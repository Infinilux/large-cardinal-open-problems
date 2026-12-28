import Mathlib.Order.BooleanSubalgebra
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Equiv.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic

/-!
Formalization of the first two open questions in W. C. Teh,
"Ramsey algebras and the existence of idempotent ultrafilters",
arXiv:1501.07353v1, Section 7.

All fields below are genuine Boolean subalgebras of power sets. The index n
denotes arity n+1. The first question is answered negatively even for a
singleton prescribed binary relation. The second has an explicit countable
admissible family whose compatible field ultrafilters are exactly principal.
-/

open Set
open scoped Classical

namespace TehAdmissible

abbrev Tuple (n : ℕ) := Fin (n+1) → ℕ
abbrev Field (n : ℕ) := BooleanSubalgebra (Set (Tuple n))
abbrev Family := (n : ℕ) → Field n

def firstSec {n : ℕ} (c : ℕ) (Y : Set (Tuple (n+1))) : Set (Tuple n) :=
  (fun x : Tuple n => Fin.cons (α := fun _ => ℕ) c x) ⁻¹' Y

def lastSec {n : ℕ} (c : ℕ) (Y : Set (Tuple (n+1))) : Set (Tuple n) :=
  (fun x => Fin.snoc x c) ⁻¹' Y

def cycle {n : ℕ} (x : Tuple (n+1)) : Tuple (n+1) :=
  Fin.snoc (fun i => x i.succ) (x 0)

structure Admissible (A : Family) : Prop where
  singleton (n : ℕ) (x : Tuple n) : {x} ∈ A n
  cyclic (n : ℕ) {Y : Set (Tuple (n+1))} : Y ∈ A (n+1) → cycle ⁻¹' Y ∈ A (n+1)
  section_first (n : ℕ) (c : ℕ) {Y : Set (Tuple (n+1))} :
    Y ∈ A (n+1) → firstSec c Y ∈ A n

lemma Admissible.section_last {A : Family} (h : Admissible A) (n : ℕ) (c : ℕ)
    {Y : Set (Tuple (n+1))} (hY : Y ∈ A (n+1)) : lastSec c Y ∈ A n := by
  have e : firstSec c (cycle ⁻¹' Y) = lastSec c Y := by
    ext x
    simp [firstSec, lastSec, cycle]
  rw [← e]
  exact h.section_first n c (h.cyclic n hY)

/-- An ultrafilter of a field, with members restricted to that field. -/
structure FieldUF {α : Type*} (B : BooleanSubalgebra (Set α)) where
  sets : Set (Set α)
  field_mem : sets ⊆ B
  top_mem : (Set.univ : Set α) ∈ sets
  empty_notMem : (∅ : Set α) ∉ sets
  inter_mem {s t : Set α} : s ∈ sets → t ∈ sets → s ∩ t ∈ sets
  up {s t : Set α} : s ∈ sets → s ⊆ t → t ∈ B → t ∈ sets
  decide_mem {s : Set α} : s ∈ B → s ∈ sets ∨ sᶜ ∈ sets

def FieldUF.Principal {α : Type*} {B : BooleanSubalgebra (Set α)} (U : FieldUF B) : Prop :=
  ∃ a : α, ∀ s : Set α, s ∈ U.sets ↔ s ∈ B ∧ a ∈ s

def FieldUF.restrict {α : Type*} (B : BooleanSubalgebra (Set α))
    (U : Ultrafilter α) : FieldUF B where
  sets := {s | s ∈ B ∧ s ∈ U}
  field_mem := fun _ h => h.1
  top_mem := ⟨B.top_mem, Filter.univ_mem⟩
  empty_notMem := fun h => Filter.empty_notMem (U : Filter α) h.2
  inter_mem hs ht := ⟨B.inf_mem hs.1 ht.1, Filter.inter_mem hs.2 ht.2⟩
  up hs hst ht := ⟨ht, Filter.mem_of_superset hs.2 hst⟩
  decide_mem {s} hs := by
    by_cases h : s ∈ U
    · exact Or.inl ⟨hs,h⟩
    · exact Or.inr ⟨B.compl_mem hs, Ultrafilter.compl_mem_iff_notMem.mpr h⟩

lemma FieldUF.principal_of_singleton {α : Type*} {B : BooleanSubalgebra (Set α)}
    (U : FieldUF B) {a : α} (ha : {a} ∈ U.sets) : U.Principal := by
  refine ⟨a, fun s => ⟨?_, ?_⟩⟩
  · intro hs
    refine ⟨U.field_mem hs, ?_⟩
    by_contra hn
    have e : s ∩ {a} = ∅ := by ext x; simp [hn]
    exact U.empty_notMem (e ▸ U.inter_mem hs ha)
  · rintro ⟨hsB, has⟩
    exact U.up ha (singleton_subset_iff.mpr has) hsB

lemma FieldUF.compl_notMem {α : Type*} {B : BooleanSubalgebra (Set α)}
    (U : FieldUF B) {s : Set α} (h : s ∈ U.sets) : sᶜ ∉ U.sets := by
  intro hc
  exact U.empty_notMem (by simpa using U.inter_mem h hc)

lemma FieldUF.union_mem_iff {α : Type*} {B : BooleanSubalgebra (Set α)}
    (U : FieldUF B) {s t : Set α} (hs : s ∈ B) (ht : t ∈ B) :
    s ∪ t ∈ U.sets ↔ s ∈ U.sets ∨ t ∈ U.sets := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have hc := U.inter_mem ((U.decide_mem hs).resolve_left hn.1)
                          ((U.decide_mem ht).resolve_left hn.2)
    exact U.compl_notMem h (by simpa only [compl_union] using hc)
  · rintro (h | h)
    · exact U.up h subset_union_left (B.sup_mem hs ht)
    · exact U.up h subset_union_right (B.sup_mem hs ht)

def Compatible (A : Family) (U : FieldUF (A 0)) : Prop :=
  ∀ (n : ℕ) (Y : Set (Tuple (n+1))), Y ∈ A (n+1) →
    {a : Tuple n | {b : Tuple 0 | Fin.snoc a (b 0) ∈ Y} ∈ U.sets} ∈ A n

lemma principal_compatible {A : Family} (hA : Admissible A)
    (U : FieldUF (A 0)) (hU : U.Principal) : Compatible A U := by
  obtain ⟨c,hc⟩ := hU
  intro n Y hY
  have e : {a : Tuple n | {b : Tuple 0 | Fin.snoc a (b 0) ∈ Y} ∈ U.sets}
      = lastSec (c 0) Y := by
    ext a
    change ({b : Tuple 0 | Fin.snoc a (b 0) ∈ Y} ∈ U.sets) ↔
      Fin.snoc a (c 0) ∈ Y
    rw [hc]
    simp only [mem_ofPred_eq, and_iff_right_iff_imp]
    intro _
    -- Fix all initial coordinates of a by repeated first sections.
    have all_sections : ∀ (k : ℕ) (x : Fin k → ℕ) (Z : Set (Tuple k)),
        Z ∈ A k → {b : Tuple 0 | Fin.snoc x (b 0) ∈ Z} ∈ A 0 := by
      intro k
      induction k with
      | zero =>
        intro x Z hZ
        convert hZ using 1
        ext b
        have he : Fin.snoc x (b 0) = b := by
          funext i
          have hi : i = Fin.last 0 := Fin.ext (by omega)
          rw [hi,Fin.snoc_last]
          rfl
        simp [he]
      | succ k ih =>
        intro x Z hZ
        let W := firstSec (x 0) Z
        have hW : W ∈ A k := hA.section_first k (x 0) hZ
        specialize ih (Fin.tail x) W hW
        convert ih using 1
        ext b
        simp only [mem_ofPred_eq, W,firstSec,mem_preimage]
        rw [Fin.cons_snoc_eq_snoc_cons,Fin.cons_self_tail]
    exact all_sections (n+1) a Y hY
  rw [e]
  exact hA.section_last n (c 0) hY

/-- A code of a finite subset of natural numbers. -/
noncomputable def decoded (m : ℕ) : Finset ℕ :=
  (Encodable.decode (α := Finset ℕ) m).getD ∅

@[simp] lemma decoded_encode (s : Finset ℕ) :
    decoded (Encodable.encode s) = s := by simp [decoded]

noncomputable def badRelation : Set (Tuple 1) :=
  {x | x 0 ∈ decoded (x 1)}

noncomputable def digitRow (a : Tuple 0) : Set (Tuple 0) :=
  {b | a 0 ∈ decoded (b 0)}

lemma row_eq (a : Tuple 0) : firstSec (a 0) badRelation = digitRow a := by
  ext b
  simp [firstSec,badRelation,digitRow]

lemma row_as_last (a : Tuple 0) :
    {b : Tuple 0 | Fin.snoc a (b 0) ∈ badRelation} = digitRow a := by
  ext b
  change (Fin.snoc (α := fun _ => ℕ) a (b 0) 0 ∈ decoded (Fin.snoc (α := fun _ => ℕ) a (b 0) (Fin.last 1))) ↔
    a 0 ∈ decoded (b 0)
  rw [Fin.snoc_apply_zero, Fin.snoc_last]

lemma tuple0_inj (a b : Tuple 0) (h : a 0 = b 0) : a = b := by
  funext i
  have hi : i = 0 := Fin.eq_zero i
  simpa [hi] using h

lemma arbitrary_pattern (H : Set (Tuple 0)) :
    ∃ U : Ultrafilter (Tuple 0), ∀ a : Tuple 0, digitRow a ∈ U ↔ a ∈ H := by
  classical
  let C : Tuple 0 → Set (Tuple 0) := fun a => if a ∈ H then digitRow a else (digitRow a)ᶜ
  obtain ⟨U,hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty (Set.range C) (by
    intro T hT
    let i : T → Tuple 0 := fun t => Classical.choose (hT t.2)
    have hi (t : T) : C (i t) = (t : Set (Tuple 0)) := Classical.choose_spec (hT t.2)
    let F : Finset ℕ := ((Finset.univ : Finset T).filter (fun t => i t ∈ H)).image
      (fun t => i t 0)
    refine ⟨fun _ => Encodable.encode F, ?_⟩
    rw [Set.mem_sInter]
    intro t ht
    let t' : T := ⟨t,ht⟩
    change (fun _ => Encodable.encode F) ∈ (t' : Set (Tuple 0))
    rw [← hi t']
    have hf : i t' 0 ∈ F ↔ i t' ∈ H := by
      simp only [F,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨r, hr,heq⟩
        exact (tuple0_inj (i r) (i t') heq) ▸ hr
      · intro h
        exact ⟨t',h,rfl⟩
    by_cases h : i t' ∈ H
    · simpa [C,h,digitRow] using hf.mpr h
    · simpa [C,h,digitRow] using mt hf.mp h)
  refine ⟨U,fun a => ?_⟩
  have hu : C a ∈ U := hU (mem_range_self a)
  by_cases h : a ∈ H
  · simpa [C,h] using hu
  · simp only [C,ite_eq_right h] at hu
    simpa [h] using (Ultrafilter.compl_mem_iff_notMem.mp hu)

theorem all_compatible_forces_full (A : Family) (hA : Admissible A)
    (hY : badRelation ∈ A 1) (h : ∀ U : FieldUF (A 0), Compatible A U) :
    A 0 = ⊤ := by
  apply BooleanSubalgebra.ext
  intro H
  constructor
  · intro _
    trivial
  · intro _
    obtain ⟨U,hU⟩ := arbitrary_pattern H
    have ha (a : Tuple 0) : digitRow a ∈ A 0 := row_eq a ▸ hA.section_first 0 (a 0) hY
    let W : FieldUF (A 0) := FieldUF.restrict (A 0) U
    have hh := h W 0 badRelation hY
    convert hh using 1
    ext a
    simp [W,FieldUF.restrict,row_as_last,ha,hU]

/-- The first §7 question, in particular for countable prescribed families. -/
theorem first_question_counterexample :
    ∃ Y : Set (Tuple 1), ∀ A : Family, Admissible A → Y ∈ A 1 →
      (A 0 : Set (Set (Tuple 0))).Countable →
      ∃ U : FieldUF (A 0), ¬Compatible A U := by
  refine ⟨badRelation,fun A hA hY hc => ?_⟩
  by_contra hn
  push Not at hn
  have e := all_compatible_forces_full A hA hY hn
  have hc' : (Set.univ : Set (Set (Tuple 0))).Countable := by
    simpa [e] using hc
  have hC : Countable (Set (Tuple 0)) := Set.countable_univ_iff.mp hc'
  obtain ⟨f,hf⟩ := exists_surjective_nat (Set (Tuple 0))
  let D : Set (Tuple 0) := {a | a ∉ f (a 0)}
  obtain ⟨n,hn⟩ := hf D
  have h : (fun _ : Fin 1 => n) ∈ f n ↔ (fun _ : Fin 1 => n) ∉ f n := by
    conv_lhs => rw [hn]
    rfl
  by_cases hp : (fun _ : Fin 1 => n) ∈ f n
  · exact h.mp hp hp
  · exact hp (h.mpr hp)



/-- The countable stages of Boolean generation; only bottom, binary join and
complement are needed. -/
def stage {α : Type*} [BooleanAlgebra α] (S : Set α) : ℕ → Set α
  | 0 => insert ⊥ S
  | n+1 => stage S n ∪ (compl '' stage S n) ∪ Set.image2 (· ⊔ ·) (stage S n) (stage S n)

lemma stage_mono {α : Type*} [BooleanAlgebra α] (S : Set α) :
    Monotone (stage S) :=
  monotone_nat_of_le_succ fun _n _a h => Or.inl (Or.inl h)

lemma closure_countable {α : Type*} [BooleanAlgebra α] {S : Set α}
    (h : S.Countable) : (BooleanSubalgebra.closure S : Set α).Countable := by
  have hS (n : ℕ) : (stage S n).Countable := by
    induction n with
    | zero => exact h.insert _
    | succ n ih => exact (ih.union (ih.image _)).union (ih.image2 ih _)
  apply (Set.countable_iUnion hS).mono
  intro x hx
  induction hx using BooleanSubalgebra.closure_bot_sup_induction with
  | mem x hx => exact Set.mem_iUnion.mpr ⟨0, Or.inr hx⟩
  | bot => exact Set.mem_iUnion.mpr ⟨0, Or.inl rfl⟩
  | sup x _ y _ ihx ihy =>
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ihx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ihy
    exact Set.mem_iUnion.mpr ⟨max i j+1, Or.inr
      ⟨x,stage_mono S (le_max_left i j) hi,y,stage_mono S (le_max_right i j) hj,rfl⟩⟩
  | compl x _ ih =>
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ih
    exact Set.mem_iUnion.mpr ⟨i+1,Or.inl (Or.inr ⟨x,hi,rfl⟩)⟩

def Z (a b : ℕ) : Prop := Even a ∧ a ≤ b

def equalityCylinder {n : ℕ} (i : Fin (n+1)) (c : ℕ) : Set (Tuple n) :=
  {x | x i = c}

def relationCylinder {n : ℕ} (i j : Fin (n+1)) : Set (Tuple n) :=
  {x | Z (x i) (x j)}

def generators (n : ℕ) : Set (Set (Tuple n)) :=
  Set.range (fun p : Fin (n+1) × ℕ => equalityCylinder p.1 p.2) ∪
  Set.range (fun p : {p : Fin (n+1) × Fin (n+1) // p.1 ≠ p.2} =>
    relationCylinder p.1.1 p.1.2)

def generated (n : ℕ) : Field n := BooleanSubalgebra.closure (generators n)

theorem generated_countable (n : ℕ) : (generated n : Set (Set (Tuple n))).Countable :=
  closure_countable ((countable_range _).union (countable_range _))

lemma eq_mem (n : ℕ) (i : Fin (n+1)) (c : ℕ) : equalityCylinder i c ∈ generated n :=
  BooleanSubalgebra.subset_closure (Or.inl ⟨(i,c),rfl⟩)

lemma rel_mem (n : ℕ) (i j : Fin (n+1)) (h : i ≠ j) :
    relationCylinder i j ∈ generated n :=
  BooleanSubalgebra.subset_closure (Or.inr ⟨⟨(i,j),h⟩,rfl⟩)

lemma generated_singleton (n : ℕ) (x : Tuple n) : {x} ∈ generated n := by
  have he : ({x} : Set (Tuple n)) = ⋂ i : Fin (n+1), equalityCylinder i (x i) := by
    ext y
    simp [equalityCylinder,funext_iff]
  rw [he]
  exact (generated n).iInf_mem (fun i => eq_mem n i (x i))

def FinCof {α : Type*} (s : Set α) : Prop := s.Finite ∨ sᶜ.Finite

lemma unary_finite (n : ℕ) (i : Fin (n+1)) (s : Set ℕ) (h : s.Finite) :
    {x : Tuple n | x i ∈ s} ∈ generated n := by
  induction s,h using Set.Finite.induction_on with
  | empty =>
    simpa using (generated n).bot_mem
  | @insert a s _ha _hs ih =>
    have he : {x : Tuple n | x i ∈ insert a s} =
      equalityCylinder i a ∪ {x : Tuple n | x i ∈ s} := by ext x; simp [equalityCylinder]
    rw [he]
    exact (generated n).sup_mem (eq_mem n i a) ih

lemma unary_finCof (n : ℕ) (i : Fin (n+1)) (s : Set ℕ) (h : FinCof s) :
    {x : Tuple n | x i ∈ s} ∈ generated n := by
  obtain h | h := h
  · exact unary_finite n i s h
  · have hc := (generated n).compl_mem (unary_finite n i sᶜ h)
    convert hc using 1
    ext x
    simp

lemma FinCof.union {α : Type*} {s t : Set α} (hs : FinCof s) (ht : FinCof t) :
    FinCof (s ∪ t) := by
  rcases hs with hs|hs
  · rcases ht with ht|ht
    · exact Or.inl (hs.union ht)
    · exact Or.inr (ht.subset (by simp))
  · exact Or.inr (hs.subset (by simp))

lemma FinCof.compl {α : Type*} {s : Set α} (h : FinCof s) : FinCof sᶜ := by
  simpa [FinCof,or_comm] using h

lemma generated_unary_finite_or_cofinite (s : Set (Tuple 0)) (h : s ∈ generated 0) :
    FinCof s := by
  induction h using BooleanSubalgebra.closure_bot_sup_induction with
  | mem s h =>
    rcases h with ⟨⟨i,c⟩,rfl⟩ | ⟨⟨⟨i,j⟩,hn⟩,_⟩
    · refine Or.inl ?_
      have he : equalityCylinder i c = {fun _ => c} := by
        ext x
        have hi : i = 0 := Fin.eq_zero i
        rw [hi]
        change x 0 = c ↔ x = (fun _ => c)
        exact ⟨fun h => tuple0_inj _ _ h,fun h => congrFun h 0⟩
      change (equalityCylinder i c).Finite
      rw [he]
      exact Set.finite_singleton _
    · exact (hn ((Fin.eq_zero i).trans (Fin.eq_zero j).symm)).elim
  | bot => exact Or.inl Set.finite_empty
  | sup _ _ _ _ hs ht => exact hs.union ht
  | compl _ _ hs => exact hs.compl

lemma field_finite {α : Type*} (B : BooleanSubalgebra (Set α))
    (hB : ∀ a : α, ({a} : Set α) ∈ B) {s : Set α} (hs : s.Finite) : s ∈ B := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact B.bot_mem
  | @insert a s _ha hf ih =>
    rw [← singleton_union]
    exact B.sup_mem (hB a) ih

lemma field_finCof {α : Type*} (B : BooleanSubalgebra (Set α))
    (hB : ∀ a : α, ({a} : Set α) ∈ B) {s : Set α} (hs : FinCof s) : s ∈ B := by
  obtain hf | hf := hs
  · exact field_finite B hB hf
  · simpa using B.compl_mem (field_finite B hB hf)

theorem generated_unary_exact (s : Set (Tuple 0)) : s ∈ generated 0 ↔ FinCof s :=
  ⟨generated_unary_finite_or_cofinite s,field_finCof (generated 0) (generated_singleton 0)⟩

lemma Z_row (c : ℕ) : FinCof {b : ℕ | Z c b} := by
  by_cases hc : Even c
  · refine Or.inr ((Set.finite_Iio c).subset ?_)
    intro b hb
    simp only [mem_compl_iff,mem_ofPred_eq,Z,hc,true_and] at hb
    exact lt_of_not_ge hb
  · refine Or.inl ?_
    have e : {b : ℕ | Z c b} = ∅ := by ext b; simp [Z,hc]
    rw [e]
    exact Set.finite_empty

lemma Z_column (c : ℕ) : FinCof {a : ℕ | Z a c} :=
  Or.inl ((Set.finite_Iic c).subset fun _a ha => ha.2)

/-- Substitute constants and pairwise distinct remaining coordinates. -/
def substTuple {m n : ℕ} (r : Fin (m+1) → Sum (Fin (n+1)) ℕ)
    (x : Tuple n) : Tuple m :=
  fun i => (r i).elim x id

lemma generated_substitution {m n : ℕ} (r : Fin (m+1) → Sum (Fin (n+1)) ℕ)
    (hr : ∀ i j k, r i = Sum.inl k → r j = Sum.inl k → i = j)
    {Y : Set (Tuple m)} (hY : Y ∈ generated m) :
    substTuple r ⁻¹' Y ∈ generated n := by
  induction hY using BooleanSubalgebra.closure_bot_sup_induction with
  | mem Y hY =>
    rcases hY with ⟨⟨i,c⟩,rfl⟩ | ⟨⟨⟨i,j⟩,hn⟩,rfl⟩
    · cases hi : r i with
      | inl k =>
        convert eq_mem n k c using 1
        ext x
        simp [substTuple,equalityCylinder,hi]
      | inr a =>
        by_cases he : a = c
        · convert (generated n).top_mem using 1
          ext x; simp [substTuple,equalityCylinder,hi,he]
        · convert (generated n).bot_mem using 1
          ext x; simp [substTuple,equalityCylinder,hi,he]
    · cases hi : r i with
      | inl k =>
        cases hj : r j with
        | inl l =>
          have hkl : k ≠ l := fun e => hn (hr i j k hi (e ▸ hj))
          convert rel_mem n k l hkl using 1
          ext x
          simp [substTuple,relationCylinder,hi,hj]
        | inr b =>
          convert unary_finCof n k {a : ℕ | Z a b} (Z_column b) using 1
          ext x; simp [substTuple,relationCylinder,hi,hj]
      | inr a =>
        cases hj : r j with
        | inl k =>
          convert unary_finCof n k {b : ℕ | Z a b} (Z_row a) using 1
          ext x; simp [substTuple,relationCylinder,hi,hj]
        | inr b =>
          by_cases he : Z a b
          · convert (generated n).top_mem using 1
            ext x; simp [substTuple,relationCylinder,hi,hj,he]
          · convert (generated n).bot_mem using 1
            ext x; simp [substTuple,relationCylinder,hi,hj,he]
  | bot => simpa using (generated n).bot_mem
  | sup _ _ _ _ ihx ihy => exact (generated n).sup_mem ihx ihy
  | compl _ _ ih => exact (generated n).compl_mem ih

theorem generated_admissible : Admissible generated := by
  refine ⟨generated_singleton,?_,?_⟩
  · intro n Y hY
    let r : Fin (n+2) → Sum (Fin (n+2)) ℕ := Fin.lastCases (Sum.inl 0)
      (fun i => Sum.inl i.succ)
    have hr : ∀ i j k, r i = Sum.inl k → r j = Sum.inl k → i = j := by
      intro i j k
      refine Fin.lastCases ?_ (fun a => ?_) i
      · refine Fin.lastCases ?_ (fun b => ?_) j
        · simp
        · simp only [r,Fin.lastCases_last,Fin.lastCases_castSucc,Sum.inl.injEq]
          intro h1 h2
          exact (Fin.succ_ne_zero b (h2.trans h1.symm)).elim
      · refine Fin.lastCases ?_ (fun b => ?_) j
        · simp only [r,Fin.lastCases_last,Fin.lastCases_castSucc,Sum.inl.injEq]
          intro h1 h2
          exact (Fin.succ_ne_zero a (h1.trans h2.symm)).elim
        · simp [r]
          aesop
    have h := generated_substitution r hr hY
    convert h using 1
    ext x
    change cycle x ∈ Y ↔ substTuple r x ∈ Y
    have e : cycle x = substTuple r x := by
      funext i
      refine Fin.lastCases ?_ (fun a => ?_) i <;> simp [cycle,substTuple,r]
    rw [e]
  · intro n c Y hY
    let r : Fin (n+2) → Sum (Fin (n+1)) ℕ := Fin.cases (Sum.inr c) (fun i => Sum.inl i)
    have hr : ∀ i j k, r i = Sum.inl k → r j = Sum.inl k → i = j := by
      intro i j k
      refine Fin.cases ?_ (fun a => ?_) i
      · simp [r]
      · refine Fin.cases ?_ (fun b => ?_) j
        · simp [r]
        · simp [r]; aesop
    have h := generated_substitution r hr hY
    convert h using 1
    ext x
    change Fin.cons (α := fun _ => ℕ) c x ∈ Y ↔ substTuple r x ∈ Y
    have e : Fin.cons (α := fun _ => ℕ) c x = substTuple r x := by
      funext i
      refine Fin.cases ?_ (fun a => ?_) i <;> simp [substTuple,r]
    rw [e]

lemma FieldUF.no_finite_of_no_singleton {α : Type*} {B : BooleanSubalgebra (Set α)}
    (U : FieldUF B) (hB : ∀ a : α, ({a} : Set α) ∈ B)
    (hU : ∀ a : α, ({a} : Set α) ∉ U.sets) {s : Set α} (hs : s.Finite) :
    s ∉ U.sets := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact U.empty_notMem
  | @insert a s _ha hf ih =>
    rw [← singleton_union,U.union_mem_iff (hB a) (field_finite B hB hf)]
    exact not_or.mpr ⟨hU a,ih⟩

lemma nonprincipal_cofinite (U : FieldUF (generated 0)) (hn : ¬U.Principal)
    (s : Set (Tuple 0)) (hs : sᶜ.Finite) : s ∈ U.sets := by
  have hne (a : Tuple 0) : ({a} : Set (Tuple 0)) ∉ U.sets :=
    fun ha => hn (U.principal_of_singleton ha)
  exact (U.decide_mem (generated_unary_exact s |>.mpr (Or.inr hs))).resolve_right
    (U.no_finite_of_no_singleton (generated_singleton 0) hne hs)

def parityRelation : Set (Tuple 1) := relationCylinder 0 1

lemma parity_mem : parityRelation ∈ generated 1 := rel_mem 1 0 1 (by decide)

lemma parity_row (a : Tuple 0) :
    {b : Tuple 0 | Fin.snoc a (b 0) ∈ parityRelation} =
      {b : Tuple 0 | Z (a 0) (b 0)} := by
  ext b
  change Z (Fin.snoc (α := fun _ => ℕ) a (b 0) 0) (Fin.snoc (α := fun _ => ℕ) a (b 0) (Fin.last 1)) ↔ Z (a 0) (b 0)
  rw [Fin.snoc_apply_zero,Fin.snoc_last]

lemma odd_even_infinite : ({a : Tuple 0 | Even (a 0)} : Set (Tuple 0)).Infinite ∧
    ({a : Tuple 0 | ¬Even (a 0)} : Set (Tuple 0)).Infinite := by
  constructor
  · apply (Set.infinite_range_of_injective (f := fun k : ℕ => fun _ : Fin 1 => 2*k)
      (by intro x y h; have e := congrFun h 0; simp only at e; omega)).mono
    rintro _ ⟨k,rfl⟩
    change Even (2*k)
    exact ⟨k,by omega⟩
  · apply (Set.infinite_range_of_injective (f := fun k : ℕ => fun _ : Fin 1 => 2*k+1)
      (by intro x y h; have e := congrFun h 0; simp only at e; omega)).mono
    rintro _ ⟨k,rfl⟩
    change ¬ Even (2*k+1)
    rintro ⟨j,h⟩
    omega

lemma cannot_compatible_nonprincipal (U : FieldUF (generated 0)) (hn : ¬U.Principal) :
    ¬ Compatible generated U := by
  intro hc
  have h := hc 0 parityRelation parity_mem
  have e : {a : Tuple 0 | {b : Tuple 0 | Fin.snoc a (b 0) ∈ parityRelation} ∈ U.sets}
        = {a : Tuple 0 | Even (a 0)} := by
    ext a
    change {b : Tuple 0 | Fin.snoc a (b 0) ∈ parityRelation} ∈ U.sets ↔ Even (a 0)
    rw [parity_row]
    by_cases ha : Even (a 0)
    · rw [iff_true_intro ha,iff_true]
      apply nonprincipal_cofinite U hn
      have hf : ((fun b : Tuple 0 => b 0) ⁻¹' Set.Iio (a 0)).Finite :=
        (Set.finite_Iio (a 0)).preimage (fun b _ c _ h => tuple0_inj b c h)
      exact hf.subset fun b hb => lt_of_not_ge (by simpa [Z,ha] using hb)
    · have hz : {b : Tuple 0 | Z (a 0) (b 0)} = ∅ := by ext b; simp [Z,ha]
      rw [hz]
      rw [iff_false_intro ha,iff_false]
      exact U.empty_notMem
  rw [e] at h
  rcases generated_unary_finite_or_cofinite _ h with hfin | hfin
  · exact odd_even_infinite.1 hfin
  · exact odd_even_infinite.2 hfin

/-- The second §7 question: the displayed countable family is admissible and
a field ultrafilter is compatible exactly when principal. -/
theorem second_question_answer :
    ∃ A : Family, Admissible A ∧ (∀ n, (A n : Set (Set (Tuple n))).Countable) ∧
      ∀ U : FieldUF (A 0), Compatible A U ↔ U.Principal := by
  refine ⟨generated,generated_admissible,generated_countable,fun U => ⟨?_,?_⟩⟩
  · intro h
    by_contra hn
    exact cannot_compatible_nonprincipal U hn h
  · exact principal_compatible generated_admissible U

#print axioms first_question_counterexample
#print axioms second_question_answer

end TehAdmissible

