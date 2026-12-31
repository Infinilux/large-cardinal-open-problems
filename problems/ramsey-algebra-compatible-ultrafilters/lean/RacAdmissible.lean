import Mathlib.Order.BooleanSubalgebra
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Equiv.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Finsupp.Encodable

/-!
整题覆盖：原文 AdmissibleFieldsUltrafilters.md 全部结论。
§2：预先给定的可数族（甚至单条二元关系）不能保证每个超滤子相容，
    全部相容迫使 A₁ = P(ω)（first_question_counterexample）。
§3：可数容许族 generated，相容超滤子恰为主超滤子（second_question_answer）。
§4：多项式加强族 𝔅（bfamily）：容许、可数、𝔅₁ = 有限-余有限域、
    每个非负系数多项式都是 𝔅-运算、相容超滤子仍恰为主超滤子；
    结合运算 f(a,b)=a+b+1 无相容幂等超滤子（rac_section4）。
编码：元组 Tuple n = Fin (n+1) → ℕ（元数 n+1）；场为幂集的布尔子代数；
多项式为 MvPolynomial (Fin (n+1)) ℕ（非负系数）。仓库原有文件只覆盖
§2、§3，§4 为本次补齐。无 sorry，核心结论不作假设。
-/

open Set
open scoped Classical

namespace Rac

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



/-! ## §4 多项式加强 -/

abbrev racPoly (n : ℕ) := MvPolynomial (Fin (n+1)) ℕ

instance rac_countable_poly (n : ℕ) : Countable (racPoly n) :=
  Function.Injective.countable
    (f := fun p : racPoly n =>
      (⟨p.support, fun d => p.coeff d, by simp [MvPolynomial.mem_support_iff]⟩ :
        (Fin (n+1) →₀ ℕ) →₀ ℕ))
    (by intro a b h; ext d
        have := congrFun (congrArg DFunLike.coe h) d
        simpa using this)

/-- 𝔅 的生成元：(3) 两类集合。 -/
def racBgenerators (n : ℕ) : Set (Set (Tuple n)) :=
  {s | ∃ p : racPoly n, ∃ F : Set ℕ, FinCof F ∧
        s = {x | MvPolynomial.eval x p ∈ F}} ∪
  {s | ∃ p q : racPoly n, Disjoint p.vars q.vars ∧
        s = {x | Z (MvPolynomial.eval x p) (MvPolynomial.eval x q)}}

def racBfamily (n : ℕ) : Field n := BooleanSubalgebra.closure (racBgenerators n)

lemma rac_bfamily_countable (n : ℕ) :
    (racBfamily n : Set (Set (Tuple n))).Countable := by
  apply closure_countable
  apply Set.Countable.mono _
    ((countable_range (fun t : racPoly n × Finset ℕ × Bool =>
      {x : Tuple n | (MvPolynomial.eval x t.1 ∈ (t.2.1 : Set ℕ)) = t.2.2})).union
     (countable_range (fun t : racPoly n × racPoly n =>
      {x : Tuple n | Z (MvPolynomial.eval x t.1) (MvPolynomial.eval x t.2)})))
  rintro s (⟨p,F,hF,rfl⟩ | ⟨p,q,_h,rfl⟩)
  · rcases hF with hF | hF
    · refine Or.inl ⟨(p, hF.toFinset, true), ?_⟩
      ext x; simp [Set.Finite.mem_toFinset]
    · refine Or.inl ⟨(p, hF.toFinset, false), ?_⟩
      ext x; simp [Set.Finite.mem_toFinset]
  · exact Or.inr ⟨(p,q), rfl⟩

lemma rac_eval_bind {m n : ℕ} (g : Fin (m+1) → racPoly n) (p : racPoly m)
    (x : Tuple n) :
    MvPolynomial.eval x (MvPolynomial.bind₁ g p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (g i)) p :=
  MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℕ) x g p

/-- 代入保持支撑不交：各 g i 的变量两两不交时如此。 -/
lemma rac_bind_disjoint {m n : ℕ} {g : Fin (m+1) → racPoly n}
    (hg : ∀ i j, i ≠ j → Disjoint (g i).vars (g j).vars)
    {p q : racPoly m} (h : Disjoint p.vars q.vars) :
    Disjoint (MvPolynomial.bind₁ g p).vars (MvPolynomial.bind₁ g q).vars := by
  rw [Finset.disjoint_left] at h ⊢
  intro k hk1 hk2
  obtain ⟨i,hi,hki⟩ := MvPolynomial.mem_vars_bind₁ g p hk1
  obtain ⟨j,hj,hkj⟩ := MvPolynomial.mem_vars_bind₁ g q hk2
  have hij : i = j := by
    by_contra hne
    exact Finset.disjoint_left.mp (hg i j hne) hki hkj
  exact h hi (hij ▸ hj)

/-- 一般代入：变量两两不交的多项式代入保持 𝔅 成员性。
    坐标置换、截面、虚拟坐标插入与多项式运算都是特例。 -/
lemma rac_b_subst {m n : ℕ} {g : Fin (m+1) → racPoly n}
    (hg : ∀ i j, i ≠ j → Disjoint (g i).vars (g j).vars)
    {Y : Set (Tuple m)} (hY : Y ∈ racBfamily m) :
    (fun x : Tuple n => fun i => MvPolynomial.eval x (g i)) ⁻¹' Y ∈ racBfamily n := by
  induction hY using BooleanSubalgebra.closure_bot_sup_induction with
  | mem Y hY =>
    rcases hY with ⟨p,F,hF,rfl⟩ | ⟨p,q,hd,rfl⟩
    · apply BooleanSubalgebra.subset_closure
      refine Or.inl ⟨MvPolynomial.bind₁ g p, F, hF, ?_⟩
      ext x; simp [rac_eval_bind]
    · apply BooleanSubalgebra.subset_closure
      refine Or.inr ⟨MvPolynomial.bind₁ g p, MvPolynomial.bind₁ g q,
        rac_bind_disjoint hg hd, ?_⟩
      ext x; simp [rac_eval_bind]
  | bot => simpa using (racBfamily n).bot_mem
  | sup _ _ _ _ ihx ihy => exact (racBfamily n).sup_mem ihx ihy
  | compl _ _ ih => exact (racBfamily n).compl_mem ih

lemma rac_bfamily_singleton (n : ℕ) (x : Tuple n) : {x} ∈ racBfamily n := by
  have he : ({x} : Set (Tuple n)) =
      ⋂ i : Fin (n+1), {y | MvPolynomial.eval y (MvPolynomial.X i) ∈ ({x i} : Set ℕ)} := by
    ext y; simp [funext_iff]
  rw [he]
  apply (racBfamily n).iInf_mem
  intro i
  apply BooleanSubalgebra.subset_closure
  exact Or.inl ⟨MvPolynomial.X i, {x i}, Or.inl (Set.finite_singleton _), rfl⟩

/-- g i = X (φ i)、φ 单射时变量两两不交。 -/
lemma rac_pairwise_X {m n : ℕ} {φ : Fin (m+1) → Fin (n+1)} (hφ : Function.Injective φ) :
    ∀ i j, i ≠ j →
      Disjoint (MvPolynomial.X (φ i) : racPoly n).vars
               (MvPolynomial.X (φ j) : racPoly n).vars := by
  intro i j hij
  rw [MvPolynomial.vars_X, MvPolynomial.vars_X]
  exact Finset.disjoint_singleton.mpr (fun h => hij (hφ h))

theorem rac_bfamily_admissible : Admissible racBfamily := by
  refine ⟨rac_bfamily_singleton, ?_, ?_⟩
  · -- 循环旋转
    intro n Y hY
    let φ : Fin (n+2) → Fin (n+2) :=
      Fin.lastCases 0 (fun i => i.succ)
    have hφ : Function.Injective φ := by
      intro i j
      refine Fin.lastCases ?_ (fun a => ?_) i <;>
        refine Fin.lastCases ?_ (fun b => ?_) j <;> intro h
      · rfl
      · simp only [φ, Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd h.symm (Fin.succ_ne_zero b)
      · simp only [φ, Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd h (Fin.succ_ne_zero a)
      · simp only [φ, Fin.lastCases_castSucc, Fin.succ_inj] at h
        rw [h]
    have h := rac_b_subst (g := fun i => MvPolynomial.X (φ i))
      (rac_pairwise_X hφ) hY
    convert h using 1
    ext x
    change cycle x ∈ Y ↔ (fun i => MvPolynomial.eval x (MvPolynomial.X (φ i))) ∈ Y
    have e : cycle x = (fun i => x (φ i)) := by
      funext i
      refine Fin.lastCases ?_ (fun a => ?_) i <;> simp [cycle, φ]
    rw [e]; simp
  · -- 固定首坐标
    intro n c Y hY
    let g : Fin (n+2) → racPoly n :=
      Fin.cases (MvPolynomial.C c) (fun i => MvPolynomial.X i)
    have hg : ∀ i j, i ≠ j → Disjoint (g i).vars (g j).vars := by
      intro i j
      refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
        intro hij
      · exact absurd rfl hij
      · simp only [g, Fin.cases_zero, Fin.cases_succ, MvPolynomial.vars_C,
          Finset.disjoint_empty_left]
      · simp only [g, Fin.cases_zero, Fin.cases_succ, MvPolynomial.vars_C,
          Finset.disjoint_empty_right]
      · have hab : a ≠ b := fun h => hij (by rw [h])
        simpa [g] using rac_pairwise_X (φ := id) Function.injective_id a b hab
    have h := rac_b_subst hg hY
    convert h using 1
    ext x
    change Fin.cons (α := fun _ => ℕ) c x ∈ Y ↔
      (fun i => MvPolynomial.eval x (g i)) ∈ Y
    have e : Fin.cons (α := fun _ => ℕ) c x =
        (fun i => MvPolynomial.eval x (g i)) := by
      funext i
      refine Fin.cases ?_ (fun a => ?_) i <;> simp [g]
    rw [e]

/-- 变量集为空的多项式求值恒定。 -/
lemma rac_eval_const_of_vars_empty {n : ℕ} {p : racPoly n} (h : p.vars = ∅)
    (x y : Tuple n) : MvPolynomial.eval x p = MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  exfalso
  have hiv : i ∈ p.vars := (MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨d, hd, hi⟩
  rw [h] at hiv
  exact Finset.notMem_empty i hiv

/-- 一元非负系数多项式：有限集的原像有限或全集，余有限集的原像余有限或空集；
    总之 {x | p(x) ∈ F} 有限或余有限。 -/
lemma rac_unary_preimage_finCof (p : racPoly 0) (F : Set ℕ) (hF : FinCof F) :
    FinCof {x : Tuple 0 | MvPolynomial.eval x p ∈ F} := by
  by_cases hv : p.vars = ∅
  · -- 常数多项式：集合为全集或空集
    by_cases hc : MvPolynomial.eval (fun _ : Fin 1 => 0) p ∈ F
    · refine Or.inr ?_
      have e : {x : Tuple 0 | MvPolynomial.eval x p ∈ F}ᶜ = ∅ := by
        ext x
        simp only [mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rw [rac_eval_const_of_vars_empty hv x (fun _ : Fin 1 => 0)]
        exact not_not.mpr hc
      rw [e]; exact Set.finite_empty
    · refine Or.inl ?_
      have e : {x : Tuple 0 | MvPolynomial.eval x p ∈ F} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rw [rac_eval_const_of_vars_empty hv x (fun _ : Fin 1 => 0)]
        exact hc
      rw [e]; exact Set.finite_empty
  · -- 非常数：p(x) ≥ x（x ≥ 1 时某单项式 ≥ x，其余项非负）
    have h0 : (0 : Fin 1) ∈ p.vars := by
      by_contra hcon
      apply hv
      ext i
      have hi : i = 0 := Fin.eq_zero i
      simp [hi, hcon]
    obtain ⟨d, hd, hd0⟩ := (MvPolynomial.mem_vars_iff_mem_support 0).mp h0
    have hge : ∀ x : Tuple 0, x 0 ≤ MvPolynomial.eval x p := by
      intro x
      by_cases hx : x 0 = 0
      · rw [hx]; exact Nat.zero_le _
      · have hterm : x 0 ≤ p.coeff d * ∏ i ∈ d.support, x i ^ d i := by
          have hprod : ∏ i ∈ d.support, x i ^ d i = x 0 ^ d 0 := by
            apply Finset.prod_eq_single 0
            · intro i _ hi
              have : i = 0 := Fin.eq_zero i
              exact absurd this hi
            · intro hcon; exact absurd hd0 hcon
          rw [hprod]
          have hc1 : 1 ≤ p.coeff d :=
            Nat.one_le_iff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hd)
          have hpow : x 0 ≤ x 0 ^ d 0 := by
            conv_lhs => rw [← pow_one (x 0)]
            apply Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.mpr hx)
            exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hd0)
          exact hpow.trans (Nat.le_mul_of_pos_left _ hc1)
        rw [MvPolynomial.eval_eq]
        exact hterm.trans (Finset.single_le_sum (f := fun d => p.coeff d * ∏ i ∈ d.support, x i ^ d i) (fun _ _ => Nat.zero_le _) hd)
    have hfin : ∀ G : Set ℕ, G.Finite →
        {x : Tuple 0 | MvPolynomial.eval x p ∈ G}.Finite := by
      intro G hG
      obtain ⟨B, hB⟩ := hG.bddAbove
      apply ((Set.finite_Iic B).preimage
        (fun a _ b _ h => tuple0_inj a b h)).subset
      intro x hx
      exact (hge x).trans (hB hx)
    rcases hF with hF | hF
    · exact Or.inl (hfin F hF)
    · refine Or.inr ?_
      have e : {x : Tuple 0 | MvPolynomial.eval x p ∈ F}ᶜ =
          {x : Tuple 0 | MvPolynomial.eval x p ∈ Fᶜ} := by
        ext x; simp
      rw [e]; exact hfin Fᶜ hF

/-- 𝔅₁ 恰为有限-余有限域。 -/
theorem rac_bfamily_zero_exact (s : Set (Tuple 0)) :
    s ∈ racBfamily 0 ↔ FinCof s := by
  constructor
  · intro hs
    induction hs using BooleanSubalgebra.closure_bot_sup_induction with
    | mem s hs =>
      rcases hs with ⟨p,F,hF,rfl⟩ | ⟨p,q,hd,rfl⟩
      · exact rac_unary_preimage_finCof p F hF
      · -- 支撑不交的一元多项式至少一个为常数
        by_cases hp : p.vars = ∅
        · have e : {x : Tuple 0 | Z (MvPolynomial.eval x p) (MvPolynomial.eval x q)} =
              {x : Tuple 0 | MvPolynomial.eval x q ∈
                {b : ℕ | Z (MvPolynomial.eval (fun _ : Fin 1 => 0) p) b}} := by
            ext x
            simp only [mem_ofPred_eq]
            rw [rac_eval_const_of_vars_empty hp x (fun _ : Fin 1 => 0)]
          rw [e]
          exact rac_unary_preimage_finCof q _ (Z_row _)
        · have hq : q.vars = ∅ := by
            by_contra hcon
            have h0p : (0 : Fin 1) ∈ p.vars := by
              by_contra hc; apply hp; ext i
              have hi : i = 0 := Fin.eq_zero i; simp [hi, hc]
            have h0q : (0 : Fin 1) ∈ q.vars := by
              by_contra hc; apply hcon; ext i
              have hi : i = 0 := Fin.eq_zero i; simp [hi, hc]
            exact Finset.disjoint_left.mp hd h0p h0q
          have e : {x : Tuple 0 | Z (MvPolynomial.eval x p) (MvPolynomial.eval x q)} =
              {x : Tuple 0 | MvPolynomial.eval x p ∈
                {a : ℕ | Z a (MvPolynomial.eval (fun _ : Fin 1 => 0) q)}} := by
            ext x
            simp only [mem_ofPred_eq]
            rw [rac_eval_const_of_vars_empty hq x (fun _ : Fin 1 => 0)]
          rw [e]
          exact rac_unary_preimage_finCof p _ (Z_column _)
    | bot => exact Or.inl Set.finite_empty
    | sup _ _ _ _ hs ht => exact hs.union ht
    | compl _ _ hs => exact hs.compl
  · intro hs
    exact field_finCof (racBfamily 0) (rac_bfamily_singleton 0) hs

/-- Teh 定义 4.13 的运算性质（对 𝔅）。 -/
def racOperation {m : ℕ} (f : racPoly m) (A : Family) : Prop :=
  ∀ (n : ℕ) (Y : Set (Tuple n)), Y ∈ A n →
    {x : Tuple (n+m) |
      Fin.snoc (fun i : Fin n => x (Fin.castAdd (m+1) i))
        (MvPolynomial.eval (fun j : Fin (m+1) => x ⟨n + j.val, by omega⟩) f) ∈ Y}
      ∈ A (n+m)

/-- 每个非负系数多项式都是 𝔅-运算。 -/
theorem rac_poly_operation {m : ℕ} (f : racPoly m) : racOperation f racBfamily := by
  intro n Y hY
  let g : Fin (n+1) → racPoly (n+m) :=
    Fin.lastCases
      (MvPolynomial.bind₁ (fun j : Fin (m+1) => MvPolynomial.X ⟨n + j.val, by omega⟩) f)
      (fun i : Fin n => MvPolynomial.X (Fin.castAdd (m+1) i))
  have hlast : ∀ k ∈ (g (Fin.last n)).vars, n ≤ k.val := by
    intro k hk
    simp only [g, Fin.lastCases_last] at hk
    obtain ⟨j,_,hkj⟩ := MvPolynomial.mem_vars_bind₁ _ f hk
    rw [MvPolynomial.vars_X] at hkj
    have : k = ⟨n + j.val, by omega⟩ := Finset.mem_singleton.mp hkj
    rw [this]; exact Nat.le_add_right n j.val
  have hg : ∀ i j, i ≠ j → Disjoint (g i).vars (g j).vars := by
    intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j <;>
      intro hij
    · exact absurd rfl hij
    · rw [Finset.disjoint_left]
      intro k hk1 hk2
      have hkn := hlast k hk1
      simp only [g, Fin.lastCases_castSucc, MvPolynomial.vars_X,
        Finset.mem_singleton] at hk2
      rw [hk2] at hkn
      simp only [Fin.val_castAdd] at hkn
      have := b.2; omega
    · rw [Finset.disjoint_left]
      intro k hk1 hk2
      have hkn := hlast k hk2
      simp only [g, Fin.lastCases_castSucc, MvPolynomial.vars_X,
        Finset.mem_singleton] at hk1
      rw [hk1] at hkn
      simp only [Fin.val_castAdd] at hkn
      have := a.2; omega
    · have hab : a ≠ b := fun h => hij (by rw [h])
      simp only [g, Fin.lastCases_castSucc, MvPolynomial.vars_X]
      refine Finset.disjoint_singleton.mpr (fun h => hab ?_)
      apply Fin.ext
      simpa using congrArg Fin.val h
  have h := rac_b_subst hg hY
  convert h using 1
  ext x
  change (Fin.snoc (fun i : Fin n => x (Fin.castAdd (m+1) i))
      (MvPolynomial.eval (fun j : Fin (m+1) => x ⟨n + j.val, by omega⟩) f) ∈ Y) ↔
    (fun i => MvPolynomial.eval x (g i)) ∈ Y
  have e : Fin.snoc (fun i : Fin n => x (Fin.castAdd (m+1) i))
        (MvPolynomial.eval (fun j : Fin (m+1) => x ⟨n + j.val, by omega⟩) f) =
      (fun i => MvPolynomial.eval x (g i)) := by
    funext i
    refine Fin.lastCases ?_ (fun a => ?_) i
    · simp only [Fin.snoc_last, g, Fin.lastCases_last]
      rw [rac_eval_bind]
      apply congrArg (fun t => MvPolynomial.eval t f)
      funext j
      simp
    · simp [g]
  rw [e]

/-- 非主超滤子含一切余有限集（A₀ 为有限-余有限域时）。 -/
lemma rac_nonprincipal_cofinite {A : Family}
    (hA0 : ∀ s : Set (Tuple 0), s ∈ A 0 ↔ FinCof s)
    (U : FieldUF (A 0)) (hn : ¬U.Principal)
    (s : Set (Tuple 0)) (hs : sᶜ.Finite) : s ∈ U.sets := by
  have hsing : ∀ a : Tuple 0, ({a} : Set (Tuple 0)) ∈ A 0 :=
    fun a => (hA0 _).mpr (Or.inl (Set.finite_singleton a))
  have hne (a : Tuple 0) : ({a} : Set (Tuple 0)) ∉ U.sets :=
    fun ha => hn (U.principal_of_singleton ha)
  exact (U.decide_mem ((hA0 s).mpr (Or.inr hs))).resolve_right
    (U.no_finite_of_no_singleton hsing hne hs)

/-- A₀ 为有限-余有限域且 Z ∈ A₂ 时，相容超滤子恰为主超滤子。 -/
theorem rac_compatible_iff_principal {A : Family} (hA : Admissible A)
    (hA0 : ∀ s : Set (Tuple 0), s ∈ A 0 ↔ FinCof s)
    (hZ : parityRelation ∈ A 1) (U : FieldUF (A 0)) :
    Compatible A U ↔ U.Principal := by
  constructor
  · intro hc
    by_contra hn
    have h := hc 0 parityRelation hZ
    have e : {a : Tuple 0 | {b : Tuple 0 | Fin.snoc a (b 0) ∈ parityRelation} ∈ U.sets}
          = {a : Tuple 0 | Even (a 0)} := by
      ext a
      change {b : Tuple 0 | Fin.snoc a (b 0) ∈ parityRelation} ∈ U.sets ↔ Even (a 0)
      rw [parity_row]
      by_cases ha : Even (a 0)
      · rw [iff_true_intro ha, iff_true]
        apply rac_nonprincipal_cofinite hA0 U hn
        have hf : ((fun b : Tuple 0 => b 0) ⁻¹' Set.Iio (a 0)).Finite :=
          (Set.finite_Iio (a 0)).preimage (fun b _ c _ h => tuple0_inj b c h)
        exact hf.subset fun b hb => lt_of_not_ge (by simpa [Z, ha] using hb)
      · have hz : {b : Tuple 0 | Z (a 0) (b 0)} = ∅ := by ext b; simp [Z, ha]
        rw [hz, iff_false_intro ha, iff_false]
        exact U.empty_notMem
    rw [e] at h
    rcases (hA0 _).mp h with hfin | hfin
    · exact odd_even_infinite.1 hfin
    · exact odd_even_infinite.2 hfin
  · exact principal_compatible hA U

lemma rac_parity_mem_bfamily : parityRelation ∈ racBfamily 1 := by
  apply BooleanSubalgebra.subset_closure
  refine Or.inr ⟨MvPolynomial.X 0, MvPolynomial.X 1, ?_, ?_⟩
  · rw [MvPolynomial.vars_X, MvPolynomial.vars_X]
    exact Finset.disjoint_singleton.mpr (by decide)
  · ext x
    simp [parityRelation, relationCylinder]

/-- f(a,b) = a+b+1 的多项式。 -/
noncomputable def racFpoly : racPoly 1 := MvPolynomial.X 0 + MvPolynomial.X 1 + 1

lemma rac_fpoly_eval (x : Tuple 1) :
    MvPolynomial.eval x racFpoly = x 0 + x 1 + 1 := by
  simp [racFpoly]

/-- f 在场超滤子上的诱导运算（张量积后推前）。 -/
def racPush (U V : FieldUF (α := Tuple 0) (racBfamily 0)) : Set (Set (Tuple 0)) :=
  {s : Set (Tuple 0) | s ∈ racBfamily 0 ∧
    {a : Tuple 0 | {b : Tuple 0 | (fun _ : Fin 1 => a 0 + b 0 + 1) ∈ s} ∈ V.sets} ∈ U.sets}

/-- 平移原像保持有限/余有限。 -/
lemma rac_translate_finCof (k : ℕ) {s : Set (Tuple 0)} (hs : FinCof s) :
    FinCof {b : Tuple 0 | (fun _ : Fin 1 => k + b 0) ∈ s} := by
  have hinj : Set.InjOn (fun b : Tuple 0 => (fun _ : Fin 1 => k + b 0)) Set.univ := by
    intro b₁ _ b₂ _ h
    apply tuple0_inj
    have := congrFun h 0
    simp only at this
    omega
  rcases hs with hs | hs
  · exact Or.inl (hs.preimage (hinj.mono (Set.subset_univ _)))
  · refine Or.inr ?_
    have e : {b : Tuple 0 | (fun _ : Fin 1 => k + b 0) ∈ s}ᶜ =
        (fun b : Tuple 0 => (fun _ : Fin 1 => k + b 0)) ⁻¹' sᶜ := by
      ext b; simp
    rw [e]
    exact hs.preimage (hinj.mono (Set.subset_univ _))

lemma rac_push_principal {U V : FieldUF (α := Tuple 0) (racBfamily 0)} {c d : Tuple 0}
    (hU : ∀ s, s ∈ U.sets ↔ s ∈ racBfamily 0 ∧ c ∈ s)
    (hV : ∀ s, s ∈ V.sets ↔ s ∈ racBfamily 0 ∧ d ∈ s) (s : Set (Tuple 0)) :
    s ∈ racPush U V ↔ s ∈ racBfamily 0 ∧ (fun _ : Fin 1 => c 0 + d 0 + 1) ∈ s := by
  have hinner : ∀ a : Tuple 0, s ∈ racBfamily 0 →
      {b : Tuple 0 | (fun _ : Fin 1 => a 0 + b 0 + 1) ∈ s} ∈ racBfamily 0 := by
    intro a hs
    rw [rac_bfamily_zero_exact] at hs ⊢
    have e : {b : Tuple 0 | (fun _ : Fin 1 => a 0 + b 0 + 1) ∈ s} =
        {b : Tuple 0 | (fun _ : Fin 1 => (a 0 + 1) + b 0) ∈ s} := by
      ext b
      simp only [mem_setOf_eq]
      have htu : (fun _ : Fin 1 => a 0 + b 0 + 1) = (fun _ : Fin 1 => (a 0 + 1) + b 0) := by
        funext i; omega
      rw [htu]
    rw [e]
    exact rac_translate_finCof (a 0 + 1) hs
  constructor
  · rintro ⟨hs, hout⟩
    refine ⟨hs, ?_⟩
    rw [hU] at hout
    obtain ⟨_, hc⟩ := hout
    change {b : Tuple 0 | (fun _ : Fin 1 => c 0 + b 0 + 1) ∈ s} ∈ V.sets at hc
    rw [hV] at hc
    exact hc.2
  · rintro ⟨hs, hcd⟩
    refine ⟨hs, ?_⟩
    rw [hU]
    have houter : {a : Tuple 0 |
        {b : Tuple 0 | (fun _ : Fin 1 => a 0 + b 0 + 1) ∈ s} ∈ V.sets} =
        {a : Tuple 0 | (fun _ : Fin 1 => (d 0 + 1) + a 0) ∈ s} := by
      ext a
      change ({b : Tuple 0 | (fun _ : Fin 1 => a 0 + b 0 + 1) ∈ s} ∈ V.sets) ↔ _
      rw [hV]
      constructor
      · rintro ⟨_, hd⟩
        simp only [mem_setOf_eq] at hd
        have e : (fun _ : Fin 1 => a 0 + d 0 + 1) = (fun _ : Fin 1 => (d 0 + 1) + a 0) := by
          funext i; omega
        rwa [e] at hd
      · intro hd
        refine ⟨hinner a hs, ?_⟩
        simp only [mem_setOf_eq]
        have e : (fun _ : Fin 1 => a 0 + d 0 + 1) = (fun _ : Fin 1 => (d 0 + 1) + a 0) := by
          funext i; omega
        rwa [e]
    refine ⟨?_, ?_⟩
    · rw [houter, rac_bfamily_zero_exact]
      exact rac_translate_finCof (d 0 + 1) ((rac_bfamily_zero_exact s).mp hs)
    · change {b : Tuple 0 | (fun _ : Fin 1 => c 0 + b 0 + 1) ∈ s} ∈ V.sets
      rw [hV]
      exact ⟨hinner c hs, hcd⟩

/-- §4 全部结论打包。 -/
theorem rac_section4 :
    Admissible racBfamily ∧
    (∀ n, (racBfamily n : Set (Set (Tuple n))).Countable) ∧
    (∀ s : Set (Tuple 0), s ∈ racBfamily 0 ↔ FinCof s) ∧
    (∀ (m : ℕ) (f : racPoly m), racOperation f racBfamily) ∧
    (∀ U : FieldUF (racBfamily 0), Compatible racBfamily U ↔ U.Principal) ∧
    (∀ a b c : ℕ, (a + b + 1) + c + 1 = a + (b + c + 1) + 1) ∧
    racOperation racFpoly racBfamily ∧
    ∀ U : FieldUF (α := Tuple 0) (racBfamily 0), Compatible racBfamily U →
      racPush U U ≠ U.sets := by
  refine ⟨rac_bfamily_admissible, rac_bfamily_countable, rac_bfamily_zero_exact,
    fun _ f => rac_poly_operation f,
    fun U => rac_compatible_iff_principal rac_bfamily_admissible
      rac_bfamily_zero_exact rac_parity_mem_bfamily U,
    fun (a b c : ℕ) => by ring, rac_poly_operation racFpoly, ?_⟩
  intro U hcomp hidem
  obtain ⟨c, hc⟩ :=
    (rac_compatible_iff_principal rac_bfamily_admissible rac_bfamily_zero_exact
      rac_parity_mem_bfamily U).mp hcomp
  have hsing : ({c} : Set (Tuple 0)) ∈ U.sets := by
    rw [hc]
    exact ⟨rac_bfamily_singleton 0 c, rfl⟩
  have hpush : ({c} : Set (Tuple 0)) ∈ racPush U U := hidem ▸ hsing
  rw [rac_push_principal hc hc] at hpush
  obtain ⟨_, hmem⟩ := hpush
  have heq : (fun _ : Fin 1 => c 0 + c 0 + 1) = c := hmem
  have := congrFun heq 0
  omega

end Rac
