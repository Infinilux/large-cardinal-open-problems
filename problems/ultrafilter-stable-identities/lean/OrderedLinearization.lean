import Mathlib.ModelTheory.Quotients
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Dedup
import Mathlib.Data.Finset.Card
import Mathlib.Order.Filter.Finite

/-!
# Ordered linearization of ultrafilter-stable identities

Goranko, arXiv:2612.30836v1, §8.1; Saveliev, *Ultrafilter Extensions
of Models*, Pisa 2013, p.29. We use Mathlib first-order terms over arbitrary
finitary signatures and the actual canonical Fubini operations on ultrafilters.
-/

namespace OrderedLinearization
open FirstOrder
open Filter
open Set
open scoped Classical
noncomputable section

variable {A : Type*}

theorem mem_bind_iff {B : Type*} (u : Ultrafilter A) (f : A → Ultrafilter B)
    (S : Set B) :
    S ∈ u.bind f ↔ {a | S ∈ f a} ∈ u := Filter.mem_bind'

/-- The canonical ordered Fubini product, on actual finite tuples. -/
def tensor : (n : ℕ) → (Fin n → Ultrafilter A) → Ultrafilter (Fin n → A)
  | 0,_ => pure Fin.elim0
  | n+1,u => (u 0).bind (fun a =>
      Ultrafilter.map (Fin.cons a) (tensor n (fun i => u i.succ)))

theorem tensor_succ_eventually {n : ℕ} (u : Fin (n+1) → Ultrafilter A)
    (P : (Fin (n+1) → A) → Prop) :
    (∀ᶠ v in tensor (n+1) u, P v) ↔
      ∀ᶠ a in u 0, ∀ᶠ v in tensor n (fun i => u i.succ), P (Fin.cons a v) := by
  change {v | P v} ∈ (u 0).bind _ ↔ _
  rw [mem_bind_iff]
  rfl

/-- Weak lifted relation: every rectangle of large sets meets the original
relation. This is not the stronger Fubini quantifier relation. -/
def WeakLift {n : ℕ} (R : (Fin n → A) → Prop)
    (u : Fin n → Ultrafilter A) : Prop :=
  ∀ B : Fin n → Set A, (∀ i, B i ∈ u i) →
    ∃ v : Fin n → A, (∀ i, v i ∈ B i) ∧ R v

theorem weak_diagonal_iff (u v : Ultrafilter A) :
    WeakLift (fun xs : Fin 2 → A => xs 0 = xs 1) (Fin.cons u (Fin.cons v Fin.elim0))
      ↔ u = v := by
  constructor
  · intro h
    apply Ultrafilter.ext
    intro B
    by_contra! hh
    rcases hh with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · have hv' : Bᶜ ∈ v := Ultrafilter.compl_mem_iff_notMem.mpr hv
      obtain ⟨x,hx,he⟩ := h (Fin.cons B (Fin.cons Bᶜ Fin.elim0))
        (by
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact hu
          · exact Fin.cases hv' (fun k => Fin.elim0 k) j)
      have h₀ : x 0 ∈ B := hx 0
      have h₁ : x 1 ∈ Bᶜ := hx 1
      exact h₁ (he ▸ h₀)
    · have hu' : Bᶜ ∈ u := Ultrafilter.compl_mem_iff_notMem.mpr hu
      obtain ⟨x,hx,he⟩ := h (Fin.cons Bᶜ (Fin.cons B Fin.elim0))
        (by
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact hu'
          · exact Fin.cases hv (fun k => Fin.elim0 k) j)
      have h₀ : x 0 ∈ Bᶜ := hx 0
      have h₁ : x 1 ∈ B := hx 1
      exact h₀ (he.symm ▸ h₁)
  · rintro rfl B hB
    have h₀ : B 0 ∈ u := hB 0
    have h₁ : B 1 ∈ u := hB 1
    obtain ⟨a,ha⟩ := Ultrafilter.nonempty_of_mem (inter_mem h₀ h₁)
    refine ⟨fun _ => a,?_,rfl⟩
    intro i
    refine Fin.cases ha.1 (fun j => ?_) i
    exact Fin.cases ha.2 (fun k => Fin.elim0 k) j

variable {L : Language} [L.Structure A]

/-- Goranko's canonical extension of each operation and basic relation. -/
@[instance_reducible]
def ultraStructure : L.Structure (Ultrafilter A) where
  funMap f u := Ultrafilter.map (Language.Structure.funMap f) (tensor _ u)
  RelMap R u := WeakLift (Language.Structure.RelMap R) u

def ultraEval {X : Type*} (u : X → Ultrafilter A) (t : L.Term X) : Ultrafilter A :=
  @Language.Term.realize L (Ultrafilter A) ultraStructure _ u t

/-- Concatenate finite leaf lists in the operation's canonical argument order. -/
def concatFin {B : Type*} : (n : ℕ) → (Fin n → List B) → List B
  | 0,_ => []
  | n+1,l => l 0 ++ concatFin n (fun i => l i.succ)

def leaves {X : Type*} : L.Term X → List X
  | .var x => [x]
  | .func (l := n) _ ts => concatFin n (fun i => leaves (ts i))

/-- Linearize a term by variables (original variable, row number), with
strictly increasing row numbers in the full leaf order. -/
def Variant {X : Type*} (t : L.Term X) (s : L.Term (X × ℕ)) : Prop :=
  s.relabel Prod.fst = t ∧ (leaves s |>.map Prod.snd).Pairwise (· < ·)

def BoundedVariant {X : Type*} (t : L.Term X) (lo hi : ℕ)
    (s : L.Term (X × ℕ)) : Prop :=
  Variant t s ∧ lo ≤ hi ∧
    ∀ v ∈ leaves s, lo ≤ v.2 ∧ v.2 < hi

def ArgsVariant {X : Type*} {n : ℕ} (ts : Fin n → L.Term X)
    (lo hi : ℕ) (ss : Fin n → L.Term (X × ℕ)) : Prop :=
  (∀ i, (ss i).relabel Prod.fst = ts i) ∧
  (concatFin n (fun i => (leaves (ss i)).map Prod.snd)).Pairwise (· < ·) ∧
  lo ≤ hi ∧
  ∀ r ∈ concatFin n (fun i => (leaves (ss i)).map Prod.snd), lo ≤ r ∧ r < hi

theorem concatFin_map {B C : Type*} (n : ℕ) (f : B → C) (l : Fin n → List B) :
    (concatFin n l).map f = concatFin n (fun i => (l i).map f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [concatFin,ih]

theorem args_variant_cons {X : Type*} {n lo mid hi : ℕ}
    {t : L.Term X} {s : L.Term (X × ℕ)} {ts : Fin n → L.Term X}
    {ss : Fin n → L.Term (X × ℕ)}
    (hh : BoundedVariant t lo mid s) (ht : ArgsVariant ts mid hi ss) :
    ArgsVariant (Fin.cons t ts) lo hi (Fin.cons s ss) := by
  rcases hh with ⟨⟨he,hord⟩,hle,hbd⟩
  rcases ht with ⟨ht,htord,htle,htbd⟩
  have hhbd : ∀ r ∈ (leaves s).map Prod.snd, lo ≤ r ∧ r < mid := by
    intro r hr
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    exact hbd v hv
  refine ⟨?_,?_,le_trans hle htle,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [he,ht]
  · simp only [concatFin,Fin.cons_zero,Fin.cons_succ,List.pairwise_append]
    exact ⟨hord,htord,fun r hr q hq => lt_of_lt_of_le (hhbd r hr).2 (htbd q hq).1⟩
  · intro r hr
    simp only [concatFin,Fin.cons_zero,Fin.cons_succ,List.mem_append] at hr
    rcases hr with hr | hr
    · exact ⟨(hhbd r hr).1,lt_of_lt_of_le (hhbd r hr).2 htle⟩
    · exact ⟨le_trans hle (htbd r hr).1,(htbd r hr).2⟩

theorem args_to_term_variant {X : Type*} {n lo hi : ℕ} {f : L.Functions n}
    {ts : Fin n → L.Term X} {ss : Fin n → L.Term (X × ℕ)}
    (h : ArgsVariant ts lo hi ss) :
    BoundedVariant (.func f ts) lo hi (.func f ss) := by
  refine ⟨⟨?_,?_⟩,h.2.2.1,?_⟩
  · change L.func f (fun i => (ss i).relabel Prod.fst) = L.func f ts
    exact congrArg (L.func f) (funext h.1)
  · change ((concatFin n (fun i => leaves (ss i))).map Prod.snd).Pairwise (· < ·)
    rw [concatFin_map]
    exact h.2.1
  · intro v hv
    apply h.2.2.2 v.2
    rw [← concatFin_map]
    exact List.mem_map.mpr ⟨v,hv,rfl⟩

/-- A single common free ultrafilter will supply all increasing rows.
Using atTop also shows every finite lower bound on the row is large. -/
def freeRows : Ultrafilter ℕ := Ultrafilter.of atTop

theorem freeRows_large (lo : ℕ) : ∀ᶠ n in freeRows, lo ≤ n :=
  Eventually.filter_mono (Ultrafilter.of_le atTop) (eventually_atTop.mpr ⟨lo,fun _ h => h⟩)

/-- For any finite list of terms, combine their individually available
ordered variants using consecutive disjoint row intervals. -/
theorem args_eventually_variant {X : Type*} (a : X × ℕ → A) (n : ℕ)
    (ts : Fin n → L.Term X) (u : X → Ultrafilter A)
    (ht : ∀ i lo, ∀ᶠ v in ultraEval u (ts i),
      ∃ hi s, BoundedVariant (ts i) lo hi s ∧ s.realize a = v)
    (lo : ℕ) :
    ∀ᶠ v : Fin n → A in tensor n (fun i => ultraEval u (ts i)),
      ∃ hi ss, ArgsVariant ts lo hi ss ∧ ∀ i, (ss i).realize a = v i := by
  induction n generalizing lo with
  | zero =>
    change _ ∈ (pure (Fin.elim0 : Fin 0 → A) : Ultrafilter _) 
    rw [Ultrafilter.mem_pure]
    refine ⟨lo,Fin.elim0,⟨fun i => Fin.elim0 i,by simp [concatFin],le_rfl,
      fun _ h => False.elim (by simp [concatFin] at h)⟩,fun i => Fin.elim0 i⟩
  | succ n ih =>
    apply (tensor_succ_eventually _ _).mpr
    refine (ht 0 lo).mono ?_
    intro v ⟨mid,s,hs,hvs⟩
    have hh := ih (fun i => ts i.succ) (fun i lo => ht i.succ lo) mid
    refine hh.mono ?_
    intro w ⟨hi,ss,hss,hww⟩
    refine ⟨hi,Fin.cons s ss,?_,?_⟩
    · rw [← Fin.cons_self_tail ts]
      exact args_variant_cons hs hss
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [hvs,hww]

/-- Forward ordered-range lemma. Every term evaluated on pushforwards of
the same free ultrafilter has a large set of values represented by a
variable-linearized copy using successively increasing rows. -/
theorem term_eventually_variant {X : Type*} (a : X × ℕ → A)
    (t : L.Term X) (lo : ℕ) :
    ∀ᶠ v in ultraEval (fun x => Ultrafilter.map (fun n => a (x,n)) freeRows) t,
      ∃ hi s, BoundedVariant t lo hi s ∧ s.realize a = v := by
  induction t generalizing lo with
  | var x =>
    change {v | ∃ hi s, BoundedVariant (.var x) lo hi s ∧ s.realize a = v} ∈
      Ultrafilter.map (fun n => a (x,n)) freeRows
    rw [Ultrafilter.mem_map]
    apply Filter.mem_of_superset (freeRows_large lo)
    intro n hn
    change lo ≤ n at hn
    refine ⟨n+1,.var (x,n),⟨⟨rfl,by simp [leaves]⟩,by omega,?_⟩,rfl⟩
    intro v hv
    simp only [leaves,List.mem_singleton] at hv
    subst v
    exact ⟨hn,Nat.lt_succ_self n⟩
  | @func n f ts ih =>
    change {v | ∃ hi s, BoundedVariant (.func f ts) lo hi s ∧ s.realize a = v} ∈
      Ultrafilter.map (Language.Structure.funMap f) (tensor n (fun i =>
        ultraEval (fun x => Ultrafilter.map (fun j => a (x,j)) freeRows) (ts i)))
    rw [Ultrafilter.mem_map]
    apply Filter.mem_of_superset (args_eventually_variant a n ts _ ih lo)
    rintro v ⟨hi,ss,hss,hv⟩
    refine ⟨hi,.func f ss,args_to_term_variant hss,?_⟩
    rw [Language.Term.realize_func,funext hv]

universe u v

/-- Positive atomic formulas, separating logical equality from the weakly
lifted basic relations. All terms are Mathlib first-order terms. -/
inductive Atom (L : Language.{u,v}) (X : Type u)
  | eq : L.Term X → L.Term X → Atom L X
  | rel {n : ℕ} : L.Relations n → (Fin n → L.Term X) → Atom L X

namespace Atom

def Holds {L : Language.{u,v}} {X : Type u} {M : Type*} [L.Structure M]
    (a : X → M) : Atom L X → Prop
  | .eq t s => t.realize a = s.realize a
  | .rel R ts => Language.Structure.RelMap R (fun i => (ts i).realize a)

def Valid {L : Language.{u,v}} {X : Type u} (M : Type*) [L.Structure M]
    (φ : Atom L X) : Prop :=
  ∀ a : X → M, Holds a φ

def Models {L : Language.{u,v}} {X : Type u} (M : Type*) [L.Structure M]
    (Γ : Set (Atom L X)) : Prop :=
  ∀ φ ∈ Γ, Valid M φ

def UltraHolds {L : Language.{u,v}} {X : Type u} {M : Type*} [L.Structure M]
    (a : X → Ultrafilter M) (φ : Atom L X) : Prop :=
  @Holds L X (Ultrafilter M) ultraStructure a φ

theorem ultraHolds_eq {L : Language.{u,v}} {X : Type u} {M : Type*}
    [L.Structure M] (a : X → Ultrafilter M) (t s : L.Term X) :
    UltraHolds a (.eq t s) ↔ ultraEval a t = ultraEval a s := Iff.rfl

theorem ultraHolds_rel {L : Language.{u,v}} {X : Type u} {M : Type*}
    [L.Structure M] (a : X → Ultrafilter M) {n : ℕ}
    (R : L.Relations n) (ts : Fin n → L.Term X) :
    UltraHolds a (.rel R ts) ↔ WeakLift (Language.Structure.RelMap R)
      (fun i => ultraEval a (ts i)) := Iff.rfl

/-- The universal validity of an atom in the ultrafilter extensions of
all nonempty models of the given atomic theory. -/
def Stable {L : Language.{u,v}} {X : Type u}
    (Γ : Set (Atom L X)) (φ : Atom L X) : Prop :=
  ∀ (M : Type u) [L.Structure M] [Nonempty M], Models M Γ →
    ∀ a : X → Ultrafilter M, UltraHolds a φ

def EntailsAlignment {L : Language.{u,v}} {X : Type u}
    (Γ : Set (Atom L X)) (ψ : Atom L (X × ℕ)) : Prop :=
  ∀ (M : Type u) [L.Structure M] [Nonempty M], Models M Γ → Valid M ψ

/-- Ordered alignments are linear in each term; identifying fresh variables
having the same original label recovers the original atom. -/
inductive Alignment {L : Language.{u,v}} {X : Type u} :
    Atom L X → Atom L (X × ℕ) → Prop
  | eq {t s : L.Term X} {t' s' : L.Term (X × ℕ)} :
      Variant t t' → Variant s s' → Alignment (.eq t s) (.eq t' s')
  | rel {n : ℕ} {R : L.Relations n} {ts : Fin n → L.Term X}
      {ss : Fin n → L.Term (X × ℕ)} :
      (∀ i, Variant (ts i) (ss i)) → Alignment (.rel R ts) (.rel R ss)

section Free
variable {L : Language.{u,v}} {X : Type u} (Γ : Set (Atom L X))

/-- The auxiliary variable guarantees a nonempty term structure even for
empty original variable sets and purely nullary relations. -/
abbrev FreeVar (X : Type u) := Option (X × ℕ)

abbrev Raw (L : Language.{u,v}) (X : Type u) := L.Term (FreeVar X)

def UniversalEq (s t : Raw L X) : Prop :=
  ∀ (M : Type u) [L.Structure M] [Nonempty M], Models M Γ →
    ∀ a : FreeVar X → M, s.realize a = t.realize a

def freeSetoid : Setoid (Raw L X) where
  r := UniversalEq Γ
  iseqv :=
    ⟨fun _ _ _ _ _ _ => rfl,
     fun h M _ _ hM a => (h M hM a).symm,
     fun h h' M _ _ hM a => (h M hM a).trans (h' M hM a)⟩

@[instance_reducible]
def rawStructure : L.Structure (Raw L X) where
  funMap f ts := .func f ts
  RelMap R ts :=
    ∀ (M : Type u) [L.Structure M] [Nonempty M], Models M Γ →
      ∀ a : FreeVar X → M, Language.Structure.RelMap R
        (fun i => (ts i).realize a)

@[instance_reducible]
def freePrestructure : L.Prestructure (freeSetoid Γ) where
  toStructure := rawStructure Γ
  fun_equiv := by
    intro n f ts ss h
    change UniversalEq Γ (.func f ts) (.func f ss)
    intro M _ _ hM a
    rw [Language.Term.realize_func,Language.Term.realize_func]
    congr 1
    funext i
    exact h i M hM a
  rel_equiv := by
    intro n R ts ss h
    change (∀ (M : Type u) [L.Structure M] [Nonempty M], Models M Γ →
        ∀ a : FreeVar X → M, Language.Structure.RelMap R
          (fun i => (ts i).realize a)) =
      (∀ (M : Type u) [L.Structure M] [Nonempty M], Models M Γ →
        ∀ a : FreeVar X → M, Language.Structure.RelMap R
          (fun i => (ss i).realize a))
    apply propext
    constructor
    · intro hts M _ _ hM a
      rw [← funext (fun i => h i M hM a)]
      exact hts M hM a
    · intro hss M _ _ hM a
      rw [funext (fun i => h i M hM a)]
      exact hss M hM a

abbrev Free := Quotient (freeSetoid Γ)

@[instance_reducible]
def freeStructure : L.Structure (Free Γ) :=
  let _ : L.Prestructure (freeSetoid Γ) := freePrestructure Γ
  Language.quotientStructure

theorem raw_realize_subst {Y : Type*} (t : L.Term Y) (a : Y → Raw L X) :
    @Language.Term.realize L (Raw L X) (rawStructure Γ) Y a t = t.subst a := by
  induction t with
  | var => rfl
  | func f ts ih =>
    change L.func f (fun i => @Language.Term.realize L _ (rawStructure Γ) Y a (ts i)) =
      L.func f (fun i => (ts i).subst a)
    rw [funext ih]

theorem free_eval_mk {Y : Type*} (t : L.Term Y) (a : Y → Raw L X) :
    @Language.Term.realize L (Free Γ) (freeStructure Γ) Y (fun i => Quotient.mk' (s := freeSetoid Γ) (a i)) t =
      Quotient.mk' (s := freeSetoid Γ) (t.subst a) := by
  let _ : L.Prestructure (freeSetoid Γ) := freePrestructure Γ
  have h := Language.Term.realize_quotient_mk' (freeSetoid Γ) t a
  change @Language.Term.realize L (Free Γ) (freeStructure Γ) Y (fun i => Quotient.mk' (s := freeSetoid Γ) (a i)) t =
    Quotient.mk' (s := freeSetoid Γ)
      (@Language.Term.realize L (Raw L X) (rawStructure Γ) Y a t) at h
  rwa [raw_realize_subst] at h

/-- Evaluation in the free quotient is exactly universal atomic consequence
of the corresponding substitution in all models of the base theory. -/
theorem free_atom_iff {Y : Type u} (φ : Atom L Y) (a : Y → Raw L X) :
    @Holds L Y (Free Γ) (freeStructure Γ) (fun i => Quotient.mk' (s := freeSetoid Γ) (a i)) φ ↔
      ∀ (M : Type u) [L.Structure M] [Nonempty M], Models M Γ →
        ∀ b : FreeVar X → M, Holds (fun i => (a i).realize b) φ := by
  cases φ with
  | eq t s =>
    change (@Language.Term.realize L (Free Γ) (freeStructure Γ) Y
      (fun i => Quotient.mk' (s := freeSetoid Γ) (a i)) t =
        @Language.Term.realize L (Free Γ) (freeStructure Γ) Y
          (fun i => Quotient.mk' (s := freeSetoid Γ) (a i)) s) ↔ _
    rw [free_eval_mk,free_eval_mk,Quotient.eq']
    change UniversalEq Γ (t.subst a) (s.subst a) ↔ _
    constructor
    · intro h M _ _ hM b
      have he := h M hM b
      simpa only [Language.Term.realize_subst,Holds] using he
    · intro h M _ _ hM b
      simpa only [Language.Term.realize_subst,Holds] using h M hM b
  | rel R ts =>
    let _ : L.Prestructure (freeSetoid Γ) := freePrestructure Γ
    let _ : L.Structure (Free Γ) := freeStructure Γ
    change Language.Structure.RelMap R (fun i =>
      @Language.Term.realize L (Free Γ) (freeStructure Γ) Y
        (fun i => Quotient.mk' (s := freeSetoid Γ) (a i)) (ts i)) ↔ _
    simp only [free_eval_mk]
    refine (Language.relMap_quotient_mk' (freeSetoid Γ) R
      (fun i => (ts i).subst a)).trans ?_
    change (∀ (M : Type u) [L.Structure M] [Nonempty M], Models M Γ →
      ∀ b : FreeVar X → M, Language.Structure.RelMap R
        (fun i => ((ts i).subst a).realize b)) ↔ _
    simp only [Language.Term.realize_subst,Holds]

theorem free_models : @Models L X (Free Γ) (freeStructure Γ) Γ := by
  let _ : L.Structure (Free Γ) := freeStructure Γ
  intro φ hφ b
  let a : X → Raw L X := fun i => (Quotient.exists_rep (b i)).choose
  have ha : (fun i => (Quotient.mk' (s := freeSetoid Γ) (a i) : Free Γ)) = b :=
    funext (fun i => (Quotient.exists_rep (b i)).choose_spec)
  rw [← ha]
  exact (free_atom_iff Γ φ a).mpr (fun M _ _ hM b' => hM φ hφ _)

def generators (x : X × ℕ) : Free Γ :=
  Quotient.mk' (s := freeSetoid Γ) (.var (some x))

theorem generator_truth_entails (ψ : Atom L (X × ℕ))
    (h : @Holds L (X × ℕ) (Free Γ) (freeStructure Γ) (generators Γ) ψ) :
    EntailsAlignment Γ ψ := by
  have he := (free_atom_iff Γ ψ (fun i => .var (some i))).mp h
  intro M _ _ hM a
  let b : FreeVar X → M := fun i => i.elim (Classical.choice inferInstance) a
  exact he M hM b

/-- The forward implication in the ordered alignment characterization of
atomic theories. In particular, every stable equation is equivalent to
one having no repeated variable on either side, with common variables
occurring in the same order. This proves the necessity conjectured by
Saveliev. -/
theorem stable_entails_ordered_alignment (φ : Atom L X) (h : Stable Γ φ) :
    ∃ ψ : Atom L (X × ℕ), Alignment φ ψ ∧ EntailsAlignment Γ ψ := by
  let _ : L.Structure (Free Γ) := freeStructure Γ
  let _ : Nonempty (Free Γ) := ⟨Quotient.mk' (s := freeSetoid Γ) (.var none)⟩
  let a := generators Γ
  let U : X → Ultrafilter (Free Γ) := fun x =>
    Ultrafilter.map (fun n => a (x,n)) freeRows
  have hu := h (Free Γ) (free_models Γ) U
  let S (t : L.Term X) : Set (Free Γ) :=
    {z | ∃ hi s, BoundedVariant t 0 hi s ∧ s.realize a = z}
  have hS (t : L.Term X) : S t ∈ ultraEval U t := term_eventually_variant a t 0
  cases φ with
  | eq t s =>
    have he := (ultraHolds_eq U t s).mp hu
    have hs : S s ∈ ultraEval U t := he.symm ▸ hS s
    obtain ⟨z,hz₀,hz₁⟩ := Ultrafilter.nonempty_of_mem (inter_mem (hS t) hs)
    obtain ⟨hi,t',ht',ht⟩ := hz₀
    obtain ⟨hj,s',hs',hs⟩ := hz₁
    refine ⟨.eq t' s',Alignment.eq ht'.1 hs'.1,?_⟩
    apply generator_truth_entails Γ
    exact ht.trans hs.symm
  | rel R ts =>
    obtain ⟨w,hw,hR⟩ := (ultraHolds_rel U R ts).mp hu (fun i => S (ts i))
      (fun i => hS (ts i))
    choose hi ss hss heq using hw
    refine ⟨.rel R ss,Alignment.rel (fun i => (hss i).1),?_⟩
    apply generator_truth_entails Γ
    change Language.Structure.RelMap R (fun i => (ss i).realize a)
    rw [funext heq]
    exact hR

end Free
end Atom


/-- Identifying fresh variables with the original variables recovers ordinary
term evaluation, with no restriction on the underlying structure. -/
theorem variant_value {X : Type*} {t : L.Term X} {s : L.Term (X × ℕ)}
    (h : Variant t s) (a : X → A) : s.realize (a ∘ Prod.fst) = t.realize a := by
  rw [← Language.Term.realize_relabel,h.1]

theorem variant_nodup {X : Type*} {t : L.Term X} {s : L.Term (X × ℕ)}
    (h : Variant t s) : (leaves s).Nodup := by
  have h' := List.pairwise_map.mp h.2
  apply h'.imp
  intro a b hab he
  subst b
  exact Nat.lt_irrefl _ hab

namespace Atom

theorem alignment_valid_identifies {L : Language.{u,v}} {X : Type u}
    {φ : Atom L X} {ψ : Atom L (X × ℕ)} (h : Alignment φ ψ)
    (M : Type*) [L.Structure M] (hv : Valid M ψ) : Valid M φ := by
  intro a
  cases h with
  | eq ht hs =>
    have he := hv (a ∘ Prod.fst)
    simpa only [Holds,variant_value ht,variant_value hs] using he
  | rel hs =>
    have he := hv (a ∘ Prod.fst)
    simpa only [Holds,variant_value (hs _)] using he

/-- Saveliev's conjecture: a stable identity is equivalent to an identity
with each side linear, and all common variables in one shared row order.
Here equivalence means validity in exactly the same ordinary structures. -/
theorem saveliev_conjecture {L : Language.{u,v}} {X : Type u}
    (t s : L.Term X) (h : Stable ({.eq t s} : Set (Atom L X)) (.eq t s)) :
    ∃ t' s' : L.Term (X × ℕ), Variant t t' ∧ Variant s s' ∧
      (leaves t').Nodup ∧ (leaves s').Nodup ∧
      ∀ (M : Type u) [L.Structure M] [Nonempty M],
        Valid M (.eq t s) ↔ Valid M (.eq t' s') := by
  obtain ⟨ψ,hψ,he⟩ := stable_entails_ordered_alignment _ _ h
  cases hψ with
  | eq ht hs =>
    refine ⟨_,_,ht,hs,variant_nodup ht,variant_nodup hs,?_⟩
    intro M _ _
    constructor
    · intro hv
      apply he M
      intro φ hφ
      have heq := Set.mem_singleton_iff.mp hφ
      simpa only [heq] using hv
    · exact alignment_valid_identifies (Alignment.eq ht hs) M
end Atom

/-- A nested query draws each variable from its own ultrafilter, updating
one assignment. The same order is shared by every term in an alignment. -/
def Nested {X : Type*} (u : X → Ultrafilter A) :
    List X → (X → A) → ((X → A) → Prop) → Prop
  | [],a,P => P a
  | x::xs,a,P => ∀ᶠ z in u x, Nested u xs (Function.update a x z) P

theorem nested_congr {X : Type*} (u : X → Ultrafilter A) (l : List X)
    (a : X → A) (P Q : (X → A) → Prop) (h : ∀ b, P b ↔ Q b) :
    Nested u l a P ↔ Nested u l a Q := by
  induction l generalizing a with
  | nil => exact h a
  | cons x xs ih =>
    exact ⟨fun hh => hh.mono (fun _ hw => (ih _).mp hw),
      fun hh => hh.mono (fun _ hw => (ih _).mpr hw)⟩

theorem nested_append {X : Type*} (u : X → Ultrafilter A) (l m : List X)
    (a : X → A) (P : (X → A) → Prop) :
    Nested u (l ++ m) a P ↔ Nested u l a (fun b => Nested u m b P) := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih =>
    exact ⟨fun hh => hh.mono (fun _ hw => (ih _).mp hw),
      fun hh => hh.mono (fun _ hw => (ih _).mpr hw)⟩

theorem nested_local_congr {X : Type*} (u : X → Ultrafilter A) (l : List X)
    (a : X → A) (P Q : (X → A) → Prop)
    (h : ∀ b, (∀ x ∉ l, b x = a x) → (P b ↔ Q b)) :
    Nested u l a P ↔ Nested u l a Q := by
  induction l generalizing a with
  | nil => exact h a (fun _ _ => rfl)
  | cons x xs ih =>
    have hh (z : A) : Nested u xs (Function.update a x z) P ↔
        Nested u xs (Function.update a x z) Q := by
      apply ih
      intro b hb
      apply h
      intro y hy
      have hyx : y ≠ x := fun he => hy (he ▸ List.mem_cons_self)
      have hyt : y ∉ xs := fun he => hy (List.mem_cons_of_mem _ he)
      rw [hb y hyt,Function.update_of_ne hyx]
    exact ⟨fun he => he.mono (fun z hz => (hh z).mp hz),
      fun he => he.mono (fun z hz => (hh z).mpr hz)⟩

def DependsOn {X : Type*} (P : (X → A) → Prop) (s : List X) : Prop :=
  ∀ a b, (∀ x ∈ s, a x = b x) → (P a ↔ P b)

theorem nested_base_agree {X : Type*} (u : X → Ultrafilter A) (l s : List X)
    (a b : X → A) (P : (X → A) → Prop)
    (hP : DependsOn P s) (hab : ∀ x ∈ s, a x = b x) :
    Nested u l a P ↔ Nested u l b P := by
  induction l generalizing a b with
  | nil => exact hP a b hab
  | cons x xs ih =>
    have hh (z : A) : Nested u xs (Function.update a x z) P ↔
        Nested u xs (Function.update b x z) P := by
      apply ih
      intro y hy
      by_cases he : y = x
      · subst y
        simp only [Function.update_self]
      · rw [Function.update_of_ne he,Function.update_of_ne he,hab y hy]
    exact ⟨fun he => he.mono (fun z hz => (hh z).mp hz),
      fun he => he.mono (fun z hz => (hh z).mpr hz)⟩

theorem nested_sublist {X : Type*} (u : X → Ultrafilter A)
    {l g : List X} (h : l.Sublist g) (hg : g.Nodup) (s : List X)
    (hd : ∀ x ∈ g, x ∉ l → x ∉ s) (a : X → A)
    (P : (X → A) → Prop) (hP : DependsOn P s) :
    Nested u g a P ↔ Nested u l a P := by
  induction h generalizing a with
  | slnil => rfl
  | @cons l g x h ih =>
    have hg' := List.nodup_cons.mp hg
    have hx : x ∉ l := fun he => hg'.1 (h.subset he)
    have hxs : x ∉ s := hd x List.mem_cons_self hx
    have hi := ih hg'.2 (fun y hy hyl => hd y (List.mem_cons_of_mem _ hy) hyl) a
    have hh (z : A) : Nested u g (Function.update a x z) P ↔ Nested u l a P := by
      refine (nested_base_agree u g s _ _ P hP ?_).trans hi
      intro y hy
      apply Function.update_of_ne
      intro he
      exact hxs (he ▸ hy)
    change (∀ᶠ z in u x, Nested u g (Function.update a x z) P) ↔ _
    constructor
    · intro he
      obtain ⟨z,hz⟩ := he.exists
      exact (hh z).mp hz
    · intro he
      exact Eventually.of_forall (fun z => (hh z).mpr he)
  | @cons_cons l g x h ih =>
    have hg' := List.nodup_cons.mp hg
    have hh (z : A) : Nested u g (Function.update a x z) P ↔
        Nested u l (Function.update a x z) P := by
      apply ih hg'.2
      intro y hy hyl
      apply hd y (List.mem_cons_of_mem _ hy)
      intro hy'
      rcases List.mem_cons.mp hy' with he | he
      · exact hg'.1 (he ▸ hy)
      · exact hyl he
    exact ⟨fun he => he.mono (fun z hz => (hh z).mp hz),
      fun he => he.mono (fun z hz => (hh z).mpr hz)⟩

theorem nested_exists {X : Type*} (u : X → Ultrafilter A) (l : List X)
    (a : X → A) (P : (X → A) → Prop) (h : Nested u l a P) : ∃ b, P b := by
  induction l generalizing a with
  | nil => exact ⟨a,h⟩
  | cons x xs ih =>
    change ∀ᶠ z in u x, Nested u xs (Function.update a x z) P at h
    obtain ⟨z,hz⟩ := h.exists
    exact ih _ hz

theorem nested_all {X I : Type*} [Finite I] (u : X → Ultrafilter A)
    (l : List X) (a : X → A) (P : I → (X → A) → Prop)
    (h : ∀ i, Nested u l a (P i)) : Nested u l a (fun b => ∀ i, P i b) := by
  induction l generalizing a with
  | nil => exact h
  | cons x xs ih =>
    change ∀ᶠ z in u x, Nested u xs (Function.update a x z) (fun b => ∀ i, P i b)
    have he : ∀ᶠ z : A in u x, ∀ i, Nested u xs (Function.update a x z) (P i) :=
      Filter.eventually_all.mpr h
    exact he.mono (fun _ hz => ih _ hz)

theorem mem_concatFin_iff {X : Type*} (n : ℕ) (ls : Fin n → List X) (x : X) :
    x ∈ concatFin n ls ↔ ∃ i, x ∈ ls i := by
  induction n with
  | zero => simp [concatFin]
  | succ n ih =>
    simp only [concatFin,List.mem_append,ih]
    constructor
    · rintro (h|⟨i,h⟩)
      · exact ⟨0,h⟩
      · exact ⟨i.succ,h⟩
    · rintro ⟨i,h⟩
      refine Fin.cases ?_ (fun j => ?_) i h
      · exact Or.inl
      · exact fun hj => Or.inr ⟨j,hj⟩

theorem realize_depends {X : Type*} (t : L.Term X) (a b : X → A)
    (h : ∀ x ∈ leaves t, a x = b x) : t.realize a = t.realize b := by
  induction t with
  | var x => exact h x (by simp [leaves])
  | @func n f ts ih =>
    simp only [Language.Term.realize_func]
    congr 1
    funext i
    apply ih i
    intro x hx
    apply h
    exact (mem_concatFin_iff n _ x).mpr ⟨i,hx⟩

/-- For disjoint linear terms in an ordered tuple, Fubini evaluation is
one left-to-right nested query of their variable leaves. -/
theorem linear_args_nested {X : Type*} (u : X → Ultrafilter A) (n : ℕ)
    (ts : Fin n → L.Term X)
    (ht : ∀ i, (leaves (ts i)).Nodup → ∀ (a : X → A) (P : A → Prop),
      (∀ᶠ v in ultraEval u (ts i), P v) ↔
        Nested u (leaves (ts i)) a (fun b => P ((ts i).realize b)))
    (hn : (concatFin n (fun i => leaves (ts i))).Nodup)
    (a : X → A) (P : (Fin n → A) → Prop) :
    (∀ᶠ v in tensor n (fun i => ultraEval u (ts i)), P v) ↔
      Nested u (concatFin n (fun i => leaves (ts i))) a
        (fun b => P (fun i => (ts i).realize b)) := by
  induction n generalizing a with
  | zero =>
    change {v | P v} ∈ (pure (Fin.elim0 : Fin 0 → A) : Ultrafilter _) ↔
      P (fun i => (ts i).realize a)
    rw [Ultrafilter.mem_pure]
    change P Fin.elim0 ↔ P (fun i => (ts i).realize a)
    have he : (Fin.elim0 : Fin 0 → A) = (fun i => (ts i).realize a) :=
      funext (fun i => Fin.elim0 i)
    rw [he]
  | succ n ih =>
    have hns := List.nodup_append.mp hn
    rw [tensor_succ_eventually]
    change (∀ᶠ z in ultraEval u (ts 0),
      ∀ᶠ w in tensor n (fun i => ultraEval u (ts i.succ)), P (Fin.cons z w)) ↔
      Nested u (leaves (ts 0) ++ concatFin n (fun i => leaves (ts i.succ))) a _
    rw [ht 0 hns.1 a,nested_append]
    apply nested_congr
    intro b
    rw [ih (fun i => ts i.succ) (fun i => ht i.succ) hns.2.1]
    apply nested_local_congr
    intro c hc
    have he : (ts 0).realize b = (ts 0).realize c := by
      apply realize_depends
      intro x hx
      symm
      apply hc x
      intro hx'
      exact hns.2.2 x hx x hx' rfl
    rw [he]
    have heq : Fin.cons ((ts 0).realize c) (fun i => (ts i.succ).realize c) =
        (fun i => (ts i).realize c) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [heq]

/-- Actual evaluation of a linear term by the canonical ultrafilter
operations agrees with nested Fubini quantification over its leaves. -/
theorem linear_term_nested {X : Type*} (u : X → Ultrafilter A) (t : L.Term X)
    (hn : (leaves t).Nodup) (a : X → A) (P : A → Prop) :
    (∀ᶠ v in ultraEval u t, P v) ↔
      Nested u (leaves t) a (fun b => P (t.realize b)) := by
  induction t generalizing a P with
  | var x =>
    change (∀ᶠ v in u x, P v) ↔ ∀ᶠ v in u x, P (Function.update a x v x)
    simp only [Function.update_self]
  | @func n f ts ih =>
    change {v | P v} ∈ Ultrafilter.map (Language.Structure.funMap f)
      (tensor n (fun i => ultraEval u (ts i))) ↔
      Nested u (concatFin n (fun i => leaves (ts i))) a _
    rw [Ultrafilter.mem_map]
    exact linear_args_nested u n ts ih hn a (fun x => P (Language.Structure.funMap f x))

/-- A list strictly sorted by rows is a sublist of any weakly row-sorted list
containing all its entries. Equal rows of distinct fresh variables can be
ordered arbitrarily in the global list. -/
theorem sublist_of_rows {X : Type*} (l g : List (X × ℕ))
    (hl : l.Pairwise (fun x y => x.2 < y.2))
    (hg : g.Pairwise (fun x y => x.2 ≤ y.2))
    (hs : l ⊆ g) : l.Sublist g := by
  induction g generalizing l with
  | nil =>
    have he : l = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by
      simpa using hs hx)
    subst l
    exact List.Sublist.slnil
  | cons y ys ih =>
    cases l with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      have hl' := List.pairwise_cons.mp hl
      have hg' := List.pairwise_cons.mp hg
      by_cases he : x = y
      · subst y
        apply List.Sublist.cons_cons
        apply ih xs hl'.2 hg'.2
        intro z hz
        rcases List.mem_cons.mp (hs (List.mem_cons_of_mem _ hz)) with hz'|hz'
        · exact False.elim (Nat.lt_irrefl _ (hz' ▸ hl'.1 z hz))
        · exact hz'
      · have hx : x ∈ ys := (List.mem_cons.mp (hs List.mem_cons_self)).resolve_left he
        apply List.Sublist.cons
        apply ih (x :: xs) hl hg'.2
        intro z hz
        rcases List.mem_cons.mp (hs hz) with hz'|hz'
        · rcases List.mem_cons.mp hz with hz|hz
          · exact False.elim (he (hz ▸ hz'))
          · have hlt := hl'.1 z hz
            have hle := hg'.1 x hx
            exact False.elim (Nat.not_lt_of_ge hle (hz' ▸ hlt))
        · exact hz'

/-- In a row-aligned tuple of terms, every rectangle of large values has
an ordinary joint realization. This is the weak relation lifting lemma. -/
theorem aligned_tuple_weakLift {X : Type*} [Nonempty A] {n : ℕ}
    (ts : Fin n → L.Term (X × ℕ))
    (ht : ∀ i, ((leaves (ts i)).map Prod.snd).Pairwise (· < ·))
    (u : X × ℕ → Ultrafilter A) (R : (Fin n → A) → Prop)
    (hR : ∀ a : X × ℕ → A, R (fun i => (ts i).realize a)) :
    WeakLift R (fun i => ultraEval u (ts i)) := by
  let l := (concatFin n (fun i => leaves (ts i))).dedup
  let r : (X × ℕ) → (X × ℕ) → Prop := fun x y => x.2 ≤ y.2
  let _ : Std.Total r := ⟨fun x y => Nat.le_total x.2 y.2⟩
  let _ : IsTrans _ r := ⟨fun _ _ _ => Nat.le_trans⟩
  let g := List.insertionSort r l
  have hgP : g.Perm l := List.perm_insertionSort r l
  have hg : g.Nodup := hgP.nodup_iff.mpr (List.nodup_dedup _)
  have hg' : g.Pairwise r := List.pairwise_insertionSort r l
  have hsub (i : Fin n) : (leaves (ts i)).Sublist g := by
    apply sublist_of_rows _ _ (List.pairwise_map.mp (ht i)) hg'
    intro x hx
    exact hgP.mem_iff.mpr (List.mem_dedup.mpr ((mem_concatFin_iff n _ x).mpr ⟨i,hx⟩))
  intro B hB
  let a : X × ℕ → A := fun _ => Classical.choice inferInstance
  let P (i : Fin n) (b : X × ℕ → A) := (ts i).realize b ∈ B i
  have hn : ∀ i, Nested u g a (P i) := by
    intro i
    apply (nested_sublist u (hsub i) hg (leaves (ts i)) (fun _ _ => id) a _ ?_).mpr
    · exact (linear_term_nested u (ts i) ((hsub i).nodup hg) a (fun z => z ∈ B i)).mp (hB i)
    · intro b c hbc
      change ((ts i).realize b ∈ B i) ↔ ((ts i).realize c ∈ B i)
      rw [realize_depends _ _ _ hbc]
  obtain ⟨b,hb⟩ := nested_exists u g a _ (nested_all u g a P hn)
  exact ⟨fun i => (ts i).realize b,hb,hR b⟩

/-- Relabeling commutes with evaluation in the canonical ultrafilter
extension because it is an ordinary Mathlib structure on ultrafilters. -/
theorem variant_ultraEval {X : Type*} {t : L.Term X} {s : L.Term (X × ℕ)}
    (h : Variant t s) (u : X → Ultrafilter A) :
    ultraEval (u ∘ Prod.fst) s = ultraEval u t :=
  @variant_value (Ultrafilter A) L ultraStructure X t s h u

namespace Atom

/-- Every ordered aligned atomic consequence is preserved in the canonical
ultrafilter extensions of all models of the atomic base theory. -/
theorem alignment_entails_stable {L : Language.{u,v}} {X : Type u}
    (Γ : Set (Atom L X)) {φ : Atom L X} {ψ : Atom L (X × ℕ)}
    (h : Alignment φ ψ) (he : EntailsAlignment Γ ψ) : Stable Γ φ := by
  intro M _ _ hM U
  have hv := he M hM
  cases h with
  | @eq t s t' s' ht hs =>
    let ts : Fin 2 → L.Term (X × ℕ) := Fin.cons t' (Fin.cons s' Fin.elim0)
    have hts (i : Fin 2) : ((leaves (ts i)).map Prod.snd).Pairwise (· < ·) := by
      refine Fin.cases ht.2 (fun j => ?_) i
      exact Fin.cases hs.2 (fun k => Fin.elim0 k) j
    have hR (b : X × ℕ → M) : (ts 0).realize b = (ts 1).realize b := hv b
    have hw := aligned_tuple_weakLift ts hts (U ∘ Prod.fst)
      (fun x => x 0 = x 1) hR
    have heq : (fun i => ultraEval (U ∘ Prod.fst) (ts i)) =
        Fin.cons (ultraEval U t) (Fin.cons (ultraEval U s) Fin.elim0) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [ts,Fin.cons_zero] using variant_ultraEval ht U
      · refine Fin.cases ?_ (fun k => Fin.elim0 k) j
        simpa only [ts,Fin.cons_succ,Fin.cons_zero] using variant_ultraEval hs U
    rw [heq] at hw
    exact (ultraHolds_eq U t s).mpr ((weak_diagonal_iff _ _).mp hw)
  | @rel n R ts ss hs =>
    have hw := aligned_tuple_weakLift ss (fun i => (hs i).2) (U ∘ Prod.fst)
      (Language.Structure.RelMap R) hv
    have hss : (fun i => ultraEval (U ∘ Prod.fst) (ss i)) =
        (fun i => ultraEval U (ts i)) := funext (fun i => variant_ultraEval (hs i) U)
    rw [hss] at hw
    exact (ultraHolds_rel U R ts).mpr hw

/-- Complete ordered-alignment characterization of universal positive atomic
consequences in canonical weak ultrafilter extensions (Goranko §8.1).
In contrast with the biconditional for a fixed algebra, this is an exact
criterion for identities preserved in every model of a given atomic theory. -/
theorem stable_iff_entails_ordered_alignment {L : Language.{u,v}} {X : Type u}
    (Γ : Set (Atom L X)) (φ : Atom L X) :
    Stable Γ φ ↔ ∃ ψ : Atom L (X × ℕ), Alignment φ ψ ∧ EntailsAlignment Γ ψ := by
  constructor
  · exact stable_entails_ordered_alignment Γ φ
  · rintro ⟨ψ,hψ,he⟩
    exact alignment_entails_stable Γ hψ he

/-- Exact characterization of a stable single identity by a logically
equivalent ordered linearization. This includes the necessity requested
in Saveliev's conjecture and a direct proof of the converse. -/
theorem identity_stable_iff_ordered_equiv {L : Language.{u,v}} {X : Type u}
    (φ : Atom L X) :
    Stable ({φ} : Set (Atom L X)) φ ↔
      ∃ ψ : Atom L (X × ℕ), Alignment φ ψ ∧
        ∀ (M : Type u) [L.Structure M] [Nonempty M], Valid M φ ↔ Valid M ψ := by
  constructor
  · intro h
    obtain ⟨ψ,hψ,he⟩ := stable_entails_ordered_alignment _ _ h
    refine ⟨ψ,hψ,fun M _ _ => ⟨?_,alignment_valid_identifies hψ M⟩⟩
    intro hv
    apply he M
    intro χ hχ
    rw [Set.mem_singleton_iff.mp hχ]
    exact hv
  · rintro ⟨ψ,hψ,he⟩
    apply alignment_entails_stable _ hψ
    intro M _ _ hM
    exact (he M).mp (hM φ (Set.mem_singleton φ))
end Atom

/-- Evaluate every occurrence independently, consuming its value from a
list. This separates the term shape from its variable labels. -/
def consumeArgs : (n : ℕ) → (Fin n → List A → A × List A) →
    List A → (Fin n → A) × List A
  | 0,_,xs => (Fin.elim0,xs)
  | n+1,f,xs =>
    let w := f 0 xs
    let v := consumeArgs n (fun i => f i.succ) w.2
    (Fin.cons w.1 v.1,v.2)

def consumeTerm {X : Type*} [Nonempty A] : L.Term X → List A → A × List A
  | .var _,xs => (xs.headD (Classical.choice inferInstance),xs.tail)
  | .func (l := n) f ts,xs =>
    let w := consumeArgs n (fun i => consumeTerm (ts i)) xs
    (Language.Structure.funMap f w.1,w.2)

theorem consumeArgs_correct {X : Type*} [Nonempty A] (n : ℕ) (ts : Fin n → L.Term X)
    (a : X → A) (rest : List A)
    (h : ∀ i tail, consumeTerm (ts i) ((leaves (ts i)).map a ++ tail) =
      ((ts i).realize a,tail)) :
    consumeArgs n (fun i => consumeTerm (ts i))
      ((concatFin n (fun i => leaves (ts i))).map a ++ rest) =
        (fun i => (ts i).realize a,rest) := by
  induction n generalizing rest with
  | zero =>
    change ((Fin.elim0 : Fin 0 → A),rest) = _
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [concatFin,List.map_append,List.append_assoc,consumeArgs,h]
    rw [ih _ _ (fun i => h i.succ)]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem consumeTerm_correct {X : Type*} [Nonempty A] (t : L.Term X)
    (a : X → A) (rest : List A) :
    consumeTerm t ((leaves t).map a ++ rest) = (t.realize a,rest) := by
  induction t generalizing rest with
  | var x => rfl
  | @func n f ts ih =>
    change (Language.Structure.funMap f (consumeArgs n (fun i => consumeTerm (ts i))
      ((concatFin n (fun i => leaves (ts i))).map a ++ rest)).1,
        (consumeArgs n (fun i => consumeTerm (ts i))
          ((concatFin n (fun i => leaves (ts i))).map a ++ rest)).2) = _
    rw [consumeArgs_correct n ts a rest ih]
    rfl

theorem consumeTerm_relabel {X Y : Type*} [Nonempty A] (t : L.Term X)
    (f : X → Y) : consumeTerm (A := A) (t.relabel f) = consumeTerm t := by
  induction t with
  | var x => rfl
  | @func n g ts ih =>
    funext xs
    change (Language.Structure.funMap g (consumeArgs n
      (fun i => consumeTerm ((ts i).relabel f)) xs).1,
      (consumeArgs n (fun i => consumeTerm ((ts i).relabel f)) xs).2) = _
    rw [funext ih]
    rfl

theorem leaves_relabel {X Y : Type*} (t : L.Term X) (f : X → Y) :
    leaves (t.relabel f) = (leaves t).map f := by
  induction t with
  | var x => rfl
  | @func n g ts ih =>
    change concatFin n (fun i => leaves ((ts i).relabel f)) =
      (concatFin n (fun i => leaves (ts i))).map f
    rw [concatFin_map,funext ih]

/-- A list-based nested quantifier, retaining the value of every variable
occurrence, including repetitions of the original variable. -/
def Query {X : Type*} (u : X → Ultrafilter A) : List X → (List A → Prop) → Prop
  | [],P => P []
  | x :: xs,P => ∀ᶠ z in u x, Query u xs (fun v => P (z :: v))

theorem query_congr_length {X : Type*} (u : X → Ultrafilter A) (l : List X)
    (P Q : List A → Prop) (h : ∀ v, v.length = l.length → (P v ↔ Q v)) :
    Query u l P ↔ Query u l Q := by
  induction l generalizing P Q with
  | nil => exact h [] rfl
  | cons x xs ih =>
    have hh (z : A) : Query u xs (fun v => P (z :: v)) ↔
        Query u xs (fun v => Q (z :: v)) := ih _ _ (fun v hv => h (z :: v) (by simp [hv]))
    exact ⟨fun he => he.mono (fun z hz => (hh z).mp hz),
      fun he => he.mono (fun z hz => (hh z).mpr hz)⟩

theorem query_append {X : Type*} (u : X → Ultrafilter A) (l m : List X)
    (P : List A → Prop) : Query u (l ++ m) P ↔
      Query u l (fun a => Query u m (fun b => P (a ++ b))) := by
  induction l generalizing P with
  | nil => rfl
  | cons x xs ih =>
    exact ⟨fun he => he.mono (fun _ hz => (ih _).mp hz),
      fun he => he.mono (fun _ hz => (ih _).mpr hz)⟩

theorem query_relabel {X Y : Type*} (u : Y → Ultrafilter A) (f : X → Y)
    (l : List X) (P : List A → Prop) : Query (u ∘ f) l P ↔ Query u (l.map f) P := by
  induction l generalizing P with
  | nil => rfl
  | cons x xs ih =>
    exact ⟨fun he => he.mono (fun _ hz => (ih _).mp hz),
      fun he => he.mono (fun _ hz => (ih _).mpr hz)⟩

theorem query_nested {X : Type*} (u : X → Ultrafilter A) (l : List X)
    (hn : l.Nodup) (a : X → A) (P : List A → Prop) :
    Query u l P ↔ Nested u l a (fun b => P (l.map b)) := by
  induction l generalizing a P with
  | nil => rfl
  | cons x xs ih =>
    have hs := List.nodup_cons.mp hn
    have hh (z : A) : Query u xs (fun v => P (z :: v)) ↔
        Nested u xs (Function.update a x z) (fun b => P ((x::xs).map b)) := by
      rw [ih hs.2 (Function.update a x z)]
      apply nested_local_congr
      intro b hb
      have he := hb x hs.1
      rw [Function.update_self] at he
      simp only [List.map_cons,he]
    exact ⟨fun he => he.mono (fun z hz => (hh z).mp hz),
      fun he => he.mono (fun z hz => (hh z).mpr hz)⟩

/-- Every term (even a nonlinear one) is evaluated by one nested query
whose bindings are all its original variable occurrences. -/
theorem term_query {X : Type*} [Nonempty A] (t : L.Term X)
    (u : X → Ultrafilter A) (P : A → Prop) :
    (∀ᶠ v in ultraEval u t, P v) ↔
      Query u (leaves t) (fun xs => P (consumeTerm t xs).1) := by
  let a : X × ℕ → A := fun _ => Classical.choice inferInstance
  obtain ⟨z,hi,s,hs,_⟩ := (term_eventually_variant a t 0).exists
  have hv := hs.1
  have hn := variant_nodup hv
  rw [← variant_ultraEval hv u,linear_term_nested (u ∘ Prod.fst) s hn a]
  have he := query_nested (u ∘ Prod.fst) (leaves s) hn a
    (fun xs => P (consumeTerm t xs).1)
  rw [query_relabel] at he
  have hl := leaves_relabel s Prod.fst
  rw [hv.1] at hl
  rw [← hl] at he
  rw [he]
  apply nested_congr
  intro b
  rw [← hv.1,consumeTerm_relabel]
  rw [← List.append_nil ((leaves s).map b),consumeTerm_correct]

/-- Goodness of every increasing prefix using the existing finite rows. -/
def FusionGood {X : Type*} (u : X → Ultrafilter A) :
    List (X → A) → List X → (List A → Prop) → Prop
  | [],l,P => Query u l P
  | a :: rs,l,P => FusionGood u rs l P ∧
    match l with
    | [] => True
    | x :: xs => FusionGood u rs xs (fun v => P (a x :: v))

/-- All next-row requirements are finitely many single-coordinate large
sets, one for each possible prefix in the old rows. -/
def requirements {X : Type*} (u : X → Ultrafilter A) :
    List (X → A) → List X → (List A → Prop) → List (X × Set A)
  | [],[],_ => []
  | [],x :: xs,P => [(x,{z | Query u xs (fun v => P (z :: v))})]
  | a :: rs,l,P => requirements u rs l P ++
    match l with
    | [] => []
    | x :: xs => requirements u rs xs (fun v => P (a x :: v))

theorem requirements_large {X : Type*} (u : X → Ultrafilter A)
    (rs : List (X → A)) (l : List X) (P : List A → Prop)
    (h : FusionGood u rs l P) : ∀ q ∈ requirements u rs l P, q.2 ∈ u q.1 := by
  induction rs generalizing l P with
  | nil =>
    cases l with
    | nil => simp [requirements]
    | cons x xs =>
      intro q hq
      have he := List.mem_singleton.mp hq
      subst q
      exact h
  | cons a rs ih =>
    cases l with
    | nil =>
      simp only [requirements,List.append_nil]
      exact ih [] P h.1
    | cons x xs =>
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact ih _ _ h.1 q hq
      · exact ih _ _ h.2 q hq

theorem good_append_row {X : Type*} (u : X → Ultrafilter A)
    (rs : List (X → A)) (l : List X) (P : List A → Prop)
    (h : FusionGood u rs l P) (a : X → A)
    (ha : ∀ q ∈ requirements u rs l P, a q.1 ∈ q.2) :
    FusionGood u (rs ++ [a]) l P := by
  induction rs generalizing l P with
  | nil =>
    cases l with
    | nil => exact ⟨h,trivial⟩
    | cons x xs =>
      exact ⟨h,ha (x,{z | Query u xs (fun v => P (z :: v))}) List.mem_cons_self⟩
  | cons b rs ih =>
    cases l with
    | nil =>
      refine ⟨ih [] P h.1 ?_,trivial⟩
      simpa only [requirements,List.append_nil] using ha
    | cons x xs =>
      refine ⟨ih _ _ h.1 (fun q hq => ha q (List.mem_append_left _ hq)),
        ih _ _ h.2 (fun q hq => ha q (List.mem_append_right _ hq))⟩

theorem realize_requirements {X : Type*} (u : X → Ultrafilter A)
    (req : List (X × Set A)) (h : ∀ q ∈ req, q.2 ∈ u q.1) :
    ∃ a : X → A, ∀ q ∈ req, a q.1 ∈ q.2 := by
  have he (x : X) : ∀ᶠ z in u x, ∀ q ∈ req, q.1 = x → z ∈ q.2 := by
    induction req with
    | nil => exact Eventually.of_forall (by simp)
    | cons q qs ih =>
      have hi := ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
      have hf : ∀ᶠ z in u x, q.1 = x → z ∈ q.2 := by
        by_cases hq : q.1 = x
        · have hw := h q List.mem_cons_self
          rw [hq] at hw
          exact Eventually.mono hw (fun _ hz _ => hz)
        · exact Eventually.of_forall (fun _ hq' => False.elim (hq hq'))
      exact (hf.and hi).mono (fun _ hz q' hq' heq => by
        rcases List.mem_cons.mp hq' with he' | ht'
        · subst q'
          exact hz.1 heq
        · exact hz.2 q' ht' heq)
  choose a ha using fun x => (he x).exists
  exact ⟨a,fun q hq => ha q.1 q hq rfl⟩

theorem extend_all_good {X : Type*} (u : X → Ultrafilter A) (n : ℕ)
    (ls : Fin n → List X) (Ps : Fin n → List A → Prop)
    (rs : List (X → A)) (h : ∀ i, FusionGood u rs (ls i) (Ps i)) :
    ∃ a : X → A, ∀ i, FusionGood u (rs ++ [a]) (ls i) (Ps i) := by
  let req := concatFin n (fun i => requirements u rs (ls i) (Ps i))
  obtain ⟨a,ha⟩ := realize_requirements u req (fun q hq => by
    obtain ⟨i,hi⟩ := (mem_concatFin_iff n _ q).mp hq
    exact requirements_large u rs _ _ (h i) q hi)
  refine ⟨a,fun i => good_append_row u rs _ _ (h i) a ?_⟩
  intro q hq
  exact ha q ((mem_concatFin_iff n _ q).mpr ⟨i,hq⟩)

theorem good_full_sublist {X : Type*} (u : X → Ultrafilter A)
    {rs chosen : List (X → A)} (hsub : chosen.Sublist rs)
    (l : List X) (P : List A → Prop) (h : FusionGood u rs l P)
    (hlen : chosen.length = l.length) :
    P (List.zipWith (fun x a => a x) l chosen) := by
  induction hsub generalizing l P with
  | slnil =>
    have he : l = [] := List.length_eq_zero_iff.mp hlen.symm
    subst l
    exact h
  | cons a hsub ih => exact ih l P h.1 hlen
  | cons_cons a hsub ih =>
    cases l with
    | nil => simp at hlen
    | cons x xs =>
      exact ih xs (fun v => P (a x :: v)) h.2 (by simpa using hlen)

/-- Simultaneous finite-prefix fusion supplies a sequence of rows on which
all the finitely many nested ultrafilter conditions hold for every strictly
increasing choice of row numbers. -/
theorem query_fusion {X : Type*} (u : X → Ultrafilter A) (n : ℕ)
    (ls : Fin n → List X) (Ps : Fin n → List A → Prop)
    (h : ∀ i, Query u (ls i) (Ps i)) :
    ∃ a : X × ℕ → A, ∀ i (ks : List ℕ), ks.Pairwise (· < ·) →
      ks.length = (ls i).length →
      Ps i (List.zipWith (fun x k => a (x,k)) (ls i) ks) := by
  let histType := {rs : List (X → A) // ∀ i, FusionGood u rs (ls i) (Ps i)}
  let next (rs : histType) : X → A := (extend_all_good u n ls Ps rs.1 rs.2).choose
  let hist : ℕ → histType := Nat.rec ⟨[],h⟩ (fun _ rs =>
    ⟨rs.1 ++ [next rs],(extend_all_good u n ls Ps rs.1 rs.2).choose_spec⟩)
  let row (k : ℕ) := next (hist k)
  have hh (k : ℕ) : (hist k).1 = (List.range k).map row := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (hist k).1 ++ [row k] = _
      rw [ih,List.range_succ,List.map_append]
      rfl
  refine ⟨fun x => row x.2 x.1,?_⟩
  intro i ks hks hlen
  have hb (l : List ℕ) : ∃ k, ∀ j ∈ l, j < k := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons j js ih =>
      obtain ⟨k,hk⟩ := ih
      refine ⟨max (j+1) k,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with he | he
      · subst v
        exact lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_left _ _)
      · exact lt_of_lt_of_le (hk v he) (le_max_right _ _)
  obtain ⟨k,hk⟩ := hb ks
  have hsub : ks.Sublist (List.range k) := List.sublist_of_subperm_of_pairwise
    (hks.nodup.subperm (fun _ hj => List.mem_range.mpr (hk _ hj)))
    (hks.imp (fun he => le_of_lt he)) List.pairwise_le_range
  have hsub' := hsub.map row
  rw [← hh k] at hsub'
  have he := good_full_sublist u hsub' (ls i) (Ps i) ((hist k).2 i) (by simp [hlen])
  rwa [List.zipWith_map_right] at he

/-- Exactly the term values obtained from strictly increasing leaf rows,
with the original variable labels retained. -/
def OrderedRange {X : Type*} (a : X × ℕ → A) (t : L.Term X) : Set A :=
  {v | ∃ s, Variant t s ∧ s.realize a = v}

theorem orderedRange_mem {X : Type*} (a : X × ℕ → A) (t : L.Term X) :
    OrderedRange a t ∈ ultraEval (fun x => Ultrafilter.map (fun n => a (x,n)) freeRows) t :=
  (term_eventually_variant a t 0).mono (fun _ ⟨_,s,hs,he⟩ => ⟨s,hs.1,he⟩)

theorem zip_map_pair {X : Type*} (a : X × ℕ → A) (l : List (X × ℕ)) :
    List.zipWith (fun x k => a (x,k)) (l.map Prod.fst) (l.map Prod.snd) = l.map a := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- All specified large sets of term values can simultaneously contain the
ordered ranges of one family of countable sequences. -/
theorem ordered_range_fusion {X : Type*} [Nonempty A] {n : ℕ}
    (ts : Fin n → L.Term X) (u : X → Ultrafilter A) (B : Fin n → Set A)
    (hB : ∀ i, B i ∈ ultraEval u (ts i)) :
    ∃ a : X × ℕ → A, ∀ i, OrderedRange a (ts i) ⊆ B i := by
  let P (i : Fin n) (xs : List A) := (consumeTerm (ts i) xs).1 ∈ B i
  have hQ (i : Fin n) : Query u (leaves (ts i)) (P i) :=
    (term_query (ts i) u (fun v => v ∈ B i)).mp (hB i)
  obtain ⟨a,ha⟩ := query_fusion u n (fun i => leaves (ts i)) P hQ
  refine ⟨a,?_⟩
  intro i z hz
  obtain ⟨s,hs,he⟩ := hz
  have hl := leaves_relabel s Prod.fst
  rw [hs.1] at hl
  have hh := ha i ((leaves s).map Prod.snd) hs.2 (by rw [hl]; simp)
  change (consumeTerm (ts i) (List.zipWith (fun x k => a (x,k))
    (leaves (ts i)) ((leaves s).map Prod.snd))).1 ∈ B i at hh
  rw [hl,zip_map_pair,← hs.1,consumeTerm_relabel] at hh
  rw [← List.append_nil ((leaves s).map a),consumeTerm_correct,he] at hh
  exact hh

/-- Fixed-structure criterion, in contrast to the free-theory criterion:
all ultrafilter tuples satisfy a weak lifted term relation iff each family
of sequences gives an ordinary tuple from the ordered ranges satisfying it. -/
theorem weak_tuple_iff_sequences {X : Type*} [Nonempty A] {n : ℕ}
    (ts : Fin n → L.Term X) (R : (Fin n → A) → Prop) :
    (∀ u : X → Ultrafilter A, WeakLift R (fun i => ultraEval u (ts i))) ↔
      ∀ a : X × ℕ → A, ∃ w : Fin n → A,
        (∀ i, w i ∈ OrderedRange a (ts i)) ∧ R w := by
  constructor
  · intro h a
    exact h (fun x => Ultrafilter.map (fun k => a (x,k)) freeRows)
      (fun i => OrderedRange a (ts i)) (fun i => orderedRange_mem a (ts i))
  · intro h u B hB
    obtain ⟨a,ha⟩ := ordered_range_fusion ts u B hB
    obtain ⟨w,hw,hR⟩ := h a
    exact ⟨w,fun i => ha i (hw i),hR⟩

namespace Atom

/-- The ultrafilter-free sequence condition for a single atomic identity in
a fixed structure; equations are interpreted by actual equality. -/
def SequenceTest {L : Language.{u,v}} {X : Type u} {M : Type*}
    [L.Structure M] (φ : Atom L X) : Prop :=
    ∀ a : X × ℕ → M, match φ with
    | .eq t s => ∃ z, z ∈ OrderedRange a t ∧ z ∈ OrderedRange a s
    | .rel R ts => ∃ w, (∀ i, w i ∈ OrderedRange a (ts i)) ∧ Language.Structure.RelMap R w

/-- Complete individual-structure characterization (paper Theorem 1).
No atomic base theory, model-theoretic completeness, or finite bound on the
structure is assumed. -/
theorem valid_ultra_iff_sequence_test {L : Language.{u,v}} {X : Type u} {M : Type*}
    [L.Structure M] [Nonempty M] (φ : Atom L X) :
    (∀ U : X → Ultrafilter M, UltraHolds U φ) ↔ SequenceTest (M := M) φ := by
  cases φ with
  | rel R ts => exact weak_tuple_iff_sequences ts (Language.Structure.RelMap R)
  | eq t s =>
    let ts : Fin 2 → L.Term X := Fin.cons t (Fin.cons s Fin.elim0)
    have hu (U : X → Ultrafilter M) :
        WeakLift (fun w => w 0 = w 1) (fun i => ultraEval U (ts i)) ↔ UltraHolds U (.eq t s) := by
      have h : (fun i => ultraEval U (ts i)) =
          Fin.cons (ultraEval U t) (Fin.cons (ultraEval U s) Fin.elim0) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · exact Fin.cases rfl (fun k => Fin.elim0 k) j
      rw [h]
      exact weak_diagonal_iff _ _
    have hs (a : X × ℕ → M) :
        (∃ w : Fin 2 → M, (∀ i, w i ∈ OrderedRange a (ts i)) ∧ w 0 = w 1) ↔
          ∃ z, z ∈ OrderedRange a t ∧ z ∈ OrderedRange a s := by
      constructor
      · rintro ⟨w,hw,he⟩
        exact ⟨w 0,hw 0,he.symm ▸ hw 1⟩
      · rintro ⟨z,h₀,h₁⟩
        refine ⟨fun _ => z,?_,rfl⟩
        intro i
        refine Fin.cases h₀ (fun j => ?_) i
        exact Fin.cases h₁ (fun k => Fin.elim0 k) j
    exact ((forall_congr' hu).symm.trans (weak_tuple_iff_sequences ts (fun w => w 0 = w 1))).trans
      (forall_congr' hs)
end Atom

/-- Compress the row indices to their ranks among the finitely many rows
actually used. -/
def rowRank (rows : Finset ℕ) (r : ℕ) : ℕ := (rows.filter (· < r)).card

theorem rowRank_lt_card (rows : Finset ℕ) {r : ℕ} (hr : r ∈ rows) :
    rowRank rows r < rows.card := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
  exact ⟨r,hr,fun he => Nat.lt_irrefl _ (Finset.mem_filter.mp he).2⟩

theorem rowRank_strict (rows : Finset ℕ) {r s : ℕ} (hr : r ∈ rows) (h : r < s) :
    rowRank rows r < rowRank rows s := by
  apply Finset.card_lt_card
  have hs : rows.filter (· < r) ⊆ rows.filter (· < s) := by
    intro a ha
    obtain ⟨ha₀,ha₁⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨ha₀,lt_trans ha₁ h⟩
  apply (Finset.ssubset_iff_of_subset hs).mpr
  exact ⟨r,Finset.mem_filter.mpr ⟨hr,h⟩,fun he => Nat.lt_irrefl _ (Finset.mem_filter.mp he).2⟩

theorem variant_compress {X : Type*} {t : L.Term X} {s : L.Term (X × ℕ)}
    (h : Variant t s) (rows : Finset ℕ) (hr : ∀ x ∈ leaves s, x.2 ∈ rows) :
    Variant t (s.relabel (fun x => (x.1,rowRank rows x.2))) := by
  constructor
  · rw [Language.Term.relabel_relabel]
    exact h.1
  · rw [leaves_relabel,List.map_map,List.pairwise_map]
    exact (List.pairwise_map.mp h.2).imp_of_mem (fun hx _ hxy => rowRank_strict rows (hr _ hx) hxy)

namespace Atom

def allLeaves {L : Language.{u,v}} {X : Type u} : Atom L X → List X
  | .eq t s => leaves t ++ leaves s
  | .rel (n := n) _ ts => concatFin n (fun i => leaves (ts i))

def relabel {L : Language.{u,v}} {X Y : Type u} (f : X → Y) : Atom L X → Atom L Y
  | .eq t s => .eq (t.relabel f) (s.relabel f)
  | .rel R ts => .rel R (fun i => (ts i).relabel f)

theorem allLeaves_relabel {L : Language.{u,v}} {X Y : Type u}
    (f : X → Y) (φ : Atom L X) : allLeaves (relabel f φ) = (allLeaves φ).map f := by
  cases φ with
  | eq t s => simp only [allLeaves,relabel,leaves_relabel,List.map_append]
  | rel R ts => simp only [allLeaves,relabel,leaves_relabel,concatFin_map]

theorem valid_relabel {L : Language.{u,v}} {X Y : Type u}
    (f : X → Y) (φ : Atom L X) (M : Type*) [L.Structure M] (h : Valid M φ) :
    Valid M (relabel f φ) := by
  intro a
  cases φ <;> simpa only [Holds,relabel,Language.Term.realize_relabel] using h (a ∘ f)

theorem alignment_relabel_fst {L : Language.{u,v}} {X : Type u}
    {φ : Atom L X} {ψ : Atom L (X × ℕ)} (h : Alignment φ ψ) :
    relabel Prod.fst ψ = φ := by
  cases h with
  | eq ht hs => simp only [relabel,ht.1,hs.1]
  | rel hs => simp only [relabel,(hs _).1]

theorem alignment_compress {L : Language.{u,v}} {X : Type u}
    {φ : Atom L X} {ψ : Atom L (X × ℕ)} (h : Alignment φ ψ)
    (rows : Finset ℕ) (hr : ∀ x ∈ allLeaves ψ, x.2 ∈ rows) :
    Alignment φ (relabel (fun x => (x.1,rowRank rows x.2)) ψ) := by
  cases h with
  | eq ht hs =>
    exact Alignment.eq (variant_compress ht rows (fun _ hx => hr _ (List.mem_append_left _ hx)))
      (variant_compress hs rows (fun _ hx => hr _ (List.mem_append_right _ hx)))
  | @rel n R ts ss hs =>
    apply Alignment.rel
    intro i
    exact variant_compress (hs i) rows (fun x hx => hr x ((mem_concatFin_iff n _ x).mpr ⟨i,hx⟩))

/-- Explicit finite row bound: any aligned consequence can be compressed
into fewer than the total original number of variable occurrences. -/
theorem stable_iff_bounded_alignment {L : Language.{u,v}} {X : Type u}
    (Γ : Set (Atom L X)) (φ : Atom L X) : Stable Γ φ ↔
      ∃ ψ : Atom L (X × ℕ), Alignment φ ψ ∧ EntailsAlignment Γ ψ ∧
        ∀ x ∈ allLeaves ψ, x.2 < (allLeaves φ).length := by
  constructor
  · intro h
    obtain ⟨ψ,hψ,hE⟩ := stable_entails_ordered_alignment Γ φ h
    let rows := ((allLeaves ψ).map Prod.snd).toFinset
    let f : X × ℕ → X × ℕ := fun x => (x.1,rowRank rows x.2)
    have hr : ∀ x ∈ allLeaves ψ, x.2 ∈ rows := fun x hx =>
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
    refine ⟨relabel f ψ,alignment_compress hψ rows hr,?_,?_⟩
    · intro M _ _ hM
      exact valid_relabel f ψ M (hE M hM)
    · have hl := allLeaves_relabel Prod.fst ψ
      rw [alignment_relabel_fst hψ] at hl
      have hc : rows.card ≤ (allLeaves φ).length := by
        rw [hl,List.length_map]
        have hcard := List.toFinset_card_le ((allLeaves ψ).map Prod.snd)
        simpa only [List.length_map] using hcard
      intro x hx
      rw [allLeaves_relabel] at hx
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hx
      rw [← he]
      exact lt_of_lt_of_le (rowRank_lt_card rows (hr y hy)) hc
  · rintro ⟨ψ,hψ,hE,_⟩
    exact alignment_entails_stable Γ hψ hE
end Atom

#print axioms Atom.stable_iff_bounded_alignment
#print axioms Atom.valid_ultra_iff_sequence_test
#print axioms query_fusion
#print axioms ordered_range_fusion
#print axioms Atom.stable_iff_entails_ordered_alignment
#print axioms Atom.identity_stable_iff_ordered_equiv
#print axioms aligned_tuple_weakLift
#print axioms Atom.saveliev_conjecture
#print axioms Atom.free_atom_iff
#print axioms Atom.free_models
#print axioms Atom.stable_entails_ordered_alignment
#print axioms term_eventually_variant
end
end OrderedLinearization
