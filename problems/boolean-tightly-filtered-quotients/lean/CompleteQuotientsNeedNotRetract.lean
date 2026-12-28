import Mathlib.Order.BooleanSubalgebra
import Mathlib.Order.Extension.Well
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Order.Ideal
import Mathlib.Data.Fintype.BigOperators

/-! Avilés–Rossetto Question 4.2, arXiv:2610.16672.
Explicit compact Boolean valuation construction; no assumed posex extension theorem. -/

open Set Cardinal Filter Topology Ordinal
open scoped Cardinal
namespace TightQuotient
noncomputable section

/-- Infinitary syntax for individual generators and cuts. It is well founded,
even when a cut has countably many children. -/
inductive Term (K : Type) : Type
  | base : Set K → Term K
  | bot : Term K
  | neg : Term K → Term K
  | inf : Term K → Term K → Term K
  | cut : (ℕ → Term K) → (ℕ → Term K) → Term K

variable {K : Type}
abbrev Val (K : Type) := Term K → Bool

/-- Given raw independent Boolean choices, enforce the equations of the terms.
A cut generator is constrained only when all its lower elements are below all
its upper elements (tested over all raw valuations of its strictly earlier terms). -/
def runCut (X Y : ℕ → Val K → Bool) (b : Bool) (r : Val K) : Bool := by
  classical
  exact if ∀ q : Val K, ∀ i j, X i q=true → Y j q=true then
    if ∃ i, X i r=true then true else
      if ∃ j, Y j r=false then false else b
    else b

def eval : Term K → Val K → Bool
  | .base A, r => r (.base A)
  | .bot, _ => false
  | .neg t, r => !(eval t r)
  | .inf t u, r => eval t r && eval u r
  | .cut X Y, r => runCut (fun i q => eval (X i) q) (fun j q => eval (Y j) q) (r (.cut X Y)) r

def evaluated (r : Val K) : Val K := fun t => eval t r

def Active (X Y : ℕ → Term K) : Prop :=
  ∀ r : Val K, ∀ i j, eval (X i) r=true → eval (Y j) r=true

open Classical in
lemma eval_cut_eq (X Y : ℕ→Term K) (r : Val K) :
    eval (.cut X Y) r = (if Active X Y then
      if ∃ i, eval (X i) r=true then true else
        if ∃ j, eval (Y j) r=false then false else r (.cut X Y)
      else r (.cut X Y)) := by
  classical
  rw [eval,runCut]
  rfl

/-- Local finite-coordinate constraints, including countably many
two-coordinate implications for active cut nodes. -/
def Constraint (t : Term K) (v : Val K) : Prop :=
  match t with
  | .base _ => True
  | .bot => v .bot=false
  | .neg s => v (.neg s)=!(v s)
  | .inf s u => v (.inf s u)= (v s && v u)
  | .cut X Y => Active X Y → (∀ i, v (X i)=true → v (.cut X Y)=true) ∧
       (∀ j, v (.cut X Y)=true → v (Y j)=true)

def Valid (K : Type) : Set (Val K) := {v | ∀ t, Constraint t v}
abbrev Space (K : Type) := {v : Val K // v∈Valid K}

lemma eval_cut_lower {X Y : ℕ→Term K} (h : Active X Y) (r : Val K) (i : ℕ)
    (hi : eval (X i) r=true) : eval (.cut X Y) r=true := by
  classical
  have he : ∃ j, eval (X j) r=true := ⟨i,hi⟩
  simp only [eval_cut_eq,ite_eq_left h,ite_eq_left he]

lemma eval_cut_upper {X Y : ℕ→Term K} (h : Active X Y) (r : Val K) (j : ℕ)
    (hj : eval (.cut X Y) r=true) : eval (Y j) r=true := by
  classical
  by_cases he : ∃ i, eval (X i) r=true
  · obtain ⟨i,hi⟩ := he
    exact h r i j hi
  · by_contra hb
    have hf : eval (Y j) r=false := Bool.eq_false_iff.mpr hb
    have hh : ∃ k, eval (Y k) r=false := ⟨j,hf⟩
    simp only [eval_cut_eq,ite_eq_left h,ite_eq_right he,ite_eq_left hh,Bool.false_eq_true] at hj

lemma evaluated_valid (r : Val K) : evaluated r∈Valid K := by
  intro t
  cases t with
  | base A => trivial
  | bot => rfl
  | neg s => rfl
  | inf s u => rfl
  | cut X Y =>
    intro h
    exact ⟨fun i => eval_cut_lower h r i,fun j => eval_cut_upper h r j⟩

lemma fix_eval (v : Space K) (t : Term K) : eval t v.1=v.1 t := by
  classical
  induction t with
  | base A => rfl
  | bot => exact (v.2 .bot).symm
  | neg s hs =>
    have h : v.1 (.neg s)= !(v.1 s) := v.2 (.neg s)
    simp [eval,hs,h]
  | inf s u hs hu =>
    have h : v.1 (.inf s u)= (v.1 s && v.1 u) := v.2 (.inf s u)
    simp [eval,hs,hu,h]
  | cut X Y hX hY =>
    by_cases h : Active X Y
    · have hc := (v.2 (.cut X Y)) h
      by_cases hl : ∃ i, v.1 (X i)=true
      · obtain ⟨i,hi⟩ := hl
        have hz := hc.1 i hi
        rw [hz]
        exact eval_cut_lower h v.1 i ((hX i).trans hi)
      · by_cases hu : ∃ j, v.1 (Y j)=false
        · obtain ⟨j,hj⟩ := hu
          have hz : v.1 (.cut X Y)=false := by
            apply Bool.eq_false_iff.mpr
            intro hh
            have he := hc.2 j hh
            rw [hj] at he
            contradiction
          have hl' : ¬∃ i, eval (X i) v.1=true := by simpa only [hX] using hl
          have hu' : ∃ j, eval (Y j) v.1=false := ⟨j,(hY j).trans hj⟩
          simp only [eval_cut_eq,ite_eq_left h,ite_eq_right hl',ite_eq_left hu',hz]
        · have hl' : ¬∃ i, eval (X i) v.1=true := by simpa only [hX] using hl
          have hu' : ¬∃ j, eval (Y j) v.1=false := by simpa only [hY] using hu
          simp only [eval_cut_eq,ite_eq_left h,ite_eq_right hl',ite_eq_right hu']
    · simp only [eval_cut_eq,ite_eq_right h]

/-- A raw assignment specifying the point of the complete target powerset;
all newly introduced generators are chosen as small as possible. -/
def rawPoint (x : K) : Val K := by
  classical
  exact fun t => match t with
    | .base A => decide (x∈A)
    | _ => false

def point (x : K) : Space K := ⟨evaluated (rawPoint x),evaluated_valid _⟩

def elt (t : Term K) : Set (Space K) := {v | v.1 t=true}

lemma elt_bot : elt (.bot : Term K)=∅ := by
  ext v
  have h : v.1 .bot=false := v.2 .bot
  simp [elt,h]
lemma elt_neg (t : Term K) : elt (.neg t)=(elt t)ᶜ := by
  ext v
  have h : v.1 (.neg t)= !(v.1 t) := v.2 (.neg t)
  simp [elt,h]
lemma elt_inf (s t : Term K) : elt (.inf s t)=elt s∩elt t := by
  ext v
  have h : v.1 (.inf s t)= (v.1 s && v.1 t) := v.2 (.inf s t)
  simp [elt,h]

lemma point_base (x : K) (A : Set K) : point x∈elt (.base A) ↔ x∈A := by
  classical
  simp [point,elt,evaluated,eval,rawPoint]

lemma active_iff (X Y : ℕ→Term K) : Active X Y ↔ ∀ i j, elt (X i)⊆elt (Y j) := by
  constructor
  · intro h i j v hv
    change v.1 (Y j)=true
    exact (fix_eval v (Y j)).symm.trans (h v.1 i j ((fix_eval v (X i)).trans hv))
  · intro h r i j hi
    exact h i j (show (⟨evaluated r,evaluated_valid r⟩ : Space K)∈elt (X i) from hi)

lemma elt_cut {X Y : ℕ→Term K} (h : ∀ i j, elt (X i)⊆elt (Y j)) :
    (∀ i, elt (X i)⊆elt (.cut X Y)) ∧ (∀ j, elt (.cut X Y)⊆elt (Y j)) := by
  have ha := (active_iff X Y).mpr h
  exact ⟨fun i v hv => ((v.2 (.cut X Y)) ha).1 i hv,
    fun j v hv => ((v.2 (.cut X Y)) ha).2 j hv⟩

lemma point_cut {X Y : ℕ→Term K} (h : Active X Y) (x : K) :
    point x∈elt (.cut X Y) ↔ ∃ i, point x∈elt (X i) := by
  classical
  constructor
  · intro hv
    by_contra hn
    have hn' : ¬∃ i, eval (X i) (rawPoint x)=true := hn
    change eval (.cut X Y) (rawPoint x)=true at hv
    by_cases hh : ∃ j, eval (Y j) (rawPoint x)=false <;>
      simp [eval_cut_eq,h,hn',hh,rawPoint] at hv
  · rintro ⟨i,hi⟩
    exact (elt_cut ((active_iff X Y).mp h)).1 i hi

/-- The whole Boolean algebra, as a concrete subalgebra of sets. -/
def whole (K : Type) : BooleanSubalgebra (Set (Space K)) where
  carrier := range elt
  bot_mem' := ⟨.bot,elt_bot⟩
  infClosed' := by rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩; exact ⟨.inf s t,elt_inf s t⟩
  supClosed' := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
    refine ⟨.neg (.inf (.neg s) (.neg t)),?_⟩
    simp [elt_neg,elt_inf]
  compl_mem' := by rintro _ ⟨s,rfl⟩; exact ⟨.neg s,elt_neg s⟩

abbrev B (K : Type) := whole K

def elem (t : Term K) : B K := ⟨elt t,⟨t,rfl⟩⟩
lemma elem_surj : Function.Surjective (elem : Term K→B K) := by
  rintro ⟨S,⟨t,ht⟩⟩
  exact ⟨t,Subtype.ext ht⟩

/-- Actual onto Boolean homomorphism to the complete algebra P(K). -/
def h (K : Type) : BoundedLatticeHom (B K) (Set K) where
  toFun := fun A => point ⁻¹' (A : Set (Space K))
  map_inf' _ _ := rfl
  map_sup' _ _ := rfl
  map_bot' := rfl
  map_top' := rfl

lemma h_surj : Function.Surjective (h K) := by
  intro A
  refine ⟨elem (.base A),?_⟩
  ext x
  exact point_base x A

/- Countable dependency closures and amalgamation of actual valuations. -/
def Child (s t : Term K) : Prop :=
  match t with
  | .base _ | .bot => False
  | .neg u => s=u
  | .inf u v => s=u ∨ s=v
  | .cut X Y => (∃ i, s=X i) ∨ (∃ j, s=Y j)

lemma child_wf : WellFounded (Child : Term K→Term K→Prop) := by
  constructor
  intro t
  induction t with
  | base A => exact Acc.intro _ (fun s hs => False.elim hs)
  | bot => exact Acc.intro _ (fun s hs => False.elim hs)
  | neg t ht =>
    constructor
    intro s hs
    change s=t at hs
    simpa only [hs] using ht
  | inf t u ht hu =>
    constructor
    intro s hs
    change s=t ∨ s=u at hs
    rcases hs with rfl|rfl <;> assumption
  | cut X Y hX hY =>
    constructor
    intro s hs
    change (∃ i,s=X i)∨(∃ j,s=Y j) at hs
    rcases hs with ⟨i,rfl⟩|⟨j,rfl⟩
    · exact hX i
    · exact hY j

def ClosedVars (C : Set (Term K)) : Prop :=
  ∀ t∈C, ∀ s, Child s t → s∈C

def deps : Term K→Set (Term K)
  | .base A => {.base A}
  | .bot => {.bot}
  | .neg t => insert (.neg t) (deps t)
  | .inf t u => insert (.inf t u) (deps t∪deps u)
  | .cut X Y => insert (.cut X Y) ((⋃ i,deps (X i))∪(⋃ j,deps (Y j)))

lemma self_deps (t : Term K) : t∈deps t := by cases t <;> simp [deps]

lemma deps_countable (t : Term K) : (deps t).Countable := by
  induction t with
  | base A => exact countable_singleton _
  | bot => exact countable_singleton _
  | neg t ht => exact ht.insert _
  | inf t u ht hu => exact (ht.union hu).insert _
  | cut X Y hX hY => exact ((countable_iUnion hX).union (countable_iUnion hY)).insert _

lemma deps_closed (t : Term K) : ClosedVars (deps t) := by
  induction t with
  | base A =>
    intro t ht s hs
    have e : t=.base A := ht
    subst t
    exact False.elim hs
  | bot =>
    intro t ht s hs
    have e : t=.bot := ht
    subst t
    exact False.elim hs
  | neg t ht =>
    intro u hu s hs
    change u=.neg t ∨ u∈deps t at hu
    rcases hu with rfl|hh
    · change s=t at hs
      exact Or.inr (hs ▸ self_deps t)
    · exact Or.inr (ht u hh s hs)
  | inf t u ht hu =>
    intro v hv s hs
    change v=.inf t u ∨ v∈deps t∪deps u at hv
    rcases hv with rfl|h|h
    · change s=t ∨ s=u at hs
      rcases hs with rfl|rfl
      · exact Or.inr (Or.inl (self_deps _))
      · exact Or.inr (Or.inr (self_deps _))
    · exact Or.inr (Or.inl (ht v h s hs))
    · exact Or.inr (Or.inr (hu v h s hs))
  | cut X Y hX hY =>
    intro v hv s hs
    change v=.cut X Y ∨ v∈((⋃ i,deps (X i))∪(⋃ j,deps (Y j))) at hv
    rcases hv with rfl|h|h
    · change (∃ i,s=X i)∨(∃ j,s=Y j) at hs
      rcases hs with ⟨i,rfl⟩|⟨j,rfl⟩
      · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨i,self_deps _⟩))
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨j,self_deps _⟩))
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact Or.inr (Or.inl (mem_iUnion.mpr ⟨i,hX i v hi s hs⟩))
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact Or.inr (Or.inr (mem_iUnion.mpr ⟨j,hY j v hj s hs⟩))

lemma deps_subset {C : Set (Term K)} (hc : ClosedVars C) {t : Term K} (ht : t∈C) :
    deps t⊆C := by
  induction t with
  | base A => exact singleton_subset_iff.mpr ht
  | bot => exact singleton_subset_iff.mpr ht
  | neg t ih =>
    exact insert_subset ht (ih (hc _ ht _ rfl))
  | inf t u ihT ihU =>
    exact insert_subset ht (union_subset (ihT (hc _ ht _ (Or.inl rfl))) (ihU (hc _ ht _ (Or.inr rfl))))
  | cut X Y ihX ihY =>
    refine insert_subset ht (union_subset (iUnion_subset fun i => ?_) (iUnion_subset fun j => ?_))
    · exact ihX i (hc _ ht _ (Or.inl ⟨i,rfl⟩))
    · exact ihY j (hc _ ht _ (Or.inr ⟨j,rfl⟩))

lemma eval_agrees {C : Set (Term K)} (hc : ClosedVars C) (v : Space K) (r : Val K)
    (hr : ∀ t∈C, r t=v.1 t) (t : Term K) (ht : t∈C) : eval t r=v.1 t := by
  classical
  induction t with
  | base A => exact hr _ ht
  | bot => exact (v.2 .bot).symm
  | neg t ih =>
    have he := ih (hc _ ht _ rfl)
    have h : v.1 (.neg t)= !(v.1 t) := v.2 (.neg t)
    simp only [eval,he,h]
  | inf t u ihT ihU =>
    have he := ihT (hc _ ht _ (Or.inl rfl))
    have hf := ihU (hc _ ht _ (Or.inr rfl))
    have h : v.1 (.inf t u)= (v.1 t && v.1 u) := v.2 (.inf t u)
    simp only [eval,he,hf,h]
  | cut X Y ihX ihY =>
    have he : ∀ i, eval (X i) r=v.1 (X i) := fun i => ihX i (hc _ ht _ (Or.inl ⟨i,rfl⟩))
    have hf : ∀ j, eval (Y j) r=v.1 (Y j) := fun j => ihY j (hc _ ht _ (Or.inr ⟨j,rfl⟩))
    rw [← fix_eval v (.cut X Y),eval_cut_eq,eval_cut_eq]
    simp only [he,hf,fix_eval,hr _ ht]

/-- The compact realization space is amalgamating over dependency-closed sets. -/
lemma amalgamate {C D : Set (Term K)} (hc : ClosedVars C) (hd : ClosedVars D)
    {v w : Space K} (hagree : ∀ t∈C∩D, v.1 t=w.1 t) :
    ∃ z : Space K, (∀ t∈C,z.1 t=v.1 t) ∧ (∀ t∈D,z.1 t=w.1 t) := by
  classical
  let r : Val K := fun t => if t∈C then v.1 t else if t∈D then w.1 t else false
  have hv : ∀ t∈C,r t=v.1 t := fun t ht => by simp [r,ht]
  have hw : ∀ t∈D,r t=w.1 t := by
    intro t ht
    by_cases htc : t∈C
    · simp [r,htc,hagree t ⟨htc,ht⟩]
    · simp [r,htc,ht]
  exact ⟨⟨evaluated r,evaluated_valid r⟩,eval_agrees hc v r hv,eval_agrees hd w r hw⟩

lemma coordinate_closed (t : Term K) (b : Bool) : IsClosed {v : Val K | v t=b} :=
  isClosed_eq (continuous_apply t) continuous_const
lemma coordinate_open (t : Term K) (b : Bool) : IsOpen {v : Val K | v t=b} := by
  change IsOpen ((fun v : Val K => v t) ⁻¹' {b})
  exact (isOpen_discrete ({b} : Set Bool)).preimage (continuous_apply t)

lemma constraint_closed (t : Term K) : IsClosed {v : Val K | Constraint t v} := by
  classical
  cases t with
  | base A =>
    change IsClosed (Set.univ : Set (Val K))
    exact isClosed_univ
  | bot => exact coordinate_closed _ _
  | neg t =>
    exact isClosed_eq (continuous_apply _) (continuous_of_discreteTopology.comp (continuous_apply t))
  | inf t u =>
    have hf : Continuous (fun v : Val K => (v t,v u)) := (continuous_apply t).prodMk (continuous_apply u)
    have hg : Continuous (fun p : Bool×Bool => p.1 && p.2) := continuous_of_discreteTopology
    exact isClosed_eq (continuous_apply _) (hg.comp hf)
  | cut X Y =>
    by_cases hh : Active X Y
    · have e : {v : Val K | Constraint (.cut X Y) v} =
        (⋂ i, {v | v (X i)=true}ᶜ∪{v | v (.cut X Y)=true}) ∩
        (⋂ j, {v | v (.cut X Y)=true}ᶜ∪{v | v (Y j)=true}) := by
        ext v
        simp [Constraint,hh,imp_iff_not_or]
      rw [e]
      exact (isClosed_iInter fun i => ((coordinate_open _ _).isClosed_compl).union (coordinate_closed _ _)).inter
        (isClosed_iInter fun j => ((coordinate_open _ _).isClosed_compl).union (coordinate_closed _ _))
    · have e : {v : Val K | Constraint (.cut X Y) v} = Set.univ := by
        ext v
        simp [Constraint,hh]
      rw [e]
      exact isClosed_univ

lemma valid_closed : IsClosed (Valid K) := by
  have e : Valid K = ⋂ t : Term K,{v : Val K | Constraint t v} := by
    ext v; simp [Valid]
  rw [e]
  exact isClosed_iInter constraint_closed

instance space_compact : CompactSpace (Space K) := isCompact_iff_compactSpace.mp valid_closed.isCompact

lemma elt_closed (t : Term K) : IsClosed (elt t) :=
  (coordinate_closed t true).preimage continuous_subtype_val
lemma elt_open (t : Term K) : IsOpen (elt t) :=
  (coordinate_open t true).preimage continuous_subtype_val

/- The subalgebra determined by finitely many coordinates in C. -/
def Supports (F : Finset (Term K)) (S : Set (Space K)) : Prop :=
  ∀ x y : Space K, (∀ t∈F,x.1 t=y.1 t) → (x∈S ↔ y∈S)

lemma support_mono {F G : Finset (Term K)} {S : Set (Space K)} (h : Supports F S) (hFG : F⊆G) :
    Supports G S := fun x y hxy => h x y (fun t ht => hxy t (hFG ht))

def alg (C : Set (Term K)) : BooleanSubalgebra (Set (Space K)) where
  carrier := {S | ∃ F : Finset (Term K), (↑F : Set (Term K))⊆C ∧ Supports F S}
  bot_mem' := ⟨∅,by simp,fun _ _ _ => Iff.rfl⟩
  compl_mem' := by
    rintro S ⟨F,hF,hS⟩
    exact ⟨F,hF,fun x y hxy => not_congr (hS x y hxy)⟩
  supClosed' := by
    classical
    rintro S ⟨F,hF,hS⟩ T ⟨G,hG,hT⟩
    refine ⟨F∪G,by simpa only [Finset.coe_union] using union_subset hF hG,?_⟩
    exact fun x y hxy => or_congr ((support_mono hS Finset.subset_union_left) x y hxy)
      ((support_mono hT Finset.subset_union_right) x y hxy)
  infClosed' := by
    classical
    rintro S ⟨F,hF,hS⟩ T ⟨G,hG,hT⟩
    refine ⟨F∪G,by simpa only [Finset.coe_union] using union_subset hF hG,?_⟩
    exact fun x y hxy => and_congr ((support_mono hS Finset.subset_union_left) x y hxy)
      ((support_mono hT Finset.subset_union_right) x y hxy)

lemma alg_mono {C D : Set (Term K)} (hCD : C⊆D) : alg C≤alg D := by
  rintro S ⟨F,hF,hS⟩
  exact ⟨F,hF.trans hCD,hS⟩

lemma elt_mem_alg {C : Set (Term K)} {t : Term K} (ht : t∈C) : elt t∈alg C := by
  classical
  refine ⟨{t},by simpa,?_⟩
  intro x y h
  change x.1 t=true ↔ y.1 t=true
  rw [h t (by simp)]

lemma support_form {F : Finset (Term K)} {S : Set (Space K)} (hS : Supports F S)
    {D : BooleanSubalgebra (Set (Space K))} (hD : ∀ t∈F, elt t∈D) : S∈D := by
  classical
  let P : Set (F→Bool) := {p | ∃ x∈S,∀ i : F,x.1 i=p i}
  let cell (p : F→Bool) : Set (Space K) := ⋂ i : F, if p i then elt i else (elt i)ᶜ
  have hcell (p : F→Bool) : cell p∈D := by
    change (⨅ i : F, if p i then elt i else (elt i)ᶜ)∈D
    apply D.iInf_mem
    intro i
    split
    · exact hD i i.2
    · exact D.compl_mem (hD i i.2)
  have hmem (p : F→Bool) (x : Space K) : x∈cell p ↔ ∀ i : F,x.1 i=p i := by
    rw [show cell p = ⋂ i : F, if p i then elt i else (elt i)ᶜ from rfl]
    simp only [mem_iInter]
    apply forall_congr'
    intro i
    cases p i <;> cases hx : x.1 i <;> simp [hx,elt]
  have e : S=⋃ p : P,cell p.1 := by
    ext x
    constructor
    · intro hx
      let p : F→Bool := fun i => x.1 i
      exact mem_iUnion.mpr ⟨⟨p,x,hx,fun _ => rfl⟩,(hmem p x).mpr (fun _ => rfl)⟩
    · intro hx
      obtain ⟨p,hp⟩ := mem_iUnion.mp hx
      obtain ⟨y,hy,hpy⟩ := p.2
      have hpx := (hmem p.1 x).mp hp
      exact (hS x y (fun i hi => (hpx ⟨i,hi⟩).trans (hpy ⟨i,hi⟩).symm)).mpr hy
  rw [e]
  exact D.iSup_mem fun p : P => hcell p.1

lemma alg_eq_closure (C : Set (Term K)) : alg C=BooleanSubalgebra.closure (elt '' C) := by
  apply le_antisymm
  · rintro S ⟨F,hF,hS⟩
    exact support_form hS (fun t ht => BooleanSubalgebra.subset_closure ⟨t,hF ht,rfl⟩)
  · apply BooleanSubalgebra.closure_le.mpr
    rintro S ⟨t,ht,rfl⟩
    exact elt_mem_alg ht

lemma alg_le_whole (C : Set (Term K)) : alg C≤whole K := by
  rw [alg_eq_closure]
  exact BooleanSubalgebra.closure_le.mpr (fun S ⟨t,_,he⟩ => ⟨t,he⟩)

lemma alg_univ : alg (univ : Set (Term K))=whole K := by
  apply le_antisymm (alg_le_whole _)
  rintro S ⟨t,rfl⟩
  exact elt_mem_alg (mem_univ t)

lemma alg_empty : alg (∅ : Set (Term K))=⊥ := by
  rw [alg_eq_closure,image_empty]
  exact le_antisymm (BooleanSubalgebra.closure_le.mpr (empty_subset _)) bot_le

lemma alg_union (C D : Set (Term K)) : alg (C∪D)=alg C⊔alg D := by
  rw [alg_eq_closure,alg_eq_closure,alg_eq_closure,image_union]
  exact le_antisymm (BooleanSubalgebra.closure_le.mpr (union_subset
    (fun x hx => (le_sup_left : BooleanSubalgebra.closure (elt '' C) ≤ _ ) (BooleanSubalgebra.subset_closure hx))
    (fun x hx => (le_sup_right : BooleanSubalgebra.closure (elt '' D) ≤ _ ) (BooleanSubalgebra.subset_closure hx))))
    (sup_le (BooleanSubalgebra.closure_mono subset_union_left)
      (BooleanSubalgebra.closure_mono subset_union_right))

lemma alg_countable {C : Set (Term K)} (hC : C.Countable) : (alg C : Set (Set (Space K))).Countable := by
  classical
  have : Countable C := hC.to_subtype
  let pattern (F : Finset C) (P : Set (F→Bool)) : Set (Space K) :=
    {x | (fun i : F => x.1 i.1.1)∈P}
  have hc : (⋃ F : Finset C, range (pattern F)).Countable :=
    countable_iUnion fun F => countable_range _
  apply hc.mono
  rintro S ⟨F,hF,hS⟩
  let emb : (↥F) ↪ C := ⟨fun t => ⟨t.1,hF t.2⟩,fun _ _ h => Subtype.ext (congrArg (fun z : C => z.1) h)⟩
  let E : Finset C := F.attach.map emb
  let P : Set (E→Bool) := {p | ∃ x∈S,∀ i : E,x.1 i.1.1=p i}
  refine mem_iUnion.mpr ⟨E,P,?_⟩
  ext x
  constructor
  · rintro ⟨y,hy,hpy⟩
    apply (hS x y ?_).mpr hy
    intro t ht
    have he : (⟨t,hF ht⟩ : C)∈E := Finset.mem_map.mpr ⟨⟨t,ht⟩,by simp,rfl⟩
    exact (hpy ⟨⟨t,hF ht⟩,he⟩).symm
  · intro hx
    exact ⟨x,hx,fun _ => rfl⟩


lemma alg_clopen {C : Set (Term K)} {S : Set (Space K)} (hs : S∈alg C) : IsClopen S := by
  let D : BooleanSubalgebra (Set (Space K)) := {
    carrier := {S | IsClopen S}
    bot_mem' := isClopen_empty
    compl_mem' := fun hs => hs.compl
    supClosed' := by intro _ hs _ ht; exact IsClopen.union hs ht
    infClosed' := by intro _ hs _ ht; exact IsClopen.inter hs ht }
  have hle : alg C≤D := by
    rw [alg_eq_closure]
    apply BooleanSubalgebra.closure_le.mpr
    rintro T ⟨t,ht,rfl⟩
    exact ⟨elt_closed t,elt_open t⟩
  exact hle hs

/-- Internal pushout interpolation, proved by compactness and amalgamation. -/
lemma interpolate {C D : Set (Term K)} (hc : ClosedVars C) (hd : ClosedVars D)
    {S T : Set (Space K)} (hs : S∈alg C) (ht : T∈alg D) (hst : S⊆T) :
    ∃ U∈alg (C∩D), S⊆U ∧ U⊆T := by
  classical
  obtain ⟨F,hF,hFS⟩ := hs
  obtain ⟨G,hG,hGT⟩ := ht
  let PairSet : Set (Space K×Space K) := S×ˢTᶜ
  have hPair : IsCompact PairSet :=
    (alg_clopen (show S∈alg C from ⟨F,hF,hFS⟩)).1.isCompact.prod
      ((alg_clopen (show T∈alg D from ⟨G,hG,hGT⟩)).2.isClosed_compl.isCompact)
  let E (t : ↥(C∩D)) : Set (Space K×Space K) := {p | p.1.1 t.1=p.2.1 t.1}
  have hE (t : ↥(C∩D)) : IsClosed (E t) :=
    isClosed_eq (((continuous_apply t.1).comp continuous_subtype_val).comp continuous_fst)
      (((continuous_apply t.1).comp continuous_subtype_val).comp continuous_snd)
  have hDis : Disjoint PairSet (⋂ t,E t) := by
    apply Set.disjoint_left.mpr
    rintro ⟨x,y⟩ ⟨hx,hy⟩ hxy
    obtain ⟨z,hzC,hzD⟩ := amalgamate hc hd (fun t ht => mem_iInter.mp hxy ⟨t,ht⟩)
    have hzS := (hFS z x (fun t ht => hzC t (hF ht))).mpr hx
    have hzT := hst hzS
    exact hy ((hGT z y (fun t ht => hzD t (hG ht))).mp hzT)
  obtain ⟨J,hJ⟩ := hPair.elim_finite_subfamily_closed E hE hDis
  let U : Set (Space K) := {z | ∃ x∈S,∀ t∈J,z.1 t.1=x.1 t.1}
  refine ⟨U,?_,?_,?_⟩
  · refine ⟨J.image Subtype.val,?_,?_⟩
    · intro t ht
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
      exact j.2
    · intro x y hxy
      constructor
      · rintro ⟨z,hz,hxz⟩
        exact ⟨z,hz,fun t ht => (hxy t.1 (Finset.mem_image.mpr ⟨t,ht,rfl⟩)).symm.trans (hxz t ht)⟩
      · rintro ⟨z,hz,hyz⟩
        exact ⟨z,hz,fun t ht => (hxy t.1 (Finset.mem_image.mpr ⟨t,ht,rfl⟩)).trans (hyz t ht)⟩
  · intro x hx
    exact ⟨x,hx,fun _ _ => rfl⟩
  · rintro y ⟨x,hx,hyx⟩
    by_contra hy
    have hh : (x,y)∈⋂ t∈J,E t := mem_iInter.mpr fun t => mem_iInter.mpr fun ht => (hyx t ht).symm
    exact Set.disjoint_left.mp hJ (show (x,y)∈PairSet from ⟨hx,hy⟩) hh

def representation (a : B K) : Term K := (elem_surj a).choose
lemma representation_eq (a : B K) : elem (representation a)=a := (elem_surj a).choose_spec

def fn (a : B K) : Set (B K) :=
  {d | (d : Set (Space K))∈alg (deps (representation a))}

lemma fn_countable (a : B K) : (fn a).Countable :=
  (alg_countable (deps_countable _)).preimage Subtype.val_injective

lemma elem_rep_mem (a : B K) :
    (a : Set (Space K))∈alg (deps (representation a)) := by
  have hh : elt (representation a)∈alg (deps (representation a)) := elt_mem_alg (self_deps _)
  have he : elt (representation a)=(a : Set (Space K)) := congrArg Subtype.val (representation_eq a)
  rw [he] at hh
  exact hh

lemma fn_interpolates {a b : B K} (hab : a≤b) :
    ∃ d∈fn a∩fn b, a≤d ∧ d≤b := by
  obtain ⟨U,hU,h1,h2⟩ := interpolate (deps_closed (representation a)) (deps_closed (representation b))
    (elem_rep_mem a) (elem_rep_mem b) (show (a : Set (Space K)) ⊆ b from hab)
  let d : B K := ⟨U,alg_le_whole _ hU⟩
  exact ⟨d,⟨alg_mono inter_subset_left hU,alg_mono inter_subset_right hU⟩,h1,h2⟩


/- The exact pushout-separable extension condition, in internal pushout form
(Avilés–Brech's defining generated-union and commuting subalgebras). -/
def Posex {β : Type} [BooleanAlgebra β] (A D : BooleanSubalgebra β) : Prop :=
  ∃ S : BooleanSubalgebra β,
    (S : Set β).Countable ∧ D=A⊔S ∧
    ∀ a∈A, ∀ s∈S, a≤s → ∃ c∈A⊓S, a≤c ∧ c≤s

/-- Continuous ordinal filtration with actual countable pushouts, ending at B.
At each nonzero limit stage the algebra is the union, not just a generated
closure of a noncontinuous chain. -/
def TightFiltered {β : Type} [BooleanAlgebra β] (B : BooleanSubalgebra β) : Prop :=
  ∃ (θ : Ordinal.{0}) (F : Ordinal.{0} → BooleanSubalgebra β),
    Monotone F ∧ F 0=⊥ ∧ F θ=B ∧
    (∀ α<θ,Posex (F α) (F (Order.succ α))) ∧
    (∀ α≤θ, 0<α → (∀ γ<α,Order.succ γ<α) →
      (↑(F α) : Set β)=⋃ γ : {γ : Ordinal.{0} // γ<α}, (↑(F γ.1) : Set β))

lemma prefix_closed {r : Term K→Term K→Prop} [IsWellOrder (Term K) r]
    (hr : Child ≤ r) (α : Ordinal.{0}) :
    ClosedVars {t : Term K | typein r t < α} := by
  intro t ht s hs
  exact ((typein_lt_typein r).mpr (hr _ _ hs)).trans ht

lemma add_prefix {r : Term K→Term K→Prop} [IsWellOrder (Term K) r]
    (hr : Child ≤ r) {α : Ordinal.{0}} (ha : α<type r) :
    {t : Term K | typein r t < Order.succ α} =
      {t : Term K | typein r t < α} ∪ deps (enum r ⟨α,ha⟩) := by
  let t := enum r ⟨α,ha⟩
  have ht : typein r t=α := typein_enum r ha
  have hp : ClosedVars {s : Term K | typein r s < Order.succ α} := prefix_closed hr _
  have ht' : t∈{s : Term K | typein r s < Order.succ α} := by
    change typein r t < Order.succ α
    rw [ht]
    exact Order.lt_succ _
  have hsub := deps_subset hp ht'
  ext v
  constructor
  · intro hv
    change typein r v < Order.succ α at hv
    rcases lt_or_eq_of_le (Order.lt_succ_iff.mp hv) with hh|hh
    · exact Or.inl hh
    · have he : v=t := typein_injective r (hh.trans ht.symm)
      exact Or.inr (he ▸ self_deps t)
  · rintro (hv|hv)
    · exact (show typein r v<α from hv).trans_le (Order.le_succ α)
    · exact hsub hv

lemma tight_whole (K : Type) : TightFiltered (whole K) := by
  classical
  have : WellFounded (Child : Term K→Term K→Prop) := child_wf
  obtain ⟨r,hr,hwo⟩ := WellFounded.exists_well_order_ge (Child : Term K→Term K→Prop)
  have : IsWellOrder (Term K) r := hwo
  let F (α : Ordinal.{0}) := alg {t : Term K | typein r t<α}
  refine ⟨type r,F,?_,?_,?_,?_,?_⟩
  · intro α β hαβ
    exact alg_mono (fun t ht => (show typein r t<α from ht).trans_le hαβ)
  · have e : {t : Term K | typein r t < (0:Ordinal)}=∅ := by ext t; simp
    change alg _=⊥
    rw [e,alg_empty]
  · have e : {t : Term K | typein r t < type r}=Set.univ := by ext t; simp [typein_lt_type]
    change alg _=whole K
    rw [e,alg_univ]
  · intro α ha
    let C : Set (Term K) := {t | typein r t<α}
    let D := deps (enum r ⟨α,ha⟩)
    refine ⟨alg D,alg_countable (deps_countable _),?_,?_⟩
    · change alg {t : Term K | typein r t<Order.succ α}=alg C⊔alg D
      rw [add_prefix hr ha,alg_union]
    · intro a ha' b hb hab
      obtain ⟨c,hc,h1,h2⟩ := interpolate (prefix_closed hr α) (deps_closed _) ha' hb hab
      exact ⟨c,⟨alg_mono inter_subset_left hc,alg_mono inter_subset_right hc⟩,h1,h2⟩
  · intro α hα hp hlim
    ext S
    constructor
    · intro hS
      obtain ⟨J,hJ,hSup⟩ := hS
      have hsu : ∃ β<α, ∀ t∈J,typein r t<β := by
        clear hSup
        induction J using Finset.induction_on with
        | empty => exact ⟨0,hp,by simp⟩
        | insert t J ht ih =>
          obtain ⟨β,hβ,hb⟩ := ih (fun t ht => hJ (Finset.mem_insert_of_mem ht))
          have ht' : typein r t<α := hJ (Finset.mem_insert_self _ _)
          refine ⟨max β (Order.succ (typein r t)),max_lt hβ (hlim _ ht'),?_⟩
          intro s hs
          rcases Finset.mem_insert.mp hs with rfl|hs
          · exact (Order.lt_succ _).trans_le (le_max_right _ _)
          · exact (hb s hs).trans_le (le_max_left _ _)
      obtain ⟨β,hβ,hb⟩ := hsu
      exact mem_iUnion.mpr ⟨⟨β,hβ⟩,J,hb,hSup⟩
    · intro hS
      obtain ⟨β,hβ⟩ := mem_iUnion.mp hS
      exact alg_mono (fun t ht => (show typein r t<β.1 from ht).trans β.2) hβ

/- Exact countable separation and proper P-ideal kernel. -/
def CSP (β : Type) [BooleanAlgebra β] : Prop :=
  ∀ X Y : Set β, X.Countable → Y.Countable →
    (∀ x∈X, ∀ y∈Y, x≤y) → ∃ z : β, (∀ x∈X,x≤z) ∧ (∀ y∈Y,z≤y)

lemma cut_seq (X Y : ℕ→B K) (hXY : ∀ i j, X i≤Y j) :
    ∃ z : B K, (∀ i,X i≤z) ∧ (∀ j,z≤Y j) ∧
      (h K z=⋃ i,h K (X i)) := by
  classical
  let T (i : ℕ) := representation (X i)
  let U (j : ℕ) := representation (Y j)
  have he (i : ℕ) : elt (T i)=(X i : Set (Space K)) := congrArg Subtype.val (representation_eq (X i))
  have hf (j : ℕ) : elt (U j)=(Y j : Set (Space K)) := congrArg Subtype.val (representation_eq (Y j))
  have hTU (i j : ℕ) : elt (T i)⊆elt (U j) := by rw [he,hf]; exact hXY i j
  have hc := elt_cut hTU
  refine ⟨elem (.cut T U),?_,?_,?_⟩
  · intro i
    change (X i : Set (Space K))⊆elt (.cut T U)
    rw [← he i]
    exact hc.1 i
  · intro j
    change elt (.cut T U)⊆(Y j : Set (Space K))
    rw [← hf j]
    exact hc.2 j
  · ext x
    change point x∈elt (.cut T U) ↔ x∈⋃ i,h K (X i)
    rw [point_cut ((active_iff T U).mpr hTU),mem_iUnion]
    simp only [he]
    rfl

lemma csp_B (K : Type) : CSP (B K) := by
  intro X Y hX hY hXY
  obtain ⟨x,hx⟩ := (hX.insert (⊥ : B K)).exists_eq_range (insert_nonempty _ _)
  obtain ⟨y,hy⟩ := (hY.insert (⊤ : B K)).exists_eq_range (insert_nonempty _ _)
  have hxy (i j : ℕ) : x i≤y j := by
    have hi : x i∈insert (⊥ : B K) X := by rw [hx]; exact mem_range_self i
    have hj : y j∈insert (⊤ : B K) Y := by rw [hy]; exact mem_range_self j
    rcases hi with hi|hi
    · rw [hi]; exact bot_le
    · rcases hj with hj|hj
      · rw [hj]; exact le_top
      · exact hXY _ hi _ hj
  obtain ⟨z,hz,hz',_⟩ := cut_seq x y hxy
  refine ⟨z,?_,?_⟩
  · intro a ha
    have hm : a∈range x := hx ▸ Or.inr ha
    obtain ⟨i,rfl⟩ := hm
    exact hz i
  · intro b hb
    have hm : b∈range y := hy ▸ Or.inr hb
    obtain ⟨j,rfl⟩ := hm
    exact hz' j

def kernel (K : Type) : Order.Ideal (B K) := Order.IsIdeal.toIdeal (I := {a | h K a=∅}) <| by
  constructor
  · intro a b hab hb
    have hu : h K b⊆h K a := fun x hx => hab hx
    change h K a=∅ at hb
    rw [hb] at hu
    exact subset_empty_iff.mp hu
  · exact ⟨⊥,(h K).map_bot'⟩
  · intro a ha b hb
    refine ⟨a⊔b,?_,le_sup_left,le_sup_right⟩
    change h K a ∪ h K b=∅
    rw [show h K a=∅ from ha,show h K b=∅ from hb]
    simp

def PIdeal {β : Type} [BooleanAlgebra β] (I : Order.Ideal β) : Prop :=
  ∀ X : Set β, X.Countable → X⊆I → ∃ z∈I, ∀ x∈X,x≤z

lemma kernel_P (K : Type) : PIdeal (kernel K) := by
  intro X hX hXI
  obtain ⟨x,hx⟩ := (hX.insert (⊥ : B K)).exists_eq_range (insert_nonempty _ _)
  let y : ℕ→B K := fun _ => ⊤
  obtain ⟨z,hz,_,hh⟩ := cut_seq x y (fun _ _ => le_top)
  have he (i : ℕ) : h K (x i)=∅ := by
    have hmem : x i∈insert (⊥ : B K) X := hx.symm ▸ mem_range_self i
    rcases hmem with h|h
    · rw [h]; exact map_bot _
    · exact hXI h
  refine ⟨z,?_ ,?_⟩
  · change h K z=∅
    rw [hh]
    simp [he]
  · intro a ha
    have hm : a∈range x := hx ▸ Or.inr ha
    obtain ⟨i,rfl⟩ := hm
    exact hz i


/- The countable interpolation map excludes a chain of type omega_2.
The witnesses at later stages avoid every previous countable interpolation
family. This argument is independent of Geschke's obstruction theorem. -/

abbrev O1 := (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType
abbrev O2 := (Cardinal.aleph 2 : Cardinal.{0}).ord.ToType

lemma O1_card : #O1=Cardinal.aleph 1 := Cardinal.mk_ord_toType _
lemma O2_card : #O2=Cardinal.aleph 2 := Cardinal.mk_ord_toType _
lemma O2_cof : Order.cof O2=Cardinal.aleph 2 := by
  have hreg : Cardinal.IsRegular (Cardinal.aleph (2:Ordinal)) := by
    simpa only [one_add_one_eq_two] using Cardinal.isRegular_aleph_add_one (1:Ordinal)
  rw [Ordinal.cof_toType,hreg.cof_ord]
local instance : Nonempty O2 := Cardinal.mk_ne_zero_iff.mp (by rw [O2_card]; exact (Cardinal.aleph_pos _).ne')
local instance : NoMaxOrder O2 :=
  (noTopOrder_iff_noMaxOrder O2).mp (Order.one_lt_cof_iff.mp
    (by rw [O2_cof]; exact Cardinal.one_lt_aleph0.trans (Cardinal.aleph0_lt_aleph.mpr (by simp))))

lemma O1_initial_countable (i : O1) : Countable {j : O1 // j < i} := by
  apply Cardinal.mk_le_aleph0_iff.mp
  apply Cardinal.lt_aleph_one_iff.mp
  have hlt := Ordinal.typein_lt_self (o := (Cardinal.aleph 1 : Cardinal.{0}).ord) i
  have hh := (Ordinal.isInitial_ord (Cardinal.aleph 1 : Cardinal.{0})).card_lt_card.mpr hlt
  rw [Cardinal.card_ord,Ordinal.card_typein] at hh
  exact hh

lemma O2_small_upper {S : Set O2} (hS : #S < Cardinal.aleph 2) :
    ∃ z : O2, ∀ x∈S,x < z := by
  have hb : BddAbove S := by
    apply BddAbove.of_not_isCofinal
    intro h
    have hh := Order.cof_le h
    rw [O2_cof] at hh
    exact hS.not_ge hh
  obtain ⟨z,hz⟩ := hb
  obtain ⟨z',hzz⟩ := exists_gt z
  exact ⟨z',fun x hx => (hz hx).trans_lt hzz⟩

lemma O2_countable_upper {S : Set O2} (hS : S.Countable) :
    ∃ z : O2, ∀ x∈S,x < z :=
  O2_small_upper ((Cardinal.le_aleph0_iff_set_countable.mpr hS).trans_lt
    (Cardinal.aleph0_lt_aleph.mpr (by simp)))

def failIndex (a : O2→B K) (b : B K) : O2 := by
  classical
  exact if h : ∃ i, ¬ a i≤b then h.choose else Classical.choice inferInstance

lemma failIndex_fail (a : O2→B K) (b : B K) (he : ∃ i, ¬ a i≤b) :
    ¬ a (failIndex a b)≤b := by
  classical
  rw [failIndex,dite_eq_left he]
  exact he.choose_spec

lemma exists_next (a : O2→B K) (i : O1) (p : ∀ j : O1, j < i → O2) :
    ∃ z : O2, ∀ j (hj : j < i),
      p j hj < z ∧ ∀ b∈fn (a (p j hj)), failIndex a b < z := by
  have : Countable {j : O1 // j < i} := O1_initial_countable i
  let S : Set O2 := ⋃ j : {j : O1 // j < i}, insert (p j.1 j.2)
    (failIndex a '' fn (a (p j.1 j.2)))
  have hs : S.Countable := countable_iUnion fun j =>
    ((fn_countable (a (p j.1 j.2))).image _).insert _
  obtain ⟨z,hz⟩ := O2_countable_upper hs
  refine ⟨z,fun j hj => ⟨?_,?_⟩⟩
  · exact hz _ (mem_iUnion.mpr ⟨⟨j,hj⟩,Or.inl rfl⟩)
  · intro b hb
    exact hz _ (mem_iUnion.mpr ⟨⟨j,hj⟩,Or.inr ⟨b,hb,rfl⟩⟩)

def indices (a : O2→B K) : O1→O2 :=
  wellFounded_lt.fix (fun i p => (exists_next a i p).choose)

lemma indices_next (a : O2→B K) (i j : O1) (hj : j < i) :
    indices a j < indices a i ∧
    ∀ b∈fn (a (indices a j)), failIndex a b < indices a i := by
  have he : indices a i=(exists_next a i (fun j _ => indices a j)).choose := by
    unfold indices
    rw [wellFounded_lt.fix_eq]
  rw [he]
  exact (exists_next a i (fun j _ => indices a j)).choose_spec j hj

lemma no_long_chain (a : O2→B K) (ha : StrictMono a) : False := by
  have hsmall : #(range (indices a)) < Cardinal.aleph 2 := by
    apply Cardinal.mk_range_le.trans_lt
    rw [O1_card]
    exact Cardinal.aleph_lt_aleph.mpr (by simp)
  obtain ⟨δ,hδ⟩ := O2_small_upper hsmall
  have hδ' (i : O1) : indices a i < δ := hδ _ (mem_range_self i)
  have hi (i : O1) := fn_interpolates ((ha (hδ' i)).le)
  choose d hd hlow hhigh using hi
  have he (i : O1) : ∃ j, ¬ a j≤d i := by
    obtain ⟨j,hj⟩ := exists_gt δ
    exact ⟨j,fun hle => (ha hj).not_ge (hle.trans (hhigh i))⟩
  have hne {i j : O1} (hij : i < j) : d i≠d j := by
    intro heq
    have hh := (indices_next a j i hij).2 (d i) ((hd i).1)
    have hle : a (failIndex a (d i))≤d i :=
      (ha hh).le.trans (heq.symm ▸ hlow j)
    exact failIndex_fail a (d i) (he i) hle
  let e (i : O1) : fn (a δ) := ⟨d i,(hd i).2⟩
  have hinj : Function.Injective e := by
    intro i j hij
    have hh : d i=d j := congrArg Subtype.val hij
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (hne h hh)
    · exact h
    · exact False.elim (hne h hh.symm)
  have : Countable (fn (a δ)) := (fn_countable _).to_subtype
  have hc : Countable O1 := hinj.countable
  have hb := Cardinal.mk_le_aleph0_iff.mpr hc
  rw [O1_card] at hb
  exact Cardinal.aleph0_lt_aleph_one.not_ge hb

lemma no_embedding : ¬ ∃ e : BoundedLatticeHom (Set O2) (B O2), Function.Injective e := by
  rintro ⟨e,he⟩
  have hm : Monotone e := by
    intro a b hab
    have h := e.map_inf' a b
    rw [inf_eq_left.mpr hab] at h
    exact inf_eq_left.mp h.symm
  have hs : StrictMono (fun i : O2 => (Iio i : Set O2)) := by
    intro i j hij
    refine lt_of_le_of_ne (Iio_subset_Iio hij.le) ?_
    intro heq
    have hi : i∈(Iio j : Set O2) := hij
    change (Iio i : Set O2)=Iio j at heq
    rw [← heq] at hi
    exact (lt_irrefl i) hi
  exact no_long_chain (fun i => e (Iio i)) ((hm.strictMono_of_injective he).comp hs)

/- The actual Boolean quotient. The usual Boolean ideal congruence is
symmetric difference in the ideal. The quotient is represented by the onto
homomorphism into P(O2), and all its operations are the actual induced ones. -/
lemma kernel_proper : (⊤ : B O2)∉kernel O2 := by
  intro htop
  change h O2 ⊤=∅ at htop
  have h : h O2 ⊤=Set.univ := (h O2).map_top'
  rw [h] at htop
  exact Set.univ_nonempty.ne_empty htop

lemma quotient_rel {a b : B K} :
    (a\b)⊔(b\a)∈kernel K ↔ h K a=h K b := by
  change h K ((a\b)⊔(b\a))=∅ ↔ _
  have e1 : h K (a\b)=h K a\h K b := rfl
  have e2 : h K (b\a)=h K b\h K a := rfl
  change h K (a\b) ∪ h K (b\a)=∅ ↔ _
  rw [e1,e2]
  constructor
  · intro hzero
    apply le_antisymm
    · intro x hx
      by_contra hn
      have he : x∈(h K a\h K b)∪(h K b\h K a) := Or.inl ⟨hx,hn⟩
      rw [hzero] at he
      exact he
    · intro x hx
      by_contra hn
      have he : x∈(h K a\h K b)∪(h K b\h K a) := Or.inr ⟨hx,hn⟩
      rw [hzero] at he
      exact he
  · intro he
    rw [he]
    simp

def QuotB (K : Type) := Quotient (Setoid.ker (h K : B K→Set K))
def qEquiv (K : Type) : QuotB K ≃ Set K :=
  Setoid.quotientKerEquivOfSurjective (h K) h_surj

def qmk (a : B K) : QuotB K := Quotient.mk _ a
lemma qmk_eq_iff {a b : B K} : qmk a=qmk b ↔ (a\b)⊔(b\a)∈kernel K := by
  rw [quotient_rel]
  exact ⟨fun hq => Quotient.exact hq,fun hq => Quotient.sound hq⟩
lemma qEquiv_mk (a : B K) : qEquiv K (qmk a)=h K a := rfl

instance : LE (QuotB K) := ⟨fun a b => qEquiv K a≤qEquiv K b⟩
instance : PartialOrder (QuotB K) := PartialOrder.lift _ (qEquiv K).injective
instance : Max (QuotB K) := ⟨fun a b => (qEquiv K).symm (qEquiv K a⊔qEquiv K b)⟩
instance : Min (QuotB K) := ⟨fun a b => (qEquiv K).symm (qEquiv K a⊓qEquiv K b)⟩
instance : Top (QuotB K) := ⟨(qEquiv K).symm ⊤⟩
instance : Bot (QuotB K) := ⟨(qEquiv K).symm ⊥⟩
instance : Compl (QuotB K) := ⟨fun a => (qEquiv K).symm (qEquiv K a)ᶜ⟩
instance : SDiff (QuotB K) := ⟨fun a b => (qEquiv K).symm (qEquiv K a\qEquiv K b)⟩
instance : HImp (QuotB K) := ⟨fun a b => (qEquiv K).symm (qEquiv K a⇨qEquiv K b)⟩

instance : BooleanAlgebra (QuotB K) :=
  Function.Injective.booleanAlgebra (qEquiv K) (qEquiv K).injective .rfl .rfl
    (fun _ _ => Equiv.apply_symm_apply _ _) (fun _ _ => Equiv.apply_symm_apply _ _)
    (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _)
    (fun _ => Equiv.apply_symm_apply _ _) (fun _ _ => Equiv.apply_symm_apply _ _)
    (fun _ _ => Equiv.apply_symm_apply _ _)

@[simp] lemma qEquiv_sup (a b : QuotB K) : qEquiv K (a⊔b)=qEquiv K a⊔qEquiv K b :=
  Equiv.apply_symm_apply _ _
@[simp] lemma qEquiv_inf (a b : QuotB K) : qEquiv K (a⊓b)=qEquiv K a⊓qEquiv K b :=
  Equiv.apply_symm_apply _ _
@[simp] lemma qEquiv_bot : qEquiv K (⊥ : QuotB K)=⊥ := Equiv.apply_symm_apply _ _
@[simp] lemma qEquiv_top : qEquiv K (⊤ : QuotB K)=⊤ := Equiv.apply_symm_apply _ _

def quotientMap (K : Type) : BoundedLatticeHom (B K) (QuotB K) where
  toFun := qmk
  map_sup' a b := by apply (qEquiv K).injective; simp [qEquiv_mk]
  map_inf' a b := by apply (qEquiv K).injective; simp [qEquiv_mk]
  map_bot' := by apply (qEquiv K).injective; simp [qEquiv_mk]
  map_top' := by apply (qEquiv K).injective; simp [qEquiv_mk]

def qInverse (K : Type) : BoundedLatticeHom (Set K) (QuotB K) where
  toFun := (qEquiv K).symm
  map_sup' a b := by apply (qEquiv K).injective; simp
  map_inf' a b := by apply (qEquiv K).injective; simp
  map_bot' := by apply (qEquiv K).injective; simp
  map_top' := by apply (qEquiv K).injective; simp

def BooleanRetract (α β : Type) [BooleanAlgebra α] [BooleanAlgebra β] : Prop :=
  ∃ (e : BoundedLatticeHom α β) (r : BoundedLatticeHom β α),∀ a,r (e a)=a

lemma quotient_not_retract : ¬ BooleanRetract (QuotB O2) (B O2) := by
  rintro ⟨e,r,hr⟩
  have he : Function.Injective e := fun x y h => by
    have h' := congrArg r h
    rwa [hr,hr] at h'
  exact no_embedding ⟨e.comp (qInverse O2),he.comp (qEquiv O2).symm.injective⟩

/-- Avilés–Rossetto Question 4.2: the actual tightly sigma-filtered BA
constructed here has CSP and a proper P-ideal whose genuine quotient is
not even isomorphic to a subalgebra, hence cannot be a Boolean retract. -/
theorem AvilesRossetto_Question_4_2 :
    TightFiltered (whole O2) ∧ CSP (B O2) ∧
    ((⊤ : B O2)∉kernel O2) ∧ PIdeal (kernel O2) ∧
    ¬ BooleanRetract (QuotB O2) (B O2) :=
  ⟨tight_whole _,csp_B _,kernel_proper,kernel_P _,quotient_not_retract⟩

#print axioms interpolate
#print axioms tight_whole
#print axioms kernel_P
#print axioms no_long_chain
#print axioms quotient_rel
#print axioms AvilesRossetto_Question_4_2


end
end TightQuotient
