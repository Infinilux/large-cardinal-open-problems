import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

/-! Kraszewski, JSL 66 (2001), question after Corollary 2.6.
An actual CH counterexample to the cofinality formula for productive
sigma-ideals without the Weak Fubini Property. -/

open Set Order Ordinal Cardinal Topology
open scoped Cardinal
namespace ProductiveIdealCofinality

abbrev O := (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType
abbrev C := ℕ→Bool

local instance : Nonempty O := Cardinal.mk_ne_zero_iff.mp (by
  rw [Cardinal.mk_ord_toType]; exact (Cardinal.aleph_pos _).ne')

lemma O_card : Cardinal.mk O = Cardinal.aleph 1 := Cardinal.mk_ord_toType _

lemma O_cof : Order.cof O = Cardinal.aleph 1 := by
  rw [Ordinal.cof_toType,Cardinal.isRegular_aleph_one.cof_ord]

lemma O_cof_ne : Order.cof O ≠ Cardinal.aleph0 := by
  rw [O_cof]
  exact Cardinal.aleph0_lt_aleph_one.ne'

local instance : IsRegularCardinalOrder O := ⟨by rw [Ordinal.type_toType,O_cof]⟩

local instance : NoMaxOrder O :=
  (noTopOrder_iff_noMaxOrder O).mp (Order.one_lt_cof_iff.mp
    (by rw [O_cof]; exact Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one))

lemma initial_countable (i : O) : Countable {j : O // j < i} := by
  apply Cardinal.mk_le_aleph0_iff.mp
  apply Cardinal.lt_aleph_one_iff.mp
  have hlt := Ordinal.typein_lt_self (o := (Cardinal.aleph 1 : Cardinal.{0}).ord) i
  have hh := (Ordinal.isInitial_ord (Cardinal.aleph 1 : Cardinal.{0})).card_lt_card.mpr hlt
  rw [Cardinal.card_ord,Ordinal.card_typein] at hh
  exact hh

lemma initial_countable_set (i : O) : (Iic i).Countable := by
  have h : (Iio i : Set O).Countable :=
    Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.mk_le_aleph0_iff.mpr (initial_countable i))
  have he : Iic i = Iio i ∪ {i} := by ext x; simp [le_iff_lt_or_eq]
  rw [he]
  exact h.union (countable_singleton _)

lemma countable_bounded {S : Set O} (hS : S.Countable) : BddAbove S := by
  apply BddAbove.of_not_isCofinal
  intro h
  have hh := Order.cof_le h
  rw [O_cof] at hh
  exact Cardinal.aleph0_lt_aleph_one.not_ge (hh.trans (Cardinal.le_aleph0_iff_set_countable.mpr hS))

def NS : Set (Set O) := {S | ¬ IsStationary S}

lemma NS_mono {S T : Set O} (hT : T∈NS) (hST : S⊆T) : S∈NS :=
  fun hs => hT (hs.mono hST)

lemma NS_countable {S : Set O} (hS : S.Countable) : S∈NS := by
  obtain ⟨b,hb⟩ := countable_bounded hS
  apply not_isStationary_iff.mpr
  refine ⟨Ioi b,isClub_Ioi b,disjoint_left.mpr ?_⟩
  exact fun x hx hxb => (not_lt_of_ge (hb hx)) hxb

lemma NS_union {S T : Set O} (hS : S∈NS) (hT : T∈NS) : S∪T∈NS := by
  exact fun h => (isStationary_union_iff O_cof_ne).mp h |>.elim hS hT

lemma NS_iUnion (S : ℕ→Set O) (hS : ∀ n,S n∈NS) : (⋃ n,S n)∈NS := by
  intro h
  obtain ⟨n,hn⟩ := (isStationary_iUnion_iff_of_countable O_cof_ne).mp h
  exact hS n hn

lemma NS_univ_not : (univ : Set O)∉NS := fun h => h IsStationary.univ

lemma club_exists_gt {D : Set O} (hD : IsClub D) (x : O) : ∃ y∈D,x<y := by
  obtain ⟨x',hx'⟩ := exists_gt x
  obtain ⟨y,hy,hxy⟩ := hD.isCofinal x'
  exact ⟨y,hy,hx'.trans_le hxy⟩

def limitPointsIn (D : Set O) : Set O :=
  {x | x∈D ∧ ∀ y<x, ∃ z∈D, y<z ∧ z<x}

lemma limitPointsIn_club {D : Set O} (hD : IsClub D) : IsClub (limitPointsIn D) := by
  constructor
  · intro T hT hTne hdir x hx
    by_cases h : x∈T
    · exact hT h
    · refine ⟨hD.isLUB_mem (fun z hz => (hT hz).1) hTne hx,?_⟩
      intro y hy
      obtain ⟨z,hz,hyz,hzx⟩ := hx.exists_between hy
      exact ⟨z,(hT hz).1,hyz,hzx.lt_of_ne (fun he => h (he ▸ hz))⟩
  · intro a
    classical
    let nxt (x : O) := (club_exists_gt hD x).choose
    have hnxt (x : O) : nxt x∈D ∧ x<nxt x := (club_exists_gt hD x).choose_spec
    let b : ℕ→O := Nat.rec (nxt a) (fun _ x => nxt x)
    have hb (n : ℕ) : b n∈D := by cases n with | zero => exact (hnxt a).1 | succ n => exact (hnxt (b n)).1
    have hbmono : StrictMono b := strictMono_nat_of_lt_succ (fun n => (hnxt (b n)).2)
    obtain ⟨ub,hub⟩ := countable_bounded (countable_range b)
    obtain ⟨x,hx,hxmin⟩ := wellFounded_lt.has_min (upperBounds (range b)) ⟨ub,hub⟩
    have hLUB : IsLUB (range b) x := ⟨hx,fun y hy => le_of_not_gt (hxmin y hy)⟩
    refine ⟨x,⟨hD.isLUB_mem (by rintro _ ⟨n,rfl⟩; exact hb n) (range_nonempty b) hLUB,?_⟩,
      (hnxt a).2.le.trans (hx ⟨0,rfl⟩)⟩
    intro y hy
    obtain ⟨z,⟨n,rfl⟩,hyn,hnx⟩ := hLUB.exists_between hy
    exact ⟨b n,hb n,hyn,(hbmono (Nat.lt_succ_self n)).trans_le (hx ⟨n+1,rfl⟩)⟩

lemma NS_cofinal_subset_of_club {D : Set O} (hD : IsClub D) :
    ∃ S : Set O, S⊆D ∧ S∈NS ∧ IsCofinal S := by
  let S := D\limitPointsIn D
  refine ⟨S,sdiff_subset,not_isStationary_iff.mpr
    ⟨limitPointsIn D,limitPointsIn_club hD,disjoint_left.mpr (fun _ hS hE => hS.2 hE)⟩,?_⟩
  intro a
  obtain ⟨d,hd,had⟩ := club_exists_gt hD a
  obtain ⟨e,he,hemin⟩ := wellFounded_lt.has_min (D∩Ioi d) (by
    obtain ⟨z,hz,hdz⟩ := club_exists_gt hD d
    exact ⟨z,hz,hdz⟩)
  refine ⟨e,⟨he.1,?_⟩,had.le.trans he.2.le⟩
  intro h
  obtain ⟨z,hz,hdz,hze⟩ := h.2 d he.2
  exact hemin z ⟨hz,hdz⟩ hze

lemma NS_no_cofinal_O (f : O→Set O) (hf : ∀ i,f i∈NS) :
    ∃ S∈NS, ∀ i, ¬ S⊆f i := by
  classical
  have h : ∀ i, ∃ D, IsClub D ∧ Disjoint (f i) D := fun i => not_isStationary_iff.mp (hf i)
  choose D hD hdis using h
  let E : Set O := {x | ∀ y<x, x∈D y}
  have hE : IsClub E := IsClub.diag O_cof_ne hD
  obtain ⟨S,hSE,hS,hSco⟩ := NS_cofinal_subset_of_club hE
  refine ⟨S,hS,fun i hsub => ?_⟩
  obtain ⟨j,hij⟩ := exists_gt i
  obtain ⟨x,hx,hjx⟩ := hSco j
  have hxD : x∈D i := hSE hx i (hij.trans_le hjx)
  exact (disjoint_left.mp (hdis i)) (hsub hx) hxD

def proj {I : Type} (e : ℕ↪I) (x : I→Bool) : C := fun n => x (e n)

lemma proj_comp {I : Type} (e : ℕ↪ℕ) (f : ℕ↪I) (x : I→Bool) :
    proj (e.trans f) x = proj e (proj f x) := rfl

lemma proj_surjective {I : Type} (e : ℕ↪I) : Function.Surjective (proj e) := by
  intro y
  refine ⟨Function.extend e y (fun _ => false),?_⟩
  funext n
  exact e.injective.extend_apply y _ n

lemma proj_continuous (e : ℕ↪ℕ) : Continuous (proj e) :=
  continuous_pi (fun n => continuous_apply (e n))

lemma nowhereDense_of_cylinder_escape {A : Set C} (hc : IsClosed A)
    (h : ∀ x : C, ∀ n : ℕ, ∃ y∈PiNat.cylinder x n, y∉A) : IsNowhereDense A := by
  apply hc.isNowhereDense_iff.mpr
  by_contra! hn
  obtain ⟨x,hx⟩ := hn
  obtain ⟨_,⟨z,n,rfl⟩,hxz,hsub⟩ := (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hx isOpen_interior
  obtain ⟨y,hy,hyn⟩ := h z n
  exact hyn (interior_subset (hsub hy))

lemma projection_fiber_nowhereDense (e : ℕ↪ℕ) (y : C) :
    IsNowhereDense ((proj e) ⁻¹' {y}) := by
  apply nowhereDense_of_cylinder_escape (isClosed_singleton.preimage (proj_continuous e))
  intro x m
  obtain ⟨a,⟨n,rfl⟩,hna⟩ := (infinite_range_of_injective e.injective).exists_gt m
  let z := Function.update x (e n) (!y n)
  refine ⟨z,PiNat.mem_cylinder_iff.mpr ?_,?_⟩
  · intro i hi
    exact Function.update_of_ne (by omega : i≠e n) _ _
  · intro he
    have hh := congrFun (show proj e z=y from he) n
    change z (e n)=y n at hh
    have hval : z (e n) = !y n := Function.update_self ..
    rw [hval] at hh
    cases y n <;> simp_all

lemma singleton_nowhereDense (y : C) : IsNowhereDense ({y} : Set C) :=
  projection_fiber_nowhereDense (Function.Embedding.refl ℕ) y

lemma fixed_nowhereDense (e : ℕ↪ℕ) (he : (range e)ᶜ.Infinite) :
    IsNowhereDense {x : C | proj e x=x} := by
  apply nowhereDense_of_cylinder_escape (isClosed_eq (proj_continuous e) continuous_id)
  intro x m
  obtain ⟨n,hn,hnm⟩ := he.exists_gt m
  have hne : n≠e n := fun h => hn ⟨n,h.symm⟩
  let z := Function.update x n (!x (e n))
  refine ⟨z,PiNat.mem_cylinder_iff.mpr ?_,?_⟩
  · intro i hi
    exact Function.update_of_ne (by omega : i≠n) _ _
  · intro hz
    have h := congrFun (show proj e z=z from hz) n
    change z (e n)=z n at h
    have h1 : z (e n) = x (e n) := Function.update_of_ne hne.symm _ _
    have h2 : z n = !x (e n) := Function.update_self ..
    rw [h1,h2] at h
    cases x (e n) <;> simp_all

structure Sparse where
  a : O → C
  inj : Function.Injective a
  distinct_coincidences : ∀ e : ℕ↪ℕ, ∃ ξ : O, ∀ i>ξ, ∀ j, proj e (a i)=a j → i=j
  fiber_tail : ∀ e : ℕ↪ℕ, ∃ ξ : O, ∀ i>ξ, ∀ j>ξ, proj e (a i)=proj e (a j) → i=j
  coinfinite : ∀ e : ℕ↪ℕ, (range e)ᶜ.Infinite → ∃ ξ : O, ∀ i>ξ, proj e (a i)∉range a

/-- At stage i avoid every earlier point, all earlier projection coincidences
and coinfinite projection fixed points. -/
def Safe (enum : O→(ℕ↪ℕ)) (i : O) (prev : ∀ j : O, j < i → C) (x : C) : Prop :=
  (∀ j (hj : j < i), x≠prev j hj) ∧
  (∀ ξ < i, ∀ j (hj : j < i), proj (enum ξ) x≠prev j hj ∧
    x≠proj (enum ξ) (prev j hj) ∧ proj (enum ξ) x≠proj (enum ξ) (prev j hj)) ∧
  (∀ ξ < i, (range (enum ξ))ᶜ.Infinite → proj (enum ξ) x≠x)

lemma exists_safe (enum : O→(ℕ↪ℕ)) (i : O) (prev : ∀ j : O, j < i → C) :
    ∃ x : C, Safe enum i prev x := by
  classical
  let : Countable {j : O // j < i} := initial_countable i
  let T := {j : O // j < i}
  let bad₁ : Set C := ⋃ j : T, {prev j.val j.property}
  let bad₂ : Set C := ⋃ ξ : T, ⋃ j : T,
    ((proj (enum ξ.val))⁻¹' {prev j.val j.property}) ∪
    {proj (enum ξ.val) (prev j.val j.property)} ∪
    ((proj (enum ξ.val))⁻¹' {proj (enum ξ.val) (prev j.val j.property)})
  let bad₃ : Set C := ⋃ ξ : T, if (range (enum ξ.val))ᶜ.Infinite then
      {x : C | proj (enum ξ.val) x=x} else ∅
  have h1 : IsMeagre bad₁ := isMeagre_iUnion fun j => (singleton_nowhereDense _).isMeagre
  have h2 : IsMeagre bad₂ := isMeagre_iUnion fun ξ =>
    isMeagre_iUnion fun j =>
      ((projection_fiber_nowhereDense _ _).isMeagre.union (singleton_nowhereDense _).isMeagre).union
        (projection_fiber_nowhereDense _ _).isMeagre
  have h3 : IsMeagre bad₃ := by
    apply isMeagre_iUnion
    intro ξ
    by_cases h : (range (enum ξ.val))ᶜ.Infinite
    · simp only [h,ite_true]
      exact (fixed_nowhereDense _ h).isMeagre
    · simp only [h,ite_false]
      exact IsMeagre.empty
  have hm : IsMeagre (bad₁∪bad₂∪bad₃) := (h1.union h2).union h3
  obtain ⟨x,hx⟩ := (dense_of_mem_residual hm).nonempty
  refine ⟨x,?_,?_,?_⟩
  · intro j hj he
    apply hx
    exact Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨j,hj⟩,he⟩))
  · intro ξ hξ j hj
    have hbad : x∉((proj (enum ξ))⁻¹' {prev j hj}) ∪
        {proj (enum ξ) (prev j hj)} ∪
        ((proj (enum ξ))⁻¹' {proj (enum ξ) (prev j hj)}) := fun h =>
      hx (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨ξ,hξ⟩,mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩⟩)))
    exact ⟨fun h => hbad (Or.inl (Or.inl h)),fun h => hbad (Or.inl (Or.inr h)),fun h => hbad (Or.inr h)⟩
  · intro ξ hξ hcoin h
    apply hx
    apply Or.inr
    apply mem_iUnion.mpr
    refine ⟨⟨ξ,hξ⟩,?_⟩
    simp only [hcoin,ite_true]
    exact h

noncomputable def sparseSeq (enum : O→(ℕ↪ℕ)) : O→C :=
  wellFounded_lt.fix (fun i prev => (exists_safe enum i prev).choose)

lemma sparseSeq_safe (enum : O→(ℕ↪ℕ)) (i : O) :
    Safe enum i (fun j _ => sparseSeq enum j) (sparseSeq enum i) := by
  have he : sparseSeq enum i = (exists_safe enum i (fun j _ => sparseSeq enum j)).choose :=
    wellFounded_lt.fix_eq _ _
  rw [he]
  exact (exists_safe enum i _).choose_spec

lemma build_sparse (enum : O→(ℕ↪ℕ)) (hsurj : Function.Surjective enum) : Nonempty Sparse := by
  classical
  let a := sparseSeq enum
  have hsafe (i : O) : Safe enum i (fun j _ => a j) (a i) := sparseSeq_safe enum i
  have hinj : Function.Injective a := by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim ((hsafe j).1 i hij h.symm)
    · exact hij
    · exact False.elim ((hsafe i).1 j hij h)
  have hdist (e : ℕ↪ℕ) (ξ : O) (hξ : enum ξ=e) (i : O) (hi : ξ < i)
      (j : O) (h : proj e (a i)=a j) : i=j := by
    rcases lt_trichotomy i j with hij | hij | hij
    · have H := ((hsafe j).2.1 ξ (hi.trans hij) i hij).2.1
      rw [hξ] at H
      exact False.elim (H h.symm)
    · exact hij
    · have H := ((hsafe i).2.1 ξ hi j hij).1
      rw [hξ] at H
      exact False.elim (H h)
  refine ⟨⟨a,hinj,?_,?_,?_⟩⟩
  · intro e
    obtain ⟨ξ,hξ⟩ := hsurj e
    exact ⟨ξ,fun i hi j h => hdist e ξ hξ i hi j h⟩
  · intro e
    obtain ⟨ξ,hξ⟩ := hsurj e
    refine ⟨ξ,fun i hi j hj h => ?_⟩
    rcases lt_trichotomy i j with hij | hij | hij
    · have H := ((hsafe j).2.1 ξ hj i hij).2.2
      rw [hξ] at H
      exact False.elim (H h.symm)
    · exact hij
    · have H := ((hsafe i).2.1 ξ hi j hij).2.2
      rw [hξ] at H
      exact False.elim (H h)
  · intro e he
    obtain ⟨ξ,hξ⟩ := hsurj e
    refine ⟨ξ,fun i hi h => ?_⟩
    obtain ⟨j,hj⟩ := h
    have hji := hdist e ξ hξ i hi j hj.symm
    subst j
    have H := (hsafe i).2.2 ξ hi
    rw [hξ] at H
    exact H he hj.symm

lemma exists_surj_of_card_le {X Y : Type} [Nonempty X]
    (h : Cardinal.mk X≤Cardinal.mk Y) : ∃ f : Y→X, Function.Surjective f := by
  obtain ⟨e⟩ := (Cardinal.le_def X Y).mp h
  exact ⟨Function.invFun e,(Function.leftInverse_invFun e.injective).surjective⟩

lemma sparse_under_CH (hCH : Cardinal.continuum = (Cardinal.aleph 1 : Cardinal.{0})) :
    Nonempty Sparse := by
  have he : Cardinal.mk (ℕ↪ℕ) ≤ Cardinal.mk O := by
    calc
      _ ≤ Cardinal.mk (ℕ→ℕ) := Cardinal.mk_le_of_injective (f := fun e : ℕ↪ℕ => (e:ℕ→ℕ)) DFunLike.coe_injective
      _ = Cardinal.continuum := by rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.mk_nat,Cardinal.aleph0_power_aleph0]
      _ = _ := hCH.trans O_card.symm
  let : Nonempty (ℕ↪ℕ) := ⟨Function.Embedding.refl ℕ⟩
  obtain ⟨enum,h⟩ := exists_surj_of_card_le he
  exact build_sparse enum h

/-- Closure under subsets of countable unions of generators. -/
def Generated {X : Type} (G : Set (Set X)) : Set (Set X) :=
  {A | ∃ g : ℕ→Set X, (∀ n,g n∈G) ∧ A⊆⋃ n,g n}

lemma Generated.generates {X : Type} {G : Set (Set X)} {A : Set X} (hA : A∈G) :
    A∈Generated G := ⟨fun _ => A,fun _ => hA,fun _ hx => mem_iUnion.mpr ⟨0,hx⟩⟩

lemma Generated.mono {X : Type} {G : Set (Set X)} {A B : Set X}
    (hB : B∈Generated G) (hAB : A⊆B) : A∈Generated G := by
  obtain ⟨g,hg,hB⟩ := hB
  exact ⟨g,hg,hAB.trans hB⟩

lemma Generated.iUnion {X : Type} {G : Set (Set X)} (A : ℕ→Set X)
    (hA : ∀ n,A n∈Generated G) : (⋃ n,A n)∈Generated G := by
  classical
  have hh : ∀ n, ∃ g : ℕ→Set X, (∀ k,g k∈G) ∧ A n⊆⋃ k,g k := hA
  choose g hg hsub using hh
  let t : ℕ→Set X := fun n => g (Nat.pairEquiv.symm n).1 (Nat.pairEquiv.symm n).2
  refine ⟨t,fun n => hg _ _,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp (hsub n hn)
  exact mem_iUnion.mpr ⟨Nat.pairEquiv (n,k),by dsimp [t]; rw [Equiv.symm_apply_apply]; exact hk⟩

def ProperSigmaIdeal {X : Type} (I : Set (Set X)) : Prop :=
  ∅∈I ∧ (∀ ⦃A B⦄, B∈I → A⊆B → A∈I) ∧
    (∀ (A : ℕ→Set X), (∀ n,A n∈I) → (⋃ n,A n)∈I) ∧
    (∀ x : X, {x}∈I) ∧ Set.univ∉I

def Productive (I : Set (Set C)) : Prop :=
  ∀ A∈I, ∀ e : ℕ↪ℕ, (proj e)⁻¹' A∈I

def BaseGen (s : Sparse) : Set (Set C) :=
  {D | ∃ e : ℕ↪ℕ, ∃ B : Set C, D=(proj e)⁻¹' B ∧
    ((B⊆range s.a ∧ s.a⁻¹' B∈NS) ∨ (∃ y : C,B={y}) ∨ (B=range s.a ∧ (range e)ᶜ.Infinite))}

def J (s : Sparse) : Set (Set C) := Generated (BaseGen s)

lemma sparse_trace_first (s : Sparse) (e : ℕ↪ℕ) {B : Set C}
    (hB : B⊆range s.a) (hNS : s.a⁻¹' B∈NS) :
    s.a⁻¹' ((proj e)⁻¹' B)∈NS := by
  obtain ⟨ξ,hξ⟩ := s.distinct_coincidences e
  apply NS_mono (NS_union hNS (NS_countable (initial_countable_set ξ)))
  intro i hi
  by_cases h : i≤ξ
  · exact Or.inr h
  · obtain ⟨j,hj⟩ := hB hi
    have hij := hξ i (lt_of_not_ge h) j hj.symm
    subst j
    exact Or.inl (show s.a i∈B from hj ▸ hi)

lemma sparse_trace_singleton (s : Sparse) (e : ℕ↪ℕ) (y : C) :
    s.a⁻¹' ((proj e)⁻¹' {y})∈NS := by
  classical
  obtain ⟨ξ,hξ⟩ := s.fiber_tail e
  by_cases H : ∃ j>ξ, proj e (s.a j)=y
  · obtain ⟨j,hj,hy⟩ := H
    apply NS_mono (NS_countable ((initial_countable_set ξ).union (countable_singleton j)))
    intro i hi
    by_cases h : i≤ξ
    · exact Or.inl h
    · exact Or.inr (hξ i (lt_of_not_ge h) j hj ((show proj e (s.a i)=y from hi).trans hy.symm))
  · apply NS_mono (NS_countable (initial_countable_set ξ))
    intro i hi
    by_contra h
    exact H ⟨i,lt_of_not_ge h,hi⟩

lemma sparse_trace_coinfinite (s : Sparse) (e : ℕ↪ℕ) (he : (range e)ᶜ.Infinite) :
    s.a⁻¹' ((proj e)⁻¹' range s.a)∈NS := by
  obtain ⟨ξ,hξ⟩ := s.coinfinite e he
  apply NS_mono (NS_countable (initial_countable_set ξ))
  intro i hi
  by_contra h
  exact hξ i (lt_of_not_ge h) hi

lemma BaseGen_trace (s : Sparse) {A : Set C} (hA : A∈BaseGen s) : s.a⁻¹' A∈NS := by
  obtain ⟨e,B,rfl,⟨hs,hns⟩ | ⟨y,rfl⟩ | ⟨rfl,hcoin⟩⟩ := hA
  · exact sparse_trace_first s e hs hns
  · exact sparse_trace_singleton s e y
  · exact sparse_trace_coinfinite s e hcoin

lemma J_trace (s : Sparse) {A : Set C} (hA : A∈J s) : s.a⁻¹' A∈NS := by
  obtain ⟨g,hg,hA⟩ := hA
  apply NS_mono (NS_iUnion (fun n => s.a⁻¹' g n) (fun n => BaseGen_trace s (hg n)))
  intro i hi
  exact mem_iUnion.mp (hA hi) |> fun ⟨n,hn⟩ => mem_iUnion.mpr ⟨n,hn⟩

lemma J_contains_NS_image (s : Sparse) {A : Set O} (hA : A∈NS) : s.a '' A∈J s := by
  apply Generated.generates
  refine ⟨Function.Embedding.refl ℕ,s.a '' A,rfl,Or.inl ⟨image_subset_range _ _,?_⟩⟩
  rwa [preimage_image_eq _ s.inj]

lemma J_singleton (s : Sparse) (x : C) : {x}∈J s :=
  Generated.generates ⟨Function.Embedding.refl ℕ,{x},rfl,Or.inr (Or.inl ⟨x,rfl⟩)⟩

lemma J_proper (s : Sparse) : (Set.univ : Set C)∉J s := by
  intro h
  have hh := J_trace s h
  rw [preimage_univ] at hh
  exact NS_univ_not hh

lemma J_sigma (s : Sparse) : ProperSigmaIdeal (J s) :=
  ⟨Generated.mono (J_singleton s (fun _ => false)) (empty_subset _),
    fun _ _ => Generated.mono,Generated.iUnion,J_singleton s,J_proper s⟩

lemma coinfinite_comp {e f : ℕ↪ℕ} (he : (range e)ᶜ.Infinite) :
    (range (e.trans f))ᶜ.Infinite := by
  apply (he.image f.injective.injOn).mono
  rintro _ ⟨x,hx,rfl⟩ ⟨n,hn⟩
  exact hx ⟨n,f.injective hn⟩

lemma BaseGen_preimage (s : Sparse) {A : Set C} (hA : A∈BaseGen s) (f : ℕ↪ℕ) :
    (proj f)⁻¹' A∈BaseGen s := by
  obtain ⟨e,B,rfl,hB⟩ := hA
  refine ⟨e.trans f,B,rfl,?_⟩
  rcases hB with h | h | ⟨rfl,h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨rfl,coinfinite_comp h⟩)

lemma J_productive (s : Sparse) : Productive (J s) := by
  intro A hA f
  obtain ⟨g,hg,hsub⟩ := hA
  refine ⟨fun n => (proj f)⁻¹' g n,fun n => BaseGen_preimage s (hg n) f,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp (hsub hx)
  exact mem_iUnion.mpr ⟨n,hn⟩

def CofinalFamily {X : Type} (I F : Set (Set X)) : Prop :=
  F⊆I ∧ ∀ A∈I, ∃ B∈F, A⊆B

def CofSizes {X : Type} (I : Set (Set X)) : Set Cardinal :=
  {κ | ∃ F : Set (Set X), CofinalFamily I F ∧ Cardinal.mk F=κ}

noncomputable def idealCof {X : Type} (I : Set (Set X)) : Cardinal := sInf (CofSizes I)

lemma cofinal_size_nonempty {X : Type} (I : Set (Set X)) : (CofSizes I).Nonempty :=
  ⟨Cardinal.mk I,I,⟨Subset.rfl,fun A hA => ⟨A,hA,Subset.rfl⟩⟩,rfl⟩

lemma J_cof_large (s : Sparse) : Cardinal.aleph 1 < idealCof (J s) := by
  by_contra! h
  have hm : idealCof (J s)∈CofSizes (J s) := csInf_mem (cofinal_size_nonempty _)
  obtain ⟨F,hF,hcard⟩ := hm
  have hfne : Nonempty F := by
    obtain ⟨B,hB,_⟩ := hF.2 {fun _ => false} (J_singleton s _)
    exact ⟨⟨B,hB⟩⟩
  let : Nonempty F := hfne
  have hle : Cardinal.mk F≤Cardinal.mk O := hcard.trans_le (h.trans O_card.symm.le)
  obtain ⟨f,hf⟩ := exists_surj_of_card_le hle
  obtain ⟨A,hA,hnsub⟩ := NS_no_cofinal_O (fun i => s.a⁻¹' (f i).val)
    (fun i => J_trace s (hF.1 (f i).property))
  obtain ⟨B,hB,hAB⟩ := hF.2 _ (J_contains_NS_image s hA)
  obtain ⟨i,hi⟩ := hf ⟨B,hB⟩
  apply hnsub i
  intro x hx
  exact hi.symm ▸ hAB (mem_image_of_mem _ hx)

abbrev Cube := O→Bool

/-- Kraszewski's lifted ideal, defined directly by projection images. -/
def Lift (I : Set (Set C)) : Set (Set Cube) :=
  {D | ∃ e : ℕ↪O, proj e '' D∈I}

def LargeGen (s : Sparse) : Set (Set Cube) :=
  {D | ∃ e : ℕ↪O, ∃ B : Set C, D=(proj e)⁻¹' B ∧
    (B=range s.a ∨ ∃ y : C,B={y})}

lemma BaseGen_enlarge (s : Sparse) (e : ℕ↪O) {A : Set C} (hA : A∈BaseGen s) :
    ∃ B∈LargeGen s, (proj e)⁻¹' A⊆B := by
  obtain ⟨f,T,rfl,hT⟩ := hA
  rcases hT with ⟨hsub,_⟩ | ⟨y,rfl⟩ | ⟨rfl,_⟩
  · exact ⟨(proj (f.trans e))⁻¹' range s.a,⟨f.trans e,range s.a,rfl,Or.inl rfl⟩,
      fun _ hx => hsub hx⟩
  · exact ⟨(proj (f.trans e))⁻¹' {y},⟨f.trans e,{y},rfl,Or.inr ⟨y,rfl⟩⟩,Subset.rfl⟩
  · exact ⟨(proj (f.trans e))⁻¹' range s.a,⟨f.trans e,range s.a,rfl,Or.inl rfl⟩,Subset.rfl⟩

lemma Lift_to_generated (s : Sparse) {D : Set Cube} (hD : D∈Lift (J s)) :
    D∈Generated (LargeGen s) := by
  classical
  obtain ⟨e,g,hg,hsub⟩ := hD
  have h : ∀ n, ∃ B∈LargeGen s, (proj e)⁻¹' (g n)⊆B := fun n => BaseGen_enlarge s e (hg n)
  choose B hB hcover using h
  refine ⟨B,hB,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp (hsub (mem_image_of_mem (proj e) hx))
  exact mem_iUnion.mpr ⟨n,hcover n hn⟩

lemma embedding_with_range {X : Type} {S : Set X} (hc : S.Countable) (hi : S.Infinite) :
    ∃ e : ℕ↪X, range e=S := by
  classical
  have heq : Cardinal.mk ℕ = Cardinal.mk S := by
    rw [Cardinal.mk_nat]
    exact le_antisymm (Cardinal.aleph0_le_mk_set.mpr hi) (Cardinal.le_aleph0_iff_set_countable.mpr hc)
  obtain ⟨q⟩ := Cardinal.eq.mp heq
  let e : ℕ↪X := ⟨fun n => (q n).val,Subtype.val_injective.comp q.injective⟩
  refine ⟨e,?_⟩
  ext x
  constructor
  · rintro ⟨n,rfl⟩
    exact (q n).property
  · intro hx
    obtain ⟨n,hn⟩ := q.surjective ⟨x,hx⟩
    exact ⟨n,congrArg Subtype.val hn⟩

lemma factor_embedding {X : Type} (e χ : ℕ↪X) (h : range e⊆range χ) :
    ∃ f : ℕ↪ℕ, ∀ n, χ (f n)=e n := by
  classical
  have H : ∀ n, ∃ m,χ m=e n := fun n => h ⟨n,rfl⟩
  choose f hf using H
  exact ⟨⟨f,fun n m hnm => e.injective ((hf n).symm.trans ((congrArg χ hnm).trans (hf m)))⟩,hf⟩

/-- A countable family of coordinate sets can be put into one countable set
with infinite spare coordinates. Every factor map then has coinfinite range. -/
lemma common_coinfinite_projection (e : ℕ→(ℕ↪O)) :
    ∃ χ : ℕ↪O, ∀ n, ∃ f : ℕ↪ℕ, (∀ j,χ (f j)=e n j) ∧ (range f)ᶜ.Infinite := by
  classical
  let K := ⋃ n,range (e n)
  have hK : K.Countable := Set.countable_iUnion (fun n => countable_range (e n))
  have hKi : K.Infinite := (infinite_range_of_injective (e 0).injective).mono (subset_iUnion (fun n => range (e n)) 0)
  have hcomp : Kᶜ.Infinite := by
    by_contra! h
    have hu : (Set.univ : Set O).Countable := by
      rw [← union_compl_self K]
      exact hK.union h.countable
    have hc := Cardinal.le_aleph0_iff_set_countable.mpr hu
    rw [Cardinal.mk_univ,O_card] at hc
    exact Cardinal.aleph0_lt_aleph_one.not_ge hc
  let d0 := Set.Infinite.natEmbedding Kᶜ hcomp
  let d : ℕ↪O := ⟨fun n => (d0 n).val,Subtype.val_injective.comp d0.injective⟩
  obtain ⟨χ,hχ⟩ := embedding_with_range (hK.union (countable_range d)) (hKi.mono (subset_union_left))
  obtain ⟨g,hg⟩ := factor_embedding d χ (by rw [hχ]; exact subset_union_right)
  refine ⟨χ,fun n => ?_⟩
  obtain ⟨f,hf⟩ := factor_embedding (e n) χ (by rw [hχ]; exact (subset_iUnion (fun n => range (e n)) n).trans subset_union_left)
  refine ⟨f,hf,(infinite_range_of_injective g.injective).mono ?_⟩
  rintro _ ⟨k,rfl⟩ ⟨j,hj⟩
  have heq : e n j = d k := (hf j).symm.trans ((congrArg χ hj).trans (hg k))
  exact (d0 k).property (mem_iUnion.mpr ⟨n,j,heq⟩)

lemma generated_to_Lift (s : Sparse) {D : Set Cube} (hD : D∈Generated (LargeGen s)) :
    D∈Lift (J s) := by
  classical
  obtain ⟨g,hg,hsub⟩ := hD
  have hh : ∀ n, ∃ e : ℕ↪O, ∃ B : Set C, g n=(proj e)⁻¹' B ∧
      (B=range s.a ∨ ∃ y : C,B={y}) := hg
  choose e B heB hB using hh
  obtain ⟨χ,hχ⟩ := common_coinfinite_projection e
  choose f hf hcoin using hχ
  refine ⟨χ,?_⟩
  refine ⟨fun n => (proj (f n))⁻¹' B n,fun n => ?_,?_⟩
  · refine ⟨f n,B n,rfl,?_⟩
    rcases hB n with h | ⟨y,h⟩
    · exact Or.inr (Or.inr ⟨h,hcoin n⟩)
    · exact Or.inr (Or.inl ⟨y,h⟩)
  · rintro z ⟨x,hx,rfl⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hsub hx)
    rw [heB n] at hn
    apply mem_iUnion.mpr
    refine ⟨n,?_⟩
    have heq : proj (f n) (proj χ x) = proj (e n) x := by
      funext j
      exact congrArg x (hf n j)
    change proj (f n) (proj χ x)∈B n
    rw [heq]
    exact hn

lemma Lift_eq_generated (s : Sparse) : Lift (J s)=Generated (LargeGen s) :=
  Set.Subset.antisymm (fun _ h => Lift_to_generated s h) (fun _ h => generated_to_Lift s h)

lemma Lift_sigma (s : Sparse) : ProperSigmaIdeal (Lift (J s)) := by
  have hi : Infinite O := Cardinal.aleph0_le_mk_iff.mp (by rw [O_card]; exact Cardinal.aleph0_lt_aleph_one.le)
  let : Infinite O := hi
  let e : ℕ↪O := Infinite.natEmbedding O
  have hs (x : Cube) : {x}∈Lift (J s) := by
    refine ⟨e,?_⟩
    rw [image_singleton]
    exact J_singleton s _
  refine ⟨?_,?_,?_,hs,?_⟩
  · rw [Lift_eq_generated]
    exact Generated.mono (by rw [← Lift_eq_generated]; exact hs (fun _ => false)) (empty_subset _)
  · rw [Lift_eq_generated]
    exact fun _ _ => Generated.mono
  · rw [Lift_eq_generated]
    exact Generated.iUnion
  · rintro ⟨χ,hχ⟩
    rw [image_univ_of_surjective (proj_surjective χ)] at hχ
    exact J_proper s hχ

abbrev GenCode := (ℕ↪O) × Option C

def codeGen (s : Sparse) (c : GenCode) : Set Cube :=
  (proj c.1)⁻¹' (match c.2 with | none => range s.a | some y => {y})

lemma codeGen_range (s : Sparse) : range (codeGen s)=LargeGen s := by
  ext D
  constructor
  · rintro ⟨⟨e,opt⟩,rfl⟩
    cases opt with
    | none => exact ⟨e,range s.a,rfl,Or.inl rfl⟩
    | some y => exact ⟨e,{y},rfl,Or.inr ⟨y,rfl⟩⟩
  · rintro ⟨e,B,rfl,rfl | ⟨y,rfl⟩⟩
    · exact ⟨(e,none),rfl⟩
    · exact ⟨(e,some y),rfl⟩

def seqGen (s : Sparse) (c : ℕ→GenCode) : Set Cube := ⋃ n,codeGen s (c n)

lemma seqGen_cofinal (s : Sparse) : CofinalFamily (Lift (J s)) (range (seqGen s)) := by
  classical
  rw [Lift_eq_generated]
  constructor
  · rintro _ ⟨c,rfl⟩
    exact ⟨fun n => codeGen s (c n),fun n => by rw [← codeGen_range]; exact ⟨_,rfl⟩,Subset.rfl⟩
  · rintro A ⟨g,hg,hsub⟩
    have hh : ∀ n, ∃ c,codeGen s c=g n := fun n => by
      have h := hg n
      rwa [← codeGen_range] at h
    choose c hc using hh
    refine ⟨seqGen s c,⟨c,rfl⟩,?_⟩
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hsub hx)
    exact mem_iUnion.mpr ⟨n,by rwa [hc n]⟩

lemma genCode_card (hCH : Cardinal.continuum = (Cardinal.aleph 1 : Cardinal.{0})) :
    Cardinal.mk GenCode≤Cardinal.continuum := by
  have he : Cardinal.mk (ℕ↪O)≤Cardinal.continuum := by
    calc
      _ ≤ Cardinal.mk (ℕ→O) := Cardinal.mk_le_of_injective (f := fun e : ℕ↪O => (e:ℕ→O)) DFunLike.coe_injective
      _ = Cardinal.continuum := by rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_nat,O_card,← hCH,Cardinal.continuum_power_aleph0]
  have hC : Cardinal.mk C=Cardinal.continuum := by rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_nat,Cardinal.mk_bool,Cardinal.two_power_aleph0]
  have ho : Cardinal.mk (Option C)=Cardinal.continuum := by
    rw [Cardinal.mk_option,hC,Cardinal.add_eq_left Cardinal.aleph0_le_continuum (Cardinal.one_le_aleph0.trans Cardinal.aleph0_le_continuum)]
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,ho]
  exact (mul_le_mul' he le_rfl).trans_eq Cardinal.continuum_mul_self

lemma Lift_cof_small (s : Sparse) (hCH : Cardinal.continuum = (Cardinal.aleph 1 : Cardinal.{0})) :
    idealCof (Lift (J s))≤Cardinal.aleph 1 := by
  have hsize : Cardinal.mk (range (seqGen s))∈CofSizes (Lift (J s)) :=
    ⟨_,seqGen_cofinal s,rfl⟩
  calc
    _ ≤ Cardinal.mk (range (seqGen s)) := csInf_le (OrderBot.bddBelow _) hsize
    _ ≤ Cardinal.mk (ℕ→GenCode) := Cardinal.mk_range_le
    _ ≤ Cardinal.continuum := by
      rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_nat,← Cardinal.continuum_power_aleph0]
      exact Cardinal.power_le_power_right (genCode_card hCH)
    _ = _ := hCH

/-- The CH counterexample itself; all ideals and lifts are genuine sets in the
standard Cantor cubes. CH is the only extra hypothesis. -/
theorem problem_counterexample_CH (hCH : Cardinal.continuum = (Cardinal.aleph 1 : Cardinal.{0})) :
    ∃ I : Set (Set C), ProperSigmaIdeal I ∧ Productive I ∧
      ProperSigmaIdeal (Lift I) ∧ idealCof (Lift I)≤Cardinal.aleph 1 ∧
      Cardinal.aleph 1 < idealCof I := by
  obtain ⟨s⟩ := sparse_under_CH hCH
  exact ⟨J s,J_sigma s,J_productive s,Lift_sigma s,Lift_cof_small s hCH,J_cof_large s⟩

/-- In the source c_κ is the cofinality of the countable subsets of κ. -/
noncomputable def cOmegaOne : Cardinal := idealCof {A : Set O | A.Countable}

theorem Kraszewski_counterexample_CH (hCH : Cardinal.continuum = (Cardinal.aleph 1 : Cardinal.{0})) :
    ∃ I : Set (Set C), ProperSigmaIdeal I ∧ Productive I ∧
      ProperSigmaIdeal (Lift I) ∧ idealCof (Lift I)≠max (idealCof I) cOmegaOne := by
  obtain ⟨I,hI,hP,hL,hsmall,hlarge⟩ := problem_counterexample_CH hCH
  exact ⟨I,hI,hP,hL,(lt_of_le_of_lt hsmall (hlarge.trans_le (le_max_left _ _))).ne⟩

#print axioms problem_counterexample_CH
#print axioms Kraszewski_counterexample_CH

end ProductiveIdealCofinality
