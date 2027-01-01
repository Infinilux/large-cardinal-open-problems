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
import Mathlib.Logic.Equiv.Fintype

/-! 整题覆盖：Kraszewski, JSL 66 (2001) Corollary 2.6 后问题。
§§3–5：CH 下生产性 σ-理想无 WFP 时 cof 公式失效的反例（CH 为假设）。
§2：Ĵ 的最小性、J_κ=Ĵ_κ、式 (6) 及其推论完整证明。
cof 公式 (5) 所引 Kraszewski Corollary 2.6 已证上界
`cof(J_κ)≤max(cof J,c_κ)`、`cof J≤cof(J_κ)` 与
`hitK κ≤cof(J_κ)`（hitK 为 hitting 族最小大小，见证范围论证）；
剩下缺口恰是 `c_κ≤hitK κ`，未证，仍以明确标注的假设
`KraszewskiCor26` 形式保留，公式 (5) 由它推出。 -/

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

/-! ## §2 精确替代公式（ZFC 部分）

`hatJ I` 是原文 (4) 的 Ĵ；`LiftK K I` 是原文 (3) 对任意不可数坐标集 K 的提升。
定理 1 的 (1)(2) 与式 (6) 在此完整证明。定理 1 的 (3) cof 公式在原文中是
引用 Kraszewski Corollary 2.6（WFP 理想的公式）得到的；该推论的上界、
`cof J` 下界与 hitting 下界在此证明（`liftK_cof_bounds`），
`c_κ` 下界只差 `c_κ≤hitK κ` 一步，未证，仍写成明确标注的假设
`KraszewskiCor26`，公式本身由此推出，不冒充已证。 -/

/-- 弱 Fubini 性质：柱体在理想中则底集在理想中。 -/
def WFP (I : Set (Set C)) : Prop :=
  ∀ (B : Set C) (e : ℕ↪ℕ), (proj e)⁻¹' B∈I → B∈I

/-- 原文的 e(n)=2n。 -/
def eEven : ℕ↪ℕ := ⟨fun n => 2*n, by intro a b h; dsimp only at h; omega⟩

lemma eEven_apply (n : ℕ) : eEven n = 2*n := rfl

lemma range_eEven_compl_infinite : (range eEven)ᶜ.Infinite := by
  apply (infinite_range_of_injective (f := fun n : ℕ => 2*n+1)
    (by intro a b h; dsimp only at h; omega)).mono
  rintro _ ⟨n,rfl⟩ ⟨m,hm⟩
  simp only [eEven_apply] at hm
  omega

/-- 部分单射扩张：把 a 的像上的指定值 b 扩张为整个 ℕ 上的嵌入，
前提是 b 的像的补集无限（原文 §2 反复用的扩张论证）。 -/
lemma extend_embedding {K : Type} (a : ℕ↪ℕ) (b : ℕ↪K)
    (hb : (range b)ᶜ.Infinite) : ∃ ψ : ℕ↪K, ∀ n, ψ (a n) = b n := by
  classical
  let g : ℕ→K := fun n => ((Set.Infinite.natEmbedding (range b)ᶜ hb) n).val
  have hg_inj : Function.Injective g :=
    Subtype.val_injective.comp (Set.Infinite.natEmbedding (range b)ᶜ hb).injective
  have hg_range : ∀ n, g n∉range b := fun n =>
    ((Set.Infinite.natEmbedding (range b)ᶜ hb) n).property
  refine ⟨⟨Function.extend a b g,?_⟩,fun n => a.injective.extend_apply b g n⟩
  intro x y hxy
  by_cases hx : ∃ n, a n = x
  · obtain ⟨n,rfl⟩ := hx
    by_cases hy : ∃ m, a m = y
    · obtain ⟨m,rfl⟩ := hy
      rw [a.injective.extend_apply b g n,a.injective.extend_apply b g m] at hxy
      exact congrArg a (b.injective hxy)
    · rw [a.injective.extend_apply b g n,Function.extend_apply' b g y hy] at hxy
      exact absurd ⟨n,hxy⟩ (hg_range y)
  · by_cases hy : ∃ m, a m = y
    · obtain ⟨m,rfl⟩ := hy
      rw [Function.extend_apply' b g x hx,a.injective.extend_apply b g m] at hxy
      exact absurd ⟨m,hxy.symm⟩ (hg_range x)
    · rw [Function.extend_apply' b g x hx,Function.extend_apply' b g y hy] at hxy
      exact hg_inj hxy

lemma proj_preimage_comp (e f : ℕ↪ℕ) (B : Set C) :
    (proj f)⁻¹' ((proj e)⁻¹' B) = (proj (e.trans f))⁻¹' B := rfl

/-- 原文 (4)：Ĵ = {B : B_e ∈ J}。 -/
def hatJ (I : Set (Set C)) : Set (Set C) := {B | (proj eEven)⁻¹' B∈I}

/-- Ĵ 的存在性刻画：某个柱体在 J 中即可。 -/
lemma mem_hatJ_iff {I : Set (Set C)} (hprod : Productive I) {B : Set C} :
    B∈hatJ I ↔ ∃ φ : ℕ↪ℕ, (proj φ)⁻¹' B∈I := by
  constructor
  · intro h
    exact ⟨eEven,h⟩
  · rintro ⟨φ,hφ⟩
    obtain ⟨ψ,hψ⟩ := extend_embedding φ eEven range_eEven_compl_infinite
    have heq : (proj eEven)⁻¹' B = (proj ψ)⁻¹' ((proj φ)⁻¹' B) := by
      ext x
      show proj eEven x∈B ↔ proj φ (proj ψ x)∈B
      rw [show proj eEven x = proj φ (proj ψ x) from
        funext fun n => congrArg x (hψ n).symm]
    show (proj eEven)⁻¹' B∈I
    rw [heq]
    exact hprod _ hφ ψ

lemma subset_hatJ {I : Set (Set C)} (hprod : Productive I) : I⊆hatJ I :=
  fun _ hB => hprod _ hB eEven

lemma hatJ_sigma {I : Set (Set C)} (hI : ProperSigmaIdeal I)
    (hprod : Productive I) : ProperSigmaIdeal (hatJ I) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · show (proj eEven)⁻¹' (∅ : Set C)∈I
    rw [preimage_empty]
    exact hI.1
  · intro A B hB hAB
    exact hI.2.1 hB (preimage_mono hAB)
  · intro A hA
    show (proj eEven)⁻¹' (⋃ n,A n)∈I
    rw [preimage_iUnion]
    exact hI.2.2.1 _ hA
  · intro x
    exact hprod _ (hI.2.2.2.1 x) eEven
  · show (proj eEven)⁻¹' (univ : Set C)∉I
    rw [preimage_univ]
    exact hI.2.2.2.2

lemma hatJ_productive {I : Set (Set C)} (hprod : Productive I) :
    Productive (hatJ I) := by
  intro B hB η
  show (proj eEven)⁻¹' ((proj η)⁻¹' B)∈I
  rw [proj_preimage_comp]
  have hcompl : (range (η.trans eEven))ᶜ.Infinite :=
    range_eEven_compl_infinite.mono (compl_subset_compl.mpr
      (fun _ h => by obtain ⟨n,hn⟩ := h; rw [← hn]; exact ⟨η n,rfl⟩))
  obtain ⟨ψ,hψ⟩ := extend_embedding eEven (η.trans eEven) hcompl
  have heq : (proj (η.trans eEven))⁻¹' B = (proj ψ)⁻¹' ((proj eEven)⁻¹' B) := by
    ext x
    show proj (η.trans eEven) x∈B ↔ proj eEven (proj ψ x)∈B
    rw [show proj (η.trans eEven) x = proj eEven (proj ψ x) from
      funext fun n => congrArg x (hψ n).symm]
  rw [heq]
  exact hprod _ hB ψ

lemma hatJ_WFP {I : Set (Set C)} (hprod : Productive I) : WFP (hatJ I) := by
  intro B η hB
  rw [mem_hatJ_iff hprod] at hB ⊢
  obtain ⟨φ,hφ⟩ := hB
  exact ⟨η.trans φ,by rwa [← proj_preimage_comp]⟩

/-- 定理 1(1)：Ĵ 是包含 J 的最小的、具 WFP 的真生产性 σ-理想。 -/
theorem hatJ_least {I : Set (Set C)} (hI : ProperSigmaIdeal I)
    (hprod : Productive I) :
    ProperSigmaIdeal (hatJ I) ∧ Productive (hatJ I) ∧ WFP (hatJ I) ∧
    I⊆hatJ I ∧ ∀ K : Set (Set C), Productive K → WFP K → I⊆K → hatJ I⊆K := by
  refine ⟨hatJ_sigma hI hprod,hatJ_productive hprod,hatJ_WFP hprod,
    subset_hatJ hprod,?_⟩
  intro K _ hK_WFP hIK B hB
  exact hK_WFP B eEven (hIK hB)

/-- 原文 (3)：提升到坐标集 K 的理想。 -/
def LiftK (K : Type) (I : Set (Set C)) : Set (Set (K→Bool)) :=
  {D | ∃ e : ℕ↪K, proj e '' D∈I}

lemma range_compl_infinite_of_uncountable {K : Type} [Uncountable K]
    (χ : ℕ↪K) : (range χ)ᶜ.Infinite := by
  by_contra h
  rw [Set.not_infinite] at h
  apply not_countable_univ (α := K)
  rw [← union_compl_self (range χ)]
  exact (countable_range χ).union h.countable

/-- 定理 1(2)：不可数坐标下 J_κ = Ĵ_κ。 -/
theorem liftK_hatJ_eq {K : Type} [Uncountable K] {I : Set (Set C)}
    (hI : ProperSigmaIdeal I) (hprod : Productive I) :
    LiftK K I = LiftK K (hatJ I) := by
  apply Subset.antisymm
  · rintro D ⟨e,he⟩
    exact ⟨e,subset_hatJ hprod he⟩
  · rintro D ⟨χ,hχ⟩
    obtain ⟨ψ,hψ⟩ := extend_embedding eEven χ
      (range_compl_infinite_of_uncountable χ)
    refine ⟨ψ,hI.2.1 hχ ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    show proj eEven (proj ψ x)∈proj χ '' D
    exact ⟨x,hx,funext fun n => congrArg x (hψ n).symm⟩

/-- 见证坐标集可扩大：像的范围变大仍是见证（原文 §1 的注记）。 -/
lemma liftK_witness_enlarge {K : Type} {I : Set (Set C)}
    (hI : ProperSigmaIdeal I) (hprod : Productive I)
    {D : Set (K→Bool)} {ψ ψ' : ℕ↪K} (h : range ψ⊆range ψ')
    (hD : proj ψ '' D∈I) : proj ψ' '' D∈I := by
  obtain ⟨η,hη⟩ := factor_embedding ψ ψ' h
  refine hI.2.1 (hprod _ hD η) ?_
  rintro _ ⟨x,hx,rfl⟩
  show proj η (proj ψ' x)∈proj ψ '' D
  exact ⟨x,hx,funext fun n => congrArg x (hη n).symm⟩

/-- 式 (6)：固定 χ 时 B∈Ĵ ↔ B_χ∈J_κ。 -/
theorem mem_hatJ_iff_cylinder_mem_liftK {K : Type} [Uncountable K]
    {I : Set (Set C)} (hI : ProperSigmaIdeal I) (hprod : Productive I)
    (χ : ℕ↪K) {B : Set C} :
    B∈hatJ I ↔ (proj χ)⁻¹' B∈LiftK K I := by
  constructor
  · intro hB
    rw [liftK_hatJ_eq hI hprod]
    exact ⟨χ,(hatJ_sigma hI hprod).2.1 hB (image_preimage_subset _ _)⟩
  · intro hD
    rw [liftK_hatJ_eq hI hprod] at hD
    obtain ⟨ψ,hψ⟩ := hD
    obtain ⟨ψ',hψ'⟩ := embedding_with_range
      ((countable_range χ).union (countable_range ψ))
      ((infinite_range_of_injective χ.injective).mono subset_union_left)
    have hD' : proj ψ' '' ((proj χ)⁻¹' B)∈hatJ I :=
      liftK_witness_enlarge (hatJ_sigma hI hprod) (hatJ_productive hprod)
        (by rw [hψ']; exact subset_union_right) hψ
    obtain ⟨η,hη⟩ := factor_embedding χ ψ' (by rw [hψ']; exact subset_union_left)
    have heq : proj ψ' '' ((proj χ)⁻¹' B) = (proj η)⁻¹' B := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        show proj η (proj ψ' x)∈B
        rwa [show proj η (proj ψ' x) = proj χ x from
          funext fun n => congrArg x (hη n)]
      · intro hy
        classical
        let x : K→Bool := Function.extend ψ' y (fun _ => false)
        have hxψ : proj ψ' x = y := by
          funext n
          show x (ψ' n) = y n
          exact ψ'.injective.extend_apply y _ n
        have hxχ : proj χ x = proj η y := by
          funext n
          show x (χ n) = y (η n)
          rw [← hη n]
          exact ψ'.injective.extend_apply y _ (η n)
        exact ⟨x,by show proj χ x∈B; rw [hxχ]; exact hy,hxψ⟩
    rw [heq] at hD'
    exact hatJ_WFP hprod B η hD'

/-- 式 (6) 的推论：同一不可数坐标下提升相同当且仅当 WFP 扩大相同，
此时所有不可数坐标下提升都相同。 -/
theorem hatJ_eq_iff_liftK_eq {K : Type} [Uncountable K]
    {I J : Set (Set C)} (hI : ProperSigmaIdeal I) (hJ : ProperSigmaIdeal J)
    (hIp : Productive I) (hJp : Productive J) :
    hatJ I = hatJ J ↔ LiftK K I = LiftK K J := by
  constructor
  · intro h
    rw [liftK_hatJ_eq hI hIp,liftK_hatJ_eq hJ hJp,h]
  · intro h
    obtain ⟨χ⟩ := (Cardinal.le_def ℕ K).mp
      (Cardinal.mk_nat.symm ▸ Cardinal.aleph0_lt_mk.le)
    ext B
    rw [mem_hatJ_iff_cylinder_mem_liftK hI hIp χ,
      mem_hatJ_iff_cylinder_mem_liftK hJ hJp χ,h]

/-- 原文 c_κ：κ 的可数子集族的共尾数。 -/
noncomputable def cK (K : Type) : Cardinal := idealCof {A : Set K | A.Countable}

/-- 共尾族达到 `idealCof`。 -/
lemma idealCof_attained {X : Type} (I : Set (Set X)) :
    ∃ F, CofinalFamily I F ∧ Cardinal.mk F = idealCof I := by
  obtain ⟨F,hF,hcard⟩ := csInf_mem (cofinal_size_nonempty I)
  exact ⟨F,hF,hcard⟩

lemma idealCof_le_of_cofinal {X : Type} {I F : Set (Set X)}
    (hF : CofinalFamily I F) : idealCof I ≤ Cardinal.mk F :=
  csInf_le (OrderBot.bddBelow _) ⟨F,hF,rfl⟩

lemma ProperSigmaIdeal.union_mem {X : Type} {I : Set (Set X)}
    (hI : ProperSigmaIdeal I) {A B : Set X} (hA : A∈I) (hB : B∈I) : A∪B∈I := by
  have h := hI.2.2.1 (fun n => if n=0 then A else B)
    (fun n => by by_cases hn : n=0 <;> simp [hn,hA,hB])
  convert h using 1
  ext x
  constructor
  · rintro (hx | hx)
    · exact mem_iUnion.mpr ⟨0,by simpa using hx⟩
    · exact mem_iUnion.mpr ⟨1,by simpa using hx⟩
  · intro hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    by_cases h0 : n=0
    · exact Or.inl (by simpa [h0] using hn)
    · exact Or.inr (by simpa [h0] using hn)

lemma ProperSigmaIdeal.sUnion_mem {X : Type} {I : Set (Set X)}
    (hI : ProperSigmaIdeal I) {F : Set (Set X)} (hF : F.Finite) (hsub : F⊆I) :
    ⋃₀F∈I := by
  revert hsub
  refine Set.Finite.induction_on F hF (fun _ => by simpa using hI.1) ?_
  rintro A S _ _ ih hsub
  rw [sUnion_insert]
  exact hI.union_mem (hsub (mem_insert _ _))
    (ih (fun B hB => hsub (mem_insert_of_mem _ hB)))

lemma ProperSigmaIdeal.finite_mem {X : Type} {I : Set (Set X)}
    (hI : ProperSigmaIdeal I) {S : Set X} (hS : S.Finite) : S∈I := by
  have he : S = ⋃₀ (singleton '' S) := by
    ext x
    simp
  rw [he]
  exact hI.sUnion_mem (hS.image _) (by
    rintro _ ⟨x,_,rfl⟩
    exact hI.2.2.2.1 x)

lemma ProperSigmaIdeal.iUnion_mem_countable {X ι : Type} [Countable ι] [Nonempty ι]
    {I : Set (Set X)} (hI : ProperSigmaIdeal I) (A : ι→Set X)
    (hA : ∀ i,A i∈I) : (⋃ i,A i)∈I := by
  obtain ⟨e⟩ := (Cardinal.le_def ι ℕ).mp
    (by rw [Cardinal.mk_nat]; exact Cardinal.mk_le_aleph0_iff.mpr inferInstance)
  have hf : Function.Surjective (Function.invFun e) :=
    (Function.leftInverse_invFun e.injective).surjective
  rw [← hf.iUnion_comp]
  exact hI.2.2.1 _ (fun n => hA (Function.invFun e n))

/-- 真 σ-理想的共尾族必无限：有限族的并含全部单点。 -/
lemma cofinal_infinite_of_proper {X : Type} {I F : Set (Set X)}
    (hI : ProperSigmaIdeal I) (hF : CofinalFamily I F) :
    Cardinal.aleph0 ≤ Cardinal.mk F := by
  by_contra h
  rw [not_le,Cardinal.mk_lt_aleph0_iff] at h
  have hFin : F.Finite := h
  have hunion : ⋃₀F∈I := hI.sUnion_mem hFin hF.1
  apply hI.2.2.2.2
  apply hI.2.1 hunion
  intro x _
  obtain ⟨B,hB,hxB⟩ := hF.2 {x} (hI.2.2.2.1 x)
  exact mem_sUnion.mpr ⟨B,hB,hxB (mem_singleton x)⟩

/-- 不可数坐标集的可数子集共尾族必无限。 -/
lemma countable_cofinal_infinite {K : Type} [Uncountable K] {F : Set (Set K)}
    (hF : CofinalFamily {A : Set K | A.Countable} F) :
    Cardinal.aleph0 ≤ Cardinal.mk F := by
  by_contra h
  rw [not_le,Cardinal.mk_lt_aleph0_iff] at h
  have hFin : F.Finite := h
  have hcount : (⋃₀F).Countable :=
    (Set.Finite.countable hFin).sUnion (fun B hB => hF.1 hB)
  obtain ⟨α,hα⟩ : ∃ α : K, α∉⋃₀F := by
    by_contra hall
    push_neg at hall
    exact not_countable_univ (hcount.mono (fun x _ => hall x))
  obtain ⟨B,hB,hαB⟩ := hF.2 {α} (countable_singleton α)
  exact hα (mem_sUnion.mpr ⟨B,hB,hαB (mem_singleton α)⟩)

/-- Corollary 2.6 的上界：柱体族 `(B)_{ψ_S}` 共尾，
`S` 跑遍可数坐标集的共尾族，`B` 跑遍 `I` 的共尾族。 -/
theorem liftK_cof_le_max {I : Set (Set C)} (hI : ProperSigmaIdeal I)
    (hprod : Productive I) (K : Type) [Uncountable K] :
    idealCof (LiftK K I) ≤ max (idealCof I) (cK K) := by
  classical
  obtain ⟨F,hF,hFcard⟩ := idealCof_attained I
  obtain ⟨G,hG,hGcard⟩ := idealCof_attained {A : Set K | A.Countable}
  obtain ⟨χ0⟩ := (Cardinal.le_def ℕ K).mp
    (Cardinal.mk_nat.symm ▸ Cardinal.aleph0_lt_mk.le)
  have hexp : ∀ S : G, ∃ ψ : ℕ↪K, (S : Set K)⊆range ψ := by
    intro S
    obtain ⟨ψ,hψ⟩ := embedding_with_range
      ((hG.1 S.property).union (countable_range χ0))
      ((infinite_range_of_injective χ0.injective).mono subset_union_right)
    exact ⟨ψ,hψ ▸ subset_union_left⟩
  choose ψ hψ using hexp
  let H : Set (Set (K→Bool)) :=
    range (fun p : G×F => (proj (ψ p.1))⁻¹' (p.2 : Set C))
  have hH : CofinalFamily (LiftK K I) H := by
    constructor
    · rintro _ ⟨⟨S,B⟩,rfl⟩
      exact ⟨ψ S,hI.2.1 (hF.1 B.property) (image_preimage_subset _ _)⟩
    · rintro D ⟨φ,hφ⟩
      obtain ⟨S,hS,hφS⟩ := hG.2 (range φ) (countable_range φ)
      have hψD : proj (ψ ⟨S,hS⟩) '' D∈I :=
        liftK_witness_enlarge hI hprod (hφS.trans (hψ ⟨S,hS⟩)) hφ
      obtain ⟨B,hB,hDB⟩ := hF.2 _ hψD
      exact ⟨(proj (ψ ⟨S,hS⟩))⁻¹' B,⟨(⟨S,hS⟩,⟨B,hB⟩),rfl⟩,
        fun x hx => hDB (mem_image_of_mem _ hx)⟩
  calc
    idealCof (LiftK K I) ≤ Cardinal.mk H := idealCof_le_of_cofinal hH
    _ ≤ Cardinal.mk (G×F) := Cardinal.mk_range_le
    _ = Cardinal.mk G * Cardinal.mk F := by
        rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    _ = max (cK K) (idealCof I) := by
        rw [hGcard,hFcard]
        exact Cardinal.mul_eq_max
          (by rw [← hGcard]; exact countable_cofinal_infinite hG)
          (by rw [← hFcard]; exact cofinal_infinite_of_proper hI hF)
    _ = max (idealCof I) (cK K) := max_comm _ _

/-- Corollary 2.6 的 `cof(I)` 下界：固定坐标 `χ`，
`B_D={y : {y}_χ⊆D}` 在 `I` 中（用 WFP）且随 `D` 共尾。 -/
theorem idealCof_le_liftK {I : Set (Set C)} (hI : ProperSigmaIdeal I)
    (hprod : Productive I) (hWFP : WFP I) (K : Type) [Uncountable K] :
    idealCof I ≤ idealCof (LiftK K I) := by
  classical
  obtain ⟨H,hH,hHcard⟩ := idealCof_attained (LiftK K I)
  obtain ⟨χ⟩ := (Cardinal.le_def ℕ K).mp
    (Cardinal.mk_nat.symm ▸ Cardinal.aleph0_lt_mk.le)
  let BD : H→Set C := fun D => {y | (proj χ)⁻¹' {y}⊆(D : Set (K→Bool))}
  have hBD : ∀ D : H, BD D∈I := by
    intro D
    obtain ⟨φ,hφ⟩ := hH.1 D.property
    obtain ⟨ψ,hψ⟩ := embedding_with_range
      ((countable_range χ).union (countable_range φ))
      ((infinite_range_of_injective χ.injective).mono subset_union_left)
    have hψD : proj ψ '' (D : Set (K→Bool))∈I :=
      liftK_witness_enlarge hI hprod (hψ ▸ subset_union_right) hφ
    obtain ⟨η,hη⟩ := factor_embedding χ ψ (hψ ▸ subset_union_left)
    apply hWFP _ η
    apply hI.2.1 hψD
    intro w hw
    let x : K→Bool := Function.extend ψ w (fun _ => false)
    have hxψ : proj ψ x = w := by
      funext n
      show x (ψ n) = w n
      exact ψ.injective.extend_apply w _ n
    have hxχ : proj χ x = proj η w := by
      funext n
      show x (χ n) = w (η n)
      rw [← hη n]
      exact ψ.injective.extend_apply w _ (η n)
    exact ⟨x,hw (by rw [mem_preimage,hxχ]; exact mem_singleton _),hxψ⟩
  have hco : CofinalFamily I (range BD) := by
    constructor
    · rintro _ ⟨D,rfl⟩
      exact hBD D
    · intro B hB
      obtain ⟨D,hD,hsub⟩ := hH.2 ((proj χ)⁻¹' B)
        ⟨χ,hI.2.1 hB (image_preimage_subset _ _)⟩
      refine ⟨BD ⟨D,hD⟩,⟨⟨D,hD⟩,rfl⟩,fun y hy z hz => hsub ?_⟩
      show proj χ z∈B
      rw [show proj χ z = y from hz]
      exact hy
  calc
    idealCof I ≤ Cardinal.mk (range BD) := idealCof_le_of_cofinal hco
    _ ≤ Cardinal.mk H := Cardinal.mk_range_le
    _ = idealCof (LiftK K I) := hHcard

/-- 有限柱体不在真生产性 σ-理想中：否则由坐标置换得到一切同
零/一计数的有限柱体，其可数并的补集只含零或一出现次数不足的点，
仍在理想中，于是全空间在理想中，矛盾。 -/
lemma finite_cylinder_not_mem {I : Set (Set C)} (hI : ProperSigmaIdeal I)
    (hprod : Productive I) {F : Finset ℕ} {p : C} :
    {z : C | ∀ n∈F, z n = p n}∉I := by
  intro hC
  classical
  let F0 := F.filter (fun n => p n = false)
  let F1 := F.filter (fun n => p n = true)
  let r := F0.card
  let s := F1.card
  have hterm : ∀ Z O : Finset ℕ, Disjoint Z O → Z.card = r → O.card = s →
      {z : C | (∀ n∈Z, z n = false) ∧ ∀ n∈O, z n = true}∈I := by
    intro Z O hdis hZ hO
    obtain ⟨e0⟩ : Nonempty ({n // n∈F0} ≃ {n // n∈Z}) :=
      ⟨Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe]; exact hZ.symm)⟩
    obtain ⟨e1⟩ : Nonempty ({n // n∈F1} ≃ {n // n∈O}) :=
      ⟨Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe]; exact hO.symm)⟩
    let f : {n // n∈F0}⊕{n // n∈F1} → ℕ := Sum.elim (fun n => n.val) (fun n => n.val)
    let g : {n // n∈F0}⊕{n // n∈F1} → ℕ :=
      Sum.elim (fun n => (e0 n).val) (fun n => (e1 n).val)
    have hf : Function.Injective f := by
      intro a b h
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (Subtype.ext h)
        | inr b =>
          exfalso
          have ha : p a.val = false := (Finset.mem_filter.mp a.property).2
          have hb : p b.val = true := (Finset.mem_filter.mp b.property).2
          rw [show a.val = b.val from h] at ha
          rw [ha] at hb
          exact Bool.false_ne_true hb
      | inr a =>
        cases b with
        | inl b =>
          exfalso
          have ha : p a.val = true := (Finset.mem_filter.mp a.property).2
          have hb : p b.val = false := (Finset.mem_filter.mp b.property).2
          rw [show a.val = b.val from h] at ha
          rw [hb] at ha
          exact Bool.false_ne_true ha
        | inr b => exact congrArg Sum.inr (Subtype.ext h)
    have hg : Function.Injective g := by
      intro a b h
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          exact congrArg Sum.inl (e0.injective (Subtype.ext h))
        | inr b =>
          exfalso
          change (e0 a).val = (e1 b).val at h
          exact Finset.disjoint_left.mp hdis (h ▸ (e0 a).property) (e1 b).property
      | inr a =>
        cases b with
        | inl b =>
          exfalso
          change (e1 a).val = (e0 b).val at h
          exact Finset.disjoint_left.mp hdis (h.symm ▸ (e0 b).property) (e1 a).property
        | inr b =>
          exact congrArg Sum.inr (e1.injective (Subtype.ext h))
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
    let ψ : ℕ↪ℕ := ⟨σ,σ.injective⟩
    have heq : (proj ψ)⁻¹' {z : C | ∀ n∈F, z n = p n} =
        {z : C | (∀ n∈Z, z n = false) ∧ ∀ n∈O, z n = true} := by
      ext z
      constructor
      · intro hz
        constructor
        · intro m hm
          let a := e0.symm ⟨m,hm⟩
          have hσa : σ a.val = m := by
            have h := hσ (Sum.inl a)
            change σ a.val = (e0 a).val at h
            rw [h]
            exact congrArg Subtype.val (e0.apply_symm_apply ⟨m,hm⟩)
          have haF : a.val∈F := (Finset.mem_filter.mp a.property).1
          have hap : p a.val = false := (Finset.mem_filter.mp a.property).2
          have := hz a.val haF
          change z (σ a.val) = p a.val at this
          rw [hσa,hap] at this
          exact this
        · intro m hm
          let a := e1.symm ⟨m,hm⟩
          have hσa : σ a.val = m := by
            have h := hσ (Sum.inr a)
            change σ a.val = (e1 a).val at h
            rw [h]
            exact congrArg Subtype.val (e1.apply_symm_apply ⟨m,hm⟩)
          have haF : a.val∈F := (Finset.mem_filter.mp a.property).1
          have hap : p a.val = true := (Finset.mem_filter.mp a.property).2
          have := hz a.val haF
          change z (σ a.val) = p a.val at this
          rw [hσa,hap] at this
          exact this
      · rintro ⟨hz0,hz1⟩ n hn
        show z (σ n) = p n
        by_cases hp : p n = false
        · have hn0 : n∈F0 := Finset.mem_filter.mpr ⟨hn,hp⟩
          have hσn : σ n = (e0 ⟨n,hn0⟩).val := hσ (Sum.inl ⟨n,hn0⟩)
          rw [hσn,hp]
          exact hz0 _ (e0 ⟨n,hn0⟩).property
        · have hp' : p n = true := by cases h : p n <;> simp_all
          have hn1 : n∈F1 := Finset.mem_filter.mpr ⟨hn,hp'⟩
          have hσn : σ n = (e1 ⟨n,hn1⟩).val := hσ (Sum.inr ⟨n,hn1⟩)
          rw [hσn,hp']
          exact hz1 _ (e1 ⟨n,hn1⟩).property
    rw [← heq]
    exact hprod _ hC ψ
  have hU : (⋃ Z : Finset ℕ, ⋃ O : Finset ℕ,
      if Disjoint Z O ∧ Z.card = r ∧ O.card = s
      then {z : C | (∀ n∈Z, z n = false) ∧ ∀ n∈O, z n = true} else ∅)∈I := by
    apply hI.iUnion_mem_countable
    intro Z
    apply hI.iUnion_mem_countable
    intro O
    by_cases h : Disjoint Z O ∧ Z.card = r ∧ O.card = s
    · rw [if_pos h]
      exact hterm Z O h.1 h.2.1 h.2.2
    · rw [if_neg h]
      exact hI.1
  have hW : ∀ (t : ℕ) (b : Bool),
      (⋃ A : Finset ℕ, if A.card < t then {z : C | ∀ n∉A, z n = b} else ∅)∈I := by
    intro t b
    apply hI.iUnion_mem_countable
    intro A
    by_cases h : A.card < t
    · rw [if_pos h]
      apply hI.finite_mem
      apply Set.Finite.of_finite_image (f := fun z : C => fun n : A => z n)
      · exact Set.toFinite _
      · intro z hz w hw hzw
        funext n
        by_cases hn : n∈A
        · exact congrFun hzw ⟨n,hn⟩
        · rw [hz n hn,hw n hn]
    · rw [if_neg h]
      exact hI.1
  apply hI.2.2.2.2
  apply hI.2.1 (hI.union_mem (hI.union_mem hU (hW r true)) (hW s false))
  intro z _
  by_cases hfalse : ∃ Z : Finset ℕ, Z.card = r ∧ ∀ n∈Z, z n = false
  · by_cases htrue : ∃ O : Finset ℕ, O.card = s ∧ ∀ n∈O, z n = true
    · obtain ⟨Z,hZ,hzZ⟩ := hfalse
      obtain ⟨O,hO,hzO⟩ := htrue
      have hdis : Disjoint Z O := by
        rw [Finset.disjoint_left]
        intro n hnZ hnO
        have h1 := hzZ n hnZ
        have h2 := hzO n hnO
        rw [h1] at h2
        exact Bool.false_ne_true h2
      refine Or.inl (Or.inl ?_)
      rw [mem_iUnion]
      exact ⟨Z,by rw [mem_iUnion]; exact ⟨O,by rw [if_pos ⟨hdis,hZ,hO⟩]; exact ⟨hzZ,hzO⟩⟩⟩
    · have hfin : {n | z n = true}.Finite := by
        by_contra hinf
        rw [Set.not_finite] at hinf
        obtain ⟨O,hOsub,hOcard⟩ := hinf.exists_subset_card_eq s
        exact htrue ⟨O,hOcard,fun n hn => hOsub hn⟩
      have hcard : hfin.toFinset.card < s := by
        by_contra hge
        obtain ⟨O,hOsub,hOcard⟩ := Finset.exists_subset_card_eq (not_lt.mp hge)
        exact htrue ⟨O,hOcard,fun n hn => by
          have := hOsub hn
          simpa [Set.Finite.mem_toFinset] using this⟩
      refine Or.inr ?_
      rw [mem_iUnion]
      exact ⟨hfin.toFinset,by
        rw [if_pos hcard]
        intro n hn
        by_cases hz : z n = true
        · exact absurd (by simpa [Set.Finite.mem_toFinset] using hz) hn
        · cases h : z n <;> simp_all⟩
  · have hfin : {n | z n = false}.Finite := by
      by_contra hinf
      rw [Set.not_finite] at hinf
      obtain ⟨Z,hZsub,hZcard⟩ := hinf.exists_subset_card_eq r
      exact hfalse ⟨Z,hZcard,fun n hn => hZsub hn⟩
    have hcard : hfin.toFinset.card < r := by
      by_contra hge
      obtain ⟨Z,hZsub,hZcard⟩ := Finset.exists_subset_card_eq (not_lt.mp hge)
      exact hfalse ⟨Z,hZcard,fun n hn => by
        have := hZsub hn
        simpa [Set.Finite.mem_toFinset] using this⟩
    refine Or.inl (Or.inr ?_)
    rw [mem_iUnion]
    exact ⟨hfin.toFinset,by
      rw [if_pos hcard]
      intro n hn
      by_cases hz : z n = false
      · exact absurd (by simpa [Set.Finite.mem_toFinset] using hz) hn
      · cases h : z n <;> simp_all⟩

/-- hitting 族：每个无限集都与某成员无限相交。 -/
def HitFamily (K : Type) (F : Set (Set K)) : Prop :=
  (∀ T∈F, T.Countable) ∧ ∀ S : Set K, S.Infinite → ∃ T∈F, (S∩T).Infinite

/-- hitting 族的最小大小。 -/
noncomputable def hitK (K : Type) : Cardinal :=
  sInf {κ | ∃ F, HitFamily K F ∧ Cardinal.mk F = κ}

/-- 共尾族的见证坐标范围构成 hitting 族：
`{0}_χ` 被某 `D` 覆盖迫使 `χ` 的范围与 `D` 的见证范围无限相交，
否则投影是有限柱体。于是 `hitK K ≤ cof(LiftK K I)`。 -/
theorem hitK_le_liftK_cof {I : Set (Set C)} (hI : ProperSigmaIdeal I)
    (hprod : Productive I) (K : Type) [Uncountable K] :
    hitK K ≤ idealCof (LiftK K I) := by
  classical
  obtain ⟨H,hH,hHcard⟩ := idealCof_attained (LiftK K I)
  have hwit : ∀ D : H, ∃ φ : ℕ↪K, proj φ '' (D : Set (K→Bool))∈I :=
    fun D => hH.1 D.property
  choose φ hφ using hwit
  let F : Set (Set K) := range (fun D : H => range (φ D))
  have hHit : HitFamily K F := by
    constructor
    · rintro _ ⟨D,rfl⟩
      exact countable_range _
    · intro S hS
      let χ : ℕ↪K := (hS.natEmbedding S).trans (Function.Embedding.subtype _)
      have hχS : range χ⊆S := by
        rintro _ ⟨n,rfl⟩
        exact ((hS.natEmbedding S) n).property
      obtain ⟨D,hD,hsub⟩ := hH.2 ((proj χ)⁻¹' {fun _ => false})
        ⟨χ,hI.2.1 (hI.2.2.2.1 _) (image_preimage_subset _ _)⟩
      refine ⟨range (φ ⟨D,hD⟩),⟨⟨D,hD⟩,rfl⟩,?_⟩
      by_contra hfin
      rw [Set.not_infinite] at hfin
      have hpre_fin : ((φ ⟨D,hD⟩) ⁻¹' range χ).Finite := by
        apply Set.Finite.of_finite_image (f := φ ⟨D,hD⟩)
        · apply hfin.subset
          rintro _ ⟨n,hn,rfl⟩
          exact ⟨hχS hn,⟨n,rfl⟩⟩
        · exact (φ ⟨D,hD⟩).injective.injOn
      have hproj : proj (φ ⟨D,hD⟩) '' ((proj χ)⁻¹' {fun _ => false})∈I :=
        hI.2.1 (hφ ⟨D,hD⟩) (Set.image_mono hsub)
      have heq : proj (φ ⟨D,hD⟩) '' ((proj χ)⁻¹' {fun _ => false}) =
          {z : C | ∀ n∈hpre_fin.toFinset, z n = (fun _ => false) n} := by
        ext z
        constructor
        · rintro ⟨x,hx,rfl⟩ n hn
          have hnχ : φ ⟨D,hD⟩ n∈range χ := by
            simpa [Set.Finite.mem_toFinset] using hn
          obtain ⟨m,hm⟩ := hnχ
          have : proj χ x = fun _ => false := hx
          have := congrFun this m
          show x (φ ⟨D,hD⟩ n) = false
          rw [← hm]
          exact this
        · intro hz
          let x : K→Bool := Function.extend (φ ⟨D,hD⟩) z (fun _ => false)
          have hxφ : proj (φ ⟨D,hD⟩) x = z := by
            funext n
            show x (φ ⟨D,hD⟩ n) = z n
            exact (φ ⟨D,hD⟩).injective.extend_apply z _ n
          refine ⟨x,?_,hxφ⟩
          show proj χ x = fun _ => false
          funext m
          show x (χ m) = false
          by_cases hm : χ m∈range (φ ⟨D,hD⟩)
          · obtain ⟨n,hn⟩ := hm
            have hnpre : n∈hpre_fin.toFinset := by
              rw [Set.Finite.mem_toFinset]
              show φ ⟨D,hD⟩ n∈range χ
              rw [hn]
              exact ⟨m,rfl⟩
            have := hz n hnpre
            rw [← hn]
            show x (φ ⟨D,hD⟩ n) = false
            rw [show x (φ ⟨D,hD⟩ n) = z n from
              (φ ⟨D,hD⟩).injective.extend_apply z _ n]
            exact this
          · exact Function.extend_apply' z (fun _ => false) (χ m) hm
      rw [heq] at hproj
      exact finite_cylinder_not_mem hI hprod hproj
  calc
    hitK K ≤ Cardinal.mk F :=
      csInf_le (OrderBot.bddBelow _) ⟨F,hHit,rfl⟩
    _ ≤ Cardinal.mk H := Cardinal.mk_range_le
    _ = idealCof (LiftK K I) := hHcard

/-- 可数集共尾族是 hitting 族，故 `hitK K ≤ cK K`。
于是 Corollary 2.6 剩下的缺口恰是反向不等式 `cK K ≤ hitK K`：
见证范围论证只给出 hitting（无限相交），给不出共尾（包含）。 -/
theorem hitK_le_cK (K : Type) [Uncountable K] : hitK K ≤ cK K := by
  obtain ⟨G,hG,hGcard⟩ := idealCof_attained {A : Set K | A.Countable}
  have hHit : HitFamily K G := by
    constructor
    · intro T hT
      exact hG.1 hT
    · intro S hS
      let χ : ℕ↪K := (hS.natEmbedding S).trans (Function.Embedding.subtype _)
      obtain ⟨T,hT,hχT⟩ := hG.2 (range χ) (countable_range χ)
      refine ⟨T,hT,(infinite_range_of_injective χ.injective).mono ?_⟩
      intro α hα
      exact ⟨by
        obtain ⟨n,hn⟩ := hα
        rw [← hn]
        exact ((hS.natEmbedding S) n).property,hχT hα⟩
  calc
    hitK K ≤ Cardinal.mk G := csInf_le (OrderBot.bddBelow _) ⟨G,hHit,rfl⟩
    _ = cK K := hGcard

/-- Corollary 2.6 目前能证的全部：下界 `max(cof I,hitK K)` 与
上界 `max(cof I,cK K)`。等号成立当且仅当补上 `cK K ≤ hitK K`
（或 `cK K ≤ cof I` 时自动成立）。 -/
theorem liftK_cof_bounds {I : Set (Set C)} (hI : ProperSigmaIdeal I)
    (hprod : Productive I) (hWFP : WFP I) (K : Type) [Uncountable K] :
    max (idealCof I) (hitK K) ≤ idealCof (LiftK K I) ∧
    idealCof (LiftK K I) ≤ max (idealCof I) (cK K) :=
  ⟨max_le (idealCof_le_liftK hI hprod hWFP K) (hitK_le_liftK_cof hI hprod K),
   liftK_cof_le_max hI hprod K⟩

/-- Kraszewski Corollary 2.6（原文 §2 引用，非本文所证）：
具 WFP 的真生产性 σ-理想满足 cof(J_κ)=max{cof(J),c_κ}。 -/
def KraszewskiCor26 : Prop :=
  ∀ I : Set (Set C), ProperSigmaIdeal I → Productive I → WFP I →
    ∀ K : Type, Uncountable K →
      idealCof (LiftK K I) = max (idealCof I) (cK K)

/-- 定理 1(3)：精确替代公式 (5)，由 (1)(2) 与引用的 Corollary 2.6 推出。 -/
theorem theorem1_cof (hcor : KraszewskiCor26)
    {I : Set (Set C)} (hI : ProperSigmaIdeal I) (hprod : Productive I)
    (K : Type) [Uncountable K] :
    idealCof (LiftK K I) = max (idealCof (hatJ I)) (cK K) := by
  rw [liftK_hatJ_eq hI hprod]
  exact hcor (hatJ I) (hatJ_sigma hI hprod) (hatJ_productive hprod)
    (hatJ_WFP hprod) K inferInstance

#print axioms hatJ_least
#print axioms liftK_hatJ_eq
#print axioms mem_hatJ_iff_cylinder_mem_liftK
#print axioms liftK_cof_bounds
#print axioms theorem1_cof

#print axioms problem_counterexample_CH
#print axioms Kraszewski_counterexample_CH

end ProductiveIdealCofinality
