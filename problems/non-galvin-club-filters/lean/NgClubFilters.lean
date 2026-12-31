import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Order.Filter.CardinalInter
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.Tactic.ByContra

/-!
# 整题完整形式化：每正则不可数基数上含 club 滤子的 κ-完备非 Galvin 滤子

原文 NonGalvinFiltersAtEveryRegularCardinal.md 全部结论：
引理 1 几乎不交族（以最终不同函数族实现，图象经配对双射即 B_α，
一负坐标性质 (1) 由此推出）、引理 2 两两不交驻定块（Solovay 分裂的
所需形式）、§3 构造：真、一致、κ-完备、含 club 滤子、¬Gal(F,κ,κ⁺)
（benhamou_conjecture）；§4 可数端点：ω 上含余有限滤子的真、一致、
非 Galvin 滤子（ng_countable）。§5 与既有结果的关系为文献讨论，
非数学结论。仓库原有文件只含不可数情形，§4 为本次补齐。
-/

open Set Cardinal Ordinal Order Function
open scoped Cardinal

universe u

namespace Ng

section StationaryBlocks

variable (α : Type u) [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] [NoMaxOrder α] [Nonempty α]

attribute [local instance]
  WellFoundedLT.toOrderBot WellFoundedLT.conditionallyCompleteLinearOrderBot

omit [NoMaxOrder α] in
/-- A small range in a regular cardinal order is bounded. -/
lemma bdd_range_of_small {ι : Type u} (hι : #ι < #α) (f : ι → α) :
    BddAbove (Set.range f) := by
  apply BddAbove.of_not_isCofinal
  intro hf
  have h := (Order.cof_le hf).trans (Cardinal.mk_range_le (f := f))
  rw [Order.cof_eq_cardinalMk] at h
  exact hι.not_ge h

omit [NoMaxOrder α] in
lemma bdd_nat_range (hκ : ℵ₀ < #α) (f : ℕ → α) : BddAbove (Set.range f) := by
  apply BddAbove.of_not_isCofinal
  intro hf
  have hcount : #(Set.range f) ≤ ℵ₀ := by simpa using Cardinal.mk_range_le_lift (f := f)
  have h := (Order.cof_le hf).trans hcount
  rw [Order.cof_eq_cardinalMk] at h
  exact hκ.not_ge h

/-- The countable limit points of the regular cardinal order. We only
need the explicit cofinal sequences, rather than an ordinal cofinality
calculation. -/
def OmegaLimit (x : α) : Prop :=
  ∃ c : ℕ → α, (∀ n, c n < x) ∧ (∀ y < x, ∃ n, y < c n)

lemma omegaLimit_stationary (hκ : ℵ₀ < #α) :
    IsStationary {x : α | OmegaLimit α x} := by
  classical
  intro C hC
  have hnext : ∀ x : α, ∃ y ∈ C, x < y := by
    intro x
    obtain ⟨z,hxz⟩ := exists_gt x
    obtain ⟨y,hy,hzy⟩ := hC.isCofinal z
    exact ⟨y,hy,hxz.trans_le hzy⟩
  choose g hg using hnext
  let c : ℕ → α := fun n => g^[n+1] ⊥
  have hstep (n : ℕ) : c n < c (n+1) := by
    have heq : c (n+1) = g (c n) := Function.iterate_succ_apply' g (n+1) ⊥
    rw [heq]
    exact (hg _).2
  have hcC (n : ℕ) : c n ∈ C := by
    unfold c
    rw [Function.iterate_succ_apply']
    exact (hg _).1
  have hbdd : BddAbove (range c) := bdd_nat_range α hκ c
  let x := sSup (range c)
  have hx : IsLUB (range c) x := isLUB_csSup (range_nonempty _) hbdd
  refine ⟨x, ⟨c, ?_, ?_⟩, hC.isLUB_mem (range_subset_iff.mpr hcC) (range_nonempty _) hx⟩
  · intro n
    exact (hstep n).trans_le (hx.1 ⟨n+1,rfl⟩)
  · intro y hy
    obtain ⟨z,⟨n,rfl⟩,hyn⟩ := hx.exists_between hy
    exact ⟨n,hyn.1⟩

/-- Fix a cofinal sequence on each member of the stationary set. -/
noncomputable def ladder (x : α) : ℕ → α := by
  classical
  exact if h : OmegaLimit α x then Classical.choose h else fun _ => x

omit [IsRegularCardinalOrder α] [NoMaxOrder α] in
lemma ladder_below {x : α} (hx : OmegaLimit α x) (n : ℕ) :
    ladder α x n < x := by
  classical
  rw [ladder, dite_eq_left hx]
  exact (Classical.choose_spec hx).1 n

omit [IsRegularCardinalOrder α] [NoMaxOrder α] in
lemma ladder_cofinal {x y : α} (hx : OmegaLimit α x) (hy : y < x) :
    ∃ n, y < ladder α x n := by
  classical
  rw [ladder, dite_eq_left hx]
  exact (Classical.choose_spec hx).2 _ hy

def fiber (n : ℕ) (y : α) : Set α :=
  {x | OmegaLimit α x ∧ ladder α x n = y}

lemma stationary_fiber_above (hκ : ℵ₀ < #α) (b : α) :
    ∃ n y, b < y ∧ IsStationary (fiber α n y) := by
  classical
  have hcof : Order.cof α ≠ ℵ₀ := by simpa using hκ.ne'
  let S := {x : α | OmegaLimit α x}
  let T : ℕ → Set α := fun n => {x | x ∈ S ∧ b < ladder α x n}
  have htail : IsStationary (S ∩ Ioi b) := by
    intro C hC
    obtain ⟨x,hx,hxc⟩ := omegaLimit_stationary α hκ (hC.inter_Ioi b)
    exact ⟨x,⟨hx,hxc.2⟩,hxc.1⟩
  have hu : S ∩ Ioi b ⊆ ⋃ n, T n := by
    intro x hx
    obtain ⟨n,hn⟩ := ladder_cofinal α hx.1 hx.2
    exact mem_iUnion.mpr ⟨n,hx.1,hn⟩
  obtain ⟨n,hn⟩ := (isStationary_iUnion_iff_of_countable hcof).mp (htail.mono hu)
  have hreg : ∀ x ∈ T n, ladder α x n < x :=
    fun _ hx => ladder_below α hx.1 n
  obtain ⟨y,hy⟩ := exists_isStationary_preimage_singleton hcof hn hreg
  obtain ⟨x,hx,heq⟩ := hy.nonempty
  have hby : b < y := (show ladder α x n = y from heq) ▸ hx.2
  refine ⟨n,y,hby,hy.mono ?_⟩
  rintro z ⟨hz,he⟩
  exact ⟨hz.1,he⟩

/-- Obtain a cofinal collection of stationary fibers with the same
ladder-position index. -/
lemma stationary_fiber_cofinal (hκ : ℵ₀ < #α) :
    ∃ n, IsCofinal {y : α | IsStationary (fiber α n y)} := by
  classical
  by_contra! h
  have hB : ∀ n : ℕ, BddAbove {y : α | IsStationary (fiber α n y)} :=
    fun n => BddAbove.of_not_isCofinal (h n)
  choose b hb using hB
  obtain ⟨d,hd⟩ := bdd_nat_range α hκ b
  obtain ⟨n,y,hdy,hy⟩ := stationary_fiber_above α hκ d
  exact hdy.not_ge ((hb n hy).trans (hd ⟨n,rfl⟩))

/-- Solovay's stationary splitting in the particular form required by the
paper proof, derived directly from Mathlib's Fodor lemma and clubs. -/
theorem stationary_blocks (hκ : ℵ₀ < #α) :
    ∃ S : α → Set α, (∀ i, IsStationary (S i)) ∧
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) := by
  classical
  obtain ⟨n,hn⟩ := stationary_fiber_cofinal α hκ
  let e := Order.enum _ hn
  refine ⟨fun i => fiber α n (e i).1, fun i => (e i).2, ?_⟩
  intro i j hij
  rw [Set.disjoint_left]
  intro x hx hy
  exact hij (e.injective (Subtype.ext (hx.2.symm.trans hy.2)))

end StationaryBlocks



section EventuallyDifferent

variable (α β : Type u) [LinearOrder α] [WellFoundedLT α]
    [LinearOrder β] [WellFoundedLT β]

/-- Every proper initial segment of the successor cardinal admits an
injection into the original cardinal. -/
noncomputable def predecessorEmbedding
    (hβ : #β = Order.succ #α) (hβord : (#β).ord = typeLT β) (a : β) :
    Set.Iio a ↪ α :=
  ((Cardinal.le_def _ _).mp (Order.le_of_lt_succ
    ((Cardinal.mk_Iio_lt a hβord).trans_eq hβ))).some

omit [WellFoundedLT β] in
/-- At coordinate ξ, fewer than κ values are forbidden by earlier rows
whose assigned predecessor labels are smaller than ξ. -/
lemma exists_fresh_value (hαord : (#α).ord = typeLT α)
    (a : β) (e : Set.Iio a ↪ α) (F : ∀ b : β, b < a → α → α) (ξ : α) :
    ∃ y : α, ∀ (b : β) (hb : b < a), e ⟨b,hb⟩ < ξ → y ≠ F b hb ξ := by
  classical
  let P := {b : Set.Iio a | e b < ξ}
  let q : P → Set.Iio ξ := fun b => ⟨e b.val,b.property⟩
  have hq : Function.Injective q := fun b c h =>
    Subtype.ext (e.injective (congrArg Subtype.val h))
  let f : P → α := fun b => F b.val.val b.val.property ξ
  have hsmall : #(range f) < #α :=
    Cardinal.mk_range_le.trans_lt
      ((Cardinal.mk_le_of_injective hq).trans_lt (Cardinal.mk_Iio_lt ξ hαord))
  have hy : ∃ y : α, y ∉ range f := by
    by_contra! h
    have heq := Set.eq_univ_of_forall h
    rw [heq, Cardinal.mk_univ] at hsmall
    exact hsmall.false
  obtain ⟨y,hy⟩ := hy
  refine ⟨y,fun b hb heq h => hy ?_⟩
  exact ⟨⟨⟨b,hb⟩,heq⟩,h.symm⟩

noncomputable def edBody (hαord : (#α).ord = typeLT α)
    (e : ∀ a : β, Set.Iio a ↪ α) (a : β)
    (F : ∀ b : β, b < a → α → α) : α → α :=
  fun ξ => (exists_fresh_value α β hαord a (e a) F ξ).choose

omit [WellFoundedLT β] in
lemma edBody_avoids (hαord : (#α).ord = typeLT α)
    (e : ∀ a : β, Set.Iio a ↪ α) (a : β)
    (F : ∀ b : β, b < a → α → α) (b : β) (hb : b < a)
    (ξ : α) (hξ : e a ⟨b,hb⟩ < ξ) :
    edBody α β hαord e a F ξ ≠ F b hb ξ :=
  (exists_fresh_value α β hαord a (e a) F ξ).choose_spec b hb hξ

/-- Transfinite recursion along the successor initial ordinal. -/
noncomputable def edFamily (hαord : (#α).ord = typeLT α)
    (e : ∀ a : β, Set.Iio a ↪ α) : β → α → α :=
  wellFounded_lt.fix (edBody α β hαord e)

lemma edFamily_avoids (hαord : (#α).ord = typeLT α)
    (e : ∀ a : β, Set.Iio a ↪ α) (a b : β) (hb : b < a) (ξ : α)
    (hξ : e a ⟨b,hb⟩ < ξ) :
    edFamily α β hαord e a ξ ≠ edFamily α β hαord e b ξ := by
  have heq : edFamily α β hαord e a =
      edBody α β hαord e a (fun b _ => edFamily α β hαord e b) :=
    WellFounded.fix_eq _ _ _
  rw [heq]
  exact edBody_avoids α β hαord e a _ b hb ξ hξ

theorem exists_eventuallyDifferent
    (hαord : (#α).ord = typeLT α)
    (hβ : #β = Order.succ #α) (hβord : (#β).ord = typeLT β) :
    ∃ f : β → α → α, ∀ ⦃a b : β⦄, a ≠ b →
      ∃ t : α, ∀ ξ > t, f a ξ ≠ f b ξ := by
  let e := predecessorEmbedding α β hβ hβord
  refine ⟨edFamily α β hαord e, ?_⟩
  intro a b hab
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨e b ⟨a,h⟩,fun ξ hξ => (edFamily_avoids α β hαord e b a h ξ hξ).symm⟩
  · exact ⟨e a ⟨b,h⟩,fun ξ hξ => edFamily_avoids α β hαord e a b h ξ hξ⟩

end EventuallyDifferent



section OneNegative

variable (α β : Type u) [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] [NoMaxOrder α] [Nonempty α]
    [LinearOrder β] [WellFoundedLT β]

/-- The one-negative-coordinate stationary intersection property.
This is the key combinatorial claim of the source conjecture's proof. -/
def OneNegative (A : β → Set α) : Prop :=
  ∀ (J : Set β), #J < #α → ∀ a ∉ J,
    IsStationary ((⋂ j ∈ J, A j) \ A a)

theorem oneNegative_family (hκ : ℵ₀ < #α)
    (hβ : #β = Order.succ #α) (hβord : (#β).ord = typeLT β) :
    ∃ A : β → Set α, OneNegative α β A := by
  classical
  obtain ⟨S,hS,hd⟩ := stationary_blocks α hκ
  obtain ⟨f,hf⟩ := exists_eventuallyDifferent α β (Cardinal.ord_cardinalMk) hβ hβord
  have hp : #(α × α) = #α := by
    simp [Cardinal.mul_eq_self hκ.le]
  obtain ⟨p⟩ := Cardinal.eq.mp hp
  let A : β → Set α := fun a => (⋃ ξ : α, S (p (ξ, f a ξ)))ᶜ
  refine ⟨A, ?_⟩
  intro J hJ a ha
  have h (j : J) : ∃ t : α, ∀ ξ > t, f a ξ ≠ f j.val ξ :=
    hf (fun heq => ha (heq ▸ j.property))
  choose t ht using h
  obtain ⟨b,hb⟩ := bdd_range_of_small α hJ t
  obtain ⟨ξ,hξ⟩ := exists_gt b
  let i := p (ξ, f a ξ)
  refine (hS i).mono ?_
  intro x hx
  refine ⟨?_,?_⟩
  · apply mem_iInter.mpr
    intro j
    apply mem_iInter.mpr
    intro hj hxOther
    obtain ⟨ζ,hζ⟩ := mem_iUnion.mp hxOther
    have hne : i ≠ p (ζ,f j ζ) := by
      intro heq
      have heq' : (ξ,f a ξ) = (ζ,f j ζ) := p.injective heq
      have hζ' : ξ = ζ := congrArg Prod.fst heq'
      subst ζ
      exact (ht ⟨j,hj⟩ ξ ((hb ⟨⟨j,hj⟩,rfl⟩).trans_lt hξ))
        (congrArg Prod.snd heq')
    exact (Set.disjoint_left.mp (hd i (p (ζ,f j ζ)) hne)) hx hζ
  · intro hxA
    exact hxA (mem_iUnion.mpr ⟨ξ,hx⟩)

end OneNegative



section FilterConstruction

variable (α β : Type u) [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] [NoMaxOrder α] [Nonempty α]

omit [WellFoundedLT α] [IsRegularCardinalOrder α] [NoMaxOrder α] [Nonempty α] in
/-- Distinct indices have distinct positive generators. -/
lemma oneNegative_injective {A : β → Set α} (hA : OneNegative α β A)
    (hκ : ℵ₀ < #α) : Function.Injective A := by
  intro a b heq
  by_contra hab
  have hsmall : #({b} : Set β) < #α := by
    rw [Cardinal.mk_singleton]
    exact one_lt_aleph0.trans hκ
  have ha : a ∉ ({b} : Set β) := by simpa using hab
  obtain ⟨x,hx,hn⟩ := (hA {b} hsmall a ha).nonempty
  have hxb : x ∈ A b :=
    mem_iInter.mp (mem_iInter.mp hx b) (by simp)
  exact hn (heq.symm ▸ hxb)

omit [WellFoundedLT α] [IsRegularCardinalOrder α] [NoMaxOrder α] [Nonempty α] in
/-- Every intersection of fewer than κ positive generators is stationary. -/
lemma oneNegative_positive {A : β → Set α} (hA : OneNegative α β A)
    (hβ : #α ≤ #β) (J : Set β) (hJ : #J < #α) :
    IsStationary (⋂ j ∈ J, A j) := by
  classical
  have ha : ∃ a : β, a ∉ J := by
    by_contra! hall
    rw [Set.eq_univ_of_forall hall, Cardinal.mk_univ] at hJ
    exact hJ.not_ge hβ
  obtain ⟨a,ha⟩ := ha
  exact (hA J hJ a ha).mono Set.sdiff_subset

/-- Generators are all clubs and the positive family. -/
def baseFamily (A : β → Set α) : Set (Set α) :=
  {C | IsClub C} ∪ range A

def generatedFilter (hreg : (#α).IsRegular) (A : β → Set α) : Filter α :=
  Filter.cardinalGenerate (baseFamily α β A) (hreg.nat_lt 2)

omit [NoMaxOrder α] [Nonempty α] in
/-- Exact shape of a basic intersection inside any generated member. -/
lemma generated_has_basic {A : β → Set α} (hreg : (#α).IsRegular)
    (hκ : ℵ₀ < #α) (hA : OneNegative α β A) {X : Set α}
    (hX : X ∈ generatedFilter α β hreg A) :
    ∃ C : Set α, IsClub C ∧ ∃ J : Set β, #J < #α ∧
      C ∩ (⋂ j ∈ J, A j) ⊆ X := by
  classical
  have hc : Order.cof α ≠ ℵ₀ := by simpa using hκ.ne'
  have hi : Function.Injective A := oneNegative_injective α β hA hκ
  obtain ⟨G,hG,hGcard,hGsub⟩ :=
    (Filter.mem_cardinalGenerate_iff (hreg := hreg)).mp hX
  let D : Set (Set α) := G ∩ {C | IsClub C}
  let J : Set β := A ⁻¹' G
  have hD : #D < Order.cof α := by
    rw [Order.cof_eq_cardinalMk]
    exact (Cardinal.mk_le_mk_of_subset (Set.inter_subset_left : D ⊆ G)).trans_lt hGcard
  have hC : IsClub (⋂₀ D) := IsClub.sInter hc hD (fun _ hx => hx.2)
  have hJ : #J < #α := by
    let e : J → G := fun j => ⟨A j.val,j.property⟩
    have he : Function.Injective e := fun i j hij =>
      Subtype.ext (hi (congrArg Subtype.val hij))
    exact (Cardinal.mk_le_of_injective he).trans_lt hGcard
  refine ⟨⋂₀ D,hC,J,hJ,?_⟩
  intro x hx
  apply hGsub
  apply mem_sInter.mpr
  intro s hs
  rcases hG hs with hsClub | hsRange
  · exact mem_sInter.mp hx.1 s ⟨hs,hsClub⟩
  · obtain ⟨j,rfl⟩ := hsRange
    exact mem_iInter.mp (mem_iInter.mp hx.2 j) hs

omit [NoMaxOrder α] [Nonempty α] in
lemma generated_member_stationary {A : β → Set α} (hreg : (#α).IsRegular)
    (hκ : ℵ₀ < #α) (hβ : #α ≤ #β) (hA : OneNegative α β A)
    {X : Set α} (hX : X ∈ generatedFilter α β hreg A) :
    IsStationary X := by
  have hc : Order.cof α ≠ ℵ₀ := by simpa using hκ.ne'
  obtain ⟨C,hC,J,hJ,hsub⟩ := generated_has_basic α β hreg hκ hA hX
  have hs := oneNegative_positive α β hA hβ J hJ
  intro D hD
  obtain ⟨x,hx,hy⟩ := hs (IsClub.inter hc hC hD)
  exact ⟨x,hsub ⟨hy.1,hx⟩,hy.2⟩

/-- The exact indexed Galvin property Gal(F,κ,κ⁺). -/
def Galvin (F : Filter α) : Prop :=
  ∀ A : β → Set α, (∀ i, A i ∈ F) →
    ∃ I : Set β, #I = #α ∧ (⋂ i ∈ I, A i) ∈ F

omit [NoMaxOrder α] [Nonempty α] in
theorem generated_nonGalvin {A : β → Set α} (hreg : (#α).IsRegular)
    (hκ : ℵ₀ < #α) (hA : OneNegative α β A) :
    ¬ Galvin α β (generatedFilter α β hreg A) := by
  classical
  intro hg
  have hAmem : ∀ i, A i ∈ generatedFilter α β hreg A :=
    fun i => Filter.CardinalGenerateSets.basic (Or.inr ⟨i,rfl⟩)
  obtain ⟨I,hI,hIin⟩ := hg A hAmem
  obtain ⟨C,hC,J,hJ,hsub⟩ := generated_has_basic α β hreg hκ hA hIin
  have ha : ∃ a ∈ I, a ∉ J := by
    by_contra! hall
    have hle := Cardinal.mk_le_mk_of_subset hall
    rw [hI] at hle
    exact hJ.not_ge hle
  obtain ⟨a,haI,haJ⟩ := ha
  obtain ⟨x,hx,hxC⟩ := (hA J hJ a haJ) hC
  have hxI := hsub ⟨hxC,hx.1⟩
  exact hx.2 (mem_iInter.mp (mem_iInter.mp hxI a) haI)

end FilterConstruction

/-- The unconditional result for each regular uncountable cardinal.
The actual ordinal initial segment is used as the filter carrier;
Galvin is tested on the actual successor initial ordinal. -/
theorem benhamou_conjecture (κ : Cardinal.{u}) (hreg : κ.IsRegular)
    (hκ : ℵ₀ < κ) :
    ∃ F : Filter κ.ord.ToType,
      F.NeBot ∧ CardinalInterFilter F κ ∧
      (∀ C : Set κ.ord.ToType, IsClub C → C ∈ F) ∧
      (∀ X ∈ F, #X = κ) ∧
      ¬ Galvin κ.ord.ToType (Order.succ κ).ord.ToType F := by
  classical
  let α := κ.ord.ToType
  let β := (Order.succ κ).ord.ToType
  let _ : IsRegularCardinalOrder α :=
    ⟨by
      change typeLT κ.ord.ToType ≤ (Order.cof κ.ord.ToType).ord
      rw [Ordinal.type_toType, Ordinal.cof_toType, hreg.cof_ord]⟩
  let _ : NoMaxOrder α := Cardinal.noMaxOrder hκ.le
  have hα : #α = κ := Cardinal.mk_ord_toType _
  let _ : Nonempty α := Cardinal.mk_ne_zero_iff.mp (hα ▸ hreg.ne_zero)
  have hβ : #β = Order.succ #α := by simp [α,β]
  have hβord : (#β).ord = typeLT β := by simp [β]
  have hsmall : ℵ₀ < #α := hα.symm ▸ hκ
  have hreg' : (#α).IsRegular := hα.symm ▸ hreg
  have hle : #α ≤ #β := by rw [hβ]; exact Order.le_succ _
  obtain ⟨A,hA⟩ := oneNegative_family α β hsmall hβ hβord
  let F := generatedFilter α β hreg' A
  have hstationary {X : Set α} (hX : X ∈ F) : IsStationary X :=
    generated_member_stationary α β hreg' hsmall hle hA hX
  have hneBot : F.NeBot := by
    rw [Filter.neBot_iff]
    intro h
    have hin : ∅ ∈ F := h.symm ▸ (show ∅ ∈ (⊥ : Filter α) by simp)
    exact not_isStationary_empty (hstationary hin)
  have hcomplete : CardinalInterFilter F (#α) :=
    Filter.cardinalInter_ofCardinalGenerate _ _
  have hcompleteκ : CardinalInterFilter F κ := by
    simpa only [hα] using hcomplete
  refine ⟨F,hneBot, hcompleteκ, ?_, ?_, generated_nonGalvin α β hreg' hsmall hA⟩
  · intro C hC
    exact Filter.CardinalGenerateSets.basic (Or.inl hC)
  · intro X hX
    have h₁ : #X ≤ #α := (Cardinal.mk_le_mk_of_subset (Set.subset_univ X)).trans_eq Cardinal.mk_univ
    have h₂ := Order.cof_le (hstationary hX).isCofinal
    rw [Order.cof_eq_cardinalMk] at h₂
    exact (le_antisymm h₁ h₂).trans hα





section CountableEndpoint

variable {β : Type u}

/-- 原文 §4 的一负坐标性质（有限版）：有限交去掉任一外部因子后仍无穷。 -/
def ngOneNegFin (A : β → Set ℕ) : Prop :=
  ∀ (J : Finset β), ∀ a ∉ J, ((⋂ j ∈ J, A j) \ A a).Infinite

/-- 生成元：余有限集与正族。 -/
def ngCountBase (A : β → Set ℕ) : Set (Set ℕ) :=
  {C | Cᶜ.Finite} ∪ range A

def ngCountFilter (A : β → Set ℕ) : Filter ℕ :=
  Filter.generate (ngCountBase A)

lemma ng_injective {A : β → Set ℕ} (hA : ngOneNegFin A) :
    Function.Injective A := by
  intro a b heq
  by_contra hab
  obtain ⟨x, hx, hn⟩ := (hA {b} a (by simpa using hab)).nonempty
  exact hn (heq.symm ▸ mem_iInter.mp (mem_iInter.mp hx b) (by simp))

/-- 生成滤子成员的基本形：余有限集交有限个正生成元。 -/
lemma ng_count_basic {A : β → Set ℕ} (hA : ngOneNegFin A)
    {X : Set ℕ} (hX : X ∈ ngCountFilter A) :
    ∃ C : Set ℕ, Cᶜ.Finite ∧ ∃ J : Finset β,
      C ∩ (⋂ j ∈ J, A j) ⊆ X := by
  classical
  obtain ⟨G, hGsub, hGfin, hGX⟩ := Filter.mem_generate_iff.mp hX
  have hi := ng_injective hA
  have hJfin : {j | A j ∈ G}.Finite :=
    Set.Finite.of_finite_image
      (Set.Finite.subset hGfin (by rintro _ ⟨j, hj, rfl⟩; exact hj)) hi.injOn
  let J : Finset β := hJfin.toFinset
  refine ⟨⋂₀ (G ∩ {C | Cᶜ.Finite}), ?_, J, ?_⟩
  · -- 有限个余有限集之交余有限
    have : (⋂₀ (G ∩ {C | Cᶜ.Finite}))ᶜ =
        ⋃₀ ((fun C => Cᶜ) '' (G ∩ {C | Cᶜ.Finite})) := by
      rw [compl_sInter]
    rw [this]
    apply Set.Finite.sUnion
    · exact (hGfin.subset inter_subset_left).image _
    · rintro _ ⟨C, ⟨-, hC⟩, rfl⟩
      exact hC
  · intro x hx
    apply hGX
    apply mem_sInter.mpr
    intro s hs
    rcases hGsub hs with hsCof | ⟨j, rfl⟩
    · exact mem_sInter.mp hx.1 s ⟨hs, hsCof⟩
    · exact mem_iInter.mp (mem_iInter.mp hx.2 j)
        (hJfin.mem_toFinset.mpr hs)

lemma ng_count_member_infinite [Infinite β] {A : β → Set ℕ}
    (hA : ngOneNegFin A) {X : Set ℕ} (hX : X ∈ ngCountFilter A) :
    X.Infinite := by
  obtain ⟨C, hC, J, hsub⟩ := ng_count_basic hA hX
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset J
  have hinf : ((⋂ j ∈ J, A j) \ A a).Infinite := hA J a ha
  have h : (((⋂ j ∈ J, A j) \ A a) \ Cᶜ).Infinite := hinf.sdiff hC
  exact h.mono (fun x (hx : x ∈ ((⋂ j ∈ J, A j) \ A a) \ Cᶜ) =>
    hsub ⟨by simpa using hx.2, hx.1.1⟩)

/-- 原文 §4：ω 上含余有限滤子的真、一致、非 Galvin 滤子。 -/
theorem ng_countable :
    ∃ F : Filter ℕ, F.NeBot ∧
      (∀ C : Set ℕ, Cᶜ.Finite → C ∈ F) ∧
      (∀ X ∈ F, #X = ℵ₀) ∧
      ¬ Galvin ℕ (Order.succ ℵ₀).ord.ToType F := by
  classical
  let β := (Order.succ ℵ₀).ord.ToType
  have hβ : #β = Order.succ #ℕ := by simp [β]
  have hβord : (#β).ord = typeLT β := by simp [β]
  have hαord : (#ℕ).ord = typeLT ℕ := by
    rw [Cardinal.mk_nat, Cardinal.ord_aleph0, Ordinal.type_nat_lt]
  obtain ⟨f, hf⟩ := exists_eventuallyDifferent ℕ β hαord hβ hβord
  let p : ℕ × ℕ ≃ ℕ := Nat.pairEquiv
  let A : β → Set ℕ := fun a => (range fun ξ => p (ξ, f a ξ))ᶜ
  have hA : ngOneNegFin A := by
    intro J a ha
    have h (j : J) : ∃ t : ℕ, ∀ ξ > t, f a ξ ≠ f j.val ξ :=
      hf (fun heq => ha (heq ▸ j.property))
    choose t ht using h
    let T := J.sup (fun j => if h : j ∈ J then t ⟨j, h⟩ else 0)
    have hsub : (range fun ξ : {ξ // T < ξ} => p (ξ.val, f a ξ.val)) ⊆
        (⋂ j ∈ J, A j) \ A a := by
      rintro _ ⟨⟨ξ, hξ⟩, rfl⟩
      refine ⟨?_, fun hmem => hmem ⟨ξ, rfl⟩⟩
      apply mem_iInter.mpr
      intro j
      apply mem_iInter.mpr
      intro hj hmem
      obtain ⟨ζ, hζ⟩ := hmem
      have heq : (ξ, f a ξ) = (ζ, f j ζ) := p.injective hζ.symm
      have hζ' : ξ = ζ := congrArg Prod.fst heq
      subst ζ
      have hT : t ⟨j, hj⟩ ≤ T := by
        have h := Finset.le_sup (s := J)
          (f := fun j => if h : j ∈ J then t ⟨j, h⟩ else 0) hj
        simpa [T, hj] using h
      exact ht ⟨j, hj⟩ ξ (hT.trans_lt hξ) (congrArg Prod.snd heq)
    refine Set.Infinite.mono hsub ?_
    haveI : Infinite {ξ // T < ξ} :=
      Infinite.of_injective (fun n : ℕ => ⟨T + 1 + n, by omega⟩)
        (fun m n h => by
          have := congrArg Subtype.val h; simp at this; omega)
    apply Set.infinite_range_of_injective
    intro ξ ζ heq
    have := p.injective heq
    exact Subtype.ext (congrArg Prod.fst this)
  haveI : Infinite β := Cardinal.infinite_iff.mpr (by
    rw [hβ]; exact (Order.le_succ _).trans_eq' (by simp))
  refine ⟨ngCountFilter A, ?_, ?_, ?_, ?_⟩
  · rw [Filter.neBot_iff]
    intro h
    have hin : (∅ : Set ℕ) ∈ ngCountFilter A :=
      h.symm ▸ (show ∅ ∈ (⊥ : Filter ℕ) by simp)
    exact (ng_count_member_infinite hA hin) (by simp)
  · intro C hC
    exact Filter.mem_generate_of_mem (Or.inl hC)
  · intro X hX
    have hinf := ng_count_member_infinite hA hX
    exact le_antisymm
      ((Cardinal.mk_le_mk_of_subset (Set.subset_univ X)).trans_eq
        (by rw [Cardinal.mk_univ, Cardinal.mk_nat]))
      (Cardinal.infinite_iff.mp hinf.to_subtype)
  · intro hg
    have hAmem : ∀ i, A i ∈ ngCountFilter A :=
      fun i => Filter.mem_generate_of_mem (Or.inr ⟨i, rfl⟩)
    obtain ⟨I, hI, hIin⟩ := hg A hAmem
    obtain ⟨C, hC, J, hsub⟩ := ng_count_basic hA hIin
    have ha : ∃ a ∈ I, a ∉ J := by
      by_contra! hall
      have hle := Cardinal.mk_le_mk_of_subset hall
      rw [hI, Cardinal.mk_nat] at hle
      have : #(J : Set β) < ℵ₀ :=
        Cardinal.mk_lt_aleph0_iff.mpr (Set.Finite.fintype J.finite_toSet).finite
      exact this.not_ge hle
    obtain ⟨a, haI, haJ⟩ := ha
    have hinf : ((⋂ j ∈ J, A j) \ A a).Infinite := hA J a haJ
    obtain ⟨x, hx, hxC⟩ := (hinf.sdiff hC).nonempty
    exact hx.2 (mem_iInter.mp
      (mem_iInter.mp (hsub ⟨by simpa using hxC, hx.1⟩) a) haI)

end CountableEndpoint

end Ng
