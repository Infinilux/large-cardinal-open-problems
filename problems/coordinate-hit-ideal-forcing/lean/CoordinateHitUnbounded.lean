module

public import CoordinateHitCone
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Choose

@[expose] public section
open Set Function Filter MeasureTheory
open scoped Topology
namespace Cieslak

local instance (n : ℕ) : TopologicalSpace (Fin n) := ⊥
local instance (n : ℕ) : DiscreteTopology (Fin n) := ⟨rfl⟩
variable {F : ℕ → ℕ}

theorem hi_ideal_mono {A B : Set (hi_X F)} (h : hi_Ideal B) (hAB : A ⊆ B) : hi_Ideal A :=
  ⟨h.choose, hAB.trans h.choose_spec⟩

theorem hi_ideal_empty (x : hi_X F) : hi_Ideal (∅ : Set (hi_X F)) :=
  ⟨fun _ => (⟨id,rfl,strictMono_id⟩,x),empty_subset _⟩

theorem hi_ideal_union {A B : Set (hi_X F)} (hA : hi_Ideal A) (hB : hi_Ideal B) :
    hi_Ideal (A ∪ B) := by
  obtain ⟨f,hf⟩ := hA
  obtain ⟨g,hg⟩ := hB
  refine ⟨fun i => if i % 2 = 0 then f (i/2) else g (i/2), ?_⟩
  rintro x (hx | hx)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp (hf hx)
    refine mem_iUnion.mpr ⟨2*i, ?_⟩
    simpa [Nat.mul_mod,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using hi
  · obtain ⟨i,hi⟩ := mem_iUnion.mp (hg hx)
    refine mem_iUnion.mpr ⟨2*i+1, ?_⟩
    have h₁ : (2*i+1) % 2 ≠ 0 := by omega
    have h₂ : (2*i+1)/2 = i := by omega
    simpa [h₁,h₂] using hi

theorem hi_ideal_iUnion {A : ℕ → Set (hi_X F)} (hA : ∀ n, hi_Ideal (A n)) :
    hi_Ideal (⋃ n, A n) := by
  classical
  choose f hf using hA
  refine ⟨fun i => f (Nat.unpair i).1 (Nat.unpair i).2, ?_⟩
  rintro x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  obtain ⟨m,hm⟩ := mem_iUnion.mp (hf n hn)
  exact mem_iUnion.mpr ⟨Nat.pair n m, by simpa only [Nat.unpair_pair] using hm⟩

/-- 生成集是可数个闭尾条件之并，每一闭尾条件本身理想小。 -/
def hi_Tail (I : hi_Part) (y : hi_X F) (N : ℕ) : Set (hi_X F) :=
  {x | ∀ n ≥ N, ∃ k ∈ Ico (I.a n) (I.a (n+1)), x k = y k}

theorem hi_tail_closed (I : hi_Part) (y : hi_X F) (N : ℕ) : IsClosed (hi_Tail I y N) := by
  have he : hi_Tail I y N = ⋂ (n : ℕ) (_ : N ≤ n), ⋃ k ∈ Ico (I.a n) (I.a (n+1)),
      {x : hi_X F | x k = y k} := by ext x; simp [hi_Tail]
  rw [he]
  refine isClosed_iInter fun n => isClosed_iInter fun _ => ?_
  exact (finite_Ico _ _).isClosed_biUnion fun k _ => isClosed_singleton.preimage (continuous_apply k)

theorem hi_tail_small (I : hi_Part) (y : hi_X F) (N : ℕ) : hi_Ideal (hi_Tail I y N) :=
  ⟨fun _ => (I,y),fun _ hx => mem_iUnion.mpr ⟨0,N,hx⟩⟩

theorem hi_closed_cover {A : Set (hi_X F)} (hA : hi_Ideal A) :
    ∃ K : ℕ → Set (hi_X F), (∀ n, IsClosed (K n) ∧ hi_Ideal (K n)) ∧ A ⊆ ⋃ n, K n := by
  obtain ⟨f,hf⟩ := hA
  let K n := hi_Tail (f (Nat.unpair n).1).1 (f (Nat.unpair n).1).2 (Nat.unpair n).2
  refine ⟨K,fun n => ⟨hi_tail_closed _ _ _,hi_tail_small _ _ _⟩,fun x hx => ?_⟩
  obtain ⟨i,N,hN⟩ := mem_iUnion.mp (hf hx)
  exact mem_iUnion.mpr ⟨Nat.pair i N,by simpa only [K,Nat.unpair_pair,hi_Tail,mem_ofPred_eq] using hN⟩

/-- Baire 空间的可数前缀圆柱基。 -/
abbrev hi_BWord := Σ n : ℕ, Fin n → ℕ
def hi_BCyl (w : hi_BWord) : Set (ℕ → ℕ) := {x | ∀ i : Fin w.1, x i.val = w.2 i}
theorem hi_bcyl_open (w : hi_BWord) : IsOpen (hi_BCyl w) := by
  let x (n : ℕ) := if h : n < w.1 then w.2 ⟨n,h⟩ else 0
  have he : hi_BCyl w = hi_Cyl w.1 x := by
    ext y
    constructor
    · intro h k hk; simpa only [x,dite_eq_left hk] using h ⟨k,hk⟩
    · intro h i; simpa only [x,dite_eq_left i.isLt] using h i.val i.isLt
  rw [he]; exact hi_cyl_open _ _

theorem hi_bcyl_refine {U : Set (ℕ → ℕ)} (hU : IsOpen U) {x} (hx : x ∈ U) :
    ∃ w : hi_BWord, x ∈ hi_BCyl w ∧ hi_BCyl w ⊆ U := by
  obtain ⟨m,_,hm⟩ := hi_cyl_refine hU hx 0
  exact ⟨⟨m,fun i => x i.val⟩,fun _ => rfl,fun y hy => hm (fun k hk => hy ⟨k,hk⟩)⟩

/-- 去掉图像小的基本开集之后，闭核每个非空相对开集的图像都正。 -/
theorem hi_positive_kernel {f : (ℕ → ℕ) → hi_X F} (hB : ¬ hi_Ideal (range f)) :
    ∃ C : Set (ℕ → ℕ), IsClosed C ∧ C.Nonempty ∧
      ∀ U : Set C, IsOpen U → U.Nonempty → ¬ hi_Ideal ((fun ξ : C => f ξ.val) '' U) := by
  classical
  let _ : Nonempty hi_BWord := ⟨⟨0,fun _ => 0⟩⟩
  obtain ⟨e,he⟩ := (countable_iff_exists_surjective (α := hi_BWord)).mp inferInstance
  let O : Set (ℕ → ℕ) := ⋃ i : ℕ, if hi_Ideal (f '' hi_BCyl (e i)) then hi_BCyl (e i) else ∅
  let C := Oᶜ
  have hO : IsOpen O := by
    apply isOpen_iUnion
    intro i
    split_ifs; exact hi_bcyl_open _; exact isOpen_empty
  have hOf : hi_Ideal (f '' O) := by
    simp only [O,image_iUnion]
    apply hi_ideal_iUnion
    intro i
    split_ifs with hi
    · exact hi
    · rw [image_empty]; exact hi_ideal_empty (f (fun _ => 0))
  have hC : C.Nonempty := by
    by_contra hn
    apply hB
    exact hi_ideal_mono hOf (by rintro _ ⟨x,rfl⟩; exact ⟨x,by by_contra h; exact hn ⟨x,h⟩,rfl⟩)
  refine ⟨C,hO.isClosed_compl,hC,fun U hU ⟨x,hx⟩ hsmall => ?_⟩
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨w,hw,hWV⟩ := hi_bcyl_refine hV hx
  have hs : hi_Ideal (f '' hi_BCyl w) := by
    apply hi_ideal_mono (hi_ideal_union hsmall hOf)
    rintro _ ⟨z,hz,rfl⟩
    by_cases hzo : z ∈ O
    · exact Or.inr ⟨z,hzo,rfl⟩
    · exact Or.inl ⟨⟨z,hzo⟩,hWV hz,rfl⟩
  obtain ⟨i,rfl⟩ := he w
  exact x.property (mem_iUnion.mpr ⟨i,by simpa only [ite_eq_left hs] using hw⟩)

/-- 闭核上任何理想小集合的原像为第一纲。 -/
theorem hi_kernel_meagre {C : Set (ℕ → ℕ)} {f : C → hi_X F} (hf : Continuous f)
    (hpos : ∀ U : Set C, IsOpen U → U.Nonempty → ¬ hi_Ideal (f '' U))
    {A : Set (hi_X F)} (hA : hi_Ideal A) : IsMeagre (f ⁻¹' A) := by
  obtain ⟨K,hK,hAK⟩ := hi_closed_cover hA
  have hn (n : ℕ) : IsNowhereDense (f ⁻¹' K n) := by
    apply (isClosed_isNowhereDense_iff_compl.mpr ⟨((hK n).1.preimage hf).isOpen_compl,?_⟩).2
    refine dense_iff_inter_open.mpr fun U hU hUne => ?_
    by_contra hn
    apply hpos U hU hUne
    exact hi_ideal_mono (hK n).2 (by rintro _ ⟨x,hx,rfl⟩; by_contra h; exact hn ⟨x,hx,h⟩)
  have hs : f ⁻¹' A ⊆ ⋃ n, f ⁻¹' K n := by
    rw [← preimage_iUnion]
    exact preimage_mono hAK
  exact (isMeagre_iUnion fun n => (hn n).isMeagre).mono hs

/-- 在闭核上，用互异新坐标使匹配目标连续稠密地发生。 -/
theorem hi_dense_match {C : Set (ℕ → ℕ)} (hC : C.Nonempty) {f : C → hi_X F}
    :
    ∃ y : hi_X F, ∀ m : ℕ, Dense {x : C | ∃ k ≥ m, f x k = y k} := by
  classical
  let _ : Nonempty hi_BWord := ⟨⟨0,fun _ => 0⟩⟩
  obtain ⟨e,he⟩ := (countable_iff_exists_surjective (α := hi_BWord)).mp inferInstance
  let W (n : ℕ) : Set C := Subtype.val ⁻¹' hi_BCyl (e (Nat.unpair n).1)
  let z (n : ℕ) : C := if h : (W n : Set C).Nonempty then ⟨h.choose.val,h.choose.property⟩
    else ⟨hC.choose,hC.choose_spec⟩
  let k : ℕ → ℕ := Nat.rec (Nat.unpair 0).2 fun n a => max (a+1) (Nat.unpair (n+1)).2
  have hk : StrictMono k := strictMono_nat_of_lt_succ fun n =>
    (Nat.lt_succ_self _).trans_le (le_max_left ..)
  have hk' (n : ℕ) : (Nat.unpair n).2 ≤ k n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right ..
  let y (i : ℕ) : Fin (F i) :=
    @dite (Fin (F i)) (∃ n : ℕ, k n = i) (Classical.propDecidable _)
      (fun h => f (z (Classical.choose h)) i) (fun _ => f (z 0) i)
  have hy (n : ℕ) : y (k n) = f (z n) (k n) := by
    have h : ∃ m : ℕ, k m = k n := ⟨n,rfl⟩
    dsimp only [y]
    rw [dite_eq_left h,show Classical.choose h = n from hk.injective (Classical.choose_spec h)]
  refine ⟨y,fun m => dense_iff_inter_open.mpr fun U hU ⟨x,hx⟩ => ?_⟩
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨w,hw,hwV⟩ := hi_bcyl_refine hV hx
  obtain ⟨i,rfl⟩ := he w
  let n := Nat.pair i m
  have hn : Nat.unpair n = (i,m) := Nat.unpair_pair _ _
  have hz : z n ∈ W n := by
    have hne : (W n : Set C).Nonempty := ⟨x,by simpa [W,hn] using hw⟩
    simpa only [z,dite_eq_left hne] using hne.choose_spec
  exact ⟨z n,hwV (by simpa [W,hn] using hz),k n,by simpa [hn] using hk' n,(hy n).symm⟩

/-- 命中无穷多个坐标的 Gδ 集。 -/
def hi_InfHit (y : hi_X F) : Set (hi_X F) := {x | ∀ m, ∃ k ≥ m, x k = y k}
theorem hi_infhit_borel (y : hi_X F) : @MeasurableSet _ (borel (hi_X F)) (hi_InfHit y) := by
  let _ : MeasurableSpace (hi_X F) := borel (hi_X F)
  let _ : BorelSpace (hi_X F) := ⟨rfl⟩
  have he : hi_InfHit y = ⋂ m : ℕ, ⋃ k ≥ m, {x : hi_X F | x k = y k} := by ext x; simp [hi_InfHit]
  rw [he]
  refine MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => ?_
  change MeasurableSet ((fun x : hi_X F => x k) ⁻¹' {y k})
  exact ((isOpen_discrete _).preimage (continuous_apply k)).measurableSet

/-- 任一正 Borel 条件有与某固定目标无穷命中的正细化。 -/
theorem hi_positive_infhit (hF : ∀ n, 0 < F n) {B : Set (hi_X F)}
    (hB : @MeasurableSet _ (borel (hi_X F)) B) (hp : ¬ hi_Ideal B) :
    ∃ y : hi_X F, ¬ hi_Ideal (B ∩ hi_InfHit y) := by
  classical
  let _ : MeasurableSpace (hi_X F) := borel (hi_X F)
  let _ : BorelSpace (hi_X F) := ⟨rfl⟩
  obtain ⟨β,t,hβ,f,hf,hfB⟩ := analyticSet_iff_exists_polishSpace_range.mp (hB.analyticSet : AnalyticSet B)
  let _ := t
  let _ := hβ
  have hn : B.Nonempty := by
    by_contra hn
    exact hp ((not_nonempty_iff_eq_empty.mp hn).symm ▸ hi_ideal_empty (fun n => ⟨0,hF n⟩))
  obtain ⟨x,hx⟩ := hn
  obtain ⟨v,hv⟩ := hfB.symm ▸ hx
  let _ : Nonempty β := ⟨v⟩
  obtain ⟨s,hs,hsurj⟩ := PolishSpace.exists_nat_nat_continuous_surjective β
  let f' := f ∘ s
  have hf' : Continuous f' := hf.comp hs
  have hf'B : range f' = B := by rw [range_comp, hsurj.range_eq, image_univ, hfB]
  obtain ⟨C,hC,hne,hpos⟩ := hi_positive_kernel (f := f') (hf'B.symm ▸ hp)
  let _ : PolishSpace C := hC.polishSpace
  let _ : Nonempty C := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let g (x : C) := f' x.val
  have hg : Continuous g := hf'.comp continuous_subtype_val
  obtain ⟨y,hy⟩ := hi_dense_match (f := g) hne
  refine ⟨y,fun hsmall => ?_⟩
  have hm := hi_kernel_meagre hg hpos hsmall
  let V (m : ℕ) : Set C := {x | ∃ k ≥ m, g x k = y k}
  have hv (m : ℕ) : IsOpen (V m) := by
    have he : V m = ⋃ k ≥ m, {x : C | g x k = y k} := by ext x; simp [V]
    rw [he]
    refine isOpen_iUnion fun k => isOpen_iUnion fun _ => ?_
    change IsOpen ((fun x : C => g x k) ⁻¹' {y k})
    exact (isOpen_discrete _).preimage ((continuous_apply k).comp hg)
  have he : g ⁻¹' (B ∩ hi_InfHit y) = ⋂ m, V m := by
    ext x
    have hb : g x ∈ B := hf'B ▸ ⟨x.val,rfl⟩
    simp [V,hi_InfHit,hb]
  exact not_isMeagre_of_mem_residual (countable_iInter_mem.mpr fun m =>
    residual_of_dense_open (hv m) (hy m)) (he ▸ hm)

/-- 给定比较函数的事件（作为环境空间的真实子集）。 -/
def hi_Dom {A : Set (hi_X F)} (r : A → ℕ → ℕ) (g : ℕ → ℕ) : Set (hi_X F) :=
  Subtype.val '' {x : A | ∀ᶠ n in atTop, r x n ≤ g n}

/-- 纸稿定理 1：每个正 Borel 条件都有正细化和实际 Borel 实数读名；
    任一地面比较函数的最终支配事件均为原理想中的 Borel 集，即商中的零元。 -/
theorem hi_no_bounding (hF : ∀ n, 0 < F n) {B : Set (hi_X F)}
    (hB : @MeasurableSet _ (borel (hi_X F)) B) (hp : ¬ hi_Ideal B) :
    ∃ A : Set (hi_X F), A ⊆ B ∧ @MeasurableSet _ (borel (hi_X F)) A ∧ ¬ hi_Ideal A ∧
      ∃ r : A → ℕ → ℕ, @Measurable _ _ (borel A) (borel (ℕ → ℕ)) r ∧
        ∀ g : ℕ → ℕ, @MeasurableSet _ (borel (hi_X F)) (hi_Dom r g) ∧ hi_Ideal (hi_Dom r g) := by
  classical
  let _ : MeasurableSpace (hi_X F) := borel (hi_X F)
  let _ : BorelSpace (hi_X F) := ⟨rfl⟩
  obtain ⟨y,hy⟩ := hi_positive_infhit hF hB hp
  let A := B ∩ hi_InfHit y
  have hA : MeasurableSet A := hB.inter (hi_infhit_borel y)
  have hhit (x : A) (n : ℕ) : ∃ k, n ≤ k ∧ x.val k = y k := x.property.2 n
  let r (x : A) (n : ℕ) := Nat.find (hhit x n)
  have hr (x : A) (n : ℕ) : n ≤ r x n ∧ x.val (r x n) = y (r x n) := Nat.find_spec (hhit x n)
  have hm : Measurable r := measurable_pi_iff.mpr fun n => by
    apply measurable_find
    intro k
    by_cases hk : n ≤ k
    · have he : {x : A | n ≤ k ∧ x.val k = y k} = (fun x : A => x.val k) ⁻¹' {y k} := by ext x; simp [hk]
      rw [he]
      exact ((isOpen_discrete _).preimage ((continuous_apply k).comp continuous_subtype_val)).measurableSet
    · have he : {x : A | n ≤ k ∧ x.val k = y k} = ∅ := by ext x; simp [hk]
      rw [he]; exact MeasurableSet.empty
  refine ⟨A,inter_subset_left,hA,hy,r,?_,fun g => ?_⟩
  · rw [← BorelSpace.measurable_eq (α := A),← BorelSpace.measurable_eq (α := ℕ → ℕ)]
    exact hm
  · constructor
    · apply (MeasurableEmbedding.subtype_coe hA).measurableSet_image.mpr
      have he : {x : A | ∀ᶠ n in atTop, r x n ≤ g n} =
          ⋃ N : ℕ, ⋂ n ≥ N, {x : A | r x n ≤ g n} := by ext x; simp [eventually_atTop]
      rw [he]
      exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
        MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_iff.mp hm n) measurable_const
    · -- 若读名被 g 支配，则 x 必命中由 g 决定的每个足够晚的区间。
      let a : ℕ → ℕ := Nat.rec 0 fun _ p => max (p+1) (g p+1)
      let I : hi_Part := ⟨a,rfl,strictMono_nat_of_lt_succ fun _ => (Nat.lt_succ_self _).trans_le (le_max_left ..)⟩
      refine ⟨fun _ => (I,y), ?_⟩
      rintro x ⟨z,hzg,rfl⟩
      obtain ⟨N,hN⟩ := eventually_atTop.mp hzg
      refine mem_iUnion.mpr ⟨0,N,fun n hn => ?_⟩
      let k := r z (a n)
      have hk₁ : a n ≤ k := (hr z (a n)).1
      have hk₂ : k ≤ g (a n) := hN (a n) (hn.trans (I.le_a n))
      have hk₃ : k < a (n+1) := (Nat.lt_succ_of_le hk₂).trans_le (le_max_right ..)
      exact ⟨k,⟨hk₁,hk₃⟩,(hr z (a n)).2⟩

/-- 源问题指定的 B_*：每个固定数值只出现有限多次。 -/
def hi_BStar (F : ℕ → ℕ) : Set (hi_X F) :=
  {x | ∀ m : ℕ, ∀ᶠ n in atTop, m ≤ (x n).val}

theorem hi_bstar_iff (x : hi_X F) :
    x ∈ hi_BStar F ↔ ∀ m : ℕ, ∀ᶠ n in atTop, (x n).val ≠ m := by
  constructor
  · intro h m
    exact (h (m+1)).mono fun n hn => by omega
  · intro h m
    have he : ∀ᶠ n in atTop, ∀ i : Fin m, (x n).val ≠ i.val :=
      eventually_all.mpr fun i => h i.val
    exact he.mono fun n hn => le_of_not_gt fun hlt => hn ⟨(x n).val,hlt⟩ rfl

theorem hi_bstar_borel : @MeasurableSet _ (borel (hi_X F)) (hi_BStar F) := by
  let _ : MeasurableSpace (hi_X F) := borel (hi_X F)
  let _ : BorelSpace (hi_X F) := ⟨rfl⟩
  have he : hi_BStar F = ⋂ m : ℕ, ⋃ N : ℕ, ⋂ n ≥ N, {x : hi_X F | m ≤ (x n).val} := by
    ext x; simp [hi_BStar,eventually_atTop]
  rw [he]
  refine MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => ?_
  change MeasurableSet ((fun x : hi_X F => x n) ⁻¹' {i | _ ≤ i.val})
  exact ((isOpen_discrete _).preimage (continuous_apply n)).measurableSet

/-- F 趋于无穷时，选每个足够晚坐标的两个最大值，得到包含于 B_* 的紧正集。 -/
theorem hi_bstar_positive (hF : ∀ n, 0 < F n) (hInf : Tendsto F atTop atTop) :
    ¬ hi_Ideal (hi_BStar F) := by
  classical
  let S (n : ℕ) : Finset (Fin (F n)) := if h : 2 ≤ F n then
    {⟨F n-2,by omega⟩,⟨F n-1,by omega⟩} else {⟨0,hF n⟩}
  have hS (n : ℕ) : (S n).Nonempty := by
    dsimp [S]; split_ifs <;> simp
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hInf.eventually_ge_atTop 2)
  have h2 (n : ℕ) (hn : b ≤ n) : (S n).card = 2 := by
    dsimp [S]; rw [dite_eq_left (hb n hn)]
    have hne : (⟨F n-2,by have := hb n hn; omega⟩ : Fin (F n)) ≠ ⟨F n-1,by have := hb n hn; omega⟩ :=
      fun he => by
        have hv := congrArg Fin.val he
        change F n - 2 = F n - 1 at hv
        have := hb n hn; omega
    simp [hne,Finset.card_insert_of_notMem]
  have hK : {x : hi_X F | ∀ n, x n ∈ S n} ⊆ hi_BStar F := by
    intro x hx m
    refine (hInf.eventually_ge_atTop (m+2)).mono fun n hn => ?_
    have hk : 2 ≤ F n := by omega
    have hx' := hx n
    dsimp [S] at hx'
    rw [dite_eq_left hk,Finset.mem_insert,Finset.mem_singleton] at hx'
    rcases hx' with h | h
    · have he := congrArg Fin.val h
      change (x n).val = F n - 2 at he
      omega
    · have he := congrArg Fin.val h
      change (x n).val = F n - 1 at he
      omega
  exact fun h => (hi_ambient_positive hS h2).2 (hi_ideal_mono h hK)

theorem hi_bstar_bounded {M : ℕ} (hF : ∀ n, F n ≤ M) : hi_BStar F = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨n,hn⟩ := (hx M).exists
  exact (not_le_of_gt (x n).isLt) ((hF n).trans hn)

end Cieslak
