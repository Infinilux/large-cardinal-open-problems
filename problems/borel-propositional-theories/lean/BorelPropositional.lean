module

public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Choose
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Hanson
universe u

/-- 实标签有限命题语法，不按逻辑等价识别公式。 -/
inductive bp_Formula (X : Type u) where
  | var : X → bp_Formula X
  | neg : bp_Formula X → bp_Formula X
  | conj : bp_Formula X → bp_Formula X → bp_Formula X
  | disj : bp_Formula X → bp_Formula X → bp_Formula X

variable {X : Type u}
def bp_eval (f : X → Bool) : bp_Formula X → Bool
  | .var x => f x
  | .neg p => !(bp_eval f p)
  | .conj p q => bp_eval f p && bp_eval f q
  | .disj p q => bp_eval f p || bp_eval f q

def bp_Models (f : X → Bool) (T : Set (bp_Formula X)) : Prop :=
  ∀ p ∈ T, bp_eval f p = true
def bp_FiniteSat (T : Set (bp_Formula X)) : Prop :=
  ∀ U : Finset (bp_Formula X), (↑U : Set (bp_Formula X)) ⊆ T → ∃ f, bp_Models f (↑U : Set (bp_Formula X))

theorem bp_cont_eval (p : bp_Formula X) : Continuous (fun f : X → Bool => bp_eval f p) := by
  induction p with
  | var x => exact continuous_apply x
  | neg p hp => exact (continuous_of_discreteTopology (f := Bool.not)).comp hp
  | conj p q hp hq => exact (continuous_of_discreteTopology (f := fun x : Bool × Bool => x.1 && x.2)).comp (hp.prodMk hq)
  | disj p q hp hq => exact (continuous_of_discreteTopology (f := fun x : Bool × Bool => x.1 || x.2)).comp (hp.prodMk hq)

/-- 任意多变量的命题紧致性，由实际紧布尔乘积的有限交性质。 -/
theorem bp_compactness {T : Set (bp_Formula X)} (h : bp_FiniteSat T) : ∃ f, bp_Models f T := by
  classical
  let C (p : T) := {f : X → Bool | bp_eval f p.val = true}
  have hC (p : T) : IsClosed (C p) := isClosed_singleton.preimage (bp_cont_eval p.val)
  have hfin (U : Finset T) : (⋂ p ∈ U, C p).Nonempty := by
    obtain ⟨f,hf⟩ := h (U.image Subtype.val) (by intro p hp; obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp; exact q.property)
    exact ⟨f,mem_iInter₂.mpr fun p hp => hf p.val (Finset.mem_image.mpr ⟨p,hp,rfl⟩)⟩
  obtain ⟨f,hf⟩ := CompactSpace.iInter_nonempty hC hfin
  exact ⟨f,fun p hp => mem_iInter.mp hf ⟨p,hp⟩⟩

def bp_Truth (f : X → Bool) : Set X := {x | f x = true}
def bp_Ext (T : Set (bp_Formula X)) (B N : Set X) : Set (bp_Formula X) :=
  T ∪ bp_Formula.var '' (B \ N) ∪ (fun r => bp_Formula.neg (.var r)) '' (B ∪ N)ᶜ

/-- 给定异常集之外精确指定每个变量，不约束异常集内的变量。 -/
theorem bp_ext_iff (f : X → Bool) (T : Set (bp_Formula X)) (B N : Set X) :
    bp_Models f (bp_Ext T B N) ↔ bp_Models f T ∧ ∀ x ∉ N, (x ∈ bp_Truth f ↔ x ∈ B) := by
  classical
  constructor
  · intro h
    refine ⟨fun p hp => h p (Or.inl (Or.inl hp)),fun x hx => ?_⟩
    constructor
    · intro hf
      by_contra hn
      have hh := h (.neg (.var x)) (Or.inr ⟨x,by simp [hn,hx],rfl⟩)
      change !(f x) = true at hh
      change f x = true at hf
      simp [hf] at hh
    · intro hB
      exact h (.var x) (Or.inl (Or.inr ⟨x,⟨hB,hx⟩,rfl⟩))
  · rintro ⟨h,hN⟩ p ((hp | ⟨x,⟨hx,hn⟩,rfl⟩) | ⟨x,hx,rfl⟩)
    · exact h p hp
    · exact (hN x hn).mpr hx
    · have hn : x ∉ N := fun h => hx (Or.inr h)
      have hb : x ∉ B := fun h => hx (Or.inl h)
      have hf : f x ≠ true := fun he => hb ((hN x hn).mp he)
      cases he : f x <;> simp [bp_eval,he] at hf ⊢

/-- 将第一纲集合扩大为可数闭稀疏覆盖。 -/
theorem bp_meager_cover (A : Set ℝ) (hA : IsMeagre A) :
    ∃ N : Set ℝ, A ⊆ N ∧ IsMeagre N ∧ MeasurableSet N ∧
      ∃ C : ℕ → Set ℝ, (∀ n, IsClosed (C n) ∧ IsNowhereDense (C n)) ∧ N = ⋃ n, C n := by
  obtain ⟨S,hS,hSc,hAS⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hA
  obtain ⟨d,hd⟩ := (hSc.insert ∅).exists_eq_range ⟨∅,mem_insert _ _⟩
  let C n := closure (d n)
  have hc (n : ℕ) : IsClosed (C n) ∧ IsNowhereDense (C n) := by
    refine ⟨isClosed_closure,?_⟩
    have h : d n ∈ insert ∅ S := hd ▸ mem_range_self n
    rcases h with h | h
    · simp [C,h,isNowhereDense_empty]
    · exact (hS _ h).closure
  refine ⟨⋃ n, C n, ?_,isMeagre_iUnion (fun n => (hc n).2.isMeagre),
    MeasurableSet.iUnion (fun n => (hc n).1.measurableSet),C,hc,rfl⟩
  intro x hx
  obtain ⟨E,hE,hxE⟩ := hAS hx
  obtain ⟨n,rfl⟩ : E ∈ range d := hd ▸ mem_insert_of_mem ∅ hE
  exact mem_iUnion.mpr ⟨n,subset_closure hxE⟩

/-- 零测集扩大为 Borel 零测 Gδ，来自实际 Lebesgue 外正则性。 -/
theorem bp_null_cover (A : Set ℝ) (hA : volume A = 0) :
    ∃ N : Set ℝ, A ⊆ N ∧ volume N = 0 ∧ IsGδ N := by
  obtain ⟨u,_,hu,ht⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
  choose U hAU hU hμ using fun n => A.exists_isOpen_lt_of_lt (μ := volume) (u n) (hA ▸ (hu n).1)
  let N := ⋂ n, U n
  refine ⟨N,subset_iInter hAU,le_antisymm ?_ bot_le,IsGδ.iInter_of_isOpen hU⟩
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht
    (fun n => (measure_mono (iInter_subset U n)).trans (hμ n).le)

theorem bp_baire_exception (T : Set (bp_Formula ℝ)) :
    (∃ f, bp_Models f T ∧ BaireMeasurableSet (bp_Truth f)) ↔
      ∃ B N : Set ℝ, IsOpen B ∧ IsMeagre N ∧
        (∃ C : ℕ → Set ℝ, (∀ n, IsClosed (C n) ∧ IsNowhereDense (C n)) ∧ N = ⋃ n, C n) ∧
        bp_FiniteSat (bp_Ext T B N) := by
  constructor
  · rintro ⟨f,hf,hreg⟩
    obtain ⟨B,hB,he⟩ := hreg.residualEq_isOpen
    have hmeager : IsMeagre {x | ¬ (x ∈ bp_Truth f ↔ x ∈ B)} :=
      Filter.mem_of_superset (eventuallyEqSet_iff.mp he) (fun x hx => by simpa using hx)
    obtain ⟨N,hN,hm,_,hC⟩ := bp_meager_cover _ hmeager
    refine ⟨B,N,hB,hm,hC,fun U hU => ⟨f,fun p hp => ?_⟩⟩
    exact ((bp_ext_iff f T B N).mpr ⟨hf,fun x hx => by
      by_contra hn; exact hx (hN hn)⟩) p (hU hp)
  · rintro ⟨B,N,hB,hm,_,hs⟩
    obtain ⟨f,hf⟩ := bp_compactness hs
    obtain ⟨hT,hN⟩ := (bp_ext_iff f T B N).mp hf
    refine ⟨f,hT,hB.baireMeasurableSet.congr ?_⟩
    exact Filter.mem_of_superset hm (fun x hx => (hN x hx).symm)

theorem bp_null_exception (T : Set (bp_Formula ℝ)) :
    (∃ f, bp_Models f T ∧ NullMeasurableSet (bp_Truth f) volume) ↔
      ∃ B N : Set ℝ, MeasurableSet B ∧ volume N = 0 ∧ IsGδ N ∧
        bp_FiniteSat (bp_Ext T B N) := by
  constructor
  · rintro ⟨f,hf,hreg⟩
    obtain ⟨B,hSB,hB,he⟩ := hreg.exists_measurable_superset_ae_eq
    have hn : volume (B \ bp_Truth f) = 0 := (ae_eq_set.mp he).1
    obtain ⟨N,hN,hN0,hG⟩ := bp_null_cover _ hn
    refine ⟨B,N,hB,hN0,hG,fun U hU => ⟨f,fun p hp => ?_⟩⟩
    exact ((bp_ext_iff f T B N).mpr ⟨hf,fun x hx => ⟨fun hx => hSB hx,fun hb => by
      by_contra hn; exact hx (hN ⟨hb,hn⟩)⟩⟩) p (hU hp)
  · rintro ⟨B,N,hB,hN,hG,hs⟩
    obtain ⟨f,hf⟩ := bp_compactness hs
    obtain ⟨hT,hN'⟩ := (bp_ext_iff f T B N).mp hf
    have he : ∀ᵐ x ∂volume, x ∉ N := by rw [ae_iff]; simpa using hN
    exact ⟨f,hT,hB.nullMeasurableSet.congr (Filter.mem_of_superset he (fun x hx => (hN' x hx).symm))⟩

/-- 固定实数稠密子群及它的奇剩余类。 -/
noncomputable def bp_K : AddSubgroup ℝ := AddSubgroup.closure {2,Real.sqrt 2}
noncomputable def bp_G : AddSubgroup ℝ := AddSubgroup.closure {1,Real.sqrt 2}
theorem bp_two : (2 : ℝ) ∈ bp_K := AddSubgroup.subset_closure (by simp)
theorem bp_oneG : (1 : ℝ) ∈ bp_G := AddSubgroup.subset_closure (by simp)
theorem bp_K_le_G : bp_K ≤ bp_G := by
  apply (AddSubgroup.closure_le bp_G).mpr
  intro x hx
  rcases (mem_insert_iff.mp hx) with rfl | hx
  · rw [show (2 : ℝ) = 1+1 by norm_num]; exact bp_G.add_mem bp_oneG bp_oneG
  · exact AddSubgroup.subset_closure (Or.inr hx)

theorem bp_G_countable : (bp_G : Set ℝ).Countable := by
  have he : (bp_G : Set ℝ) = range (fun p : ℤ × ℤ => p.1 • (1 : ℝ) + p.2 • Real.sqrt 2) := by
    ext x
    exact AddSubgroup.mem_closure_pair.trans ⟨fun ⟨m,n,h⟩ => ⟨(m,n),h⟩,fun ⟨⟨m,n⟩,h⟩ => ⟨m,n,h⟩⟩
  rw [he]; exact countable_range _
theorem bp_K_dense : Dense (bp_K : Set ℝ) := by
  rw [bp_K,pair_comm,dense_addSubgroupClosure_pair_iff]
  simpa using (irrational_div_natCast_iff (x := √2) (n := 2)).mpr ⟨by decide,irrational_sqrt_two⟩

theorem bp_one_not_K : (1 : ℝ) ∉ bp_K := by
  intro h
  obtain ⟨m,n,he⟩ := AddSubgroup.mem_closure_pair.mp h
  simp only [zsmul_eq_mul] at he
  by_cases hn : n = 0
  · subst n
    simp only [Int.cast_zero,zero_mul,add_zero] at he
    have he' : m * 2 = 1 := by exact_mod_cast he
    omega
  · apply irrational_sqrt_two.ne_rational (1-2*m) n
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    push_cast
    apply (eq_div_iff hnr).mpr
    linarith

/-- 两个 K-陪集由商群上的无不动点二阶平移交替着色。 -/
theorem bp_global_color : ∃ f : ℝ → Bool, ∀ x y : ℝ, y-x-1 ∈ bp_K → f x ≠ f y := by
  classical
  let Q := ℝ ⧸ bp_K
  let q := QuotientAddGroup.mk' bp_K
  let t : Q := q 1
  have ht : t ≠ 0 := fun h => bp_one_not_K ((QuotientAddGroup.eq_zero_iff _).mp h)
  have htt : t+t = 0 := by
    change q 1 + q 1 = 0
    rw [← map_add]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    rw [show (1 : ℝ) + 1 = 2 by norm_num]
    exact bp_two
  let c (z : Q) : Bool := decide (WellOrderingRel z (z+t))
  refine ⟨fun x => c (q x),fun x y h => ?_⟩
  have hz : q y - q x - t = 0 := by
    rw [← map_sub,← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr h
  have hy : q y = q x+t := by
    exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp hz)).trans (add_comm _ _)
  have he : q x + t + t = q x := by rw [add_assoc,htt,add_zero]
  have hne : q x ≠ q x+t := fun h => ht (add_left_cancel (show q x+t = q x+0 by simpa using h.symm))
  rcases trichotomous_of WellOrderingRel (q x) (q x+t) with h | h | h
  · have h' := asymm_of WellOrderingRel h
    change c (q x) ≠ c (q y)
    simp [c,hy,he,h,h']
  · exact False.elim (hne h)
  · have h' := asymm_of WellOrderingRel h
    change c (q x) ≠ c (q y)
    simp [c,hy,he,h,h']

/-- 固定的四叶语法：两变量不等价，并保留两次变量出现。 -/
def bp_neq (x y : ℝ) : bp_Formula ℝ :=
  .conj (.disj (.var x) (.var y)) (.neg (.conj (.var x) (.var y)))
theorem bp_eval_neq (f : ℝ → Bool) (x y : ℝ) : bp_eval f (bp_neq x y) = true ↔ f x ≠ f y := by
  cases hx : f x <;> cases hy : f y <;> simp [bp_neq,bp_eval,hx,hy]

def bp_Edge (S : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ S ∧ p.2 ∈ S ∧ p.2-p.1-1 ∈ bp_K}
/-- 关系的固定四叶语法和实际 Borel 代码。 -/
def bp_relTheory (R : Set (ℝ × ℝ)) : Set (bp_Formula ℝ) :=
  (fun p : ℝ × ℝ => bp_neq p.1 p.2) '' R
def bp_relCode (R : Set (ℝ × ℝ)) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | (p.1,p.2.1) ∈ R ∧ p.2.2.1 = p.1 ∧ p.2.2.2 = p.2.1}
theorem bp_relCode_borel {R : Set (ℝ × ℝ)} (hR : MeasurableSet R) :
    MeasurableSet (bp_relCode R) := by
  change MeasurableSet (((fun p : ℝ × ℝ × ℝ × ℝ => (p.1,p.2.1)) ⁻¹' R) ∩
    ({p | p.2.2.1 = p.1} ∩ {p | p.2.2.2 = p.2.1}))
  refine (hR.preimage (measurable_fst.prodMk measurable_snd.fst)).inter ?_
  exact (measurableSet_eq_fun measurable_snd.snd.fst measurable_fst).inter
    (measurableSet_eq_fun measurable_snd.snd.snd measurable_snd.fst)
theorem bp_relCode_exact (R : Set (ℝ × ℝ)) :
    bp_relTheory R =
      (fun p : ℝ × ℝ × ℝ × ℝ => bp_Formula.conj (.disj (.var p.1) (.var p.2.1))
        (.neg (.conj (.var p.2.2.1) (.var p.2.2.2)))) '' bp_relCode R := by
  ext q
  constructor
  · rintro ⟨⟨x,y⟩,h,rfl⟩; exact ⟨(x,y,x,y),⟨h,rfl,rfl⟩,rfl⟩
  · rintro ⟨⟨x,y,z,w⟩,⟨h,hzx,hwy⟩,rfl⟩
    change z = x at hzx; change w = y at hwy; subst z; subst w
    exact ⟨(x,y),h,rfl⟩

def bp_Theory (S : Set ℝ) : Set (bp_Formula ℝ) := bp_relTheory (bp_Edge S)
def bp_Code (S : Set ℝ) : Set (ℝ × ℝ × ℝ × ℝ) := bp_relCode (bp_Edge S)

theorem bp_edge_borel {S : Set ℝ} (hS : MeasurableSet S) : MeasurableSet (bp_Edge S) := by
  have hk : MeasurableSet (bp_K : Set ℝ) := (bp_G_countable.mono bp_K_le_G).measurableSet
  exact (hS.preimage measurable_fst).inter ((hS.preimage measurable_snd).inter
    (hk.preimage ((measurable_snd.sub measurable_fst).sub measurable_const)))

/-- 对于参数域的不等约束，通用四叶语法直接给出 Borel 代码。 -/
theorem bp_code_borel {S : Set ℝ} (hS : MeasurableSet S) : MeasurableSet (bp_Code S) :=
  bp_relCode_borel (bp_edge_borel hS)

theorem bp_code_exact (S : Set ℝ) :
    bp_Theory S =
      (fun p : ℝ × ℝ × ℝ × ℝ => bp_Formula.conj (.disj (.var p.1) (.var p.2.1))
        (.neg (.conj (.var p.2.2.1) (.var p.2.2.2)))) '' bp_Code S :=
  bp_relCode_exact (bp_Edge S)

theorem bp_models_ineq_iff (S : Set ℝ) (f : ℝ → Bool) :
    bp_Models f (bp_Theory S) ↔ ∀ x ∈ S, ∀ y ∈ S, y-x-1 ∈ bp_K → f x ≠ f y := by
  constructor
  · intro h x hx y hy hk
    exact (bp_eval_neq f x y).mp (h _ ⟨(x,y),⟨hx,hy,hk⟩,rfl⟩)
  · rintro h _ ⟨⟨x,y⟩,⟨hx,hy,hk⟩,rfl⟩
    exact (bp_eval_neq f x y).mpr (h x hx y hy hk)

theorem bp_consistent (S : Set ℝ) : ∃ f, bp_Models f (bp_Theory S) := by
  obtain ⟨f,hf⟩ := bp_global_color
  exact ⟨f,(bp_models_ineq_iff S f).mpr fun x _ y _ => hf x y⟩

/-- 稠密子群不变的 Baire 集，要么第一纲要么余第一纲。 -/
theorem bp_category_zero_one (A : Set ℝ) (hA : BaireMeasurableSet A)
    (h : ∀ k ∈ bp_K, (fun x : ℝ => x+k) ⁻¹' A = A) :
    IsMeagre A ∨ IsMeagre Aᶜ := by
  classical
  obtain ⟨U,hU,he⟩ := hA.residualEq_isOpen
  by_cases hUne : U.Nonempty
  · right
    have hm : IsMeagre (U \ A) := Filter.mem_of_superset he (fun x hx h => h.2 (hx.mpr h.1))
    have hT (k : bp_K) : IsMeagre ((fun x : ℝ => x+k.val) ⁻¹' U \ A) := by
      rw [← h k.val k.property,← preimage_sdiff]
      exact hm.preimage_of_isOpenMap (Homeomorph.addRight k.val).continuous (Homeomorph.addRight k.val).isOpenMap
    let _ : Countable bp_K := bp_G_countable.mono bp_K_le_G
    refine (isMeagre_iUnion hT).mono fun x hx => ?_
    have H : IsOpen ((fun k : ℝ => x+k) ⁻¹' U) := hU.preimage (continuous_const.add continuous_id)
    obtain ⟨u,hu⟩ := hUne
    obtain ⟨k,hk,hkU⟩ := bp_K_dense.exists_mem_open H ⟨u-x,by simpa [add_sub_cancel] using hu⟩
    exact mem_iUnion.mpr ⟨⟨k,hk⟩,hkU,hx⟩
  · left
    exact Filter.mem_of_superset he (fun x hx ha => hUne ⟨x,hx.mp ha⟩)

/-- 构造 G 不变的 Borel 零测余第一纲集。 -/
theorem bp_null_comeager :
    ∃ C : Set ℝ, MeasurableSet C ∧ volume C = 0 ∧ C ∈ residual ℝ ∧
      ∀ g ∈ bp_G, (fun x : ℝ => x+g) ⁻¹' C = C := by
  have hQ : volume (range ((↑) : ℚ → ℝ)) = 0 := (countable_range _).measure_zero _
  obtain ⟨N,hQN,hN,hG⟩ := bp_null_cover _ hQ
  obtain ⟨U,hU,hNU⟩ := hG.eq_iInter_nat
  have hDense (n : ℕ) : Dense (U n) := Rat.isDenseEmbedding_coe_real.dense.mono
    (hQN.trans (hNU ▸ iInter_subset U n))
  have hres : N ∈ residual ℝ := hNU.symm ▸ countable_iInter_mem.mpr (fun n => residual_of_dense_open (hU n) (hDense n))
  let _ : Countable bp_G := bp_G_countable
  let C := ⋂ g : bp_G, (fun x : ℝ => x+g.val) ⁻¹' N
  refine ⟨C,MeasurableSet.iInter (fun g => hG.measurableSet.preimage (by fun_prop)),
    measure_mono_null (by intro x hx; have := mem_iInter.mp hx (0 : bp_G); simpa using this) hN,
    countable_iInter_mem.mpr (fun g => tendsto_residual_of_isOpenMap (Homeomorph.addRight g.val).continuous
      (Homeomorph.addRight g.val).isOpenMap hres),fun g hg => ?_⟩
  ext x; simp only [C,mem_preimage,mem_iInter]
  constructor
  · intro hx k
    have h := hx ⟨k.val-g,bp_G.sub_mem k.property hg⟩
    simpa [add_assoc] using h
  · intro hx k
    simpa only [add_assoc] using hx ⟨g+k.val,bp_G.add_mem hg k.property⟩

/-- 正则性反例中的两个色类，分别在偶子群下不变、奇平移下交换。 -/
theorem bp_color_invariance {S : Set ℝ} (hS : ∀ g ∈ bp_G, (fun x : ℝ => x+g) ⁻¹' S = S)
    {f : ℝ → Bool} (hf : bp_Models f (bp_Theory S)) :
    (∀ k ∈ bp_K, (fun x : ℝ => x+k) ⁻¹' (S ∩ bp_Truth f) = S ∩ bp_Truth f) ∧
    (fun x : ℝ => x+1) ⁻¹' (S ∩ bp_Truth f) = S \ bp_Truth f := by
  have hm := (bp_models_ineq_iff S f).mp hf
  have hflip {x : ℝ} (hx : x ∈ S) : f (x+1) = !f x := by
    have hs := (Set.ext_iff.mp (hS 1 bp_oneG) x).mpr hx
    have hne := hm x hx (x+1) hs (by convert bp_K.zero_mem using 1; ring)
    cases h₀ : f x <;> cases h₁ : f (x+1) <;> simp [h₀,h₁] at hne ⊢
  constructor
  · intro k hk
    ext x
    have hs : x+k ∈ S ↔ x ∈ S := Set.ext_iff.mp (hS k (bp_K_le_G hk)) x
    by_cases hx : x ∈ S
    · have h1 := (Set.ext_iff.mp (hS 1 bp_oneG) x).mpr hx
      have h2 := hs.mpr hx
      have hne := hm (x+1) h1 (x+k) h2 (by convert bp_K.sub_mem hk bp_two using 1; ring)
      have he := hflip hx
      have hh : f (x+k) = f x := by cases h₀ : f x <;> cases h₁ : f (x+k) <;> simp [he,h₀,h₁] at hne ⊢
      simp [bp_Truth,hs,hx,hh]
    · simp [bp_Truth,hs,hx]
  · ext x
    have hs : x+1 ∈ S ↔ x ∈ S := Set.ext_iff.mp (hS 1 bp_oneG) x
    by_cases hx : x ∈ S
    · have he := hflip hx
      cases h₀ : f x <;> simp [bp_Truth,hs,hx,he,h₀]
    · simp [bp_Truth,hs,hx]

/-- 只要不变参数域非第一纲，真实 Borel 不等约束理论便无 Baire 赋值。 -/
theorem bp_no_baire {S : Set ℝ} (hS : MeasurableSet S) (hn : ¬ IsMeagre S)
    (hinv : ∀ g ∈ bp_G, (fun x : ℝ => x+g) ⁻¹' S = S) :
    ¬ ∃ f, bp_Models f (bp_Theory S) ∧ BaireMeasurableSet (bp_Truth f) := by
  rintro ⟨f,hf,hreg⟩
  let A := S ∩ bp_Truth f
  let B := S \ bp_Truth f
  obtain ⟨hA,he⟩ := bp_color_invariance hinv hf
  have hdis : Disjoint A B := disjoint_left.mpr fun _ hx hy => hy.2 hx.2
  rcases bp_category_zero_one A (hS.baireMeasurableSet.inter hreg) hA with h | h
  · have hB : IsMeagre B := by
      change IsMeagre (S \ bp_Truth f)
      rw [← he]
      exact h.preimage_of_isOpenMap (Homeomorph.addRight (1 : ℝ)).continuous (Homeomorph.addRight (1 : ℝ)).isOpenMap
    exact hn ((h.union hB).mono (by intro x hx; by_cases ht : x ∈ bp_Truth f; exact Or.inl ⟨hx,ht⟩; exact Or.inr ⟨hx,ht⟩))
  · have hB : IsMeagre Bᶜ := by
      change IsMeagre (S \ bp_Truth f)ᶜ
      rw [← he,← preimage_compl]
      exact h.preimage_of_isOpenMap (Homeomorph.addRight (1 : ℝ)).continuous (Homeomorph.addRight (1 : ℝ)).isOpenMap
    have hAll : IsMeagre (univ : Set ℝ) := (h.union hB).mono (by
      intro x _; by_cases hx : x ∈ A
      · exact Or.inr (fun hb => disjoint_left.mp hdis hx hb)
      · exact Or.inl hx)
    exact not_isMeagre_of_isOpen isOpen_univ ⟨(0 : ℝ),mem_univ _⟩ hAll

/-- 纸稿定理 4(1)：一个实际 Borel 理论有 Lebesgue 赋值，却没有 Baire 赋值。 -/
theorem bp_lebesgue_not_baire :
    ∃ S : Set ℝ, MeasurableSet (bp_Code S) ∧
      (∃ f, bp_Models f (bp_Theory S) ∧ NullMeasurableSet (bp_Truth f) volume) ∧
      ¬ ∃ f, bp_Models f (bp_Theory S) ∧ BaireMeasurableSet (bp_Truth f) := by
  classical
  obtain ⟨C,hC,hnull,hres,hInv⟩ := bp_null_comeager
  obtain ⟨f,hf⟩ := bp_global_color
  let g (x : ℝ) := if x ∈ C then f x else false
  have hg : bp_Models g (bp_Theory C) := by
    apply (bp_models_ineq_iff C g).mpr
    intro x hx y hy hk
    simpa only [g,ite_eq_left hx,ite_eq_left hy] using hf x y hk
  have hsub : bp_Truth g ⊆ C := by
    intro x hx; by_contra hn
    have he : g x = false := ite_eq_right hn
    exact Bool.false_ne_true (he.symm.trans hx)
  exact ⟨C,bp_code_borel hC,⟨g,hg,NullMeasurableSet.of_null (measure_mono_null hsub hnull)⟩,
    bp_no_baire hC (not_isMeagre_of_mem_residual hres) hInv⟩

end Hanson
