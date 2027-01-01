module

public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # E₁ 的两个 Borel 不变可数一致化反例
对应 Kechris--Wolman Problem 5.3 的 Borel 序列值形式。 -/

@[expose] public section

namespace E1Uniformization

open Set Filter TopologicalSpace MeasureTheory
open scoped Topology ENNReal

/-- Kuratowski–Ulam 的截面方向，使用稠密开投影。 -/
theorem E_KU_sections {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [BaireSpace A] [BaireSpace B] [BaireSpace (A × B)] [SecondCountableTopology B]
    (S : Set (A × B)) (hS : IsMeagre S) :
    ∀ᶠ x in residual A, IsMeagre (Prod.mk x ⁻¹' S) := by
  classical
  obtain ⟨T,hT,hG,hD⟩ := mem_residual.mp hS
  obtain ⟨V,ho,hr⟩ := hG.eq_iInter_nat
  obtain ⟨B',hB⟩ := exists_seq_basis B
  let W (i : ℕ) (k : ℕ) : Set A :=
    if (B' k).Nonempty then Prod.fst '' (V i ∩ (univ ×ˢ B' k)) else univ
  have hw (i k) : IsOpen (W i k) ∧ Dense (W i k) := by
    by_cases hk : (B' k).Nonempty
    · simp only [W,ite_eq_left hk]
      refine ⟨isOpenMap_fst _ ((ho i).inter (isOpen_univ.prod (hB.isOpen (mem_range_self k)))),?_⟩
      refine dense_iff_inter_open.mpr fun U hU hUn => ?_
      obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hxy⟩ := (hD.mono (hr ▸ iInter_subset V i)).inter_open_nonempty
        (U ×ˢ B' k) (hU.prod (hB.isOpen (mem_range_self k))) (hUn.prod hk)
      exact ⟨x,hx,⟨(x,y),⟨hxy,trivial,hy⟩,rfl⟩⟩
    · simp [W,hk,dense_univ]
  have hW : (⋂ i, ⋂ k, W i k) ∈ residual A :=
    countable_iInter_mem.mpr fun i => countable_iInter_mem.mpr fun k => residual_of_dense_open (hw i k).1 (hw i k).2
  refine mem_of_superset hW fun x hx => ?_
  let D (i : ℕ) : Set B := Prod.mk x ⁻¹' V i
  have od (i) : IsOpen (D i) := (ho i).preimage (continuous_const.prodMk continuous_id)
  have dd (i) : Dense (D i) := by
    apply hB.dense_iff.mpr
    rintro _ ⟨k,rfl⟩ hk
    have hx' : x ∈ W i k := mem_iInter.mp (mem_iInter.mp hx i) k
    simp only [W,ite_eq_left hk] at hx'
    obtain ⟨⟨a,b⟩,hb,e⟩ := hx'
    cases e
    exact ⟨b,hb.2.2,hb.1⟩
  refine mem_of_superset (residual_of_dense_Gδ (.iInter_of_isOpen od)
    (dense_iInter_of_isOpen od dd)) fun y hy => hT ?_
  rw [hr,mem_iInter]
  exact fun i => mem_iInter.mp hy i

/-- Kuratowski–Ulam 的逆方向：具有 Baire 性质的集合若每个竖直
截面均瘠薄，则自身瘠薄。 -/
theorem E_KU {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [BaireSpace X] [BaireSpace Y] [BaireSpace (X × Y)] [SecondCountableTopology Y]
    (A : Set (X × Y)) (hA : BaireMeasurableSet A)
    (h : ∀ x : X, IsMeagre ((fun y : Y => (x,y)) ⁻¹' A)) : IsMeagre A := by
  obtain ⟨U,hU,he⟩ := hA.residualEq_isOpen
  let M : Set (X × Y) := {p | ¬ (p ∈ A ↔ p ∈ U)}
  have hm : IsMeagre M := mem_of_superset he fun p hp => fun hn => hn hp
  have hk := E_KU_sections M hm
  have hUempty : U = ∅ := by
    by_contra hne
    obtain ⟨⟨a,b⟩,hab⟩ := nonempty_iff_ne_empty.mpr hne
    obtain ⟨p,q,hp,hq,hap,hbq,hpq⟩ := isOpen_prod_iff.mp hU a b hab
    obtain ⟨x,hxp,hx⟩ := (dense_of_mem_residual hk).inter_open_nonempty p hp ⟨a,hap⟩
    have hEq : ∀ᶠ y in residual Y, (x,y) ∈ A ↔ (x,y) ∈ U :=
      mem_of_superset hx fun y hy => by simpa [M] using hy
    have hA' : ∀ᶠ y in residual Y, (x,y) ∉ A := h x
    obtain ⟨y,hyq,hye,hya⟩ := (dense_of_mem_residual (hEq.and hA')).inter_open_nonempty q hq ⟨b,hbq⟩
    exact hya (hye.mpr (hpq ⟨hxp,hyq⟩))
  rw [hUempty] at he
  exact mem_of_superset he (by intro x hx; simpa using hx)

/-- Cantor 群及其可数次幂；两者均是实际积拓扑、积 Borel 结构。 -/
abbrev Y := ℕ → ZMod 2
abbrev X := ℕ → Y
abbrev H := Σ n : ℕ, Fin n → ZMod 2


def E_h (h : H) : Y := fun k => if t : k < h.1 then h.2 ⟨k,t⟩ else 0

/-- 紧群的 Haar 概率，直接沿用 Mathlib 对整个紧空间的归一化。 -/
noncomputable def E_haar (G : Type*) [TopologicalSpace G] [AddGroup G]
    [IsTopologicalAddGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] : Measure G :=
  Measure.addHaarMeasure ⟨⟨univ,isCompact_univ⟩, by change (interior (univ : Set G)).Nonempty; rw [interior_univ]; exact ⟨0,trivial⟩⟩

theorem E_haar_group (G : Type*) [TopologicalSpace G] [AddGroup G]
    [IsTopologicalAddGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    (E_haar G).IsAddHaarMeasure := by unfold E_haar; infer_instance

theorem E_haar_prob (G : Type*) [TopologicalSpace G] [AddGroup G]
    [IsTopologicalAddGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    IsProbabilityMeasure (E_haar G) := ⟨Measure.addHaarMeasure_self⟩

/-- Cantor 群里存在稠密 Gδ 零测集：稠密可数集的任意小开覆盖取交。 -/
theorem E_dense_null : ∃ B : Set Y, IsGδ B ∧ Dense B ∧ E_haar Y B = 0 := by
  let μ := E_haar Y
  let := E_haar_group Y
  let := E_haar_prob Y
  have hzero (y : Y) : μ {y} = 0 := by
    by_contra hn
    have ht : μ univ = ∞ := (infinite_univ : (univ : Set Y).Infinite).meas_eq_top
      ⟨μ {y},hn, fun z _ => by rw [Measure.addHaar_singleton μ y,Measure.addHaar_singleton μ z]⟩
    simp at ht
  let : NullSingletonClass μ := ⟨hzero⟩
  obtain ⟨D,hD,hdd⟩ := exists_countable_dense Y
  have d0 : μ D = 0 := hD.measure_zero μ
  have outer : μ.OuterRegular := by unfold μ E_haar; infer_instance
  have ho (n : ℕ) : ∃ O : Set Y, D ⊆ O ∧ IsOpen O ∧ μ O < (↑n + 1 : ℝ≥0∞)⁻¹ :=
    D.exists_isOpen_lt_of_lt _ (by rw [d0]; exact ENNReal.inv_pos.mpr (by simp))
  choose O hd hop hm using ho
  refine ⟨⋂ n, O n, .iInter_of_isOpen hop, dense_iInter_of_isOpen hop (fun n => hdd.mono (hd n)), ?_⟩
  by_contra hn
  obtain ⟨n,hn0,hn⟩ := ENNReal.exists_nat_pos_inv_mul_lt (a := 1) (b := μ (⋂ n, O n))
    (by simp) hn
  have hle := measure_mono (μ := μ) (iInter_subset O (n-1))
  have hEq : (↑(n-1) + 1 : ℝ≥0∞) = ↑n := by
    norm_cast
    exact Nat.sub_add_cancel hn0
  have ht := lt_of_le_of_lt hle (hm (n-1))
  rw [hEq] at ht
  exact (not_lt_of_ge ht.le) (by simpa only [mul_one] using hn)

/-- 原题的 Q：在每个有限支撑平移后仍落在 B 内。 -/
def E_Q (B : Set Y) : Set (Y × Y) :=
  {p | ∀ h : H, p.1 + E_h h + p.2 ∈ B}

theorem E_Q_gdelta {B : Set Y} (hB : IsGδ B) : IsGδ (E_Q B) := by
  have e : E_Q B = ⋂ h : H, (fun p : Y × Y => p.1 + E_h h + p.2) ⁻¹' B := by
    ext p; simp [E_Q]
  rw [e]
  exact .iInter fun h => hB.preimage ((continuous_fst.add continuous_const).add continuous_snd)

theorem E_Q_section {B : Set Y} (hB : IsGδ B) (hd : Dense B) (h0 : E_haar Y B = 0) (y : Y) :
    IsMeagre {x : Y | (x,y) ∉ E_Q B} ∧ E_haar Y {x : Y | (x,y) ∈ E_Q B} = 0 := by
  let := E_haar_group Y
  let C (h : H) : Set Y := (fun x : Y => x + (E_h h + y)) ⁻¹' B
  have hg (h) : IsGδ (C h) := hB.preimage (Homeomorph.addRight (E_h h + y)).continuous
  have hdc (h) : Dense (C h) := hd.preimage (Homeomorph.addRight (E_h h + y)).isOpenMap
  have e : {x : Y | (x,y) ∈ E_Q B} = ⋂ h, C h := by ext x; simp [E_Q,C,add_assoc]
  constructor
  · change {x : Y | (x,y) ∈ E_Q B}ᶜᶜ ∈ residual Y
    rw [compl_compl,e]
    exact residual_of_dense_Gδ (.iInter hg) (dense_iInter_of_Gδ hg hdc)
  · rw [e]
    apply measure_mono_null (iInter_subset C ⟨0,fun t => Fin.elim0 t⟩)
    simp [C,add_comm _ (E_h _ + y),h0]

theorem E_Q_comm (B : Set Y) (x y : Y) : (x,y) ∈ E_Q B ↔ (y,x) ∈ E_Q B := by
  simp only [E_Q, mem_ofPred_eq]
  exact forall_congr' fun h => by rw [add_right_comm x _ y, add_comm x y, ← add_right_comm y x _]

/-- E₁：只在有限行上不同；一致化只要求整个可数值域不变。 -/
def E_rel (x z : X) : Prop := ∃ N, ∀ n ≥ N, x n = z n

def E_inv (f : X → ℕ → Y) : Prop :=
  ∀ x z, E_rel x z → Set.range (f x) = Set.range (f z)

def E_P (B : Set Y) : Set (X × Y) :=
  {p | ∃ m, ∀ n ≥ m, (p.1 n,p.2) ∉ E_Q B}

def E_R (B : Set Y) : Set (X × Y) :=
  {p | ∀ m, ∃ n ≥ m, (p.1 n,p.2) ∈ E_Q B}

theorem E_compl (B : Set Y) : (E_P B)ᶜ = E_R B := by
  ext p; simp [E_P,E_R,not_forall]

/-- 两种测试关系都是 Borel、E₁ 不变的，分别具有余零、余瘠薄截面。 -/
theorem E_test {B : Set Y} (hB : IsGδ B) (hd : Dense B) (h0 : E_haar Y B = 0) :
    MeasurableSet (E_P B) ∧ MeasurableSet (E_R B) ∧
    (∀ x z, E_rel x z → ∀ y, (x,y) ∈ E_P B ↔ (z,y) ∈ E_P B) ∧
    (∀ x, E_haar Y {y : Y | (x,y) ∉ E_P B} = 0) ∧
    (∀ x, IsMeagre {y : Y | (x,y) ∉ E_R B}) := by
  have hq (n : ℕ) : MeasurableSet ((fun p : X × Y => (p.1 n,p.2)) ⁻¹' E_Q B) :=
    (E_Q_gdelta hB).measurableSet.preimage (((continuous_apply n).comp continuous_fst).prodMk continuous_snd).measurable
  have hP : MeasurableSet (E_P B) := by
    have e : E_P B = ⋃ m : ℕ, ⋂ n : ℕ, ⋂ (_ : m ≤ n),
        ((fun p : X × Y => (p.1 n,p.2)) ⁻¹' E_Q B)ᶜ := by ext p; simp [E_P]
    rw [e]
    exact MeasurableSet.iUnion fun _ => .iInter fun n => .iInter fun _ => (hq n).compl
  refine ⟨hP,E_compl B ▸ hP.compl,?_,?_,?_⟩
  · intro x z ⟨N,hN⟩ y
    have aux : ∀ a b : X, (∀ n ≥ N, a n = b n) → (a,y) ∈ E_P B → (b,y) ∈ E_P B := by
      intro a b he h
      obtain ⟨m,hm⟩ := h
      refine ⟨max m N,fun n hn => ?_⟩
      change (b n,y) ∉ E_Q B
      rw [← he n ((le_max_right ..).trans hn)]
      exact hm n ((le_max_left ..).trans hn)
    exact ⟨aux x z hN,aux z x fun n hn => (hN n hn).symm⟩
  · intro x
    apply measure_mono_null (t := ⋃ n, {y : Y | (y,x n) ∈ E_Q B})
    · intro y hy
      have h : (x,y) ∈ E_R B := E_compl B ▸ hy
      obtain ⟨n,_,hn⟩ := h 0
      exact mem_iUnion.mpr ⟨n,(E_Q_comm B _ _).mp hn⟩
    · exact measure_iUnion_null fun n => (E_Q_section hB hd h0 (x n)).2
  · intro x
    refine (isMeagre_iUnion (fun n : ℕ => (E_Q_section hB hd h0 (x n)).1)).mono ?_
    intro y hy
    by_contra h
    apply hy
    exact fun m => ⟨m,le_rfl,(E_Q_comm B _ _).mpr (by
      by_contra hn; exact h (mem_iUnion.mpr ⟨m,hn⟩))⟩


abbrev T (n : ℕ) := {i : ℕ // i ≠ n} → Y

/-- 把第 n 行分离；它仍是实际的乘积同胚与加群同构。 -/
def E_cut (n : ℕ) : X ≃ₜ T n × Y where
  toFun x := (fun i => x i, x n)
  invFun p i := if h : i = n then p.2 else p.1 ⟨i,h⟩
  left_inv x := by funext i; by_cases h : i=n <;> simp [h]
  right_inv p := by
    apply Prod.ext
    · funext i; simp [i.property]
    · simp
  continuous_toFun := (continuous_pi fun _ => continuous_apply _).prodMk (continuous_apply _)
  continuous_invFun := continuous_pi fun i => by
    by_cases h : i=n
    · simpa only [dite_eq_left h] using (continuous_snd : Continuous (Prod.snd : T n × Y → Y))
    · simp only [dite_eq_right h]
      exact (continuous_apply (⟨i,h⟩ : {i : ℕ // i ≠ n})).comp continuous_fst

theorem E_cut_measure (n : ℕ) :
    MeasurePreserving (E_cut n).symm ((E_haar (T n)).prod (E_haar Y)) (E_haar X) := by
  let e : X ≃+ T n × Y :=
    { (E_cut n).toEquiv with map_add' := by intros; rfl }
  let := E_haar_group (T n)
  let := E_haar_group Y
  let := E_haar_group X
  let := E_haar_prob (T n)
  let := E_haar_prob Y
  let := E_haar_prob X
  let μ := (E_haar (T n)).prod (E_haar Y)
  have hf : Continuous e.symm := (E_cut n).symm.continuous
  have hg : Continuous e := (E_cut n).continuous
  have : (μ.map e.symm).IsAddHaarMeasure := e.symm.isAddHaarMeasure_map μ hf hg
  have : IsProbabilityMeasure (μ.map e.symm) :=
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr inferInstance
  exact ⟨hf.measurable,Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure (μ.map e.symm) _⟩

def E_Bad (B : Set Y) (f : X → ℕ → Y) (n : ℕ) (s : Bool) : Set X :=
  {x | ∃ k, ((x n,f x k) ∈ E_Q B) ↔ s = true}

private theorem E_bad_borel {B : Set Y} (hB : IsGδ B) {f : X → ℕ → Y} (hf : Measurable f)
    (n : ℕ) (s : Bool) : MeasurableSet (E_Bad B f n s) := by
  let A (k : ℕ) := (fun x : X => (x n,f x k)) ⁻¹' E_Q B
  have ha (k) : MeasurableSet (A k) := (E_Q_gdelta hB).measurableSet.preimage
    ((measurable_pi_apply n).prodMk ((measurable_pi_apply k).comp hf))
  cases s
  · have e : E_Bad B f n false = ⋃ k, (A k)ᶜ := by ext x; simp [E_Bad,A]
    rw [e]; exact .iUnion fun k => (ha k).compl
  · have e : E_Bad B f n true = ⋃ k, A k := by ext x; simp [E_Bad,A]
    rw [e]; exact .iUnion ha

/-- 固定其余行后，值域独立于这一行；无需任何枚举函数本身不变。 -/
private theorem E_bad_section (B : Set Y) (f : X → ℕ → Y) (hi : E_inv f)
    (n : ℕ) (s : Bool) (u : T n) :
    (fun y : Y => (E_cut n).symm (u,y)) ⁻¹' E_Bad B f n s =
      ⋃ k, {y : Y | ((y,f ((E_cut n).symm (u,0)) k) ∈ E_Q B) ↔ s = true} := by
  ext y
  let a := (E_cut n).symm (u,y)
  let b := (E_cut n).symm (u,0)
  have hh : E_rel a b := ⟨n+1,fun i h => by
    have hne : i ≠ n := by omega
    simp [a,b,E_cut,hne]⟩
  have hr := hi a b hh
  change (∃ k, ((a n, f a k) ∈ E_Q B) ↔ s = true) ↔ _
  have ha : a n = y := by simp [a,E_cut]
  rw [ha,mem_iUnion]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨j,hj⟩ := (show f a k ∈ range (f b) from hr ▸ mem_range_self k)
    exact ⟨j,hj.symm ▸ hk⟩
  · rintro ⟨k,hk⟩
    obtain ⟨j,hj⟩ := (show f b k ∈ range (f a) from hr.symm ▸ mem_range_self k)
    exact ⟨j,hj.symm ▸ hk⟩

/-- 一行置换：在几乎所有输入上每个输出错开这一行的 Q；
而在余瘠薄多输入上每个输出均命中这一行的 Q。 -/
theorem E_row {B : Set Y} (hB : IsGδ B) (hd : Dense B) (h0 : E_haar Y B = 0)
    {f : X → ℕ → Y} (hf : Measurable f) (hi : E_inv f) (n : ℕ) :
    E_haar X (E_Bad B f n true) = 0 ∧ IsMeagre (E_Bad B f n false) := by
  let I (s : Bool) := (E_cut n).symm ⁻¹' E_Bad B f n s
  have hI (s) : MeasurableSet (I s) := (E_bad_borel hB hf n s).preimage (E_cut n).symm.continuous.measurable
  have e (s : Bool) (u : T n) :
      Prod.mk u ⁻¹' I s = ⋃ k, {y : Y | ((y,f ((E_cut n).symm (u,0)) k) ∈ E_Q B) ↔ s = true} :=
    E_bad_section B f hi n s u
  constructor
  · let := E_haar_prob Y
    rw [← (E_cut_measure n).measure_preimage (E_bad_borel hB hf n true).nullMeasurableSet]
    change ((E_haar (T n)).prod (E_haar Y)) (I true) = 0
    rw [Measure.prod_apply (hI true)]
    have hz (u : T n) : E_haar Y (Prod.mk u ⁻¹' I true) = 0 := by
      rw [e]
      exact measure_iUnion_null fun k => by simpa using (E_Q_section hB hd h0 (f ((E_cut n).symm (u,0)) k)).2
    simp [hz]
  · have hM : IsMeagre (I false) := E_KU _ (hI false).baireMeasurableSet fun u => by
      rw [e]
      exact isMeagre_iUnion fun k => by simpa using (E_Q_section hB hd h0 (f ((E_cut n).symm (u,0)) k)).1
    have he : (E_cut n) ⁻¹' I false = E_Bad B f n false := by ext x; simp [I]
    rw [← he]
    exact hM.preimage_of_isOpenMap (E_cut n).continuous (E_cut n).isOpenMap

/-- 原题要求的两个反例：固定同一个稠密零测 Gδ 集的 P 与 P′，
不存在 Borel 的 E₁ 不变可数序列值一致化。 -/
theorem E_no_uniform {B : Set Y} (hB : IsGδ B) (hd : Dense B) (h0 : E_haar Y B = 0)
    {f : X → ℕ → Y} (hf : Measurable f) (hi : E_inv f) :
    (¬ ∀ x k, (x,f x k) ∈ E_R B) ∧ (¬ ∀ x k, (x,f x k) ∈ E_P B) := by
  constructor
  · intro h
    let := E_haar_prob X
    have hz := measure_iUnion_null (fun n => (E_row hB hd h0 hf hi n).1)
    have hu : (⋃ n, E_Bad B f n true) = univ := eq_univ_of_forall fun x => by
      obtain ⟨n,_,hn⟩ := h x 0 0
      exact mem_iUnion.mpr ⟨n,0,by simp [hn]⟩
    rw [hu,measure_univ] at hz
    exact one_ne_zero hz
  · intro h
    have hm := isMeagre_iUnion (fun n => (E_row hB hd h0 hf hi n).2)
    have hu : (⋃ n, E_Bad B f n false) = univ := eq_univ_of_forall fun x => by
      obtain ⟨n,hn⟩ := h x 0
      exact mem_iUnion.mpr ⟨n,0,by simp [hn n le_rfl]⟩
    rw [hu] at hm
    exact not_isMeagre_of_isGδ_of_dense IsGδ.univ dense_univ hm


/-- 编码的平移恰为全部有限支撑平移。 -/
theorem E_h_range : range E_h = {x : Y | ∃ N, ∀ n ≥ N, x n = 0} := by
  ext x
  constructor
  · rintro ⟨⟨N,f⟩,rfl⟩
    exact ⟨N,fun n hn => by simp [E_h,Nat.not_lt.mpr hn]⟩
  · rintro ⟨N,hN⟩
    refine ⟨⟨N,fun i => x i⟩,?_⟩
    funext n
    by_cases h : n < N
    · simp [E_h,h]
    · simp [E_h,h,hN n (Nat.le_of_not_gt h)]

/-- 完整 Borel 版 Problem 5.3。U 是原题指定的测试关系的补关系，
所有截面非空；整个值域必须 E₁ 不变，但各枚举项无需 E₁ 不变。 -/
theorem E_problem53 :
    ∃ B : Set Y, IsGδ B ∧ Dense B ∧ E_haar Y B = 0 ∧
      MeasurableSet (E_P B) ∧ MeasurableSet (E_R B) ∧
      (E_P B)ᶜ = E_R B ∧
      (∀ x z, E_rel x z → ∀ y, (x,y) ∈ E_P B ↔ (z,y) ∈ E_P B) ∧
      (∀ x, E_haar Y {y : Y | (x,y) ∉ E_P B} = 0) ∧
      (∀ x, IsMeagre {y : Y | (x,y) ∉ E_R B}) ∧
      (∀ x : X, (∃ y : Y, (x,y) ∈ E_P B) ∧ ∃ y : Y, (x,y) ∈ E_R B) ∧
      ∀ f : X → ℕ → Y, Measurable f → E_inv f →
        (¬ ∀ x k, (x,f x k) ∈ E_P B) ∧ (¬ ∀ x k, (x,f x k) ∈ E_R B) := by
  obtain ⟨B,hB,hd,h0⟩ := E_dense_null
  obtain ⟨hP,hR,hi,hm,hc⟩ := E_test hB hd h0
  refine ⟨B,hB,hd,h0,hP,hR,E_compl B,hi,hm,hc,fun x => ?_,?_⟩
  · constructor
    · by_contra h
      let := E_haar_prob Y
      have e : {y : Y | (x,y) ∉ E_P B} = univ := eq_univ_of_forall fun y hy => h ⟨y,hy⟩
      have hz := hm x
      rw [e,measure_univ] at hz
      exact one_ne_zero hz
    · exact (dense_of_mem_residual (hc x : {y : Y | (x,y) ∉ E_R B}ᶜ ∈ residual Y)).nonempty.imp
        fun y hy => by simpa using hy
  · intro f hf h
    exact (E_no_uniform hB hd h0 hf h).symm

end E1Uniformization
