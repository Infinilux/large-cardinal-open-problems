module

public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Tactic.Abel

/-! # 随机代数的 reaping 关系：零测理想的显式 Tukey 映射 -/
@[expose] public section
namespace RandomReaping
open Set Filter MeasureTheory TopologicalSpace Function
open scoped Topology ENNReal Classical

abbrev X := ℕ → ZMod 2
noncomputable def D_μ : Measure X :=
  Measure.addHaarMeasure ⟨⟨univ,isCompact_univ⟩,by simp⟩
local notation "μ₀" => D_μ
local instance : IsProbabilityMeasure μ₀ := ⟨Measure.addHaarMeasure_self⟩
local instance : D_μ.IsAddHaarMeasure := by unfold D_μ; infer_instance

abbrev D_Word := Σ n : ℕ, Fin n → ZMod 2
def D_pre (n : ℕ) (x : X) : Fin n → ZMod 2 := fun i => x i
def D_ext {n : ℕ} (u : Fin n → ZMod 2) : X := fun i => if h : i<n then u ⟨i,h⟩ else 0
def D_C (n : ℕ) (x : X) : Set X := PiNat.cylinder x n
def D_cyl (w : D_Word) : Set X := D_C w.1 (D_ext w.2)

theorem D_pre_ext {n} (u : Fin n → ZMod 2) : D_pre n (D_ext u) = u := by
  funext i; simp [D_pre,D_ext,i.2]

theorem D_C_eq (n : ℕ) (x : X) : D_C n x = D_pre n ⁻¹' {D_pre n x} := by
  ext y; simp only [D_C,PiNat.mem_cylinder_iff,mem_preimage,mem_singleton_iff]
  exact ⟨fun h => funext fun i => h i i.2,fun h i hi => congrFun h ⟨i,hi⟩⟩

theorem D_C_center {n : ℕ} {x y : X} (h : D_pre n x = D_pre n y) :
    D_C n x = D_C n y := by simp [D_C_eq,h]

theorem D_C_meas (n : ℕ) (x : X) : MeasurableSet (D_C n x) :=
  (PiNat.isOpen_cylinder (fun _ => ZMod 2) x n).measurableSet

theorem D_C_pos (n : ℕ) (x : X) : 0 < (μ₀).real (D_C n x) :=
  ENNReal.toReal_pos (IsOpen.measure_pos μ₀ (PiNat.isOpen_cylinder (fun _ => ZMod 2) x n) ⟨x,PiNat.self_mem_cylinder x n⟩).ne'
    (measure_ne_top μ₀ _)

def D_filtr : Filtration ℕ (inferInstance : MeasurableSpace X) where
  seq n := MeasurableSpace.comap (D_pre n) inferInstance
  mono' := by
    intro n m hnm s hs
    obtain ⟨B,hB,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    let r (u : Fin m → ZMod 2) : Fin n → ZMod 2 := fun i => u ⟨i,i.2.trans_le hnm⟩
    exact MeasurableSpace.measurableSet_comap.mpr
      ⟨r ⁻¹' B,hB.preimage (measurable_of_countable r),rfl⟩
  le' := fun n => measurable_iff_comap_le.mp (Measurable.of_eval fun i => measurable_pi_apply i.1)

theorem D_C_filtr (n : ℕ) (x : X) : MeasurableSet[D_filtr n] (D_C n x) :=
  MeasurableSpace.measurableSet_comap.mpr ⟨{D_pre n x},measurableSet_singleton _,(D_C_eq n x).symm⟩

theorem D_filtr_sup : ⨆ n, D_filtr n = (inferInstance : MeasurableSpace X) := by
  apply le_antisymm (iSup_le D_filtr.le)
  have h : borel X ≤ ⨆ n, D_filtr n := by
    rw [(PiNat.isTopologicalBasis_cylinders (fun _ => ZMod 2)).borel_eq_generateFrom]
    apply MeasurableSpace.generateFrom_le
    rintro s ⟨x,n,rfl⟩
    exact (le_iSup (fun n => D_filtr n) n) _ (D_C_filtr n x)
  exact (BorelSpace.measurable_eq (α := X)).le.trans h

noncomputable def D_den (S : Set X) (x : X) (n : ℕ) : ℝ :=
  (μ₀).real (D_C n x ∩ S) / (μ₀).real (D_C n x)

theorem D_den_meas (S : Set X) (n : ℕ) : Measurable (fun x => D_den S x n) := by
  have hf : Measurable (D_pre n) := Measurable.of_eval fun i => measurable_pi_apply i.1
  have he : (fun x => D_den S x n) = (fun u => D_den S (D_ext u) n) ∘ D_pre n := by
    funext x
    simp only [D_den,Function.comp_apply]
    rw [D_C_center (D_pre_ext (D_pre n x)).symm]
  rw [he]
  exact (measurable_of_countable _).comp hf

/-- 有限前缀条件期望在每个圆柱上常值，积分恒等式给出实际密度比。 -/
theorem D_condExp (S : Set X) (hS : MeasurableSet S) (n : ℕ) (x : X) :
    (μ₀[S.indicator (fun _ => (1:ℝ)) | D_filtr n]) x = D_den S x n := by
  let f := S.indicator (fun _ => (1:ℝ))
  let g := μ₀[f | D_filtr n]
  have hf : Integrable f μ₀ := (integrable_const 1).indicator hS
  have hg : StronglyMeasurable[D_filtr n] g := stronglyMeasurable_condExp
  have hconst : ∀ y ∈ D_C n x, g y=g x := by
    have hs : MeasurableSet[D_filtr n] (g ⁻¹' {g x}) := hg.measurable (measurableSet_singleton _)
    obtain ⟨B,hB,he⟩ := MeasurableSpace.measurableSet_comap.mp hs
    intro y hy
    have hx : D_pre n x ∈ B := by
      change x ∈ D_pre n ⁻¹' B
      rw [he]; simp
    have hpre : D_pre n y = D_pre n x := by simpa [D_C_eq] using hy
    have hyB : y ∈ D_pre n ⁻¹' B := by simpa [hpre] using hx
    rw [he] at hyB
    exact hyB
  have he := setIntegral_condExp (μ := μ₀) (D_filtr.le n) hf (D_C_filtr n x)
  have hgi : ∫ y in D_C n x, g y ∂μ₀ = (μ₀).real (D_C n x) * g x := by
    rw [setIntegral_congr_fun (D_C_meas n x) (fun y hy => hconst y hy),setIntegral_const,smul_eq_mul]
  have hfi : ∫ y in D_C n x, f y ∂μ₀ = (μ₀).real (D_C n x ∩ S) := by
    simp [f,setIntegral_indicator hS,integral_const,inter_comm]
  change g x = D_den S x n
  change (∫ y in D_C n x, g y ∂μ₀) = _ at he
  rw [hgi,hfi] at he
  exact (eq_div_iff (D_C_pos n x).ne').mpr (by simpa [mul_comm] using he)

/-- 由 Mathlib 的 L¹ 鞅收敛定理得到二进制密度定理。 -/
theorem D_density (S : Set X) (hS : MeasurableSet S) :
    ∀ᵐ x ∂μ₀, Tendsto (D_den S x) atTop (𝓝 (S.indicator (fun _ => (1:ℝ)) x)) := by
  let f := S.indicator (fun _ => (1:ℝ))
  have hf : Integrable f μ₀ := (integrable_const 1).indicator hS
  have hmeas : StronglyMeasurable[⨆ n, D_filtr n] f := by
    rw [D_filtr_sup]
    exact (measurable_const.indicator hS).stronglyMeasurable
  filter_upwards [hf.tendsto_ae_condExp hmeas] with x hx
  change Tendsto (fun n => D_den S x n) atTop _
  simpa only [f,D_condExp S hS] using hx

def D_one (S : Set X) : Set X := {x | Tendsto (D_den S x) atTop (𝓝 1)}

theorem D_one_meas (S : Set X) : MeasurableSet (D_one S) :=
  measurableSet_tendsto _ (D_den_meas S)

theorem D_one_pos (S : Set X) (hS : MeasurableSet S) (hp : 0<μ₀ S) : 0<μ₀ (D_one S) :=
  hp.trans_le (measure_mono_ae (by filter_upwards [D_density S hS] with x hx hs; simpa [D_one,hs] using hx))

/-- 有限支集的二进制平移由有限词给出，有限和和逆仍是有限词。 -/
private theorem D_word_add (u v : D_Word) :
    ∃ w : D_Word, D_ext w.2 = D_ext u.2 + D_ext v.2 := by
  let n := max u.1 v.1
  let z := D_ext u.2 + D_ext v.2
  refine ⟨⟨n,D_pre n z⟩,?_⟩
  funext i
  by_cases h : i<n
  · simp [D_ext,D_pre,h,z]
  · have hu : ¬i<u.1 := fun h' => h (h'.trans_le (le_max_left ..))
    have hv : ¬i<v.1 := fun h' => h (h'.trans_le (le_max_right ..))
    simp [D_ext,h,hu,hv]

private theorem D_word_neg (u : D_Word) :
    ∃ w : D_Word, D_ext w.2 = -D_ext u.2 := by
  refine ⟨⟨u.1,-u.2⟩,?_⟩
  funext i
  by_cases h : i<u.1 <;> simp [D_ext,h]

def D_sat (S : Set X) : Set X :=
  ⋃ w : D_Word, (fun x => x+D_ext w.2) ⁻¹' S

theorem D_sat_meas {S : Set X} (hS : MeasurableSet S) : MeasurableSet (D_sat S) :=
  MeasurableSet.iUnion fun _ => hS.preimage (measurable_id.add measurable_const)

theorem D_sat_null {S : Set X} (hS : μ₀ S=0) : μ₀ (D_sat S)=0 :=
  measure_iUnion_null fun w => (measurePreserving_add_right μ₀ (D_ext w.2)).quasiMeasurePreserving.preimage_null hS

theorem D_sat_sub (S : Set X) : S ⊆ D_sat S := by
  intro x hx
  have he : D_ext (n:=0) (fun _ => 0) = 0 := by funext i; simp [D_ext]
  exact mem_iUnion.mpr ⟨⟨0,fun _ => 0⟩,by change x+D_ext (n:=0) (fun _ => 0) ∈ S; simpa [he] using hx⟩

theorem D_sat_add (S : Set X) (v : D_Word) (x : X) :
    x+D_ext v.2 ∈ D_sat S ↔ x∈D_sat S := by
  constructor
  · intro hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    obtain ⟨z,hz⟩ := D_word_add v w
    exact mem_iUnion.mpr ⟨z,by simpa [hz,← add_assoc] using hw⟩
  · intro hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    obtain ⟨u,hu⟩ := D_word_neg v
    obtain ⟨z,hz⟩ := D_word_add u w
    exact mem_iUnion.mpr ⟨z,by simpa [hz,hu,← add_assoc] using hw⟩

private theorem D_shift_cyl (n : ℕ) (x y : X) :
    ∃ v : D_Word, (fun z => z+D_ext v.2) ⁻¹' D_C n y = D_C n x := by
  refine ⟨⟨n,D_pre n y-D_pre n x⟩,?_⟩
  ext z
  simp only [mem_preimage,D_C,PiNat.mem_cylinder_iff]
  constructor
  · intro h i hi
    have he := h i hi
    change z i + D_ext (D_pre n y - D_pre n x) i = y i at he
    simp [D_ext,D_pre,hi] at he
    exact add_right_cancel (he.trans (show y i=x i+(y i-x i) by abel))
  · intro h i hi
    change z i + D_ext (D_pre n y-D_pre n x) i = y i
    simp only [D_ext,hi,dite_eq_left,Pi.sub_apply,D_pre]
    rw [h i hi]
    abel

private theorem D_uniform_num (B : Set X) (hB : MeasurableSet B)
    (hinv : ∀ v : D_Word, ∀ x : X, x+D_ext v.2∈B ↔ x∈B)
    (n : ℕ) (x y : X) :
    (μ₀).real (D_C n x ∩ B) = (μ₀).real (D_C n y ∩ B) := by
  obtain ⟨v,hv⟩ := D_shift_cyl n x y
  have he : (fun z => z+D_ext v.2) ⁻¹' B = B := ext (hinv v)
  have hm := (measurePreserving_add_right μ₀ (D_ext v.2)).measure_preimage
    ((D_C_meas n y).inter hB).nullMeasurableSet
  rw [preimage_inter,hv,he] at hm
  exact congrArg ENNReal.toReal hm

/-- 平移不变的 Borel 集在每层的各个圆柱中密度相同。 -/
theorem D_uniform_den (B : Set X) (hB : MeasurableSet B)
    (hinv : ∀ v : D_Word, ∀ x : X, x+D_ext v.2∈B ↔ x∈B) (n : ℕ) (x : X) :
    D_den B x n = (μ₀).real B := by
  let C (u : Fin n → ZMod 2) := D_C n (D_ext u)
  have hC (u) : C u = D_pre n ⁻¹' {u} := by rw [show C u = D_C n (D_ext u) from rfl,D_C_eq,D_pre_ext]
  have hc : Pairwise (Disjoint on C) := by
    intro u v huv
    change Disjoint (C u) (C v)
    rw [hC,hC]
    exact Disjoint.preimage _ (by simpa)
  have hcov : (⋃ u, C u) = univ := eq_univ_of_forall fun z =>
    mem_iUnion.mpr ⟨D_pre n z,by rw [hC]; exact rfl⟩
  have hn : (⋃ u, C u ∩ B) = B := by rw [← iUnion_inter,hcov,univ_inter]
  have hnum := measureReal_iUnion_fintype (μ := μ₀)
    (fun u v huv => (hc huv).mono inter_subset_left inter_subset_left : Pairwise (Disjoint on fun u => C u ∩ B))
    (fun u => (D_C_meas n _).inter hB)
  rw [hn] at hnum
  have hsame (u : Fin n → ZMod 2) : (μ₀).real (C u ∩ B) = (μ₀).real (D_C n x ∩ B) :=
    D_uniform_num B hB hinv n _ _
  simp only [hsame,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hnum
  have hden := measureReal_iUnion_fintype (μ := μ₀) hc (fun u => D_C_meas n _)
  rw [hcov,probReal_univ] at hden
  have hc' (u : Fin n → ZMod 2) : (μ₀).real (C u) = (μ₀).real (D_C n x) := by
    simpa using D_uniform_num univ MeasurableSet.univ (by simp) n (D_ext u) x
  simp only [hc',Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hden
  unfold D_den
  apply (div_eq_iff (D_C_pos n x).ne').mpr
  rw [hnum]
  nlinarith [congrArg (fun z : ℝ => z * (μ₀).real (D_C n x ∩ B)) hden]

/-- 密度定理给出有限翻转零一律；正测 Borel 集的翻转饱和为余零测。 -/
theorem D_sat_conull {B : Set X} (hB : MeasurableSet B) (hp : 0<μ₀ B) :
    μ₀ (D_sat B)ᶜ=0 := by
  have hS := D_sat_meas hB
  have hp' := hp.trans_le (measure_mono (D_sat_sub B))
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero (D_one_pos _ hS hp').ne'
  have he : D_den (D_sat B) x = fun _ => (μ₀).real (D_sat B) :=
    funext fun n => D_uniform_den _ hS (D_sat_add B) n x
  have h : Tendsto (D_den (D_sat B) x) atTop (𝓝 1) := hx
  rw [he] at h
  have hμ : (μ₀).real (D_sat B)=1 := tendsto_nhds_unique tendsto_const_nhds h
  apply (measureReal_eq_zero_iff (measure_ne_top μ₀ _)).mp
  rw [measureReal_compl hS,probReal_univ,hμ,sub_self]

private theorem D_prefix_cyl {n : ℕ} {x y : X} (h : y∈D_C n x) :
    D_C n y = D_C n x := PiNat.mem_cylinder_iff_eq.mp h

private theorem D_overlap {m n : ℕ} {x y z : X} (hm : m≤n)
    (hx : z∈D_C m x) (hy : z∈D_C n y) : D_C n y ⊆ D_C m x := by
  rw [← D_prefix_cyl hx,← D_prefix_cyl hy]
  exact PiNat.cylinder_anti z hm

private theorem D_short_eq {m n : ℕ} {x y z : X} (hm : m≤n)
    (hx : z∈D_C m x) (hy : z∈D_C n y) : D_C m y = D_C m x := by
  rw [← D_prefix_cyl hx]
  exact (D_prefix_cyl (PiNat.cylinder_anti y hm hy)).symm

/-- U 的最短圆柱分解，要求前缀长度至少 k。 -/
def D_stop (U : Set X) (k : ℕ) :=
  {w : D_Word // k≤w.1 ∧ D_cyl w ⊆ U ∧
    ∀ m, k≤m → m<w.1 → ¬D_C m (D_ext w.2) ⊆ U}

private theorem D_stop_cover {U : Set X} (hU : IsOpen U) (k : ℕ) :
    (⋃ w : D_stop U k, D_cyl w.1) = U := by
  apply subset_antisymm (iUnion_subset fun w => w.2.2.1)
  intro x hx
  have h : ∃ n, k≤n ∧ D_C n x ⊆ U := by
    obtain ⟨C,⟨y,n,rfl⟩,hy,hs⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ => ZMod 2)).exists_subset_of_mem_open hx hU
    exact ⟨max k n,le_max_left ..,(PiNat.cylinder_anti x (le_max_right _ _)).trans
      (by change D_C n x ⊆ U; rw [D_prefix_cyl hy]; exact hs)⟩
  let n := Nat.find h
  have hspec := Nat.find_spec h
  let w : D_Word := ⟨n,D_pre n x⟩
  have he : D_cyl w = D_C n x := D_C_center (D_pre_ext _)
  have hw : w ∈ {w : D_Word | k≤w.1 ∧ D_cyl w ⊆ U ∧
      ∀ m, k≤m → m<w.1 → ¬D_C m (D_ext w.2) ⊆ U} := by
    refine ⟨hspec.1,he.symm ▸ hspec.2,fun m hm hmn hmu => ?_⟩
    have hx' : x∈D_cyl w := he.symm ▸ PiNat.self_mem_cylinder _ _
    have hpre : D_C m (D_ext w.2) = D_C m x :=
      (D_prefix_cyl (PiNat.cylinder_anti _ hmn.le hx')).symm
    apply (Nat.find_min h hmn)
    exact ⟨hm,hpre ▸ hmu⟩
  exact mem_iUnion.mpr ⟨⟨w,hw⟩,he.symm ▸ PiNat.self_mem_cylinder _ _⟩

private theorem D_word_eq {u v : D_Word} {x : X}
    (h : u.1=v.1) (hx : x∈D_cyl u) (hy : x∈D_cyl v) : u=v := by
  cases u with
  | mk n a =>
    cases v with
    | mk m b =>
      change n=m at h
      subst m
      have ha : D_pre n x=a := by simpa [D_cyl,D_C_eq,D_pre_ext] using hx
      have hb : D_pre n x=b := by simpa [D_cyl,D_C_eq,D_pre_ext] using hy
      rw [ha] at hb
      cases hb
      rfl

private theorem D_stop_disjoint (U : Set X) (k : ℕ) :
    Pairwise (Disjoint on fun w : D_stop U k => D_cyl w.1) := by
  intro u v huv
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_trichotomy u.1.1 v.1.1 with h | h | h
  · have he := D_short_eq h.le hx hy
    exact v.2.2.2 u.1.1 u.2.1 h (he.symm ▸ u.2.2.1)
  · exact huv (Subtype.ext (D_word_eq h hx hy))
  · have he := D_short_eq h.le hy hx
    exact u.2.2.2 v.1.1 v.2.1 h (he.symm ▸ v.2.2.1)

noncomputable def D_delta (k : ℕ) : ℝ := 1/((k:ℝ)+4)

/-- 在每个最短圆柱里以很小的开集覆盖零测集。 -/
private theorem D_step {H U : Set X} (hH : μ₀ H=0) (hU : IsOpen U) (hHU : H⊆U) (k : ℕ) :
    ∃ V, IsOpen V ∧ H⊆V ∧ V⊆U ∧
      ∀ w : D_stop U k, (μ₀).real (V ∩ D_cyl w.1) < D_delta k * (μ₀).real (D_cyl w.1) := by
  have hf (w : D_stop U k) : ∃ V, IsOpen V ∧ H∩D_cyl w.1⊆V ∧ V⊆D_cyl w.1 ∧
      (μ₀).real V < D_delta k * (μ₀).real (D_cyl w.1) := by
    have hp : 0 < D_delta k * (μ₀).real (D_cyl w.1) := mul_pos (by unfold D_delta; positivity) (D_C_pos _ _)
    obtain ⟨V,hV,hVo,hVm⟩ := (H∩D_cyl w.1).exists_isOpen_lt_of_lt
      (μ := μ₀) (ENNReal.ofReal (D_delta k * (μ₀).real (D_cyl w.1)))
      (by rw [measure_mono_null inter_subset_left hH]; exact ENNReal.ofReal_pos.mpr hp)
    refine ⟨V∩D_cyl w.1,hVo.inter (PiNat.isOpen_cylinder (fun _=>ZMod 2) _ _),
      subset_inter hV inter_subset_right,inter_subset_right,?_⟩
    refine (measureReal_mono inter_subset_left).trans_lt ?_
    have ht := (ENNReal.toReal_lt_toReal (measure_ne_top μ₀ V) ENNReal.ofReal_ne_top).mpr hVm
    rw [ENNReal.toReal_ofReal hp.le] at ht
    exact ht
  choose W hWo hWH hWC hWm using hf
  let V := ⋃ w, W w
  refine ⟨V,isOpen_iUnion hWo,?_,iUnion_subset fun w => (hWC w).trans w.2.2.1,?_⟩
  · intro x hx
    have he : x∈⋃ w : D_stop U k,D_cyl w.1 := (D_stop_cover hU k).symm ▸ hHU hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp he
    exact mem_iUnion.mpr ⟨w,hWH w ⟨hx,hw⟩⟩
  · intro w
    have he : V ∩ D_cyl w.1 ⊆ W w := by
      rintro x ⟨hx,hw⟩
      obtain ⟨v,hv⟩ := mem_iUnion.mp hx
      by_cases h : v=w
      · exact h ▸ hv
      · exact ((Set.disjoint_left.mp (D_stop_disjoint U k h)) (hWC v hv) hw).elim
    exact (measureReal_mono he).trans_lt (hWm w)

/-- 密度振荡：零测集的每一点在任意晚的层都有任意小的两色密度。
这一表述等价于颜色集密度的 liminf=0、limsup=1。 -/
theorem D_oscillation (H : Set X) (hH : μ₀ H=0) :
    ∃ c : Set X, MeasurableSet c ∧ ∀ x∈H, ∀ N (ε : ℝ), 0<ε →
      (∃ n≥N, D_den c x n<ε) ∧ (∃ n≥N, D_den cᶜ x n<ε) := by
  classical
  let O := {U : Set X // IsOpen U ∧ H⊆U}
  have hs (k : ℕ) (U : O) : ∃ V : O, V.1⊆U.1 ∧
      ∀ w : D_stop U.1 k, (μ₀).real (V.1∩D_cyl w.1)<D_delta k*(μ₀).real (D_cyl w.1) := by
    obtain ⟨V,ho,hHV,hVU,h⟩ := D_step hH U.2.1 U.2.2 k
    exact ⟨⟨V,ho,hHV⟩,hVU,h⟩
  choose step hstep using hs
  let o : ℕ → O := Nat.rec ⟨univ,isOpen_univ,subset_univ _⟩ step
  let U (n : ℕ) := (o n).1
  have hm : Antitone U := antitone_nat_of_succ_le fun n => (hstep n (o n)).1
  let shell (n : ℕ) := U n \ U (n+1)
  let c := ⋃ n : {n : ℕ // n%2=0}, shell n.1
  have hc : MeasurableSet c := MeasurableSet.iUnion fun n =>
    ((o n.1).2.1.measurableSet).diff ((o (n.1+1)).2.1.measurableSet)
  have hodd (k : ℕ) (hk : k%2≠0) : shell k ⊆ cᶜ := by
    intro x hx hg
    obtain ⟨n,hn⟩ := mem_iUnion.mp hg
    rcases lt_trichotomy k n.1 with h | h | h
    · exact hx.2 (hm (by omega : k+1≤n.1) hn.1)
    · exact hk (h ▸ n.2)
    · exact hn.2 (hm (by omega : n.1+1≤k) hx.1)
  have heven (k : ℕ) (hk : k%2=0) : shell k ⊆ c :=
    fun x hx => mem_iUnion.mpr ⟨⟨k,hk⟩,hx⟩
  refine ⟨c,hc,fun x hx N ε hε => ?_⟩
  obtain ⟨m,hm'⟩ := exists_nat_one_div_lt hε
  have hsmall (k : ℕ) (hk : max N m ≤ k) (A : Set X) (hA : shell k ⊆ Aᶜ) :
      ∃ n≥N, D_den A x n < ε := by
    have hxU : x∈(o k).1 := (o k).2.2 hx
    have hxC : x∈⋃ w : D_stop (o k).1 k, D_cyl w.1 :=
      (D_stop_cover (o k).2.1 k).symm ▸ hxU
    obtain ⟨w,hw⟩ := mem_iUnion.mp hxC
    have hsub : D_cyl w.1 ∩ A ⊆ U (k+1) ∩ D_cyl w.1 := by
      rintro y ⟨hy,hya⟩
      by_contra h
      have hy' : y∉U (k+1) := fun h' => h ⟨h',hy⟩
      exact hA ⟨w.2.2.1 hy,hy'⟩ hya
    refine ⟨w.1.1,(le_max_left N m).trans (hk.trans w.2.1),?_⟩
    unfold D_den
    rw [D_prefix_cyl hw]
    apply (div_lt_iff₀ (D_C_pos _ _)).mpr
    have hbound := (measureReal_mono (μ := μ₀) hsub).trans_lt ((hstep k (o k)).2 w)
    have hδ : D_delta k < ε := by
      unfold D_delta
      exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : m+1≤k+4))).trans_lt hm'
    exact hbound.trans_le (mul_le_mul_of_nonneg_right hδ.le (by positivity : 0≤(μ₀).real (D_cyl w.1)))
  exact ⟨hsmall (2*(max N m)+1) (by omega) c (hodd (2*(max N m)+1) (by omega)),
    hsmall (2*(max N m)) (by omega) cᶜ (by simpa using heven (2*(max N m)) (by omega))⟩

/-- 模零包含保持密度一的点，适用于逐个实际圆柱。 -/
theorem D_one_mono {S T : Set X} (h : μ₀ (S \ T)=0) : D_one S ⊆ D_one T := by
  intro x hx
  have hsub : ∀ᵐ y ∂μ₀, y∈S → y∈T := ae_iff.mpr (by rw [show {y | ¬ (y∈S → y∈T)} = S \ T by ext y; simp [not_imp]]; exact h)
  have hle (n : ℕ) : D_den S x n ≤ D_den T x n := by
    unfold D_den
    apply div_le_div_of_nonneg_right _ (D_C_pos n x).le
    exact ENNReal.toReal_mono (measure_ne_top μ₀ _) (measure_mono_ae (by
      filter_upwards [hsub] with y hy hz using ⟨hz.1,hy hz.2⟩))
  have htop (n : ℕ) : D_den T x n ≤ 1 := by
    unfold D_den
    apply (div_le_one (D_C_pos n x)).mpr
    exact measureReal_mono inter_subset_left
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hx tendsto_const_nhds hle htop

private theorem D_not_one {S : Set X} {x : X}
    (h : ∀ N, ∃ n≥N, D_den S x n < 1/2) : x∉D_one S := by
  intro hx
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)))
  obtain ⟨n,hn,hlt⟩ := h N
  exact (not_lt_of_ge hlt.le) (hN n hn)

abbrev D_Null := {N : Set X // μ₀ N=0}
abbrev D_Borel := {c : Set X // MeasurableSet c}
abbrev D_Pos := {r : Set X // MeasurableSet r ∧ 0<μ₀ r}

def D_reaps (c : D_Borel) (r : D_Pos) : Prop :=
  μ₀ (r.1 \ c.1)=0 ∨ μ₀ (r.1 ∩ c.1)=0

/-- 单代数的显式关系型 Tukey 归约，所有零测集均允许非 Borel。 -/
theorem D_reaping :
    ∃ φ : D_Null → D_Borel, ∃ ψ : D_Pos → D_Null,
      ∀ N r, D_reaps (φ N) r → N.1 ⊆ (ψ r).1 := by
  classical
  choose c hc using fun N : D_Null => D_oscillation (D_sat N.1) (D_sat_null N.2)
  let φ (N : D_Null) : D_Borel := ⟨c N,(hc N).1⟩
  let ψ (r : D_Pos) : D_Null :=
    ⟨(D_sat (D_one r.1))ᶜ,D_sat_conull (D_one_meas _) (D_one_pos _ r.2.1 r.2.2)⟩
  refine ⟨φ,ψ,fun N r h x hx => ?_⟩
  intro hs
  obtain ⟨w,hw⟩ := mem_iUnion.mp hs
  change x+D_ext w.2 ∈ D_one r.1 at hw
  have hsat : x+D_ext w.2 ∈ D_sat N.1 := (D_sat_add N.1 w x).mpr (D_sat_sub N.1 hx)
  have hb := (hc N).2 _ hsat
  rcases h with h | h
  · exact D_not_one (fun k => (hb k (1/2) (by norm_num)).1) (D_one_mono h hw)
  · have he : r.1 \ (c N)ᶜ = r.1 ∩ c N := by ext x; simp
    exact D_not_one (fun k => (hb k (1/2) (by norm_num)).2)
      (D_one_mono (show μ₀ (r.1 \ (c N)ᶜ)=0 from he ▸ h) hw)

/-- 模有限的正元素有无穷多个正坐标；用任意晚的正坐标来表述。 -/
abbrev D_RedPos := {r : ℕ → D_Borel // ∀ k, ∃ n≥k, 0<μ₀ (r n).1}

def D_red_reaps (c : ℕ → D_Borel) (r : D_RedPos) : Prop :=
  (∀ᶠ n in atTop, μ₀ ((r.1 n).1 \ (c n).1)=0) ∨
  (∀ᶠ n in atTop, μ₀ ((r.1 n).1 ∩ (c n).1)=0)

/-- 原稿的 reduced power 归约：左边取常值序列，右边取所有正坐标的零测障碍之并。 -/
theorem D_reaping_reduced :
    ∃ φ : D_Null → D_Borel, ∃ ψ : D_RedPos → D_Null,
      ∀ N r, D_red_reaps (fun _ => φ N) r → N.1 ⊆ (ψ r).1 := by
  obtain ⟨φ,ψ,h⟩ := D_reaping
  let J (r : D_RedPos) (n : ℕ) : D_Null := if hp : 0<μ₀ (r.1 n).1 then
    ψ ⟨(r.1 n).1,(r.1 n).2,hp⟩ else ⟨∅,measure_empty⟩
  refine ⟨φ,fun r => ⟨⋃ n,(J r n).1,measure_iUnion_null fun n => (J r n).2⟩,
    fun N r hr => ?_⟩
  have hchoose : ∃ (n : ℕ) (hp : 0<μ₀ (r.1 n).1), D_reaps (φ N) ⟨(r.1 n).1,(r.1 n).2,hp⟩ := by
    rcases hr with hr | hr
    · obtain ⟨k,hk⟩ := eventually_atTop.mp hr
      obtain ⟨n,hn,hp⟩ := r.2 k
      exact ⟨n,hp,Or.inl (hk n hn)⟩
    · obtain ⟨k,hk⟩ := eventually_atTop.mp hr
      obtain ⟨n,hn,hp⟩ := r.2 k
      exact ⟨n,hp,Or.inr (hk n hn)⟩
  obtain ⟨n,hp,hn⟩ := hchoose
  intro x hx
  exact mem_iUnion.mpr ⟨n,by simpa [J,hp] using h N _ hn hx⟩


/-- 随机代数本身：Borel 集关于几乎处处相等的商。 -/
def D_setoid : Setoid D_Borel :=
  ⟨fun a b => a.1 =ᵐ[μ₀] b.1,⟨fun _ => ae_of_all _ fun _ => Iff.rfl,fun h => h.symm,fun h k => h.trans k⟩⟩
abbrev D_Alg := Quotient D_setoid
def D_class (a : D_Borel) : D_Alg := Quotient.mk D_setoid a
def D_zero : D_Alg := D_class ⟨∅,MeasurableSet.empty⟩

theorem D_class_pos (a : D_Borel) : D_class a≠D_zero ↔ 0<μ₀ a.1 := by
  rw [pos_iff_ne_zero]
  apply not_congr
  constructor
  · intro h
    exact (measure_congr (Quotient.exact h : a.1 =ᵐ[μ₀] (∅ : Set X))).trans measure_empty
  · intro h
    apply Quotient.sound
    change a.1 =ᵐ[μ₀] (∅ : Set X)
    have he : ∀ᵐ x ∂μ₀, x∉a.1 := ae_iff.mpr (by
      rw [show {x | ¬ x∉a.1}=a.1 by ext x; simp]; exact h)
    filter_upwards [he] with x hx
    simp [hx]

def D_le (a b : D_Alg) : Prop :=
  Quotient.liftOn₂ a b (fun A B => μ₀ (A.1 \ B.1)=0) fun A B A' B' ha hb => by
    apply propext
    have he : A.1 \ B.1 =ᵐ[μ₀] A'.1 \ B'.1 := by
      filter_upwards [ha,hb] with x hx hy
      simp only [Set.mem_sdiff,hx,hy]
    rw [measure_congr he]

def D_compl (a : D_Alg) : D_Alg :=
  Quotient.map (fun A : D_Borel => ⟨A.1ᶜ,A.2.compl⟩) (fun _ _ h => by
    filter_upwards [h] with x hx
    simp only [mem_compl_iff,hx]) a

/-- 商代数的序正是模零包含。 -/
theorem D_le_iff_ae (a b : D_Borel) :
    D_le (D_class a) (D_class b) ↔ ∀ᵐ x ∂μ₀, x∈a.1 → x∈b.1 := by
  change μ₀ (a.1 \ b.1)=0 ↔ _
  rw [ae_iff]
  have he : a.1 \ b.1 = {x | ¬ (x∈a.1 → x∈b.1)} := by
    ext x; simp only [Set.mem_sdiff,mem_ofPred_eq,not_imp]
  rw [he]

theorem D_le_refl (a : D_Alg) : D_le a a := by
  induction a using Quotient.inductionOn with | _ a =>
  exact (D_le_iff_ae a a).mpr (ae_of_all _ fun _ h => h)
theorem D_le_trans {a b c : D_Alg} (h : D_le a b) (k : D_le b c) : D_le a c := by
  induction a using Quotient.inductionOn with | _ a =>
  induction b using Quotient.inductionOn with | _ b =>
  induction c using Quotient.inductionOn with | _ c =>
  apply (D_le_iff_ae a c).mpr
  filter_upwards [(D_le_iff_ae a b).mp h,(D_le_iff_ae b c).mp k] with x hx hy
  exact hy ∘ hx
theorem D_le_antisymm {a b : D_Alg} (h : D_le a b) (k : D_le b a) : a=b := by
  induction a using Quotient.inductionOn with | _ a =>
  induction b using Quotient.inductionOn with | _ b =>
  apply Quotient.sound
  change a.1 =ᵐ[μ₀] b.1
  filter_upwards [(D_le_iff_ae a b).mp h,(D_le_iff_ae b a).mp k] with x hx hy
  exact ⟨hx,hy⟩

abbrev D_PosAlg := {r : D_Alg // r≠D_zero}
def D_alg_reaps (c : D_Alg) (r : D_PosAlg) : Prop :=
  D_le r.1 c ∨ D_le r.1 (D_compl c)

theorem D_reaping_alg :
    ∃ φ : D_Null → D_Alg, ∃ ψ : D_PosAlg → D_Null,
      ∀ N r, D_alg_reaps (φ N) r → N.1 ⊆ (ψ r).1 := by
  classical
  obtain ⟨φ,ψ,h⟩ := D_reaping
  let R (r : D_PosAlg) : D_Pos :=
    ⟨r.1.out.1,r.1.out.2,(D_class_pos _).mp (show D_class r.1.out≠D_zero from
      by rw [show D_class r.1.out=r.1 from Quotient.out_eq _]; exact r.2)⟩
  refine ⟨fun N => D_class (φ N),fun r => ψ (R r),fun N r hr => ?_⟩
  have he : D_class r.1.out=r.1 := Quotient.out_eq _
  unfold D_alg_reaps at hr
  rw [←he] at hr
  apply h N (R r)
  change μ₀ (r.1.out.1 \ (φ N).1)=0 ∨ μ₀ (r.1.out.1 \ (φ N).1ᶜ)=0 at hr
  simpa [D_reaps,R,sdiff_compl] using hr

/-- 实际 reduced power：随机代数序列关于最终相等的商（模有限集）。 -/
def D_red_setoid : Setoid (ℕ → D_Alg) :=
  ⟨fun a b => a =ᶠ[atTop] b,⟨fun _ => Eventually.of_forall fun _ => rfl,fun h => h.symm,fun h k => h.trans k⟩⟩
abbrev D_RedAlg := Quotient D_red_setoid
def D_red_class (a : ℕ → D_Alg) : D_RedAlg := Quotient.mk D_red_setoid a
def D_red_zero : D_RedAlg := D_red_class fun _ => D_zero

theorem D_red_class_pos (a : ℕ → D_Alg) :
    D_red_class a≠D_red_zero ↔ ∀ k, ∃ n≥k, a n≠D_zero := by
  classical
  have he : D_red_class a=D_red_zero ↔ ∀ᶠ n in atTop, a n=D_zero :=
    ⟨fun h => Quotient.exact h,fun h => Quotient.sound (s:=D_red_setoid) h⟩
  rw [ne_eq,he,eventually_atTop]
  push Not
  rfl

def D_red_le (a b : D_RedAlg) : Prop :=
  Quotient.liftOn₂ a b (fun A B => ∀ᶠ n in atTop, D_le (A n) (B n)) fun A B A' B' ha hb => by
    apply propext
    exact ⟨fun h => by filter_upwards [ha,hb,h] with n hn hm ht; simpa only [←hn,←hm] using ht,
      fun h => by filter_upwards [ha,hb,h] with n hn hm ht; simpa only [hn,hm] using ht⟩

def D_red_compl (a : D_RedAlg) : D_RedAlg :=
  Quotient.map (fun A => D_compl ∘ A) (fun A B h => by
    change D_compl ∘ A =ᶠ[atTop] D_compl ∘ B
    exact (show A =ᶠ[atTop] B from h).mono fun n hn => congrArg D_compl hn) a

/-- 模有限的商序仍是反对称的。 -/
theorem D_red_le_refl (a : D_RedAlg) : D_red_le a a := by
  induction a using Quotient.inductionOn with | _ a =>
  exact Eventually.of_forall fun n => D_le_refl (a n)
theorem D_red_le_trans {a b c : D_RedAlg} (h : D_red_le a b) (k : D_red_le b c) : D_red_le a c := by
  induction a using Quotient.inductionOn with | _ a =>
  induction b using Quotient.inductionOn with | _ b =>
  induction c using Quotient.inductionOn with | _ c =>
  filter_upwards [h,k] with n hn hm using D_le_trans hn hm
theorem D_red_le_antisymm {a b : D_RedAlg} (h : D_red_le a b) (k : D_red_le b a) : a=b := by
  induction a using Quotient.inductionOn with | _ a =>
  induction b using Quotient.inductionOn with | _ b =>
  apply Quotient.sound
  filter_upwards [h,k] with n hn hm using D_le_antisymm hn hm

/-- 等价关系与商序分别是模有限相等和模有限包含。 -/
theorem D_red_eq_iff_finite (a b : ℕ → D_Alg) :
    D_red_class a=D_red_class b ↔ {n | a n≠b n}.Finite := by
  change (Quotient.mk D_red_setoid a=Quotient.mk D_red_setoid b) ↔ _
  rw [show (Quotient.mk D_red_setoid a=Quotient.mk D_red_setoid b) ↔ a =ᶠ[atTop] b from
    ⟨fun h => Quotient.exact h,fun h => Quotient.sound (s:=D_red_setoid) h⟩]
  rw [← Nat.cofinite_eq_atTop]
  exact eventually_cofinite

theorem D_red_le_iff_finite (a b : ℕ → D_Alg) :
    D_red_le (D_red_class a) (D_red_class b) ↔ {n | ¬D_le (a n) (b n)}.Finite := by
  change (∀ᶠ n in atTop, D_le (a n) (b n)) ↔ _
  rw [← Nat.cofinite_eq_atTop]
  exact eventually_cofinite

abbrev D_RedPosAlg := {r : D_RedAlg // r≠D_red_zero}
def D_red_alg_reaps (c : D_RedAlg) (r : D_RedPosAlg) : Prop :=
  D_red_le r.1 c ∨ D_red_le r.1 (D_red_compl c)

/-- 原稿 §6 的实际商代数结论；左映射是常值序列。 -/
theorem D_reaping_reduced_alg :
    ∃ φ : D_Null → D_Alg, ∃ ψ : D_RedPosAlg → D_Null,
      ∀ N r, D_red_alg_reaps (D_red_class fun _ => φ N) r → N.1 ⊆ (ψ r).1 := by
  classical
  obtain ⟨φ,ψ,h⟩ := D_reaping_reduced
  let F (r : D_RedPosAlg) : ℕ → D_Borel := fun n => (r.1.out n).out
  have hF (r : D_RedPosAlg) (n : ℕ) : D_class (F r n)=r.1.out n := Quotient.out_eq _
  let R (r : D_RedPosAlg) : D_RedPos := ⟨F r,by
    have hr : D_red_class r.1.out≠D_red_zero := by
      rw [show D_red_class r.1.out=r.1 from Quotient.out_eq _]; exact r.2
    intro k
    obtain ⟨n,hn,hp⟩ := (D_red_class_pos _).mp hr k
    exact ⟨n,hn,(D_class_pos _).mp (by rw [hF]; exact hp)⟩⟩
  refine ⟨fun N => D_class (φ N),fun r => ψ (R r),fun N r hr => ?_⟩
  have he : D_red_class (fun n => D_class (F r n))=r.1 := by
    rw [show (fun n => D_class (F r n))=r.1.out from funext (hF r)]
    exact Quotient.out_eq _
  unfold D_red_alg_reaps at hr
  rw [←he] at hr
  apply h N (R r)
  change (∀ᶠ n in atTop, μ₀ ((F r n).1 \ (φ N).1)=0) ∨
    (∀ᶠ n in atTop, μ₀ ((F r n).1 \ (φ N).1ᶜ)=0) at hr
  simpa [D_red_reaps,R,sdiff_compl] using hr

end RandomReaping
