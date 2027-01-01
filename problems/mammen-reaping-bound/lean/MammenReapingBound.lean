import Mathlib.Analysis.Real.OfDigits
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Rat
import Mathlib.Data.Rat.Denumerable
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Zorn
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Constructions
import Mathlib.Order.Filter.Pi
import Mathlib.Data.Fintype.EquivFin

/-! Törnquist–Mammen, Review of Symbolic Logic 16(4), 2023, Question 7。

整题覆盖（原文框定理链）：`max{cov(𝒩),cov(𝒨)} ≤ 𝔯 ≤ 𝔲_M ≤ 𝔲_T`，
及推论 `add(𝒩) ≤ 𝔲_M`。定义与原文对应方式：`cov(𝒩)` 取 [0,1] 的
Lebesgue 零集覆盖数（原文经二进展开把 Cantor 空间 fair-coin 零理想
识别为 Lebesgue 零理想，已有部分正是用二进展开像 `nonsplitImage` 证零测）；
`cov(𝒨)` 取 Cantor 空间 `2^ω` 的 meager 覆盖数（原文明确说标准
meager covering number 即 Cantor 空间上的）；`𝔯` 为 reaping 族大小的
sInf，`𝔲_M`、`𝔲_T` 为相应拓扑的基大小的 sInf。`𝔲_M ≤ 𝔲_T` 不引用
原文 Corollary 3.8，而是直接证：极大完美 Hausdorff 拓扑以
`{C | interior C = ∅}` 为 choices 构成同拓扑的完备 Mammen 空间。 -/

open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Cardinal BigOperators Topology

namespace MammenReapingBound

/-- Definition 1.1 (including the subsequent completeness condition). -/
structure CompleteMammen where
  topology : TopologicalSpace ℕ
  hausdorff : @T2Space ℕ topology
  perfect : ∀ U : Set ℕ, @IsOpen ℕ topology U → U.Nonempty → U.Infinite
  choices : Set (Set ℕ)
  choice_nonempty : ∃ C∈choices, C.Nonempty
  choice_union : ∀ A∈choices, ∀ B∈choices, A∪B∈choices
  choice_inter : ∀ A∈choices, ∀ B∈choices, A∩B∈choices
  choice_singleton : ∀ C∈choices, C.Nonempty → ∃ x∈C, ({x} : Set ℕ)∈choices
  disjoint_categories : ∀ C : Set ℕ, (@IsOpen ℕ topology C ∧ C∈choices) ↔ C=∅
  open_choice_inter : ∀ C∈choices, ∀ U : Set ℕ, @IsOpen ℕ topology U → C∩U∈choices
  complete : ∀ X : Set ℕ, ∃ U C : Set ℕ, @IsOpen ℕ topology U ∧ C∈choices ∧ X=U∪C

def Splits (X B : Set ℕ) : Prop := (B∩X).Infinite ∧ (B\X).Infinite

def Reaping (fam : Set (Set ℕ)) : Prop :=
  (∀ B∈fam, B.Infinite) ∧ ∀ X : Set ℕ, ∃ B∈fam, ¬ Splits X B

lemma no_open_mem_choices (M : CompleteMammen) (X : Set ℕ)
    (h : ∀ U : Set ℕ, @IsOpen ℕ M.topology U → U⊆X → U=∅) :
    X∈M.choices := by
  obtain ⟨U,C,hU,hC,he⟩ := M.complete X
  have hsub : U⊆X := he.symm ▸ subset_union_left
  rw [h U hU hsub,empty_union] at he
  rwa [he]

theorem basis_reaping (M : CompleteMammen) (fam : Set (Set ℕ))
    (hf : @IsTopologicalBasis ℕ M.topology fam) :
    Reaping {B∈fam | B.Nonempty} := by
  let : TopologicalSpace ℕ := M.topology
  refine ⟨?_,fun X => ?_⟩
  · rintro B ⟨hB,hne⟩
    exact M.perfect B (hf.isOpen hB) hne
  · by_contra! hh
    have hX : ∀ U : Set ℕ, IsOpen U → U⊆X → U=∅ := by
      intro U hU hsub
      by_contra! hne
      obtain ⟨x,hx⟩ := hne
      obtain ⟨B,hB,hxB,hBU⟩ := hf.exists_subset_of_mem_open hx hU
      have hp := (hh B ⟨hB,⟨x,hxB⟩⟩).2
      obtain ⟨y,hy⟩ := hp.nonempty
      exact hy.2 (hsub (hBU hy.1))
    have hXC : ∀ U : Set ℕ, IsOpen U → U⊆Xᶜ → U=∅ := by
      intro U hU hsub
      by_contra! hne
      obtain ⟨x,hx⟩ := hne
      obtain ⟨B,hB,hxB,hBU⟩ := hf.exists_subset_of_mem_open hx hU
      have hp := (hh B ⟨hB,⟨x,hxB⟩⟩).1
      obtain ⟨y,hy⟩ := hp.nonempty
      exact hsub (hBU hy.1) hy.2
    have h := M.choice_union X (no_open_mem_choices M X hX)
      Xᶜ (no_open_mem_choices M Xᶜ hXC)
    rw [union_compl_self] at h
    have he := (M.disjoint_categories univ).mp ⟨isOpen_univ,h⟩
    exact univ_nonempty.ne_empty he

abbrev Digits := ℕ → Fin 2

/-- Real numbers obtained from binary sequences constant on B. -/
noncomputable def constDigitImage (B : Set ℕ) (e : Fin 2) : Set ℝ :=
  Real.ofDigits '' {d : Digits | ∀ i∈B, d i=e}

noncomputable def prefixDigits {n : ℕ} (t : Finset (Fin n)) (e : Fin 2)
    (p : (↥tᶜ) → Fin 2) : Digits :=
  fun i => if hi : i<n then
    if ht : (⟨i,hi⟩ : Fin n) ∈ t then e
    else p ⟨⟨i,hi⟩,by simpa using ht⟩
  else 0

noncomputable def prefixValue {n : ℕ} (t : Finset (Fin n)) (e : Fin 2)
    (p : (↥tᶜ) → Fin 2) : ℝ :=
  ∑ i ∈ Finset.range n, Real.ofDigitsTerm (prefixDigits t e p) i

lemma prefix_cover {B : Set ℕ} {n : ℕ} (t : Finset (Fin n)) (e : Fin 2)
    (ht : ∀ i∈t, (i : ℕ)∈B) :
    constDigitImage B e ⊆ ⋃ p : (↥tᶜ) → Fin 2,
      Icc (prefixValue t e p) (prefixValue t e p + ((2 : ℝ)^n)⁻¹) := by
  rintro x ⟨d,hd,rfl⟩
  let p : (↥tᶜ) → Fin 2 := fun i => d i.val.val
  have heq : ∀ i<n, prefixDigits t e p i = d i := by
    intro i hi
    unfold prefixDigits
    rw [dite_eq_left hi]
    split
    next h => exact (hd i (ht ⟨i,hi⟩ h)).symm
    next h => rfl
  have hsum : (∑ i ∈ Finset.range n, Real.ofDigitsTerm d i) = prefixValue t e p := by
    unfold prefixValue
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.ofDigitsTerm,Real.ofDigitsTerm,heq i (Finset.mem_range.mp hi)]
  apply mem_iUnion.mpr
  refine ⟨p,?_⟩
  rw [Real.ofDigits_eq_sum_add_ofDigits d n,hsum]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.ofDigits_nonneg _))
  · change prefixValue t e p + ((2:ℝ)^n)⁻¹ * Real.ofDigits (fun i => d (i+n)) ≤
      prefixValue t e p + ((2:ℝ)^n)⁻¹
    exact add_le_add_right (mul_le_of_le_one_right (by positivity) (Real.ofDigits_le_one _)) _

lemma finite_prefix_measure_bound {B : Set ℕ} {n : ℕ} (t : Finset (Fin n)) (e : Fin 2)
    (ht : ∀ i∈t, (i : ℕ)∈B) :
    volume (constDigitImage B e) ≤ ((2 : ℝ≥0∞)⁻¹)^t.card := by
  classical
  have hc : Fintype.card ((↥tᶜ) → Fin 2) = 2^(n-t.card) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Finset.card_compl,Fintype.card_fin]
  have htn : t.card≤n := by simpa using Finset.card_le_univ t
  have hm : ∀ p : (↥tᶜ) → Fin 2,
      volume (Icc (prefixValue t e p) (prefixValue t e p+((2:ℝ)^n)⁻¹)) =
        ((2 : ℝ≥0∞)^n)⁻¹ := by
    intro p
    rw [Real.volume_Icc,add_sub_cancel_left,ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_ofNat]
  calc
    _ ≤ volume (⋃ p : (↥tᶜ) → Fin 2,
        Icc (prefixValue t e p) (prefixValue t e p+((2:ℝ)^n)⁻¹)) := measure_mono (prefix_cover t e ht)
    _ ≤ ∑' p : (↥tᶜ) → Fin 2,
        volume (Icc (prefixValue t e p) (prefixValue t e p+((2:ℝ)^n)⁻¹)) :=
          measure_iUnion_le _
    _ = ((2:ℝ≥0∞)^(n-t.card))*(((2:ℝ≥0∞)^n)⁻¹) := by
      simp_rw [hm]
      rw [tsum_fintype,Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    _ = _ := by
      rw [← ENNReal.inv_pow]
      apply (ENNReal.mul_right_inj (by positivity : ((2:ℝ≥0∞)^n) ≠ 0) (by simp)).mp
      calc
        ((2:ℝ≥0∞)^n) * ((2:ℝ≥0∞)^(n-t.card)*(((2:ℝ≥0∞)^n)⁻¹)) =
            (2:ℝ≥0∞)^(n-t.card) := by
              rw [mul_left_comm,ENNReal.mul_inv_cancel (by positivity) (by simp),mul_one]
        _ = ((2:ℝ≥0∞)^n)*(((2:ℝ≥0∞)^t.card)⁻¹) := by
              have hp : (2:ℝ≥0∞)^n = (2:ℝ≥0∞)^(n-t.card)*(2:ℝ≥0∞)^t.card := by
                rw [← pow_add, Nat.sub_add_cancel htn]
              rw [hp]
              rw [mul_assoc,ENNReal.mul_inv_cancel (by positivity) (by simp),mul_one]

lemma finite_constraints {B : Set ℕ} (hB : B.Infinite) (k : ℕ) :
    ∃ (n : ℕ) (t : Finset (Fin n)), t.card=k ∧ ∀ i∈t, (i:ℕ)∈B := by
  classical
  obtain ⟨S,hS,hfin,hcard⟩ := hB.exists_subset_ncard_eq k
  obtain ⟨m,hm⟩ := hfin.exists_le
  let n := m+1
  let f : S → Fin n := fun i => ⟨i.val,by have := hm i.val i.property; omega⟩
  have hf : Function.Injective f := fun i j h => Subtype.ext (congrArg Fin.val h)
  let : Fintype S := hfin.fintype
  let t : Finset (Fin n) := Finset.univ.map ⟨f,hf⟩
  refine ⟨n,t,?_ ,?_⟩
  · simp [t,hcard]
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact hS j.property

theorem constDigitImage_null {B : Set ℕ} (hB : B.Infinite) (e : Fin 2) :
    volume (constDigitImage B e)=0 := by
  apply le_antisymm _ bot_le
  have h : ∀ k : ℕ, volume (constDigitImage B e) ≤ ((2:ℝ≥0∞)⁻¹)^k := by
    intro k
    obtain ⟨n,t,hcard,ht⟩ := finite_constraints hB k
    rw [← hcard]
    exact finite_prefix_measure_bound t e ht
  exact ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
    (Eventually.of_forall h)

def digitSet (d : Digits) : Set ℕ := {i | d i=1}

noncomputable def nonsplitImage (B : Set ℕ) : Set ℝ :=
  Real.ofDigits '' {d : Digits | ¬ Splits (digitSet d) B}

lemma not_split_eventually_constant {B : Set ℕ} {d : Digits}
    (h : ¬ Splits (digitSet d) B) :
    ∃ (m : ℕ) (e : Fin 2), ∀ i∈B\Iio m, d i=e := by
  classical
  have hh : (B∩digitSet d).Finite ∨ (B\digitSet d).Finite := by
    by_contra! h'
    exact h ⟨h'.1,h'.2⟩
  rcases hh with hf | hf
  · obtain ⟨N,hN⟩ := hf.exists_le
    refine ⟨N+1,0,fun i hi => ?_⟩
    have hne : d i ≠ 1 := by
      intro hdi
      have hle := hN i ⟨hi.1,hdi⟩
      exact hi.2 (Nat.lt_succ_of_le hle)
    apply Fin.ext
    have hlt := (d i).isLt
    have hval : (d i).val ≠ 1 := fun hval => hne (Fin.ext hval)
    change (d i).val = 0
    omega
  · obtain ⟨N,hN⟩ := hf.exists_le
    refine ⟨N+1,1,fun i hi => ?_⟩
    by_contra hdi
    have hle := hN i ⟨hi.1,hdi⟩
    exact hi.2 (Nat.lt_succ_of_le hle)

theorem nonsplitImage_null {B : Set ℕ} (hB : B.Infinite) :
    volume (nonsplitImage B)=0 := by
  have hsub : nonsplitImage B ⊆ ⋃ m : ℕ, ⋃ e : Fin 2, constDigitImage (B\Iio m) e := by
    rintro x ⟨d,hd,rfl⟩
    obtain ⟨m,e,he⟩ := not_split_eventually_constant hd
    exact mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨e,⟨d,he,rfl⟩⟩⟩
  apply le_antisymm _ bot_le
  refine (measure_mono hsub).trans ?_
  refine (measure_iUnion_le _).trans ?_
  have hz : ∀ m : ℕ, volume (⋃ e : Fin 2, constDigitImage (B\Iio m) e)=0 := by
    intro m
    apply le_antisymm _ bot_le
    refine (measure_iUnion_le _).trans ?_
    simp only [constDigitImage_null (hB.sdiff (finite_Iio m)),tsum_zero]
    exact le_rfl
  simp only [hz,tsum_zero]
  exact le_rfl

theorem reaping_null_cover (fam : Set (Set ℕ)) (hf : Reaping fam) :
    ∃ A : Set (Set ℝ), Cardinal.mk A ≤ Cardinal.mk fam ∧
      (∀ E∈A, volume E=0) ∧ Icc (0:ℝ) 1 ⊆ ⋃₀ A := by
  let A : Set (Set ℝ) := nonsplitImage '' fam
  refine ⟨A,Cardinal.mk_image_le,?_,?_⟩
  · rintro E ⟨B,hB,rfl⟩
    exact nonsplitImage_null (hf.1 B hB)
  · intro x hx
    obtain ⟨d,_,hd⟩ := Real.ofDigits_SurjOn (b := 2) (by decide) hx
    obtain ⟨B,hB,hns⟩ := hf.2 (digitSet d)
    exact mem_sUnion.mpr ⟨nonsplitImage B,mem_image_of_mem _ hB,⟨d,hns,hd⟩⟩

/-- The usual collection of possible cardinal sizes in the definition of
the additivity of the Lebesgue-null ideal. -/
def NullAddWitnesses : Set Cardinal :=
  {κ | ∃ A : Set (Set ℝ), Cardinal.mk A=κ ∧
    (∀ E∈A, volume E=0) ∧ volume (⋃₀ A)≠0}

noncomputable def addLM : Cardinal := sInf NullAddWitnesses

theorem addLM_le_reaping (fam : Set (Set ℕ)) (hf : Reaping fam) :
    addLM ≤ Cardinal.mk fam := by
  obtain ⟨A,hA,hnull,hcover⟩ := reaping_null_cover fam hf
  have hpos : volume (⋃₀ A) ≠0 := by
    intro he
    have hle := measure_mono (μ := volume) hcover
    rw [he,Real.volume_Icc] at hle
    norm_num at hle
  have hmem : Cardinal.mk A ∈ NullAddWitnesses := ⟨A,rfl,hnull,hpos⟩
  exact (csInf_le (OrderBot.bddBelow _) hmem).trans hA

/-- The exact base-size definition from the published Mammen paper. -/
def MammenBaseSizes : Set Cardinal :=
  {κ | ∃ M : CompleteMammen, ∃ B : Set (Set ℕ),
    @IsTopologicalBasis ℕ M.topology B ∧ Cardinal.mk B=κ}

noncomputable def uM : Cardinal := sInf MammenBaseSizes

/-- Main lower bound, for every complete Mammen space and every base, with
actual Lebesgue measure on ℝ and no assumed cardinal characteristic inequality. -/
theorem problem7_base (M : CompleteMammen) (fam : Set (Set ℕ))
    (hf : @IsTopologicalBasis ℕ M.topology fam) :
    addLM ≤ Cardinal.mk fam := by
  have hr := basis_reaping M fam hf
  have hi : Cardinal.mk {B∈fam | Set.Nonempty B} ≤ Cardinal.mk fam :=
    Cardinal.mk_le_of_injective (f := fun B => (⟨B.val,B.property.1⟩ : fam))
      (fun B C h => Subtype.ext (congrArg (fun z : fam => z.val) h))
  exact (addLM_le_reaping _ hr).trans hi

-- The known existence theorem (source Theorem 1.2) is included here
-- just to remove even the nonemptiness premise from the infimum statement.
def PerfectTopology (t : TopologicalSpace ℕ) : Prop :=
  ∀ U : Set ℕ, @IsOpen ℕ t U → U.Nonempty → U.Infinite

private lemma perfect_generated {G : Set (Set ℕ)}
    (hinter : ∀ ⦃A⦄, A∈G → ∀ ⦃B⦄, B∈G → A∩B∈G)
    (hinf : ∀ A∈G, Set.Nonempty A → Set.Infinite A) :
    PerfectTopology (generateFrom G) := by
  let : TopologicalSpace ℕ := generateFrom G
  have hb : IsTopologicalBasis (insert univ G) :=
    isTopologicalBasis_of_subbasis_of_inter rfl hinter
  intro U hU hne
  obtain ⟨x,hx⟩ := hne
  obtain ⟨B,hB,hxB,hBU⟩ := hb.exists_subset_of_mem_open hx hU
  apply Set.Infinite.mono hBU
  rcases mem_insert_iff.mp hB with rfl | hB
  · exact infinite_univ
  · exact hinf B hB ⟨x,hxB⟩

private noncomputable def ratEquiv : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm

private noncomputable abbrev ratTopology : TopologicalSpace ℕ :=
  TopologicalSpace.induced ratEquiv inferInstance

private theorem ratTopology_t2 : @T2Space ℕ ratTopology := by
  let : TopologicalSpace ℕ := ratTopology
  exact (Topology.IsEmbedding.mk ⟨rfl⟩ ratEquiv.injective).t2Space

private lemma ratTopology_perfect : PerfectTopology ratTopology := by
  let : TopologicalSpace ℕ := ratTopology
  intro U hU hne
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨x,hx⟩ := hne
  obtain ⟨a,b,hab,hsub⟩ := hV.exists_Ioo_subset ⟨ratEquiv x,hx⟩
  have hI : (Ioo a b).Infinite := infinite_coe_iff.mp (Set.Ioo.infinite hab)
  exact (hI.mono hsub).preimage (by rw [ratEquiv.surjective.range_eq]; exact subset_univ _)

private def Candidates : Set (TopologicalSpace ℕ) :=
  {t | t≤ratTopology ∧ PerfectTopology t}

private lemma candidates_chain {c : Set (TopologicalSpace ℕ)}
    (hc : c⊆Candidates) (hchain : IsChain (fun a b : TopologicalSpace ℕ => b≤a) c)
    {y : TopologicalSpace ℕ} (hy : y∈c) :
    ∃ t∈Candidates, ∀ z∈c, t≤z := by
  let G : Set (Set ℕ) := {U | ∃ s∈c, @IsOpen ℕ s U}
  let t := generateFrom G
  have hle : ∀ z∈c, t≤z := by
    intro z hz
    apply TopologicalSpace.le_def.mpr
    intro U hU
    exact isOpen_generateFrom_of_mem (g := G) ⟨z,hz,hU⟩
  refine ⟨t,⟨(hle y hy).trans (hc hy).1,perfect_generated ?_ ?_⟩,hle⟩
  · rintro A ⟨s,hs,hA⟩ B ⟨z,hz,hB⟩
    rcases hchain.total hs hz with h | h
    · let : TopologicalSpace ℕ := z
      exact ⟨z,hz,(TopologicalSpace.le_def.mp h A hA).inter hB⟩
    · let : TopologicalSpace ℕ := s
      exact ⟨s,hs,hA.inter (TopologicalSpace.le_def.mp h B hB)⟩
  · rintro A ⟨s,hs,hA⟩ hne
    exact (hc hs).2 A hA hne

private theorem exists_maximal_perfect : ∃ t, Minimal (·∈Candidates) t := by
  obtain ⟨t,_,ht⟩ := zorn_ge_nonempty₀ Candidates
    (fun c hc hchain y hy => candidates_chain hc hchain hy)
    ratTopology ⟨le_rfl,ratTopology_perfect⟩
  exact ⟨t,ht⟩

private lemma dense_inter_infinite {t : TopologicalSpace ℕ} (ht : PerfectTopology t)
    (hT2 : @T2Space ℕ t) {D U : Set ℕ} (hD : @Dense ℕ t D)
    (hU : @IsOpen ℕ t U) (hne : (U∩D).Nonempty) : (U∩D).Infinite := by
  let : TopologicalSpace ℕ := t
  let : T2Space ℕ := hT2
  by_contra! hf
  have hUinf := ht U hU (hne.mono inter_subset_left)
  have hv : IsOpen (U\(U∩D)) := hU.inter hf.isClosed.isOpen_compl
  have hvne := (hUinf.sdiff hf).nonempty
  obtain ⟨z,hz⟩ := hD.inter_open_nonempty _ hv hvne
  -- The dense-set intersection and the removed finite part are incompatible.
  exact hz.1.2 ⟨hz.1.1,hz.2⟩

private theorem maximal_dense_open {t : TopologicalSpace ℕ}
    (ht : Minimal (·∈Candidates) t) (D : Set ℕ) (hD : @Dense ℕ t D) :
    @IsOpen ℕ t D := by
  let : TopologicalSpace ℕ := t
  let G : Set (Set ℕ) := {V | ∃ U : Set ℕ, IsOpen U ∧ (V=U ∨ V=U∩D)}
  have hsle : generateFrom G≤t := TopologicalSpace.le_def.mpr
    (fun U hU => isOpen_generateFrom_of_mem (g := G) ⟨U,hU,Or.inl rfl⟩)
  have hT2 : @T2Space ℕ t := t2Space_antitone ht.prop.1 ratTopology_t2
  have hsperfect : PerfectTopology (generateFrom G) := by
    apply perfect_generated
    · rintro A ⟨U,hU,hAU|hAU⟩ B ⟨V,hV,hBV|hBV⟩
      · exact ⟨U∩V,hU.inter hV,Or.inl (by rw [hAU,hBV])⟩
      · exact ⟨U∩V,hU.inter hV,Or.inr (by rw [hAU,hBV,inter_assoc])⟩
      · exact ⟨U∩V,hU.inter hV,Or.inr (by rw [hAU,hBV]; ext x; simp only [mem_inter_iff]; tauto)⟩
      · exact ⟨U∩V,hU.inter hV,Or.inr (by rw [hAU,hBV]; ext x; simp only [mem_inter_iff]; tauto)⟩
    · rintro A ⟨U,hU,hAU|hAU⟩ hne
      · rw [hAU] at hne ⊢
        exact ht.prop.2 U hU hne
      · rw [hAU] at hne ⊢
        exact dense_inter_infinite ht.prop.2 hT2 hD hU hne
  have he : generateFrom G=t := ht.eq_of_le ⟨hsle.trans ht.prop.1,hsperfect⟩ hsle
  rw [← he]
  exact isOpen_generateFrom_of_mem (g := G) ⟨univ,isOpen_univ,Or.inr (univ_inter _).symm⟩

private lemma singleton_interior_empty {t : TopologicalSpace ℕ}
    (ht : PerfectTopology t) (x : ℕ) : @interior ℕ t {x}=∅ := by
  let : TopologicalSpace ℕ := t
  by_contra! h
  have hi := ht (interior {x}) isOpen_interior h
  exact hi.not_finite ((finite_singleton x).subset interior_subset)

private theorem completeMammen_exists : Nonempty CompleteMammen := by
  obtain ⟨t,ht⟩ := exists_maximal_perfect
  let : TopologicalSpace ℕ := t
  let : T2Space ℕ := t2Space_antitone ht.prop.1 ratTopology_t2
  have hc : ∀ C : Set ℕ, interior C=∅ → IsClosed C := by
    intro C he
    have hd : Dense Cᶜ := by
      rw [dense_iff_closure_eq,closure_compl,he,compl_empty]
    exact isOpen_compl_iff.mp (maximal_dense_open ht Cᶜ hd)
  have hi : ∀ A B : Set ℕ, A⊆B → interior B=∅ → interior A=∅ := by
    intro A B hab hb
    exact eq_empty_of_subset_empty (hb ▸ interior_mono hab)
  refine ⟨{
    topology := t
    hausdorff := inferInstance
    perfect := ht.prop.2
    choices := {C | interior C=∅}
    choice_nonempty := ⟨{0},singleton_interior_empty ht.prop.2 0,singleton_nonempty _⟩
    choice_union := ?_
    choice_inter := fun A hA B _ => hi (A∩B) A inter_subset_left hA
    choice_singleton := ?_
    disjoint_categories := ?_
    open_choice_inter := fun C hC U _ => hi (C∩U) C inter_subset_left hC
    complete := ?_ }⟩
  · intro A hA B hB
    change interior (A∪B)=∅
    by_contra! hne
    let U := interior (A∪B)
    have hUs : U⊆A∪B := interior_subset
    have hUo : IsOpen U := isOpen_interior
    have hVA : ¬ U⊆A := by
      intro hsub
      have h'' : U⊆interior A := interior_maximal hsub hUo
      rw [hA] at h''
      exact hne.ne_empty (eq_empty_of_subset_empty h'')
    obtain ⟨x,hx,hxa⟩ := not_subset.mp hVA
    have hV : IsOpen (U\A) := hUo.inter (hc A hA).isOpen_compl
    have hVB : U\A⊆B := fun z hz => (hUs hz.1).resolve_left hz.2
    have h'' := interior_maximal hVB hV
    rw [hB] at h''
    exact h'' ⟨hx,hxa⟩
  · intro C _ hne
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,hx,singleton_interior_empty ht.prop.2 x⟩
  · intro C
    change (IsOpen C ∧ interior C=∅) ↔ C=∅
    constructor
    · rintro ⟨ho,he⟩
      exact ho.interior_eq.symm.trans he
    · rintro rfl
      exact ⟨isOpen_empty,interior_empty⟩
  · intro X
    refine ⟨interior X,X\interior X,isOpen_interior,?_ ,?_⟩
    · change interior (X\interior X)=∅
      have h1 : interior (X\interior X) ⊆ interior X :=
        interior_maximal (interior_subset.trans sdiff_subset) isOpen_interior
      have h2 : interior (X\interior X) ⊆ (interior X)ᶜ :=
        interior_subset.trans (sdiff_subset_compl _ _)
      exact eq_empty_of_subset_empty (by simpa only [inter_compl_self] using subset_inter h1 h2)
    · exact (union_sdiff_cancel interior_subset).symm

/-- The exact, unconditional infimum formulation of Q7. -/
theorem problem7 : addLM ≤ uM := by
  obtain ⟨M⟩ := completeMammen_exists
  let B : Set (Set ℕ) := {U | @IsOpen ℕ M.topology U}
  have hB : @IsTopologicalBasis ℕ M.topology B := by
    let : TopologicalSpace ℕ := M.topology
    exact isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h) (fun a U ha ho => ⟨U,ho,ha,Subset.rfl⟩)
  apply le_csInf
  · exact ⟨Cardinal.mk B, M,B,hB,rfl⟩
  · rintro κ ⟨M',B',hB',rfl⟩
    exact problem7_base M' B' hB'

/-! ## 框定理链：`max{cov(𝒩),cov(𝒨)} ≤ 𝔯 ≤ 𝔲_M ≤ 𝔲_T` -/

/-- reaping 族的可能大小；`𝔯` 为其 sInf。 -/
def ReapingSizes : Set Cardinal :=
  {κ | ∃ fam : Set (Set ℕ), Reaping fam ∧ Cardinal.mk fam = κ}

noncomputable def reapingNum : Cardinal := sInf ReapingSizes

/-- [0,1] 的 Lebesgue 零集覆盖的可能大小；`cov(𝒩)` 为其 sInf。 -/
def CovNullSizes : Set Cardinal :=
  {κ | ∃ A : Set (Set ℝ), Cardinal.mk A = κ ∧
    (∀ E ∈ A, volume E = 0) ∧ Icc (0 : ℝ) 1 ⊆ ⋃₀ A}

noncomputable def covNull : Cardinal := sInf CovNullSizes

/-- Cantor 空间 `2^ω` 的 meager 覆盖的可能大小；`cov(𝒨)` 为其 sInf。 -/
def CovMeagreSizes : Set Cardinal :=
  {κ | ∃ A : Set (Set Digits), Cardinal.mk A = κ ∧
    (∀ E ∈ A, IsMeagre E) ∧ (univ : Set Digits) ⊆ ⋃₀ A}

noncomputable def covMeagre : Cardinal := sInf CovMeagreSizes

/-- 极大完美 Hausdorff 拓扑：无严格更细的完美 Hausdorff 拓扑
（拓扑序中 `s ≤ t` 表示 `s` 更细）。 -/
def MaximalPerfect (t : TopologicalSpace ℕ) : Prop :=
  @T2Space ℕ t ∧ PerfectTopology t ∧
    ∀ s : TopologicalSpace ℕ, @T2Space ℕ s → PerfectTopology s → s ≤ t → t ≤ s

/-- 极大完美 Hausdorff 拓扑的基的可能大小；`𝔲_T` 为其 sInf。 -/
def MaxPerfectBaseSizes : Set Cardinal :=
  {κ | ∃ t : TopologicalSpace ℕ, MaximalPerfect t ∧
    ∃ B : Set (Set ℕ), @IsTopologicalBasis ℕ t B ∧ Cardinal.mk B = κ}

noncomputable def uT : Cardinal := sInf MaxPerfectBaseSizes

lemma exists_basis (t : TopologicalSpace ℕ) :
    ∃ B : Set (Set ℕ), @IsTopologicalBasis ℕ t B := by
  refine ⟨{U | @IsOpen ℕ t U}, ?_⟩
  let : TopologicalSpace ℕ := t
  exact isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h)
    (fun a U ha ho => ⟨U, ho, ha, Subset.rfl⟩)

lemma reapingSizes_nonempty : ReapingSizes.Nonempty := by
  refine ⟨Cardinal.mk {B : Set ℕ | B.Infinite}, {B | B.Infinite}, ⟨fun _ hB => hB, fun X => ?_⟩, rfl⟩
  by_cases hX : X.Infinite
  · exact ⟨X, hX, fun h => by simpa using h.2⟩
  · exact ⟨univ, infinite_univ, fun h => hX (by simpa using h.1)⟩

lemma covNullSizes_nonempty : CovNullSizes.Nonempty := by
  refine ⟨Cardinal.mk ((fun x : ℝ => {x}) '' Icc 0 1), _, rfl, ?_, ?_⟩
  · rintro E ⟨x, _, rfl⟩
    simp
  · intro x hx
    exact mem_sUnion.mpr ⟨{x}, ⟨x, hx, rfl⟩, rfl⟩

/-- Cantor 空间中：若每点任意有限坐标外都能翻转一坐标离开 `s`，
则 `s` 内点为空（有限圆柱基论证）。 -/
lemma digits_interior_empty {s : Set Digits}
    (h : ∀ d ∈ s, ∀ I : Finset ℕ, ∃ i ∉ I, Function.update d i (d i + 1) ∉ s) :
    interior s = ∅ := by
  apply eq_empty_of_forall_notMem
  intro d hd
  have hnhds : s ∈ 𝓝 d := mem_interior_iff_mem_nhds.mp hd
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨I, t, ht, hsub⟩ := hnhds
  obtain ⟨i, hiI, hi⟩ := h d (interior_subset hd) I
  apply hi
  apply hsub
  intro j hj
  have hji : j ≠ i := fun hh => hiI (hh ▸ hj)
  rw [Function.update_of_ne hji]
  exact mem_of_mem_nhds (ht j)

lemma digits_singleton_meagre (d : Digits) : IsMeagre ({d} : Set Digits) := by
  apply IsNowhereDense.isMeagre
  rw [IsNowhereDense, isClosed_singleton.closure_eq]
  apply digits_interior_empty
  intro d' hd' I
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset I
  refine ⟨i, hi, ?_⟩
  rw [mem_singleton_iff] at hd'
  subst hd'
  intro hmem
  rw [mem_singleton_iff] at hmem
  have := congrFun hmem i
  rw [Function.update_self] at this
  exact (by decide : ∀ e : Fin 2, e + 1 ≠ e) _ this

lemma covMeagreSizes_nonempty : CovMeagreSizes.Nonempty := by
  refine ⟨Cardinal.mk ((fun d : Digits => {d}) '' univ), _, rfl, ?_, ?_⟩
  · rintro E ⟨d, _, rfl⟩
    exact digits_singleton_meagre d
  · intro d _
    exact mem_sUnion.mpr ⟨{d}, ⟨d, mem_univ d, rfl⟩, rfl⟩

/-- 在无穷坐标集上取常值的二进序列集：闭且内点空，即 nowhere dense
（原文：有限圆柱不能规定无穷多坐标）。 -/
lemma constDigits_nowhereDense {B : Set ℕ} (hB : B.Infinite) (e : Fin 2) :
    IsNowhereDense {d : Digits | ∀ i ∈ B, d i = e} := by
  have hclosed : IsClosed {d : Digits | ∀ i ∈ B, d i = e} := by
    have he : {d : Digits | ∀ i ∈ B, d i = e} =
        ⋂ i ∈ B, (fun d : Digits => d i) ⁻¹' {e} := by
      ext d
      simp
    rw [he]
    exact isClosed_biInter fun i _ => isClosed_singleton.preimage (continuous_apply i)
  rw [IsNowhereDense, hclosed.closure_eq]
  apply digits_interior_empty
  intro d hd I
  obtain ⟨i, hiB, hiI⟩ : ∃ i ∈ B, i ∉ I := by
    by_contra hc
    push Not at hc
    exact hB ((Finset.finite_toSet I).subset fun i hi => hc i hi)
  refine ⟨i, hiI, fun hmem => ?_⟩
  have h1 := hmem i hiB
  rw [Function.update_self, hd i hiB] at h1
  exact (by decide : ∀ e : Fin 2, e + 1 ≠ e) _ h1

/-- `E_B`：不 split `B` 的特征函数集（Cantor 空间版）。 -/
def nonsplitDigits (B : Set ℕ) : Set Digits :=
  {d | ¬ Splits (digitSet d) B}

/-- 原文：`E_B` 是可数个 nowhere dense 集之并，故 meager。 -/
theorem nonsplitDigits_meagre {B : Set ℕ} (hB : B.Infinite) :
    IsMeagre (nonsplitDigits B) := by
  have hsub : nonsplitDigits B ⊆
      ⋃ m : ℕ, ⋃ e : Fin 2, {d : Digits | ∀ i ∈ B \ Iio m, d i = e} := by
    intro d hd
    obtain ⟨m, e, he⟩ := not_split_eventually_constant hd
    exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨e, he⟩⟩
  exact IsMeagre.mono hsub (isMeagre_iUnion fun m => isMeagre_iUnion fun e =>
    (constDigits_nowhereDense (hB.sdiff (finite_Iio m)) e).isMeagre)

lemma covNull_le_of_reaping {fam : Set (Set ℕ)} (hf : Reaping fam) :
    covNull ≤ Cardinal.mk fam := by
  obtain ⟨A, hA, hnull, hcover⟩ := reaping_null_cover fam hf
  have hmem : Cardinal.mk A ∈ CovNullSizes := ⟨A, rfl, hnull, hcover⟩
  exact (csInf_le (OrderBot.bddBelow _) hmem).trans hA

lemma covMeagre_le_of_reaping {fam : Set (Set ℕ)} (hf : Reaping fam) :
    covMeagre ≤ Cardinal.mk fam := by
  have hcover : (univ : Set Digits) ⊆ ⋃₀ (nonsplitDigits '' fam) := by
    intro d _
    obtain ⟨B, hB, hns⟩ := hf.2 (digitSet d)
    exact mem_sUnion.mpr ⟨nonsplitDigits B, mem_image_of_mem _ hB, hns⟩
  have hmeagre : ∀ E ∈ nonsplitDigits '' fam, IsMeagre E := by
    rintro E ⟨B, hB, rfl⟩
    exact nonsplitDigits_meagre (hf.1 B hB)
  have hmem : Cardinal.mk (nonsplitDigits '' fam) ∈ CovMeagreSizes :=
    ⟨nonsplitDigits '' fam, rfl, hmeagre, hcover⟩
  exact (csInf_le (OrderBot.bddBelow _) hmem).trans Cardinal.mk_image_le

lemma reapingNum_le_of_reaping {fam : Set (Set ℕ)} (hf : Reaping fam) :
    reapingNum ≤ Cardinal.mk fam := by
  have hmem : Cardinal.mk fam ∈ ReapingSizes := ⟨fam, hf, rfl⟩
  exact csInf_le (OrderBot.bddBelow _) hmem

theorem covNull_le_reapingNum : covNull ≤ reapingNum := by
  apply le_csInf reapingSizes_nonempty
  rintro _ ⟨fam, hf, rfl⟩
  exact covNull_le_of_reaping hf

theorem covMeagre_le_reapingNum : covMeagre ≤ reapingNum := by
  apply le_csInf reapingSizes_nonempty
  rintro _ ⟨fam, hf, rfl⟩
  exact covMeagre_le_of_reaping hf

/-- 原文末段：覆盖 [0,1] 的零集族并集非零，故 `add(𝒩) ≤ cov(𝒩)`。 -/
theorem addLM_le_covNull : addLM ≤ covNull := by
  apply le_csInf covNullSizes_nonempty
  rintro _ ⟨A, rfl, hnull, hcover⟩
  have hpos : volume (⋃₀ A) ≠ 0 := by
    intro he
    have hle := measure_mono (μ := volume) hcover
    rw [he, Real.volume_Icc] at hle
    norm_num at hle
  have hmem : Cardinal.mk A ∈ NullAddWitnesses := ⟨A, rfl, hnull, hpos⟩
  exact csInf_le (OrderBot.bddBelow _) hmem

lemma mammenBaseSizes_nonempty : MammenBaseSizes.Nonempty := by
  obtain ⟨M⟩ := completeMammen_exists
  obtain ⟨B, hB⟩ := exists_basis M.topology
  exact ⟨Cardinal.mk B, M, B, hB, rfl⟩

/-- 基（删空集）是 reaping 族，故 `𝔯 ≤ 𝔲_M`。 -/
theorem reapingNum_le_uM : reapingNum ≤ uM := by
  apply le_csInf mammenBaseSizes_nonempty
  rintro _ ⟨M, B, hB, rfl⟩
  refine (reapingNum_le_of_reaping (basis_reaping M B hB)).trans ?_
  exact Cardinal.mk_le_of_injective (f := fun b => (⟨b.val, b.property.1⟩ : B))
    (fun b c h => Subtype.ext (congrArg (fun z : B => z.val) h))

/-- 极大完美 Hausdorff 拓扑中稠密集是开集：把 `U ∩ D` 加入生成元
得到的更细拓扑仍完美，由极大性只能等于原拓扑。 -/
private theorem maximal_dense_open' {t : TopologicalSpace ℕ}
    (ht : MaximalPerfect t) (D : Set ℕ) (hD : @Dense ℕ t D) :
    @IsOpen ℕ t D := by
  let : TopologicalSpace ℕ := t
  let G : Set (Set ℕ) := {V | ∃ U : Set ℕ, IsOpen U ∧ (V = U ∨ V = U ∩ D)}
  have hsle : generateFrom G ≤ t := TopologicalSpace.le_def.mpr
    (fun U hU => isOpen_generateFrom_of_mem (g := G) ⟨U, hU, Or.inl rfl⟩)
  have hsperfect : PerfectTopology (generateFrom G) := by
    apply perfect_generated
    · rintro A ⟨U, hU, hAU | hAU⟩ B ⟨V, hV, hBV | hBV⟩
      · exact ⟨U ∩ V, hU.inter hV, Or.inl (by rw [hAU, hBV])⟩
      · exact ⟨U ∩ V, hU.inter hV, Or.inr (by rw [hAU, hBV, inter_assoc])⟩
      · exact ⟨U ∩ V, hU.inter hV, Or.inr (by rw [hAU, hBV]; ext x; simp only [mem_inter_iff]; tauto)⟩
      · exact ⟨U ∩ V, hU.inter hV, Or.inr (by rw [hAU, hBV]; ext x; simp only [mem_inter_iff]; tauto)⟩
    · rintro A ⟨U, hU, hAU | hAU⟩ hne
      · rw [hAU] at hne ⊢
        exact ht.2.1 U hU hne
      · rw [hAU] at hne ⊢
        exact dense_inter_infinite ht.2.1 ht.1 hD hU hne
  have he : generateFrom G = t :=
    le_antisymm hsle (ht.2.2 _ (t2Space_antitone hsle ht.1) hsperfect hsle)
  rw [← he]
  exact isOpen_generateFrom_of_mem (g := G) ⟨univ, isOpen_univ, Or.inr (univ_inter _).symm⟩

/-- 原文 Corollary 3.8 的内容直接证明：极大完美 Hausdorff 拓扑
以 `{C | interior C = ∅}` 为 choices 构成同拓扑的完备 Mammen 空间。 -/
theorem exists_completeMammen_of_maximal {t : TopologicalSpace ℕ}
    (ht : MaximalPerfect t) : ∃ M : CompleteMammen, M.topology = t := by
  let : TopologicalSpace ℕ := t
  let : T2Space ℕ := ht.1
  have hc : ∀ C : Set ℕ, interior C = ∅ → IsClosed C := by
    intro C he
    have hd : Dense Cᶜ := by
      rw [dense_iff_closure_eq, closure_compl, he, compl_empty]
    exact isOpen_compl_iff.mp (maximal_dense_open' ht Cᶜ hd)
  have hi : ∀ A B : Set ℕ, A ⊆ B → interior B = ∅ → interior A = ∅ := by
    intro A B hab hb
    exact eq_empty_of_subset_empty (hb ▸ interior_mono hab)
  refine ⟨{
    topology := t
    hausdorff := ht.1
    perfect := ht.2.1
    choices := {C | interior C = ∅}
    choice_nonempty := ⟨{0}, singleton_interior_empty ht.2.1 0, singleton_nonempty _⟩
    choice_union := ?_
    choice_inter := fun A hA B _ => hi (A ∩ B) A inter_subset_left hA
    choice_singleton := ?_
    disjoint_categories := ?_
    open_choice_inter := fun C hC U _ => hi (C ∩ U) C inter_subset_left hC
    complete := ?_ }, rfl⟩
  · intro A hA B hB
    change interior (A ∪ B) = ∅
    by_contra! hne
    let U := interior (A ∪ B)
    have hUs : U ⊆ A ∪ B := interior_subset
    have hUo : IsOpen U := isOpen_interior
    have hVA : ¬ U ⊆ A := by
      intro hsub
      have h'' : U ⊆ interior A := interior_maximal hsub hUo
      rw [hA] at h''
      exact hne.ne_empty (eq_empty_of_subset_empty h'')
    obtain ⟨x, hx, hxa⟩ := not_subset.mp hVA
    have hV : IsOpen (U \ A) := hUo.inter (hc A hA).isOpen_compl
    have hVB : U \ A ⊆ B := fun z hz => (hUs hz.1).resolve_left hz.2
    have h'' := interior_maximal hVB hV
    rw [hB] at h''
    exact h'' ⟨hx, hxa⟩
  · intro C _ hne
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, singleton_interior_empty ht.2.1 x⟩
  · intro C
    change (IsOpen C ∧ interior C = ∅) ↔ C = ∅
    constructor
    · rintro ⟨ho, he⟩
      exact ho.interior_eq.symm.trans he
    · rintro rfl
      exact ⟨isOpen_empty, interior_empty⟩
  · intro X
    refine ⟨interior X, X \ interior X, isOpen_interior, ?_, ?_⟩
    · change interior (X \ interior X) = ∅
      have h1 : interior (X \ interior X) ⊆ interior X :=
        interior_maximal (interior_subset.trans sdiff_subset) isOpen_interior
      have h2 : interior (X \ interior X) ⊆ (interior X)ᶜ :=
        interior_subset.trans (sdiff_subset_compl _ _)
      exact eq_empty_of_subset_empty (by simpa only [inter_compl_self] using subset_inter h1 h2)
    · exact (union_sdiff_cancel interior_subset).symm

lemma maxPerfectBaseSizes_nonempty : MaxPerfectBaseSizes.Nonempty := by
  obtain ⟨t, ht⟩ := exists_maximal_perfect
  have hmax : MaximalPerfect t := by
    refine ⟨t2Space_antitone ht.prop.1 ratTopology_t2, ht.prop.2, fun s _ hsperf hst => ?_⟩
    exact ht.le_of_le ⟨hst.trans ht.prop.1, hsperf⟩ hst
  obtain ⟨B, hB⟩ := exists_basis t
  exact ⟨Cardinal.mk B, t, hmax, B, hB, rfl⟩

/-- 每个极大完美 Hausdorff 拓扑的基也是完备 Mammen 空间的基，
故 `𝔲_M ≤ 𝔲_T`。 -/
theorem uM_le_uT : uM ≤ uT := by
  apply le_csInf maxPerfectBaseSizes_nonempty
  rintro _ ⟨t, ht, B, hB, rfl⟩
  obtain ⟨M, hM⟩ := exists_completeMammen_of_maximal ht
  exact csInf_le (OrderBot.bddBelow _) ⟨M, B, by rwa [hM], rfl⟩

/-- 原文框定理：`max{cov(𝒩),cov(𝒨)} ≤ 𝔯 ≤ 𝔲_M ≤ 𝔲_T`。 -/
theorem mammen_chain :
    max covNull covMeagre ≤ reapingNum ∧ reapingNum ≤ uM ∧ uM ≤ uT :=
  ⟨sup_le covNull_le_reapingNum covMeagre_le_reapingNum,
    reapingNum_le_uM, uM_le_uT⟩

/-- Question 7 的肯定回答，经框定理链：`add(𝒩) ≤ cov(𝒩) ≤ 𝔯 ≤ 𝔲_M`。 -/
theorem problem7_of_chain : addLM ≤ uM :=
  (addLM_le_covNull.trans covNull_le_reapingNum).trans reapingNum_le_uM

#print axioms mammen_chain
#print axioms problem7_of_chain
#print axioms nonsplitDigits_meagre

end MammenReapingBound
