module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Order.Ideal
public import Mathlib.Data.Set.BoolIndicator
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith

@[expose] public section

open Set Topology TopologicalSpace
namespace Kwela

/-- Fσδ：可数个闭集的并，再取可数交。 -/
def kw_fsδ {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ F : ℕ → ℕ → Set X, (∀ i j, IsClosed (F i j)) ∧ S = ⋂ i, ⋃ j, F i j

/-- Cantor 空间中的坏指标集，直接用特征函数表示。 -/
noncomputable def kw_bad {X : Type*} (g : ℕ → X → ℝ) (x : X) (ε : ℝ) : ℕ → Bool :=
  {n | ε ≤ g n x}.boolIndicator

def kw_convergence {X : Type*} (I : Set (ℕ → Bool)) (g : ℕ → X → ℝ) : Set X :=
  {x | ∀ ε : ℝ, 0 < ε → kw_bad g x ε ∈ I}

private theorem kw_indicator_mono {A B : Set ℕ} (h : A ⊆ B) :
    A.boolIndicator ≤ B.boolIndicator := by
  classical
  intro n
  by_cases hn : n ∈ A
  · simp [Set.boolIndicator, hn, h hn]
  · simp [Set.boolIndicator, hn]

/-- 闭截面的内部之并稠密，当且仅当每个非空基开集包含某个完全落入一片闭截面的基开集。 -/
private theorem kw_dense_iff {T : Type*} [TopologicalSpace T] {U : ℕ → Set T}
    (hU : IsTopologicalBasis (Set.range U)) (hne : ∀ k, (U k).Nonempty) (F : ℕ → Set T) :
    Dense (⋃ j, interior (F j)) ↔
      ∀ k, ∃ j m, U m ⊆ U k ∧ U m ⊆ F j := by
  constructor
  · intro h k
    obtain ⟨t, ht, hj⟩ := h.inter_open_nonempty _ (hU.isOpen (mem_range_self k)) (hne k)
    obtain ⟨j, hj⟩ := mem_iUnion.mp hj
    have ht' : t ∈ U k ∩ interior (F j) := ⟨ht,hj⟩
    obtain ⟨_, ⟨m, rfl⟩, _, hm⟩ :=
      hU.exists_subset_of_mem_open ht' ((hU.isOpen (mem_range_self k)).inter isOpen_interior)
    exact ⟨j, m, hm.trans inter_subset_left, hm.trans (inter_subset_right.trans interior_subset)⟩
  · intro h
    refine hU.dense_iff.mpr ?_
    rintro _ ⟨k, rfl⟩ _
    obtain ⟨j, m, hm, hF⟩ := h k
    obtain ⟨t, ht⟩ := hne m
    exact ⟨t, hm ht, mem_iUnion.mpr ⟨j, interior_maximal hF (hU.isOpen (mem_range_self m)) ht⟩⟩

/-- 原论文的上界在任意拓扑空间均成立，不要求 Farah 性质。
将阈值作为独立实参数，在排除等号的截面上连续化，再用 Baire 定理消去该参数。 -/
theorem kw_fsδ_convergence {X : Type*} [TopologicalSpace X] {I : Set (ℕ → Bool)}
    (hI : IsLowerSet I) (hF : kw_fsδ I) (g : ℕ → X → ℝ) (hg : ∀ n, Continuous (g n)) :
    kw_fsδ (kw_convergence I g) := by
  classical
  obtain ⟨F, hF, hEq⟩ := hF
  let T := Set.Ioi (0 : ℝ)
  let _ : BaireSpace T := (isOpen_Ioi (a := (0:ℝ))).baireSpace
  let C : Set (X × T) := {p | ∀ n, g n p.1 ≠ (p.2 : ℝ)}
  let f (p : C) : ℕ → Bool := kw_bad g p.val.1 p.val.2
  have hf : Continuous f := by
    apply continuous_pi
    intro n
    apply (continuous_bool_rng true).mpr
    have ht : Continuous (fun p : C => (p.val.2 : ℝ)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have hgn : Continuous (fun p : C => g n p.val.1) :=
      (hg n).comp (continuous_fst.comp continuous_subtype_val)
    have hset : (fun p : C => f p n) ⁻¹' {true} = {p : C | (p.val.2 : ℝ) ≤ g n p.val.1} := by
      ext p
      exact (Set.mem_iff_boolIndicator {k | (p.val.2 : ℝ) ≤ g k p.val.1} n).symm
    rw [hset]
    refine ⟨isClosed_le ht hgn, ?_⟩
    convert isOpen_lt ht hgn using 1
    ext p
    exact ⟨fun h => lt_of_le_of_ne h (Ne.symm (p.property n)), le_of_lt⟩
  -- 子空间闭集提升到原空间；只在无等号的点上比较。
  have hK (i j : ℕ) : ∃ K : Set (X × T), IsClosed K ∧
      Subtype.val ⁻¹' K = f ⁻¹' F i j :=
    Topology.IsInducing.subtypeVal.isClosed_iff.mp ((hF i j).preimage hf)
  choose K hK hLift using hK
  have hmatch (p : C) : f p ∈ I ↔ ∀ i, ∃ j, p.val ∈ K i j := by
    rw [hEq]
    simp only [mem_iInter, mem_iUnion]
    exact forall_congr' fun i => exists_congr fun j =>
      (Set.ext_iff.mp (hLift i j) p).symm
  -- 任意固定 x，仅有可数个例外阈值，其补为稠密 Gδ。
  let good (x : X) : Set T := {t | (x,t) ∈ C}
  have hgood (x : X) : IsGδ (good x) ∧ Dense (good x) := by
    have hset : good x = ⋂ n, (Subtype.val : T → ℝ) ⁻¹' {g n x}ᶜ := by
      ext t
      simp [good, C, ne_comm]
    rw [hset]
    have ho (n : ℕ) : IsOpen ((Subtype.val : T → ℝ) ⁻¹' {g n x}ᶜ) :=
      isOpen_compl_singleton.preimage continuous_subtype_val
    exact ⟨IsGδ.iInter_of_isOpen ho, dense_iInter_of_isOpen_nat ho fun n =>
      (dense_compl_singleton (g n x)).preimage
        isOpen_Ioi.isOpenEmbedding_subtypeVal.isOpenMap⟩
  -- 用可数非空开基表达闭截面的稠密内部条件。
  obtain ⟨B, hBc, hB₀, hB⟩ := TopologicalSpace.exists_countable_basis T
  have hBn : B.Nonempty := by
    obtain ⟨U, hU, _, _⟩ := hB.exists_subset_of_mem_open
      (Set.mem_univ (⟨1, by change (0:ℝ) < 1; norm_num⟩ : T)) isOpen_univ
    exact ⟨U, hU⟩
  obtain ⟨U, rfl⟩ := hBc.exists_eq_range hBn
  have hne (k) : (U k).Nonempty := nonempty_iff_ne_empty.mpr fun h => hB₀ (h ▸ mem_range_self k)
  let sectionSet (x : X) (i j : ℕ) : Set T := (fun t => (x,t)) ⁻¹' K i j
  have hs (x : X) (i j : ℕ) : IsClosed (sectionSet x i j) :=
    (hK i j).preimage (continuous_const.prodMk continuous_id)
  have hcriterion (x : X) : x ∈ kw_convergence I g ↔
      ∀ i k, ∃ j m, U m ⊆ U k ∧ U m ⊆ sectionSet x i j := by
    constructor
    · intro hx i
      have hcover : good x ⊆ ⋃ j, sectionSet x i j := by
        intro t ht
        exact mem_iUnion.mpr ((hmatch ⟨(x,t),ht⟩).mp (hx t t.property) i)
      exact (kw_dense_iff hB hne _).mp
        ((hgood x).1.dense_iUnion_interior_of_closed (hgood x).2 (hs x i) hcover)
    · intro h ε hε
      let V (i : ℕ) : Set T := ⋃ j, interior (sectionSet x i j)
      have hVo (i : ℕ) : IsOpen (V i) := isOpen_iUnion fun _ => isOpen_interior
      have hV : Dense (⋂ i, V i) :=
        dense_iInter_of_isOpen_nat hVo fun i => (kw_dense_iff hB hne _).mpr (h i)
      have hd := (hgood x).2.inter_of_Gδ (hgood x).1 (IsGδ.iInter_of_isOpen hVo) hV
      let W : Set T := (Subtype.val : T → ℝ) ⁻¹' Set.Iio ε
      obtain ⟨t, ht, htG, htV⟩ := hd.inter_open_nonempty W
        (isOpen_Iio.preimage continuous_subtype_val)
        ⟨⟨ε/2, by change (0:ℝ) < ε/2; linarith⟩, by change ε/2 < ε; exact half_lt_self hε⟩
      have hAccepted : f ⟨(x,t),htG⟩ ∈ I := (hmatch _).mpr fun i => by
        obtain ⟨j, hj⟩ := mem_iUnion.mp (mem_iInter.mp htV i)
        have htF : t ∈ sectionSet x i j := interior_subset hj
        exact ⟨j, htF⟩
      exact hI (kw_indicator_mono fun n hn => le_trans (le_of_lt ht) hn) hAccepted
  -- 将基开集的包含关系移到闭集表达式中；每个固定截点都给出闭集。
  let H (i k j m : ℕ) : Set X :=
    if U m ⊆ U k then ⋂ t ∈ U m, (fun x => (x,t)) ⁻¹' K i j else ∅
  have hH (i k j m) : IsClosed (H i k j m) := by
    dsimp [H]; split_ifs
    · exact isClosed_biInter fun t _ => (hK i j).preimage (continuous_id.prodMk continuous_const)
    · exact isClosed_empty
  refine ⟨fun n r => H (Nat.unpair n).1 (Nat.unpair n).2 (Nat.unpair r).1 (Nat.unpair r).2,
    fun _ _ => hH _ _ _ _, ?_⟩
  ext x
  simp only [mem_iInter, mem_iUnion]
  rw [hcriterion]
  constructor
  · intro h n
    obtain ⟨j,m,hm,hsec⟩ := h (Nat.unpair n).1 (Nat.unpair n).2
    refine ⟨Nat.pair j m, ?_⟩
    simp only [Nat.unpair_pair, H, hm, ↓reduceIte, mem_iInter]
    exact hsec
  · intro h i k
    obtain ⟨r,hr⟩ := h (Nat.pair i k)
    simp only [Nat.unpair_pair, H] at hr
    split_ifs at hr with hm
    · refine ⟨(Nat.unpair r).1, (Nat.unpair r).2, hm, ?_⟩
      intro t ht
      exact mem_iInter.mp (mem_iInter.mp hr t) ht
    · exact (notMem_empty x hr).elim

section Characters
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]
variable (I : Order.Ideal (ℕ → Bool)) (v : ℕ → G →+ UnitAddCircle)

/-- 由圆群特征序列和指标理想真正定义的子群。 -/
noncomputable def kw_subgroup : AddSubgroup G where
  carrier := kw_convergence (I : Set (ℕ → Bool)) (fun n x => ‖v n x‖)
  zero_mem' := by
    intro ε hε
    have hzero : kw_bad (fun n x => ‖v n x‖) (0 : G) ε = ⊥ := by
      funext n
      simp [kw_bad, Set.boolIndicator, not_le_of_gt hε]
    rw [hzero]
    exact I.bot_mem
  neg_mem' := by
    intro x hx ε hε
    simpa [kw_bad, map_neg, norm_neg] using hx ε hε
  add_mem' := by
    intro x y hx hy ε hε
    apply I.lower ?_ (I.sup_mem (hx (ε / 2) (by linarith)) (hy (ε / 2) (by linarith)))
    intro n
    simp only [kw_bad, Pi.sup_apply]
    by_cases h₁ : ε / 2 ≤ ‖v n x‖
    · simp [Set.boolIndicator, h₁]
    by_cases h₂ : ε / 2 ≤ ‖v n y‖
    · simp [Set.boolIndicator, h₂]
    have h := norm_add_le (v n x) (v n y)
    have hh : ¬ ε ≤ ‖v n x + v n y‖ := by linarith
    simp [Set.boolIndicator, hh]

/-- Kwela 原问题的肯定答案：每个 Fσδ 指标理想定义 Fσδ 特征子群。 -/
theorem kw_q_fsδ (hI : kw_fsδ (I : Set (ℕ → Bool))) (hv : ∀ n, Continuous (v n)) :
    kw_fsδ (kw_subgroup I v : Set G) :=
  kw_fsδ_convergence I.lower hI (fun n x => ‖v n x‖) (fun n => (hv n).norm)

end Characters
end Kwela
