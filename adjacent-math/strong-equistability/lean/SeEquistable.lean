/-
强等稳定代入反例（原文 §2–§3 抽象部分）之一：通用定义。
normal weighting：非负且每个极大独立集权重和为 1。
equistable：存在 normal weighting 使权重和为 1 的集合必为极大独立集
（反方向由 normal 定义自动成立）。
strongly equistable：每个非空、非极大独立集 S 与每个 γ ≤ 1，
存在 normal weighting 使 S 权重 ≠ γ。
本文件另证 K₂（Bool 上的完全图）强等稳定。
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

open Finset SimpleGraph

namespace Se

variable {W : Type*} [Fintype W] {G : SimpleGraph W}

/-- normal weighting：非负，每个极大独立集权重和为 1。 -/
def SeNormal (G : SimpleGraph W) (x : W → ℝ) : Prop :=
  (∀ v, 0 ≤ x v) ∧ ∀ S : Finset W, Maximal G.IsIndepSet (S : Set W) →
    ∑ v ∈ S, x v = 1

/-- equistable：存在 normal weighting，权重和为 1 的集合必极大独立。 -/
def SeEquistable (G : SimpleGraph W) : Prop :=
  ∃ x : W → ℝ, SeNormal G x ∧ ∀ S : Finset W, ∑ v ∈ S, x v = 1 →
    Maximal G.IsIndepSet (S : Set W)

/-- strongly equistable（原文定义）。 -/
def SeStronglyEquistable (G : SimpleGraph W) : Prop :=
  ∀ S : Finset W, S.Nonempty → ¬ Maximal G.IsIndepSet (S : Set W) →
    ∀ γ : ℝ, γ ≤ 1 → ∃ x : W → ℝ, SeNormal G x ∧ ∑ v ∈ S, x v ≠ γ

/-- 极大独立集的逐点刻画：独立，且集外每点都与集内某点相邻。 -/
theorem se_maximalIndep_iff {S : Finset W} :
    Maximal G.IsIndepSet (S : Set W) ↔
      G.IsIndepSet (S : Set W) ∧ ∀ v ∉ S, ∃ u ∈ S, G.Adj v u := by
  classical
  constructor
  · intro h
    refine ⟨h.1, fun v hv => ?_⟩
    by_contra hc
    push_neg at hc
    have hi : G.IsIndepSet (↑(insert v S) : Set W) := by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact hc b hb
      · exact fun hadj => hc a ha hadj.symm
      · exact h.1 ha hb hab
    have hsub := h.2 hi (show (↑S : Set W) ⊆ ↑(insert v S) from fun a ha =>
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp ha)))
    have : v ∈ (↑S : Set W) := hsub (by simp)
    exact hv this
  · rintro ⟨hi, hmax⟩
    refine ⟨hi, fun t ht hsub => ?_⟩
    intro v hv
    by_contra hvS
    obtain ⟨u, huS, hadj⟩ := hmax v (by simpa using hvS)
    exact ht hv (hsub (by simpa using huS)) (fun h => hvS (h ▸ huS)) hadj

/-- K₂ 的极大独立集恰为单点集。 -/
theorem se_k2_maximal_iff {S : Finset Bool} :
    Maximal (⊤ : SimpleGraph Bool).IsIndepSet (S : Set Bool) ↔ ∃ b, S = {b} := by
  constructor
  · intro h
    have hclass : S = ∅ ∨ S = {true} ∨ S = {false} ∨ S = Finset.univ := by
      have : ∀ T : Finset Bool, T = ∅ ∨ T = {true} ∨ T = {false} ∨ T = Finset.univ := by
        decide
      exact this S
    rcases hclass with rfl | rfl | rfl | rfl
    · exfalso
      have hi : (⊤ : SimpleGraph Bool).IsIndepSet (↑({true} : Finset Bool) : Set Bool) := by
        intro a ha b hb hab
        simp at ha hb
        exact absurd (ha.trans hb.symm) hab
      have := h.2 hi (by simp)
      simp at this
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
    · exfalso
      have hadj := h.1 (show true ∈ (↑(Finset.univ : Finset Bool) : Set Bool) by simp)
        (show false ∈ (↑(Finset.univ : Finset Bool) : Set Bool) by simp) (by decide)
      exact hadj (by simp)
  · rintro ⟨b, rfl⟩
    rw [se_maximalIndep_iff]
    constructor
    · intro a ha c hc hac
      simp at ha hc
      exact absurd (ha.trans hc.symm) hac
    · intro v hv
      simp only [Finset.mem_singleton] at hv
      exact ⟨b, Finset.mem_singleton_self b, by simp [hv]⟩

/-- K₂ 强等稳定：唯一非空非极大独立集是全集，权重恒为 2。 -/
theorem se_k2_strongly : SeStronglyEquistable (⊤ : SimpleGraph Bool) := by
  intro S hS hmax γ hγ
  have hclass : S = ∅ ∨ S = {true} ∨ S = {false} ∨ S = Finset.univ := by
    have : ∀ T : Finset Bool, T = ∅ ∨ T = {true} ∨ T = {false} ∨ T = Finset.univ := by
      decide
    exact this S
  have hSuni : S = Finset.univ := by
    rcases hclass with rfl | rfl | rfl | rfl
    · exact absurd hS (by simp)
    · exact absurd (se_k2_maximal_iff.mpr ⟨true, rfl⟩) hmax
    · exact absurd (se_k2_maximal_iff.mpr ⟨false, rfl⟩) hmax
    · rfl
  refine ⟨fun _ => 1, ⟨fun _ => zero_le_one, fun T hT => ?_⟩, ?_⟩
  · obtain ⟨b, rfl⟩ := se_k2_maximal_iff.mp hT
    simp
  · rw [hSuni]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_ofNat, mul_one]
    intro h
    linarith

end Se
