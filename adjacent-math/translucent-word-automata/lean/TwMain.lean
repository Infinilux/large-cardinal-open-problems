/-
整题组装：`adjacent-math/translucent-word-automata/paper/IndependentNonSemilinearity.md`
主定理——独立确定性 translucent-word 自动机的语言不是半线性的。

覆盖范围（整题三节齐全）：
- 自动机具体语义、τ 前缀码、§1 单 # 限制、§2 减半轮次与界 N ≤ 2^k、
  极端词 (ab)^(2^k)(cd)^k# 接受：`TwMachine.lean`；
- §3 半线性有限纤维线性界与指数推论：`SemilinearFiberBound.lean`；
- §3 Parikh 像与 #=1 求交、投影到 (c 数, a 数) 的半线性闭包：
  `TwSemilinearClosure.lean`；
- 本文件：Parikh 像定义与主定理组装（坐标 0=a,1=b,2=c,3=d,4=#）。
-/
import TwMachine
import SemilinearFiberBound
import TwSemilinearClosure
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

namespace Tw

open TranslucentWordAutomata

/-- Parikh 像：坐标依次为 a、b、c、d、# 的个数。 -/
def parikh (w : List Sym) : Fin 5 → ℕ :=
  ![w.count Sym.a, w.count Sym.b, w.count Sym.c, w.count Sym.d,
    w.count Sym.hash]

private lemma tw_parikh_zero (w : List Sym) : parikh w 0 = w.count Sym.a := rfl
private lemma tw_parikh_two (w : List Sym) : parikh w 2 = w.count Sym.c := rfl
private lemma tw_parikh_four (w : List Sym) : parikh w 4 = w.count Sym.hash := rfl

/-- 重复词的字母计数。 -/
private lemma tw_count_rep (x : Sym) (u : List Sym) :
    ∀ n, (tw_rep u n).count x = n * u.count x
  | 0 => by simp [tw_rep]
  | n + 1 => by
      simp [tw_rep, List.count_append, tw_count_rep x u n, Nat.succ_mul,
        Nat.add_comm]

/-- 主定理：该自动机语言的 Parikh 像不是半线性的。 -/
theorem tw_language_not_semilinear :
    ¬ SemilinearN (parikh '' {w | accepts w}) := by
  intro h
  -- §3：与 #=1 求交并投影到 (c 数, a 数)，仍半线性。
  have hS := tw_semilinear_proj_hash h
  -- 纤维有限：§1+§2 给出 N ≤ 2^k。
  have hfib : ∀ k, {N | (k, N) ∈ {(k, N) | ∃ p ∈ parikh '' {w | accepts w},
      p 4 = 1 ∧ p 2 = k ∧ p 0 = N}}.Finite := by
    intro k
    apply Set.Finite.subset (Finset.finite_toSet (Finset.range (2 ^ k + 1)))
    intro N hN
    obtain ⟨p, ⟨w, hw, rfl⟩, h4, h2, h0⟩ := hN
    rw [tw_parikh_four] at h4
    rw [tw_parikh_two] at h2
    rw [tw_parikh_zero] at h0
    obtain ⟨l, rfl, hl⟩ := tw_accepts_one_hash h4 hw
    have hc : (blocksWord l ++ [Sym.hash]).count Sym.c = countCD l := by
      simp [List.count_append, tw_count_c_blocks]
    have ha : (blocksWord l ++ [Sym.hash]).count Sym.a = countAB l := by
      simp [List.count_append, tw_count_a_blocks]
    have hbound := tw_bound hl
    have hcd : countCD l = k := by omega
    have hab : countAB l = N := by omega
    rw [hcd] at hbound
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  -- 极端词给出每个 (k, 2^k) 都在投影中，与有限纤维界矛盾。
  refine not_semilinear_finite_fibers_contains_exp hS hfib (fun k => ?_)
  refine ⟨parikh (tw_rep [Sym.a, Sym.b] (2 ^ k)
      ++ tw_rep [Sym.c, Sym.d] k ++ [Sym.hash]),
    ⟨_, tw_extremal k, rfl⟩, ?_, ?_, ?_⟩
  · rw [tw_parikh_four]
    simp [List.count_append, tw_count_rep]
  · rw [tw_parikh_two]
    simp [List.count_append, tw_count_rep]
  · rw [tw_parikh_zero]
    simp [List.count_append, tw_count_rep]

end Tw
