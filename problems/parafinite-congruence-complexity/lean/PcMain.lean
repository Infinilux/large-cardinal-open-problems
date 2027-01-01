/*
整题组装：原文 §5 末段主结论。pc_P 为 §4 单运算代数的 parafinite
同余集（ambient 编码空间 (pc_A × pc_A → Bool)）；pc_P_sigma03（§3 上界）、
pc_P_complete（任一 Σ⁰₃ 集连续归约到 pc_P）、pc_P_not_sigma02。
与 SyntacticKernel（§1）、PcUpper（§2–§3）、PcExample（§4）、
PcComplete（§5）合为整题完整形式化。
*/
import PcUpper
import PcExample
import PcComplete

namespace ParafiniteCongruence

open Set

/-- §5 的 S 与 §4 的 (4) 右端是同一个集合。 -/
theorem pc_S_eq : pc_S = {x : ℕ × ℕ → Bool | {n | {j | x (n, j) = true}.Finite}.Finite} := by
  ext x
  simp only [pc_S, mem_setOf_eq]
  constructor
  · rintro ⟨N, hN⟩
    apply Set.Finite.subset (Set.finite_lt_nat N)
    intro n hn
    by_contra hge
    have hfin : {j | x (n, j) = true}.Finite := hn
    have hnN : N ≤ n := by simpa using hge
    exact (Set.infinite_of_forall_exists_gt (fun J => by
      obtain ⟨j, hj, hjt⟩ := hN n hnN (J + 1)
      exact ⟨j, hjt, by omega⟩)) hfin
  · intro hfin
    obtain ⟨N, hN⟩ := hfin.bddAbove
    refine ⟨N + 1, fun n hn J => ?_⟩
    by_contra hcon
    push_neg at hcon
    have hrow : {j | x (n, j) = true}.Finite := by
      apply Set.Finite.subset (Set.finite_lt_nat J)
      intro j hj
      simp only [mem_setOf_eq, mem_Iio] at hj ⊢
      by_contra hge
      push_neg at hge
      exact hcon j hge hj
    have hle : n ≤ N := hN hrow
    omega


/-- §4 代数的 parafinite 同余集（ambient 编码空间）。 -/
def pc_P : Set (pc_A × pc_A → Bool) :=
  {e | IsCongruence pc_interp (fun a b => e (a, b) = true)
    ∧ Parafinite pc_interp (fun a b => e (a, b) = true)}

open Classical in
/-- x ↦ ρ_x 的编码把 S 恰好送入 pc_P。 -/
theorem pc_S_preimage :
    pc_S = (fun x : ℕ × ℕ → Bool =>
      fun uv : pc_A × pc_A => decide (pc_rho x uv.1 uv.2)) ⁻¹' pc_P := by
  rw [pc_S_eq]
  ext x
  simp only [mem_setOf_eq, mem_preimage, pc_P]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using pc_rho_congr (x := x)
    · have : Parafinite pc_interp (pc_rho x) := (pc_parafinite_iff x).mpr h
      simpa using this
  · rintro ⟨-, hpar⟩
    have : Parafinite pc_interp (pc_rho x) := by simpa using hpar
    exact (pc_parafinite_iff x).mp this

/-- Σ⁰₂ 在连续原像下封闭。 -/
theorem pc_sigma02_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {s : Set Y} (hs : Sigma02 s) :
    Sigma02 (f ⁻¹' s) := by
  obtain ⟨F, hF, rfl⟩ := hs
  refine ⟨fun n => f ⁻¹' F n, fun n => (hF n).preimage hf, ?_⟩
  rw [preimage_iUnion]

/-- 主结论下界：pc_P 不是 Σ⁰₂（原文 §5 末句）。 -/
theorem pc_P_not_sigma02 : ¬ Sigma02 pc_P := by
  intro h
  have hS := pc_S_not_sigma02
  rw [pc_S_preimage] at hS
  exact hS (pc_sigma02_preimage pc_continuous h)

open Classical in
/-- 主结论完全性：任一 Σ⁰₃ 集 D ⊆ 2^ω 连续归约到 pc_P。 -/
theorem pc_P_complete (D : Set (ℕ → Bool)) (hD : Sigma03 D) :
    ∃ f : (ℕ → Bool) → (pc_A × pc_A → Bool), Continuous f ∧ D = f ⁻¹' pc_P := by
  obtain ⟨g, hg, hDg⟩ := pc_S_complete D hD
  refine ⟨fun z uv => decide (pc_rho (g z) uv.1 uv.2),
    pc_continuous.comp hg, ?_⟩
  rw [hDg, pc_S_preimage]
  rfl

/-- §4 载体的编码（构造子进 ℕ⁴）。 -/
def pc_encode : pc_A → ℕ × ℕ × ℕ × ℕ
  | .bot => (0, 0, 0, 0)
  | .top => (1, 0, 0, 0)
  | .root n s i => (2, n, s, i.val)
  | .term n j i => (3, n, j, i.val)
  | .h => (4, 0, 0, 0)
  | .q n j => (5, n, j, 0)
  | .p k => (6, k, 0, 0)
  | .dR n s => (7, n, s, 0)
  | .dT n j => (8, n, j, 0)

instance : Countable pc_A :=
  Function.Injective.countable (f := pc_encode) (by
    intro a b h
    cases a <;> cases b <;>
      simp only [pc_encode, Prod.mk.injEq, reduceCtorEq, true_and, and_true] at h
    all_goals
      first
        | rfl
        | (obtain ⟨rfl, rfl, h⟩ := h; congr 1; exact Fin.ext h)
        | (obtain ⟨rfl, rfl⟩ := h; rfl)
        | (obtain ⟨rfl⟩ := h; rfl)
        | (exact absurd h (by decide))
        | (exact absurd h.1 (by decide)))

/-- 主结论上界特例：pc_P 是 Σ⁰₃（§3 对 §4 代数）。 -/
theorem pc_P_sigma03 : Sigma03 pc_P :=
  pc_parafiniteSet_sigma03 pc_interp

end ParafiniteCongruence
