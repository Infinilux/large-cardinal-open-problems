import FdBase
import Mathlib.Data.Nat.Pairing
import Mathlib.Analysis.SpecificLimits.Basic

/-! Alvarez–López-Martínez arXiv:2510.20240, Problem 6.1(b) 反例。
原文 EndographSensitivityCounterexample.md：构造度量空间 X（行 R_{i,b,t}，
Cantor 坐标），紧集超空间敏感，但 Zadeh 模糊扩张在 endograph 度量下不敏感。
划分 ℕ = ⊔ A_i 取 A_i = {Nat.pair (i-1) k}（原文任取无穷划分），
Cantor 坐标取 {0,1}^ℕ、加权度量 D（原文 A_i 坐标的等价实现，符号只用 x(t)）。 -/
namespace FdCounter
open Set Metric
open EndographStrongSensitivity
noncomputable section

/-- 点 (i,b,t,x)，类型为 i+1。 -/
structure Pt where
  i : ℕ
  b : Bool
  t : ℕ
  x : ℕ → Bool

/-- r(t)=i ⟺ t∈A_i，A_i 无穷。 -/
def r (t : ℕ) : ℕ := (Nat.unpair t).1 + 1

theorem r_pos (t : ℕ) : 0 < r t := Nat.succ_pos _
theorem r_pair (i k : ℕ) : r (Nat.pair i k) = i + 1 := by simp [r]

/-- 符号 s(p)。 -/
def sym (p : Pt) : ℕ :=
  if r p.t > p.i + 1 then 0
  else if r p.t < p.i + 1 then (if p.b then r p.t else 0)
  else if p.x p.t then p.i + 1 else 0

theorem sym_le (p : Pt) : sym p ≤ p.i + 1 := by
  unfold sym; split_ifs <;> omega

theorem sym_eq_self {p : Pt} (h : sym p = p.i + 1) : r p.t = p.i + 1 ∧ p.x p.t = true := by
  unfold sym at h; split_ifs at h <;> simp_all <;> omega

/-- a_t = 2^{-t-2}。 -/
def a (t : ℕ) : ℝ := (1/2) ^ (t + 2)

theorem a_pos (t : ℕ) : 0 < a t := by unfold a; positivity
theorem a_le (t : ℕ) : a t ≤ 1/4 := by
  unfold a
  calc (1/2 : ℝ) ^ (t + 2) ≤ (1/2) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1/4 := by norm_num
theorem a_succ (t : ℕ) : a (t + 1) = a t / 2 := by
  unfold a; rw [show t + 1 + 2 = (t + 2) + 1 by ring, pow_succ]; ring
theorem a_anti {s t : ℕ} (h : s ≤ t) : a t ≤ a s := by
  unfold a
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-- Cantor 坐标加权度量 D ≤ 1。 -/
def D (x y : ℕ → Bool) : ℝ :=
  ∑' k, if x k = y k then 0 else (1/2 : ℝ) ^ (k + 1)

theorem summable_half_succ : Summable fun k => (1/2 : ℝ) ^ (k + 1) := by
  simpa [pow_succ'] using summable_geometric_two.mul_left (1/2 : ℝ)

theorem D_summable (x y : ℕ → Bool) :
    Summable fun k => if x k = y k then (0 : ℝ) else (1/2) ^ (k + 1) := by
  refine Summable.of_nonneg_of_le (fun k => by split <;> positivity) (fun k => ?_)
    summable_half_succ
  split
  · positivity
  · exact le_rfl

theorem D_nonneg (x y : ℕ → Bool) : 0 ≤ D x y :=
  tsum_nonneg fun k => by split <;> positivity

theorem D_le_one (x y : ℕ → Bool) : D x y ≤ 1 := by
  calc D x y ≤ ∑' k, (1/2 : ℝ) ^ (k + 1) :=
        (D_summable x y).tsum_le_tsum (fun k => by split <;> [positivity; exact le_rfl])
          summable_half_succ
    _ = 1 := by
        have h : (∑' k, (1/2 : ℝ) ^ (k + 1)) = ∑' k, (1/2 : ℝ) * (1/2) ^ k :=
          tsum_congr fun k => by rw [pow_succ']
        rw [h, tsum_mul_left, tsum_geometric_two]; norm_num

theorem D_self (x : ℕ → Bool) : D x x = 0 := by simp [D]
theorem D_comm (x y : ℕ → Bool) : D x y = D y x := by
  unfold D; congr 1; ext k; by_cases h : x k = y k <;> simp [h, eq_comm]

theorem D_triangle (x y z : ℕ → Bool) : D x z ≤ D x y + D y z := by
  unfold D
  rw [← (D_summable x y).tsum_add (D_summable y z)]
  apply (D_summable x z).tsum_le_tsum _ ((D_summable x y).add (D_summable y z))
  intro k
  cases hx : x k <;> cases hy : y k <;> cases hz : z k <;> simp [hx, hy, hz] <;>
    linarith [pow_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) (k + 1)]

theorem D_eq_zero {x y : ℕ → Bool} (h : D x y = 0) : x = y := by
  funext k
  by_contra hk
  have hle := (D_summable x y).le_tsum k (fun j _ => by split <;> positivity)
  simp only [hk, ↓reduceIte] at hle
  unfold D at h
  rw [h] at hle
  exact absurd hle (not_le.mpr (by positivity))

theorem D_update_le (x : ℕ → Bool) (c : ℕ) (v : Bool) :
    D x (Function.update x c v) ≤ (1/2 : ℝ) ^ (c + 1) := by
  unfold D
  rw [tsum_eq_single c (fun k hk => by simp [Function.update, hk])]
  split <;> [positivity; exact le_rfl]

theorem D_lt_imp_eq {x y : ℕ → Bool} {c : ℕ}
    (h : D x y < (1/2 : ℝ) ^ (c + 1)) : x c = y c := by
  by_contra hk
  have hle := (D_summable x y).le_tsum c (fun j _ => by split <;> positivity)
  simp only [hk, ↓reduceIte] at hle
  exact absurd (hle.trans_lt h) (lt_irrefl _)

/-- 行内 ρ = a_t·D，跨行 ρ = a_t + a_u。 -/
def sameRow (p q : Pt) : Prop := p.i = q.i ∧ p.b = q.b ∧ p.t = q.t

instance (p q : Pt) : Decidable (sameRow p q) := by unfold sameRow; infer_instance

def rho (p q : Pt) : ℝ :=
  if sameRow p q then a p.t * D p.x q.x else a p.t + a q.t

theorem rho_nonneg (p q : Pt) : 0 ≤ rho p q := by
  unfold rho; split
  · exact mul_nonneg (a_pos _).le (D_nonneg _ _)
  · linarith [a_pos p.t, a_pos q.t]

theorem rho_comm (p q : Pt) : rho p q = rho q p := by
  unfold rho
  by_cases h : sameRow p q
  · have h' : sameRow q p := ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    rw [if_pos h, if_pos h', h.2.2, D_comm]
  · have h' : ¬ sameRow q p := fun hh => h ⟨hh.1.symm, hh.2.1.symm, hh.2.2.symm⟩
    rw [if_neg h, if_neg h', add_comm]

theorem rho_self (p : Pt) : rho p p = 0 := by
  unfold rho; rw [if_pos ⟨rfl, rfl, rfl⟩, D_self, mul_zero]

theorem rho_le_add (p q : Pt) : rho p q ≤ a p.t + a q.t := by
  unfold rho; split
  · rename_i h
    have : a p.t * D p.x q.x ≤ a p.t :=
      by nlinarith [a_pos p.t, D_le_one p.x q.x, D_nonneg p.x q.x]
    linarith [a_pos q.t]
  · exact le_rfl

theorem rho_of_diff {p q : Pt} (h : ¬ sameRow p q) : rho p q = a p.t + a q.t := by
  unfold rho; rw [if_neg h]

theorem rho_of_same {p q : Pt} (h : sameRow p q) : rho p q = a p.t * D p.x q.x := by
  unfold rho; rw [if_pos h]

theorem rho_triangle (p q s : Pt) : rho p s ≤ rho p q + rho q s := by
  by_cases h1 : sameRow p q <;> by_cases h2 : sameRow q s
  · have h3 : sameRow p s := ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
    rw [rho_of_same h3, rho_of_same h1, rho_of_same h2, h1.2.2, ← mul_add]
    exact mul_le_mul_of_nonneg_left (D_triangle p.x q.x s.x) (a_pos _).le
  · rw [rho_of_diff h2]
    have he : a q.t = a p.t := by rw [← h1.2.2]
    linarith [rho_le_add p s, rho_nonneg p q]
  · rw [rho_of_diff h1]
    have he : a s.t = a q.t := by rw [← h2.2.2]
    linarith [rho_le_add p s, rho_nonneg q s]
  · rw [rho_of_diff h1, rho_of_diff h2]
    linarith [rho_le_add p s, a_pos q.t]

/-- d(p,q) = 1_{s(p)≠s(q)} + ρ(p,q)。 -/
def fdDist (p q : Pt) : ℝ := (if sym p = sym q then 0 else 1) + rho p q

theorem fdDist_nonneg (p q : Pt) : 0 ≤ fdDist p q := by
  unfold fdDist; split <;> linarith [rho_nonneg p q]

instance : MetricSpace Pt where
  dist := fdDist
  dist_self p := by unfold fdDist; rw [if_pos rfl, rho_self, add_zero]
  dist_comm p q := by
    unfold fdDist; rw [rho_comm]
    by_cases h : sym p = sym q <;> simp [h, eq_comm]
  dist_triangle p q s := by
    unfold fdDist
    have h := rho_triangle p q s
    by_cases hps : sym p = sym s
    · rw [if_pos hps]; split_ifs <;> linarith [rho_nonneg p q, rho_nonneg q s]
    · rw [if_neg hps]
      have hne : sym p ≠ sym q ∨ sym q ≠ sym s := by
        by_contra hc
        push_neg at hc
        exact hps (hc.1.trans hc.2)
      rcases hne with h' | h' <;> rw [if_neg h'] <;> split_ifs <;>
        linarith [rho_nonneg p q, rho_nonneg q s]
  eq_of_dist_eq_zero {p q} h := by
    unfold fdDist at h
    have hr : rho p q = 0 := by
      split at h
      · simpa using h
      · linarith [rho_nonneg p q]
    unfold rho at hr
    split at hr
    · rename_i hrow
      have : D p.x q.x = 0 := by
        rcases mul_eq_zero.mp hr with hh | hh
        · exact absurd hh (ne_of_gt (a_pos _))
        · exact hh
      cases p; cases q
      simp only [Pt.mk.injEq]
      exact ⟨hrow.1, hrow.2.1, hrow.2.2, D_eq_zero this⟩
    · linarith [a_pos p.t, a_pos q.t]

theorem dist_eq (p q : Pt) : dist p q = fdDist p q := rfl

theorem rho_le_dist (p q : Pt) : rho p q ≤ dist p q := by
  rw [dist_eq]; unfold fdDist; split <;> linarith

theorem dist_lt_one_sym {p q : Pt} (h : dist p q < 1) : sym p = sym q := by
  rw [dist_eq] at h; unfold fdDist at h
  split at h
  · assumption
  · linarith [rho_nonneg p q]

theorem dist_sameRow {p q : Pt} (h : dist p q < a p.t) : sameRow p q := by
  by_contra hrow
  have : rho p q = a p.t + a q.t := by unfold rho; rw [if_neg hrow]
  linarith [rho_le_dist p q, a_pos q.t]

/-- 动力学 f(i,b,t,x) = (i,b,t+1,x)。 -/
def f (p : Pt) : Pt := ⟨p.i, p.b, p.t + 1, p.x⟩

theorem f_iter (n : ℕ) (p : Pt) : f^[n] p = ⟨p.i, p.b, p.t + n, p.x⟩ := by
  induction n generalizing p with
  | zero => cases p; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    cases p; rfl

theorem f_continuous : Continuous f := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨min ε (min (a p.t) (a p.t * (1/2) ^ (p.t + 2))),
    lt_min hε (lt_min (a_pos _) (mul_pos (a_pos _) (by positivity))), ?_⟩
  intro q hq
  rw [dist_comm q p] at hq
  have hq1 : dist p q < ε := lt_of_lt_of_le hq (min_le_left _ _)
  have hq2 : dist p q < a p.t :=
    lt_of_lt_of_le hq (le_trans (min_le_right _ _) (min_le_left _ _))
  have hq3 : dist p q < a p.t * (1/2) ^ (p.t + 2) :=
    lt_of_lt_of_le hq (le_trans (min_le_right _ _) (min_le_right _ _))
  have hrow := dist_sameRow hq2
  have hsym : sym p = sym q := dist_lt_one_sym (hq2.trans_le (a_le _ |>.trans (by norm_num)))
  -- 坐标 p.t+1 相同 ⇒ f 后符号相同
  have hD : D p.x q.x < (1/2) ^ (p.t + 2) := by
    have hr : rho p q = a p.t * D p.x q.x := by unfold rho; rw [if_pos hrow]
    have : a p.t * D p.x q.x < a p.t * (1/2) ^ (p.t + 2) :=
      hr ▸ lt_of_le_of_lt (rho_le_dist p q) hq3
    exact lt_of_mul_lt_mul_left this (a_pos _).le
  have hcoord : p.x (p.t + 1) = q.x (p.t + 1) := D_lt_imp_eq hD
  have hsymf : sym (f p) = sym (f q) := by
    rw [hrow.2.2] at hcoord
    unfold sym f
    rw [hrow.1, hrow.2.1, hrow.2.2]
    by_cases h1 : r (q.t + 1) > q.i + 1 <;> by_cases h2 : r (q.t + 1) < q.i + 1 <;>
      simp [h1, h2, hcoord]
  have hrhof : rho (f p) (f q) ≤ rho p q := by
    have hr1 : rho p q = a p.t * D p.x q.x := by unfold rho; rw [if_pos hrow]
    have hr2 : rho (f p) (f q) = a (p.t + 1) * D p.x q.x := by
      unfold rho f; rw [if_pos ⟨hrow.1, hrow.2.1, by rw [hrow.2.2]⟩]
    rw [hr1, hr2, a_succ]
    have : a p.t / 2 * D p.x q.x ≤ a p.t * D p.x q.x := by
      apply mul_le_mul_of_nonneg_right _ (D_nonneg _ _); linarith [a_pos p.t]
    exact this
  have hle : dist (f p) (f q) ≤ dist p q := by
    rw [dist_eq, dist_eq]; unfold fdDist
    rw [if_pos hsymf, if_pos hsym]; simpa using hrhof
  rw [dist_comm (f q) (f p)]
  exact hle.trans_lt hq1

end
end FdCounter
