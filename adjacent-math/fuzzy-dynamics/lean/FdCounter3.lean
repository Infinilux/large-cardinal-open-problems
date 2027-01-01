import FdCounter2

/-! Problem 6.1(b) 反例续：endograph 不敏感（原文 §3）。 -/
namespace FdCounter
open Set Metric
open EndographStrongSensitivity
noncomputable section

theorem sym_r_lt {p : Pt} (h : r p.t < p.i + 1) :
    sym p = if p.b then r p.t else 0 := by
  unfold sym; rw [if_neg (by omega), if_pos h]

theorem sym_r_gt {p : Pt} (h : r p.t > p.i + 1) : sym p = 0 := by
  unfold sym; rw [if_pos h]

theorem sym_pos {p : Pt} (h : 0 < sym p) : sym p = r p.t ∧ r p.t ≤ p.i + 1 := by
  unfold sym at h ⊢
  by_cases h1 : r p.t > p.i + 1
  · rw [if_pos h1] at h; omega
  by_cases h2 : r p.t < p.i + 1
  · rw [if_neg h1, if_pos h2] at h ⊢
    cases hb : p.b <;> simp [hb] at h ⊢ <;> omega
  · rw [if_neg h1, if_neg h2] at h ⊢
    cases hx : p.x p.t <;> simp [hx] at h ⊢ <;> omega

/-- 原文 §3 的行代表点与等级 h_i = 1-(i-1)/m（此处 k=i-1）。 -/
def ptOf (k : ℕ) (b : Bool) : Pt := ⟨k, b, 0, fun _ => false⟩
def grade (m k : ℕ) : ℝ := 1 - k / m

theorem grade_le_one (m k : ℕ) : grade m k ≤ 1 := by
  unfold grade
  have : (0:ℝ) ≤ k / m := by positivity
  linarith

theorem grade_ge {m k : ℕ} (hk : k < m) : 1 / (m : ℝ) ≤ grade m k := by
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  unfold grade
  rw [div_le_iff₀ hm]
  have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  field_simp
  linarith

def Sset (m : ℕ) : Set (Pt × ℝ) :=
  {p | ∃ k < m, ∃ b, p = (ptOf k b, grade m k)}

theorem Sset_finite (m : ℕ) : (Sset m).Finite := by
  apply Set.Finite.subset (s := (fun q : ℕ × Bool => (ptOf q.1 q.2, grade m q.1)) ''
    (↑(Finset.range m) ×ˢ univ))
  · exact (Finset.finite_toSet _ |>.prod Set.finite_univ).image _
  · rintro p ⟨k, hk, b, rfl⟩
    exact ⟨(k, b), ⟨Finset.mem_coe.mpr (Finset.mem_range.mpr hk), mem_univ b⟩, rfl⟩

theorem Sset_bound {m : ℕ} (hm : 0 < m) : ∀ a ∈ Sset m, 0 ≤ a.2 ∧ a.2 ≤ 1 := by
  rintro a ⟨k, hk, b, rfl⟩
  exact ⟨le_trans (by positivity) (grade_ge hk), grade_le_one m k⟩

theorem Sset_normal {m : ℕ} (hm : 0 < m) : ∃ x, (x, 1) ∈ Sset m :=
  ⟨ptOf 0 false, 0, hm, false, by simp [grade]⟩

/-- 原文 §3 的模糊集 u：2m 个代表点，等级 h_i。 -/
def uOf (m : ℕ) (hm : 0 < m) : Fuzzy Pt :=
  finiteSet (Sset m) (Sset_finite m) (Sset_bound hm) (Sset_normal hm)

theorem uOf_char {m : ℕ} (hm : 0 < m) {p : Pt × ℝ} (hp : p ∈ (uOf m hm).E) :
    p.2 = 0 ∨ ∃ k < m, ∃ b, p.1 = ptOf k b ∧ p.2 ≤ grade m k := by
  rcases (mem_finiteSet _ _ _ _ p).mp hp with h | ⟨a, ha, he, -, hpa⟩
  · exact Or.inl h
  · obtain ⟨k, hk, b, rfl⟩ := ha
    exact Or.inr ⟨k, hk, b, he, hpa⟩

theorem uOf_rep {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : k < m) (b : Bool) :
    (ptOf k b, grade m k) ∈ (uOf m hm).E :=
  finite_member _ _ _ _ ⟨k, hk, b, rfl⟩

theorem mem_iter (w : Fuzzy Pt) (n : ℕ) (p : Pt × ℝ) :
    p ∈ ((zadeh f f_continuous)^[n] w).E ↔
      p.2 = 0 ∨ ∃ q ∈ w.E, f^[n] q.1 = p.1 ∧ q.2 = p.2 := by
  rw [zadeh_iterate_E]
  exact mem_zadeh _ _ _

/-- 高点的来源：行 k,b、原点距代表点 <δ、等级 ≤ h_k+δ。 -/
def Origin (w : Fuzzy Pt) (n m : ℕ) (δ : ℝ) : Prop :=
  ∀ p ∈ ((zadeh f f_continuous)^[n] w).E, δ < p.2 →
    ∃ k < m, ∃ b, ∃ q0, p.1 = f^[n] q0 ∧ dist q0 (ptOf k b) < δ ∧
      p.2 ≤ grade m k + δ

/-- 每行供给：原点距代表点 <δ、等级 h_k-δ 的点在迭代像中。 -/
def Supply (w : Fuzzy Pt) (n m : ℕ) (δ : ℝ) : Prop :=
  ∀ k < m, ∀ b, ∃ q0, dist q0 (ptOf k b) < δ ∧
    (f^[n] q0, grade m k - δ) ∈ ((zadeh f f_continuous)^[n] w).E

theorem origin_uOf {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    Origin (uOf m hm) n m δ := by
  intro p hp hp2
  rcases (mem_iter _ n p).mp hp with h | ⟨q, hq, hq1, hq2⟩
  · exfalso; linarith
  · rcases uOf_char hm hq with h | ⟨k, hk, b, h1, h2⟩
    · exfalso; linarith
    · exact ⟨k, hk, b, ptOf k b, by rw [← hq1, h1], by
        rw [dist_self]; exact hδ, by rw [← hq2]; linarith⟩

theorem supply_uOf {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ)
    (hδm : δ < 1 / (2 * m)) (n : ℕ) : Supply (uOf m hm) n m δ := by
  intro k hk b
  refine ⟨ptOf k b, by rw [dist_self]; exact hδ, ?_⟩
  apply (mem_iter (uOf m hm) n (f^[n] (ptOf k b), grade m k - δ)).mpr
    (Or.inr ⟨(ptOf k b, grade m k - δ), ?_, rfl, rfl⟩)
  exact (uOf m hm).down (uOf_rep hm hk b)
    (by have h1 := grade_ge hk
        have h2 : (1:ℝ) / (2 * m) ≤ 1 / m := by
          apply one_div_le_one_div_of_le (by positivity)
          have : (m:ℝ) ≤ 2 * m := by
            have : (0:ℝ) ≤ m := by positivity
            linarith
          exact this
        linarith) (by linarith)

theorem origin_of_close {m : ℕ} (hm : 0 < m) {δ : ℝ} {v : Fuzzy Pt}
    (hv : dE v (uOf m hm) < δ) (n : ℕ) : Origin v n m δ := by
  intro p hp hp2
  rcases (mem_iter _ n p).mp hp with h | ⟨q, hq, hq1, hq2⟩
  · exfalso
    have hδpos : 0 < δ := lt_of_le_of_lt (by
      have := hausdorffDist_nonneg (s := v.E) (t := (uOf m hm).E)
      unfold dE at hv; linarith) hv
    linarith
  · obtain ⟨s, hs, hdist⟩ := exists_dist_lt_of_hausdorffDist_lt hq hv (dE_finite v _)
    rcases uOf_char hm hs with h | ⟨k, hk, b, h1, h2⟩
    · have : dist q.2 s.2 ≤ dist q s := by
        rw [Prod.dist_eq]; exact le_max_right _ _
      rw [h] at this
      simp only [dist_zero_right, Real.norm_eq_abs] at this
      have hq2' : 0 ≤ q.2 := (v.bound q hq).1
      rw [abs_of_nonneg hq2'] at this
      exfalso; linarith
    · refine ⟨k, hk, b, q.1, hq1.symm, ?_, ?_⟩
      · have : dist q.1 s.1 ≤ dist q s := by
          rw [Prod.dist_eq]; exact le_max_left _ _
        rw [h1] at this; linarith
      · have hle : dist q.2 s.2 ≤ dist q s := by
          rw [Prod.dist_eq]; exact le_max_right _ _
        rw [Real.dist_eq] at hle
        have := abs_le.mp (hle.trans hdist.le)
        rw [← hq2]; linarith

theorem supply_of_close {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδm : δ < 1 / (2 * m))
    {v : Fuzzy Pt} (hv : dE v (uOf m hm) < δ) (n : ℕ) : Supply v n m δ := by
  intro k hk b
  obtain ⟨q, hq, hdist⟩ := exists_dist_lt_of_hausdorffDist_lt'
    (uOf_rep hm hk b) hv (dE_finite v _)
  refine ⟨q.1, ?_, ?_⟩
  · have : dist q.1 (ptOf k b) ≤ dist q (ptOf k b, grade m k) := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    linarith
  · apply (mem_iter v n (f^[n] q.1, grade m k - δ)).mpr
      (Or.inr ⟨(q.1, grade m k - δ), ?_, rfl, rfl⟩)
    have hle : dist q.2 (grade m k) ≤ dist q (ptOf k b, grade m k) := by
      rw [Prod.dist_eq]; exact le_max_right _ _
    rw [Real.dist_eq] at hle
    have habs := abs_le.mp (hle.trans hdist.le)
    have h1 := grade_ge hk
    have h2 : (1:ℝ) / (2 * m) ≤ 1 / m := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (0:ℝ) ≤ m := by positivity
      linarith
    exact v.down hq (by linarith) (by linarith)

end
end FdCounter
