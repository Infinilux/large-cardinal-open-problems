/-
小题狂做 problems/qi-lty-critical-cut-height §1 有限 Laver 表引理形式化。

原文 PaperProof.md §1：标准 Laver 表 A_N（元素 1,…,d，d=2^N，
d⋆x=x，p<d 时 p⋆1=p+1，p⋆(q+1)=(p⋆q)⋆(p+1)）中，奇数生成元 a
从恒等元 d 出发右迭代，首次返回 d 前的最后一元是 d−1。

完全按原文路线：行不等式（p<d 时行 p 元素全 >p）保证迭代严格递增直至
返回；模 h=2^(N−1) 约化是到 A_{N−1} 的同态，约化后的迭代是小表中的
同类迭代，由对 N 的归纳得最后一元 b≡h−1 (mod h)，即 b=h−1 或 2h−1；
(h−1) 行奇数列恒为 h（该行在 h,2h 间交替），故 b≠h−1，b=2h−1=d−1。

运算以燃料递归定义：测度 μ(d,p,q)=(d−p)d+q 在两步递归
(p,q)→(p,q−1)、(p,q)→(p⋆(q−1),p+1) 下严格减小（后者用行不等式
p⋆(q−1)>p），燃料取 μ 本身，lt_f_spec 证燃料无关性与行不等式。
约化同态证明中 q=h+1 一步需要小表末列恒为恒等元
（x<2^m ⟹ x⋆2^m=2^m），与同态一起对 m 归纳（lt_hom_last）；
末列结论的证明用轨道 o(k)=x⋆(k+1) 的周期与约化轨道周期整除 h 的计数。

未做：§2 有向商序与最大元、§3 Question 3 的无限高度反例（LTY/I2 部分）。
-/
import Mathlib.Tactic.Ring

namespace Lt

/-- 燃料版 Laver 运算：`lt_f d f p q`，d 为表大小，f 为燃料。 -/
def lt_f : ℕ → ℕ → ℕ → ℕ → ℕ
  | _, 0, _, q => q
  | d, f + 1, p, q =>
      if p = d then q
      else if q = 1 then p + 1
      else lt_f d f (lt_f d f p (q - 1)) (p + 1)

/-- 测度：递归两步都使它严格减小。 -/
def lt_μ (d p q : ℕ) : ℕ := (d - p) * d + q

/-- Laver 表 A_n 的运算，燃料取测度本身。 -/
def lt_op (n p q : ℕ) : ℕ := lt_f (2 ^ n) (lt_μ (2 ^ n) p q) p q

theorem lt_pow_succ_two (m : ℕ) : 2 ^ (m + 1) = 2 * 2 ^ m := by
  rw [pow_succ]; exact mul_comm _ _

theorem lt_two_pow_pos (m : ℕ) : 0 < 2 ^ m := by
  induction m with
  | zero => exact Nat.zero_lt_one
  | succ m ih => rw [lt_pow_succ_two]; omega

/-- 测度减小：r>p 时 (r,p+1) 的测度小于 (p,q)（q>1）。 -/
theorem lt_μ_lt {d p q r : ℕ} (hpd : p < d) (hq : 1 < q) (hr : p < r) (hrd : r ≤ d) :
    lt_μ d r (p + 1) < lt_μ d p q := by
  have h1 : (d - r) * d + d ≤ (d - p) * d := by
    have h2 : d - r + 1 ≤ d - p := by omega
    calc (d - r) * d + d = (d - r + 1) * d := by ring
      _ ≤ (d - p) * d := Nat.mul_le_mul_right d h2
  unfold lt_μ; omega

theorem lt_f_id {d f q : ℕ} (hf : 1 ≤ f) : lt_f d f d q = q := by
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  simp [lt_f]

theorem lt_f_one {d f p : ℕ} (hf : 1 ≤ f) (hpd : p ≠ d) : lt_f d f p 1 = p + 1 := by
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  simp [lt_f, hpd]

theorem lt_f_succ {d f p q : ℕ} (hpd : p ≠ d) (hq : q ≠ 1) :
    lt_f d (f + 1) p q = lt_f d f (lt_f d f p (q - 1)) (p + 1) := by
  simp [lt_f, hpd, hq]

/-- 燃料无关性、值域与行不等式。 -/
theorem lt_f_spec : ∀ f d p q, 1 ≤ p → p ≤ d → 1 ≤ q → q ≤ d → lt_μ d p q ≤ f →
    lt_f d f p q = lt_f d (lt_μ d p q) p q ∧ 1 ≤ lt_f d f p q ∧ lt_f d f p q ≤ d ∧
    (p < d → p < lt_f d f p q) := by
  intro f
  induction f using Nat.strong_induction_on with
  | _ f ih =>
    intro d p q hp hpd hq hqd hμ
    have hμpos : 1 ≤ lt_μ d p q := by unfold lt_μ; omega
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    by_cases hpd' : p = d
    · subst hpd'
      have hμq : lt_μ p p q = q := by unfold lt_μ; simp
      rw [lt_f_id (by omega), hμq, lt_f_id hq]
      exact ⟨rfl, hq, hqd, fun h => by omega⟩
    · have hplt : p < d := lt_of_le_of_ne hpd hpd'
      by_cases hq1 : q = 1
      · subst hq1
        rw [lt_f_one (by omega) hpd', lt_f_one hμpos hpd']
        exact ⟨rfl, by omega, by omega, fun _ => by omega⟩
      · have hq2 : 1 < q := by omega
        set r := lt_f d f p (q - 1) with hr_def
        have hμ1 : lt_μ d p (q - 1) ≤ f := by unfold lt_μ at hμ ⊢; omega
        have ih1 := ih f (Nat.lt_succ_self f) d p (q - 1) hp hpd (by omega) (by omega) hμ1
        have hrgt : p < r := ih1.2.2.2 hplt
        have hμr : lt_μ d r (p + 1) < lt_μ d p q := lt_μ_lt hplt hq2 hrgt ih1.2.2.1
        have ih2 := ih f (Nat.lt_succ_self f) d r (p + 1) ih1.2.1 ih1.2.2.1
          (by omega) (by omega) (by omega)
        have hstep : lt_f d (f + 1) p q = lt_f d f r (p + 1) := lt_f_succ hpd' hq1
        have hμeq : lt_μ d p (q - 1) = lt_μ d p q - 1 := by unfold lt_μ; omega
        have hinner : lt_f d (lt_μ d p q - 1) p (q - 1) = r := by
          rw [← hμeq, ← ih1.1]
        have ih3 := ih (lt_μ d p q - 1) (by omega) d r (p + 1) ih1.2.1 ih1.2.2.1
          (by omega) (by omega) (by omega)
        have hstepμ : lt_f d (lt_μ d p q) p q = lt_f d (lt_μ d p q - 1) r (p + 1) := by
          conv_lhs => rw [show lt_μ d p q = (lt_μ d p q - 1) + 1 by omega]
          rw [lt_f_succ hpd' hq1, hinner]
        refine ⟨?_, ?_, ?_, fun _ => ?_⟩
        · rw [hstep, ih2.1, ← ih3.1, hstepμ]
        · rw [hstep]; exact ih2.2.1
        · rw [hstep]; exact ih2.2.2.1
        · rw [hstep]
          by_cases hrd : r = d
          · have hf1 : 1 ≤ f := by unfold lt_μ at hμ1; omega
            rw [hrd, lt_f_id hf1]; omega
          · have := ih2.2.2.2 (lt_of_le_of_ne ih1.2.2.1 hrd); omega

/-- 运算值域与行不等式：p<d 时 p⋆q>p。 -/
theorem lt_op_bounds {n p q : ℕ} (hp : 1 ≤ p) (hpd : p ≤ 2 ^ n)
    (hq : 1 ≤ q) (hqd : q ≤ 2 ^ n) :
    1 ≤ lt_op n p q ∧ lt_op n p q ≤ 2 ^ n ∧ (p < 2 ^ n → p < lt_op n p q) := by
  unfold lt_op
  exact (lt_f_spec _ _ _ _ hp hpd hq hqd le_rfl).2

theorem lt_op_id {n q : ℕ} (hq : 1 ≤ q) : lt_op n (2 ^ n) q = q := by
  unfold lt_op
  have hμq : lt_μ (2 ^ n) (2 ^ n) q = q := by unfold lt_μ; simp
  rw [hμq, lt_f_id hq]

theorem lt_op_one {n p : ℕ} (hpd : p < 2 ^ n) : lt_op n p 1 = p + 1 := by
  unfold lt_op
  apply lt_f_one _ (ne_of_lt hpd)
  unfold lt_μ; omega

/-- 定义递推：p⋆q=(p⋆(q−1))⋆(p+1)（p<d，q>1）。 -/
theorem lt_op_succ {n p q : ℕ} (hp : 1 ≤ p) (hpd : p < 2 ^ n)
    (hq : 1 < q) (hqd : q ≤ 2 ^ n) :
    lt_op n p q = lt_op n (lt_op n p (q - 1)) (p + 1) := by
  set d := 2 ^ n with hd
  set r := lt_op n p (q - 1) with hr_def
  have hb := lt_op_bounds hp (le_of_lt hpd) (by omega : 1 ≤ q - 1) (by omega)
  have hrgt : p < r := hb.2.2 hpd
  have hμr : lt_μ d r (p + 1) < lt_μ d p q := lt_μ_lt hpd hq hrgt hb.2.1
  have hμeq : lt_μ d p (q - 1) = lt_μ d p q - 1 := by unfold lt_μ; omega
  have ih3 := lt_f_spec (lt_μ d p q - 1) d r (p + 1) hb.1 hb.2.1
    (by omega) (by omega) (by omega)
  unfold lt_op
  conv_lhs => rw [show lt_μ d p q = (lt_μ d p q - 1) + 1 by
    have h1 : 1 ≤ lt_μ d p q := by unfold lt_μ; omega
    omega]
  rw [lt_f_succ (ne_of_lt hpd) (by omega : q ≠ 1)]
  have hinner : lt_f d (lt_μ d p q - 1) p (q - 1) = r := by
    rw [← hμeq]; rfl
  rw [hinner, ih3.1]

/-- 模 h 约化：余数 0 以 h 代表。 -/
def lt_red (h x : ℕ) : ℕ := if x ≤ h then x else x - h

theorem lt_red_bounds {h x : ℕ} (_hh : 1 ≤ h) (hx : 1 ≤ x) (hxd : x ≤ 2 * h) :
    1 ≤ lt_red h x ∧ lt_red h x ≤ h := by
  unfold lt_red; split_ifs <;> omega

theorem lt_red_eq_h {h x : ℕ} (hxd : x ≤ 2 * h) (hx : lt_red h x = h) :
    x = h ∨ x = 2 * h := by
  unfold lt_red at hx; split_ifs at hx <;> omega

theorem lt_red_of_lt {h p : ℕ} (_hh : 1 ≤ h) (_hp : 1 ≤ p) (_hpd : p < 2 * h)
    (hrp : lt_red h p < h) : lt_red h (p + 1) = lt_red h p + 1 := by
  unfold lt_red at hrp ⊢; split_ifs at hrp ⊢ <;> omega

theorem lt_red_one {h : ℕ} (hh : 1 ≤ h) : lt_red h 1 = 1 := by
  unfold lt_red; split_ifs; omega

theorem lt_red_two_mul {h : ℕ} (hh : 1 ≤ h) : lt_red h (2 * h) = h := by
  unfold lt_red; split_ifs <;> omega

/-- 轨道 o(k)=x⋆(k+1)：o(0)=x+1，o(k+1)=o(k)⋆(x+1)。 -/
def lt_orb (n x : ℕ) : ℕ → ℕ
  | 0 => x + 1
  | k + 1 => lt_op n (lt_orb n x k) (x + 1)

theorem lt_orb_bounds {n x : ℕ} (hx : 1 ≤ x) (hxd : x < 2 ^ n) :
    ∀ k, 1 ≤ lt_orb n x k ∧ lt_orb n x k ≤ 2 ^ n := by
  intro k
  induction k with
  | zero => exact ⟨by show 1 ≤ x + 1; omega, by show x + 1 ≤ 2 ^ n; omega⟩
  | succ k ih =>
    have hb := lt_op_bounds ih.1 ih.2 (by omega : 1 ≤ x + 1) (by omega)
    exact ⟨hb.1, hb.2.1⟩

theorem lt_orb_eq_op {n x : ℕ} (hx : 1 ≤ x) (hxd : x < 2 ^ n) :
    ∀ k, k + 1 ≤ 2 ^ n → lt_orb n x k = lt_op n x (k + 1) := by
  intro k
  induction k with
  | zero => intro _; exact (lt_op_one hxd).symm
  | succ k ih =>
    intro hk
    have h1 : lt_orb n x (k + 1) = lt_op n (lt_op n x (k + 1)) (x + 1) := by
      show lt_op n (lt_orb n x k) (x + 1) = _
      rw [ih (by omega)]
    have hsucc := lt_op_succ (n := n) (p := x) (q := k + 2) hx hxd (by omega) hk
    rw [show k + 2 - 1 = k + 1 by omega] at hsucc
    rw [h1, ← hsucc]

/-- 约化同态：已知小表末列恒为恒等元时，模 2^m 约化是同态。 -/
theorem lt_hom_of_last {m : ℕ}
    (hm : ∀ x, 1 ≤ x → x < 2 ^ m → lt_op m x (2 ^ m) = 2 ^ m) :
    ∀ p q, 1 ≤ p → p ≤ 2 ^ (m + 1) → 1 ≤ q → q ≤ 2 ^ (m + 1) →
      lt_red (2 ^ m) (lt_op (m + 1) p q) =
        lt_op m (lt_red (2 ^ m) p) (lt_red (2 ^ m) q) := by
  set h := 2 ^ m with hh_def
  have hh : 1 ≤ h := lt_two_pow_pos m
  have hd : 2 ^ (m + 1) = 2 * h := lt_pow_succ_two m
  have hid : ∀ p q, p = 2 * h → 1 ≤ q → q ≤ 2 * h →
      lt_red h (lt_op (m + 1) p q) = lt_op m (lt_red h p) (lt_red h q) := by
    intro p q hp hq hqd
    subst hp
    rw [lt_red_two_mul hh, show (2 * h : ℕ) = 2 ^ (m + 1) by rw [hd], lt_op_id hq]
    have hb := lt_red_bounds hh hq hqd
    exact (lt_op_id hb.1).symm
  -- 对 d−p 归纳（行自下而上），内层对 q 归纳
  have key : ∀ k p, 2 * h - p ≤ k → 1 ≤ p → p ≤ 2 * h →
      ∀ q, 1 ≤ q → q ≤ 2 * h →
        lt_red h (lt_op (m + 1) p q) = lt_op m (lt_red h p) (lt_red h q) := by
    intro k
    induction k with
    | zero =>
      intro p hk hp hpd q hq hqd
      exact hid p q (by omega) hq hqd
    | succ k ihk =>
      intro p hk hp hpd q
      by_cases hpd' : p = 2 * h
      · intro hq hqd; exact hid p q hpd' hq hqd
      · have hplt : p < 2 * h := lt_of_le_of_ne hpd hpd'
        intro hq hqd
        induction q with
        | zero => omega
        | succ q ihq =>
          cases q with
          | zero =>
            -- q+1=1：p⋆1=p+1
            rw [lt_op_one (by rw [hd]; exact hplt), lt_red_one hh]
            by_cases hrp : lt_red h p = h
            · have hp_eq : p = h := by
                rcases lt_red_eq_h hpd hrp with h1 | h1
                · exact h1
                · omega
              subst hp_eq
              have h1 : lt_red h (h + 1) = 1 := by unfold lt_red; split_ifs <;> omega
              rw [h1, hrp, lt_op_id (by omega : 1 ≤ 1)]
            · have hrplt : lt_red h p < h :=
                lt_of_le_of_ne (lt_red_bounds hh hp hpd).2 hrp
              rw [lt_red_of_lt hh hp hplt hrplt,
                lt_op_one (show lt_red h p < 2 ^ m from hrplt)]
          | succ q =>
            -- 当前列 q+2：递推一步
            set r := lt_op (m + 1) p (q + 1) with hr_def
            have hb := lt_op_bounds hp (by rw [hd]; exact le_of_lt hplt)
              (by omega : 1 ≤ q + 1) (by rw [hd]; omega)
            have hrgt : p < r := hb.2.2 (by rw [hd]; exact hplt)
            have hrec : lt_op (m + 1) p (q + 2) = lt_op (m + 1) r (p + 1) :=
              lt_op_succ hp (by rw [hd]; exact hplt) (by omega) (by rw [hd]; exact hqd)
            rw [hrec,
              ihk r (by omega) hb.1 (by rw [← hd]; exact hb.2.1) (p + 1) (by omega) (by omega),
              ihq (by omega) (by omega)]
            by_cases hrp : lt_red h p = h
            · have hp_eq : p = h := by
                rcases lt_red_eq_h hpd hrp with h1 | h1
                · exact h1
                · omega
              subst hp_eq
              have h1 : lt_red h (h + 1) = 1 := by unfold lt_red; split_ifs <;> omega
              rw [h1, hrp, lt_op_id (lt_red_bounds hh (by omega) (by omega)).1,
                lt_op_id (lt_red_bounds hh (by omega) (by omega)).1]
              -- red(q+1)⋆1 = red(q+2)
              by_cases hrq : lt_red h (q + 1) = h
              · have hq_eq : q + 1 = h := by
                  rcases lt_red_eq_h (by omega : q + 1 ≤ 2 * h) hrq with h2 | h2
                  · exact h2
                  · omega
                have h2 : lt_red h (q + 2) = 1 := by
                  unfold lt_red; split_ifs <;> omega
                rw [h2, hrq, lt_op_id (by omega : 1 ≤ 1)]
              · have hrqlt : lt_red h (q + 1) < h :=
                  lt_of_le_of_ne (lt_red_bounds hh (by omega) (by omega)).2 hrq
                rw [lt_red_of_lt hh (by omega) (by omega) hrqlt,
                  lt_op_one (show lt_red h (q + 1) < 2 ^ m from hrqlt)]
            · have hrplt : lt_red h p < h :=
                lt_of_le_of_ne (lt_red_bounds hh hp hpd).2 hrp
              rw [lt_red_of_lt hh hp hplt hrplt]
              by_cases hq2 : q + 2 ≤ h
              · have e1 : lt_red h (q + 2) = q + 2 := by unfold lt_red; split_ifs; omega
                have e2 : lt_red h (q + 1) = q + 1 := by
                  unfold lt_red; split_ifs <;> omega
                rw [e1, e2]
                exact (lt_op_succ (lt_red_bounds hh hp hpd).1 hrplt
                  (by omega : 1 < q + 2) (by omega)).symm
              · by_cases hq2' : q + 2 = h + 1
                · have e1 : lt_red h (q + 2) = 1 := by
                    unfold lt_red; split_ifs; omega
                  have e2 : lt_red h (q + 1) = h := by
                    unfold lt_red; split_ifs <;> omega
                  rw [e1, e2, hm _ (lt_red_bounds hh hp hpd).1 hrplt,
                    lt_op_id (by omega : 1 ≤ lt_red h p + 1),
                    lt_op_one (show lt_red h p < 2 ^ m from hrplt)]
                · have e1 : lt_red h (q + 2) = q + 2 - h := by
                    unfold lt_red; split_ifs; omega
                  have e2 : lt_red h (q + 1) = q + 1 - h := by
                    unfold lt_red; split_ifs <;> omega
                  rw [e1, e2]
                  have hsucc := lt_op_succ (n := m) (p := lt_red h p) (q := q + 2 - h)
                    (lt_red_bounds hh hp hpd).1 hrplt (by omega) (by omega)
                  rw [show q + 2 - h - 1 = q + 1 - h by omega] at hsucc
                  exact hsucc.symm
  intro p q hp hpd hq hqd
  exact key (2 * h) p (by omega) hp (by rw [← hd]; exact hpd) q hq
    (by rw [← hd]; exact hqd)

/-- 末列结论：已知约化同态与小表末列时，x⋆d=d。 -/
theorem lt_last_of_hom {m : ℕ}
    (hm : ∀ x, 1 ≤ x → x < 2 ^ m → lt_op m x (2 ^ m) = 2 ^ m)
    (hhom : ∀ p q, 1 ≤ p → p ≤ 2 ^ (m + 1) → 1 ≤ q → q ≤ 2 ^ (m + 1) →
      lt_red (2 ^ m) (lt_op (m + 1) p q) =
        lt_op m (lt_red (2 ^ m) p) (lt_red (2 ^ m) q)) :
    ∀ x, 1 ≤ x → x < 2 ^ (m + 1) → lt_op (m + 1) x (2 ^ (m + 1)) = 2 ^ (m + 1) := by
  set h := 2 ^ m with hh_def
  have hh : 1 ≤ h := lt_two_pow_pos m
  have hd : 2 ^ (m + 1) = 2 * h := lt_pow_succ_two m
  intro x hx hxd
  have hx2 : x < 2 * h := by rw [← hd]; exact hxd
  set s := lt_op (m + 1) x (2 ^ (m + 1)) with hs_def
  have hb := lt_op_bounds hx (le_of_lt hxd) (by omega : 1 ≤ 2 ^ (m + 1)) le_rfl
  have hsx : x < s := hb.2.2 hxd
  have hreds : lt_red h s = h := by
    rw [hs_def, hhom x _ hx (le_of_lt hxd) (by omega) le_rfl, hd, lt_red_two_mul hh]
    by_cases hrx : lt_red h x = h
    · rw [hrx]; exact lt_op_id hh
    · have hrxlt : lt_red h x < h :=
        lt_of_le_of_ne (lt_red_bounds hh hx (le_of_lt hx2)).2 hrx
      exact hm _ (lt_red_bounds hh hx (le_of_lt hx2)).1 hrxlt
  rcases lt_red_eq_h (by rw [← hd]; exact hb.2.1) hreds with hs | hs
  · -- s=h：导出矛盾，此时必 x<h
    exfalso
    have hxh : x < h := by omega
    -- 轨道 o 与约化轨道 o'
    set o := lt_orb (m + 1) x with ho_def
    set o' := lt_orb m x with ho'_def
    have hob : ∀ k, 1 ≤ o k ∧ o k ≤ 2 ^ (m + 1) := lt_orb_bounds hx hxd
    have ho_d : o (2 * h - 1) = h := by
      have e := lt_orb_eq_op hx hxd (2 * h - 1) (by rw [hd]; omega)
      rw [show 2 * h - 1 + 1 = 2 ^ (m + 1) by rw [hd]; omega] at e
      rw [ho_def, e]; exact hs
    have hred_orb : ∀ k, lt_red h (o k) = o' k := by
      intro k
      induction k with
      | zero =>
        show lt_red h (x + 1) = x + 1
        unfold lt_red; split_ifs <;> omega
      | succ k ih =>
        show lt_red h (lt_op (m + 1) (o k) (x + 1)) = lt_op m (o' k) (x + 1)
        rw [hhom _ _ (hob k).1 (hob k).2 (by omega) (by rw [hd]; omega), ih]
        congr 1
        unfold lt_red; split_ifs <;> omega
    have ho'_h : o' (h - 1) = h := by
      have e := lt_orb_eq_op hx hxh (h - 1) (by omega)
      rw [show h - 1 + 1 = h by omega] at e
      rw [ho'_def, e]; exact hm x hx hxh
    have ho_h : o (h - 1) = h ∨ o (h - 1) = 2 * h := by
      have h1 : lt_red h (o (h - 1)) = h := by rw [hred_orb]; exact ho'_h
      exact lt_red_eq_h (by rw [← hd]; exact (hob _).2) h1
    -- 轨道首次到达 d=2h 的位置 L
    have hex : ∃ k, o k = 2 * h := by
      by_contra hcon
      push Not at hcon
      have hgrow : ∀ t, x + 1 + t ≤ o t := by
        intro t
        induction t with
        | zero => exact le_rfl
        | succ t ih =>
          have hlt : o t < 2 * h :=
            lt_of_le_of_ne (by rw [← hd]; exact (hob t).2) (hcon t)
          have hstep : o t < o (t + 1) := by
            show o t < lt_op (m + 1) (o t) (x + 1)
            exact (lt_op_bounds (hob t).1 (hob t).2 (by omega) (by rw [hd]; omega)).2.2
              (by rw [hd]; exact hlt)
          omega
      have := hgrow (2 * h)
      have := (hob (2 * h)).2
      omega
    set L := Nat.find hex with hL_def
    have hL : o L = 2 * h := Nat.find_spec hex
    have hLmin : ∀ k, k < L → o k ≠ 2 * h := fun k hk => Nat.find_min hex hk
    -- 周期 L+1
    have hper : ∀ k, o (k + (L + 1)) = o k := by
      intro k
      induction k with
      | zero =>
        simp only [zero_add]
        show o (L + 1) = x + 1
        show lt_op (m + 1) (o L) (x + 1) = x + 1
        rw [hL, show (2 * h : ℕ) = 2 ^ (m + 1) by rw [hd],
          lt_op_id (by omega : 1 ≤ x + 1)]
      | succ k ih =>
        have e : k + 1 + (L + 1) = (k + (L + 1)) + 1 := by omega
        rw [e]
        show lt_op (m + 1) (o (k + (L + 1))) (x + 1) = lt_op (m + 1) (o k) (x + 1)
        rw [ih]
    have homod : ∀ k, o k = o (k % (L + 1)) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        by_cases hk : k < L + 1
        · rw [Nat.mod_eq_of_lt hk]
        · have e1 : o k = o (k - (L + 1)) := by
            conv_lhs => rw [show k = (k - (L + 1)) + (L + 1) by omega]
            exact hper _
          have e2 : (k - (L + 1)) % (L + 1) = k % (L + 1) := by
            conv_rhs => rw [show k = (k - (L + 1)) + (L + 1) by omega]
            exact (Nat.add_mod_right _ _).symm
          rw [e1, ih _ (by omega), e2]
    -- o 在 [0,L] 上严格递增，故单射
    have hgrow : ∀ t i, i + t ≤ L → o i + t ≤ o (i + t) := by
      intro t
      induction t with
      | zero => intro i _; simp
      | succ t ih =>
        intro i hi
        have hlt : o (i + t) < 2 * h := by
          have hne : o (i + t) ≠ 2 * h := hLmin _ (by omega)
          exact lt_of_le_of_ne (by rw [← hd]; exact (hob _).2) hne
        have hstep : o (i + t) < o (i + t + 1) := by
          show o (i + t) < lt_op (m + 1) (o (i + t)) (x + 1)
          exact (lt_op_bounds (hob _).1 (hob _).2 (by omega) (by rw [hd]; omega)).2.2
            (by rw [hd]; exact hlt)
        have := ih i (by omega)
        have e : i + (t + 1) = i + t + 1 := by omega
        rw [e]; omega
    have hinj : ∀ i j, i ≤ L → j ≤ L → o i = o j → i = j := by
      intro i j hi hj heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := hgrow (j - i) i (by omega)
        rw [show i + (j - i) = j by omega, ← heq] at this
        omega
      · have := hgrow (i - j) j (by omega)
        rw [show j + (i - j) = i by omega, heq] at this
        omega
    set r := (h - 1) % (L + 1) with hr_def
    set r2 := (2 * h - 1) % (L + 1) with hr2_def
    have hrL : r ≤ L := by
      have := Nat.mod_lt (h - 1) (show 0 < L + 1 by omega); omega
    have hr2L : r2 ≤ L := by
      have := Nat.mod_lt (2 * h - 1) (show 0 < L + 1 by omega); omega
    have hor : o r = o (h - 1) := (homod _).symm
    have hor2 : o r2 = h := by rw [← homod]; exact ho_d
    have hdiv1 : (L + 1) * ((h - 1) / (L + 1)) + r = h - 1 := Nat.div_add_mod _ _
    have hdiv2 : (L + 1) * ((2 * h - 1) / (L + 1)) + r2 = 2 * h - 1 := Nat.div_add_mod _ _
    -- L+1 ∣ h
    have hdvd : L + 1 ∣ h := by
      rcases ho_h with hoh | hoh
      · -- o(h−1)=h：r=r2，两式相减
        have hrr : r = r2 := hinj r r2 hrL hr2L (by rw [hor, hoh, hor2])
        refine ⟨(2 * h - 1) / (L + 1) - (h - 1) / (L + 1), ?_⟩
        have hmul : (L + 1) * ((2 * h - 1) / (L + 1) - (h - 1) / (L + 1)) =
            (L + 1) * ((2 * h - 1) / (L + 1)) - (L + 1) * ((h - 1) / (L + 1)) :=
          Nat.mul_sub _ _ _
        omega
      · -- o(h−1)=2h：r=L
        have hr_eq : r = L := hinj r L hrL le_rfl (by rw [hor, hoh, hL])
        refine ⟨(h - 1) / (L + 1) + 1, ?_⟩
        have hmul : (L + 1) * ((h - 1) / (L + 1) + 1) =
            (L + 1) * ((h - 1) / (L + 1)) + (L + 1) := by ring
        omega
    obtain ⟨c, hc⟩ := hdvd
    have hc1 : 1 ≤ c := by
      by_contra hcon
      have : c = 0 := by omega
      subst this; simp at hc; omega
    have hLh : L + 1 ≤ h := by
      rw [hc]; exact Nat.le_mul_of_pos_right _ hc1
    -- 由整除与带余除法得 r2=L
    have hr2_eq : r2 = L := by
      have hmono1 : (L + 1) * ((2 * h - 1) / (L + 1)) ≤ (L + 1) * (2 * c - 1) ∨
          (L + 1) * (2 * c) ≤ (L + 1) * ((2 * h - 1) / (L + 1)) := by
        rcases Nat.lt_or_ge ((2 * h - 1) / (L + 1)) (2 * c) with hlt | hge
        · exact Or.inl (Nat.mul_le_mul_left _ (by omega))
        · exact Or.inr (Nat.mul_le_mul_left _ hge)
      have hmulc : (L + 1) * (2 * c) = 2 * h := by
        have e : (L + 1) * (2 * c) = 2 * ((L + 1) * c) := by ring
        rw [e, ← hc]
      have hmulc1 : (L + 1) * (2 * c - 1) = 2 * h - (L + 1) := by
        rw [Nat.mul_sub, hmulc]; simp
      omega
    rw [hr2_eq, hL] at hor2
    omega
  · rw [hs, hd]

/-- 末列结论与约化同态，对 m 联合归纳。 -/
theorem lt_hom_last : ∀ m,
    (∀ x, 1 ≤ x → x < 2 ^ m → lt_op m x (2 ^ m) = 2 ^ m) ∧
    (∀ p q, 1 ≤ p → p ≤ 2 ^ (m + 1) → 1 ≤ q → q ≤ 2 ^ (m + 1) →
      lt_red (2 ^ m) (lt_op (m + 1) p q) =
        lt_op m (lt_red (2 ^ m) p) (lt_red (2 ^ m) q)) := by
  intro m
  induction m with
  | zero =>
    refine ⟨fun x hx hxd => by omega, ?_⟩
    exact lt_hom_of_last (fun x hx hxd => by omega)
  | succ m ih =>
    have hhom := lt_hom_of_last ih.1
    exact ⟨lt_last_of_hom ih.1 hhom, lt_hom_of_last (lt_last_of_hom ih.1 hhom)⟩

/-- 右迭代：iter(0)=d，iter(k+1)=iter(k)⋆a。 -/
def lt_iter (n a : ℕ) : ℕ → ℕ
  | 0 => 2 ^ n
  | k + 1 => lt_op n (lt_iter n a k) a

theorem lt_iter_bounds {n a : ℕ} (ha : 1 ≤ a) (had : a ≤ 2 ^ n) :
    ∀ k, 1 ≤ lt_iter n a k ∧ lt_iter n a k ≤ 2 ^ n := by
  intro k
  induction k with
  | zero => exact ⟨lt_two_pow_pos n, le_rfl⟩
  | succ k ih =>
    have hb := lt_op_bounds ih.1 ih.2 ha had
    exact ⟨hb.1, hb.2.1⟩

/-- (h−1) 行奇数列恒为 h（h=2^(m+1)）。 -/
theorem lt_pred_h_op_odd : ∀ m a, a % 2 = 1 → 1 ≤ a → a ≤ 2 * 2 ^ (m + 1) →
    lt_op (m + 2) (2 ^ (m + 1) - 1) a = 2 ^ (m + 1) := by
  intro m a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro haodd ha had
    set h := 2 ^ (m + 1) with hh_def
    have hh : 2 ≤ h := by
      rw [hh_def, lt_pow_succ_two]
      have := lt_two_pow_pos m; omega
    have hd : 2 ^ (m + 2) = 2 * h := lt_pow_succ_two (m + 1)
    by_cases ha1 : a = 1
    · subst ha1
      rw [lt_op_one (by rw [hd]; omega)]
      omega
    · have ha3 : 3 ≤ a := by omega
      have hrec1 : lt_op (m + 2) (h - 1) a =
          lt_op (m + 2) (lt_op (m + 2) (h - 1) (a - 1)) h := by
        have := lt_op_succ (n := m + 2) (p := h - 1) (q := a)
          (by omega) (by rw [hd]; omega) (by omega) (by rw [hd]; exact had)
        rwa [show h - 1 + 1 = h by omega] at this
      have hrec2 : lt_op (m + 2) (h - 1) (a - 1) =
          lt_op (m + 2) (lt_op (m + 2) (h - 1) (a - 2)) h := by
        have := lt_op_succ (n := m + 2) (p := h - 1) (q := a - 1)
          (by omega) (by rw [hd]; omega) (by omega) (by rw [hd]; omega)
        rwa [show h - 1 + 1 = h by omega, show a - 1 - 1 = a - 2 by omega] at this
      have hih : lt_op (m + 2) (h - 1) (a - 2) = h :=
        ih (a - 2) (by omega) (by omega) (by omega) (by omega)
      have hhh : lt_op (m + 2) h h = 2 * h := by
        have hb := lt_op_bounds (n := m + 2) (p := h) (q := h)
          (by omega) (by rw [hd]; omega) (by omega) (by rw [hd]; omega)
        have hgt : h < lt_op (m + 2) h h := hb.2.2 (by rw [hd]; omega)
        have hred : lt_red h (lt_op (m + 2) h h) = h := by
          rw [(lt_hom_last (m + 1)).2 h h (by omega) (by rw [hd]; omega)
            (by omega) (by rw [hd]; omega)]
          have e : lt_red h h = h := by unfold lt_red; split_ifs <;> omega
          rw [e]; exact lt_op_id (by omega : 1 ≤ h)
        rcases lt_red_eq_h (by rw [← hd]; exact hb.2.1) hred with h1 | h1
        · omega
        · exact h1
      rw [hrec1, hrec2, hih, hhh, show (2 * h : ℕ) = 2 ^ (m + 2) by rw [hd],
        lt_op_id (by omega : 1 ≤ h)]

/-- 主引理：奇数生成元右迭代首次返回恒等元前最后一元是 d−1。 -/
theorem lt_odd_last : ∀ n a, a % 2 = 1 → a < 2 ^ n →
    ∃ T, 2 ≤ T ∧ (∀ k, 1 ≤ k → k < T → lt_iter n a k ≠ 2 ^ n) ∧
      lt_iter n a T = 2 ^ n ∧ lt_iter n a (T - 1) = 2 ^ n - 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a haodd had
    have ha : 1 ≤ a := by omega
    set d := 2 ^ n with hd_def
    have hdpos : 1 ≤ d := lt_two_pow_pos n
    -- 首次返回存在：迭代在返回前严格递增
    have hex : ∃ k, lt_iter n a (k + 1) = d := by
      by_contra hcon
      push Not at hcon
      have hgrow : ∀ t, a + t ≤ lt_iter n a (1 + t) := by
        intro t
        induction t with
        | zero =>
          show a ≤ lt_op n d a
          rw [lt_op_id ha]
        | succ t iht =>
          have hne : lt_iter n a (1 + t) ≠ d := by
            rw [show 1 + t = t + 1 by omega]; exact hcon t
          have hb := lt_iter_bounds ha (le_of_lt had) (1 + t)
          have hlt : lt_iter n a (1 + t) < d := lt_of_le_of_ne hb.2 hne
          have hstep : lt_iter n a (1 + t) < lt_iter n a (1 + (t + 1)) := by
            have e : 1 + (t + 1) = (1 + t) + 1 := by omega
            rw [e]
            show lt_iter n a (1 + t) < lt_op n (lt_iter n a (1 + t)) a
            exact (lt_op_bounds hb.1 hb.2 ha (le_of_lt had)).2.2 hlt
          omega
      have h1 := hgrow d
      have h2 := (lt_iter_bounds ha (le_of_lt had) (1 + d)).2
      omega
    set T := Nat.find hex + 1 with hT_def
    have hT : lt_iter n a T = d := Nat.find_spec hex
    have hTmin : ∀ k, 1 ≤ k → k < T → lt_iter n a k ≠ d := by
      intro k hk1 hkT heq
      have : Nat.find hex ≤ k - 1 := Nat.find_min' hex (by
        show lt_iter n a (k - 1 + 1) = d
        rw [show k - 1 + 1 = k by omega]; exact heq)
      omega
    have hT2 : 2 ≤ T := by
      by_contra hcon
      have hT1 : T = 1 := by omega
      rw [hT1] at hT
      have hT' : lt_op n d a = d := hT
      rw [lt_op_id ha] at hT'
      omega
    refine ⟨T, hT2, hTmin, hT, ?_⟩
    set b := lt_iter n a (T - 1) with hb_def
    have hb_bounds := lt_iter_bounds ha (le_of_lt had) (T - 1)
    have hb_ne : b ≠ d := hTmin (T - 1) (by omega) (by omega)
    have hb_lt : b < d := lt_of_le_of_ne hb_bounds.2 hb_ne
    have hba : lt_op n b a = d := by
      have e : T = (T - 1) + 1 := by omega
      rw [e] at hT
      exact hT
    -- 小情形 n≤1
    by_cases hn : n ≤ 1
    · have hn01 : n = 0 ∨ n = 1 := by omega
      rcases hn01 with rfl | rfl
      · omega
      · -- d=2，b<2，b≥1
        have hd2' : d = 2 := rfl
        omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      set h := 2 ^ (m + 1) with hh_def
      have hh : 2 ≤ h := by
        rw [hh_def, lt_pow_succ_two]
        have := lt_two_pow_pos m; omega
      have hd2 : d = 2 * h := lt_pow_succ_two (m + 1)
      -- 约化生成元 a' 仍为奇数且 <h
      set a' := lt_red h a with ha'_def
      have hheven : h % 2 = 0 := by
        rw [hh_def, lt_pow_succ_two]; omega
      have ha'_bounds : 1 ≤ a' ∧ a' ≤ h :=
        lt_red_bounds (by omega) ha (by rw [← hd2]; exact le_of_lt had)
      have ha'_odd : a' % 2 = 1 := by
        unfold lt_red at ha'_def
        rw [ha'_def]
        split_ifs <;> omega
      have ha'_lt : a' < h := by
        rcases lt_or_eq_of_le ha'_bounds.2 with hlt | heq
        · exact hlt
        · omega
      obtain ⟨T', hT'2, hT'min, hT', hT'last⟩ :=
        ih (m + 1) (by omega) a' ha'_odd ha'_lt
      -- 约化迭代即小表迭代
      have hred_iter : ∀ k, lt_red h (lt_iter (m + 2) a k) = lt_iter (m + 1) a' k := by
        intro k
        induction k with
        | zero =>
          show lt_red h d = h
          rw [hd2]; exact lt_red_two_mul (by omega)
        | succ k ihk =>
          show lt_red h (lt_op (m + 2) (lt_iter (m + 2) a k) a) =
            lt_op (m + 1) (lt_iter (m + 1) a' k) a'
          rw [(lt_hom_last (m + 1)).2 _ _ (lt_iter_bounds ha (le_of_lt had) k).1
            (lt_iter_bounds ha (le_of_lt had) k).2 ha (le_of_lt had), ihk]
      -- 小表迭代以 T' 为周期
      have hper : ∀ k, lt_iter (m + 1) a' (k + T') = lt_iter (m + 1) a' k := by
        intro k
        induction k with
        | zero =>
          simp only [zero_add]
          show lt_iter (m + 1) a' T' = h
          exact hT'
        | succ k ihk =>
          have e : k + 1 + T' = (k + T') + 1 := by omega
          rw [e]
          show lt_op (m + 1) (lt_iter (m + 1) a' (k + T')) a' =
            lt_op (m + 1) (lt_iter (m + 1) a' k) a'
          rw [ihk]
      have hper_mul : ∀ q r, lt_iter (m + 1) a' (r + q * T') = lt_iter (m + 1) a' r := by
        intro q
        induction q with
        | zero => intro r; simp
        | succ q ihq =>
          intro r
          have e : r + (q + 1) * T' = (r + q * T') + T' := by ring
          rw [e, hper, ihq]
      -- T' ∣ T
      have hdiv : T' ∣ T := by
        have hmod : lt_iter (m + 1) a' (T % T') = h := by
          have e : T = T % T' + (T / T') * T' := by
            have hdm := Nat.div_add_mod T T'
            rw [Nat.mul_comm (T / T') T']
            omega
          have hper' := hper_mul (T / T') (T % T')
          rw [← e] at hper'
          have hredT := hred_iter T
          rw [hT, hd2, lt_red_two_mul (by omega)] at hredT
          rw [← hper', ← hredT]
        have hr0 : T % T' = 0 := by
          by_contra hcon
          have hlt : T % T' < T' := Nat.mod_lt _ (by omega)
          exact hT'min _ (by omega) hlt hmod
        exact Nat.dvd_of_mod_eq_zero hr0
      obtain ⟨q, hq⟩ := hdiv
      have hq1 : 1 ≤ q := by
        by_contra hcon
        have hq0 : q = 0 := by omega
        subst hq0
        simp at hq
      -- red b = h−1
      have hredb : lt_red h b = h - 1 := by
        have e1 : lt_iter (m + 1) a' (T - 1) = h - 1 := by
          have e : T - 1 = (T' - 1) + (q - 1) * T' := by
            rw [hq]
            have hqq : T' * q = (q - 1) * T' + T' := by
              conv_lhs => rw [show q = (q - 1) + 1 by omega]
              ring
            rw [hqq, Nat.add_sub_assoc (show 1 ≤ T' by omega)]
            exact add_comm _ _
          rw [e, hper_mul]
          exact hT'last
        have e2 := hred_iter (T - 1)
        rw [e1] at e2
        exact e2
      -- b = h−1 或 2h−1，排除前者
      have hb_cases : b = h - 1 ∨ b = 2 * h - 1 := by
        unfold lt_red at hredb
        split_ifs at hredb <;> omega
      rcases hb_cases with hb1 | hb1
      · exfalso
        rw [hb1] at hba
        have := lt_pred_h_op_odd m a haodd ha (by rw [← hd2]; exact le_of_lt had)
        rw [this] at hba
        omega
      · rw [hb1]
        show 2 * h - 1 = d - 1
        rw [hd2]

end Lt
