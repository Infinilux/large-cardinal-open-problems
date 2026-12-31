import Mathlib.Tactic
import MathlibEnv.PegDefs

/-!
# 扭曲指数和的 support 引理（原文 §1）

抽象 `T : G → A → A`（原文中 `A=G'` 加法记号、`T_g(a)=g⁻¹ag`），
只用证明真正需要的四条：`hadd` 每 `T g` 加性；`hcomp`
`T (g*b) x = T b (T g x)`；`hcomm` 各 `T g` 互交换；`hbij` 每 `T g` 双射。
主定理整数形式 `|G| ≤ 2^{|J|-1} · |supp F|`，
`F(g)=Σ_{j∈J} T_g^j a_j` 非零。复用仓库已有
`power-equation-gaps/lean/SupportLemma.lean`（改命名空间/前缀/注释）。
-/

attribute [local instance] Classical.propDecidable

namespace Peg

variable {G A : Type*} [Group G] [Fintype G] [AddCommGroup A]
  {T : G → A → A}

/-- 自同构 `T g` 的 `j` 次幂（`j : ℤ`）。 -/
noncomputable def peg_tpow (hbij : ∀ g, Function.Bijective (T g))
    (g : G) (j : ℤ) (x : A) : A :=
  ((Equiv.ofBijective (T g) (hbij g)) ^ j) x

section peg_tpowProperties

variable (hadd : ∀ g x y, T g (x + y) = T g x + T g y)
  (hcomp : ∀ g b x, T (g * b) x = T b (T g x))
  (hcomm : ∀ g b x, T g (T b x) = T b (T g x))
  (hbij : ∀ g, Function.Bijective (T g))

include hcomp hbij in
omit [Fintype G] [AddCommGroup A] in
private theorem peg_perm_mul (g b : G) :
    Equiv.ofBijective (T (g * b)) (hbij (g * b))
      = Equiv.ofBijective (T b) (hbij b)
        * Equiv.ofBijective (T g) (hbij g) :=
  Equiv.ext fun x => hcomp g b x

include hcomm hbij in
omit [Group G] [Fintype G] [AddCommGroup A] in
private theorem peg_perm_commute (g b : G) :
    Commute (Equiv.ofBijective (T g) (hbij g))
      (Equiv.ofBijective (T b) (hbij b)) :=
  Equiv.ext fun x => hcomm g b x

include hcomp hcomm hbij in
omit [Fintype G] [AddCommGroup A] in
/-- `(T_{gb})^j = T_b^j ∘ T_g^j`，由 `T_{gb} = T_b ∘ T_g` 与交换性。 -/
theorem peg_tpow_mul (g b : G) (j : ℤ) (x : A) :
    peg_tpow hbij (g * b) j x = peg_tpow hbij b j (peg_tpow hbij g j x) := by
  unfold peg_tpow
  rw [peg_perm_mul hcomp hbij g b,
    (peg_perm_commute hcomm hbij b g).mul_zpow]
  rfl

include hcomm hbij in
omit [Group G] [Fintype G] [AddCommGroup A] in
/-- 各 `T_g` 的幂互交换。 -/
theorem peg_tpow_commute (g b : G) (j k : ℤ) (x : A) :
    peg_tpow hbij g j (peg_tpow hbij b k x)
      = peg_tpow hbij b k (peg_tpow hbij g j x) := by
  unfold peg_tpow
  have h := (peg_perm_commute hcomm hbij g b).zpow_zpow j k
  exact Equiv.ext_iff.mp h.eq x

include hadd hbij in
omit [Group G] [Fintype G] in
/-- 每个 `peg_tpow` 加性。 -/
theorem peg_tpow_add (g : G) (j : ℤ) (x y : A) :
    peg_tpow hbij g j (x + y) = peg_tpow hbij g j x + peg_tpow hbij g j y := by
  -- 先归纳自然数幂。
  have hnat : ∀ n : ℕ, ∀ x y : A,
      peg_tpow hbij g (n : ℤ) (x + y)
        = peg_tpow hbij g (n : ℤ) x + peg_tpow hbij g (n : ℤ) y := by
    intro n
    induction n with
    | zero =>
      intro x y
      simp [peg_tpow]
    | succ n ih =>
      intro x y
      have step : ∀ z : A, peg_tpow hbij g ((n + 1 : ℕ) : ℤ) z
          = peg_tpow hbij g (n : ℤ) (T g z) := by
        intro z
        unfold peg_tpow
        rw [Nat.cast_add, Nat.cast_one, zpow_add_one]
        rfl
      rw [step, step, step, hadd, ih]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · exact hnat n x y
  · -- 负幂：加性双射的逆
    -- 由单射性仍加性。
    set e := Equiv.ofBijective (T g) (hbij g) with he
    have hform : ∀ z : A, peg_tpow hbij g (-(n : ℤ)) z = (e ^ n).symm z := by
      intro z
      unfold peg_tpow
      rw [zpow_neg, zpow_natCast]
      rfl
    rw [hform, hform, hform]
    apply (e ^ n).injective
    rw [Equiv.apply_symm_apply]
    have haddn : ∀ u v : A, (e ^ n) (u + v) = (e ^ n) u + (e ^ n) v := by
      intro u v
      have := hnat n u v
      unfold peg_tpow at this
      rwa [zpow_natCast] at this
    rw [haddn, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

include hadd hbij in
omit [Group G] [Fintype G] in
theorem peg_tpow_zero (g : G) (j : ℤ) : peg_tpow hbij g j 0 = 0 := by
  have h := peg_tpow_add hadd hbij g j 0 0
  simpa using h

include hadd hbij in
omit [Group G] [Fintype G] in
theorem peg_tpow_sub (g : G) (j : ℤ) (x y : A) :
    peg_tpow hbij g j (x - y) = peg_tpow hbij g j x - peg_tpow hbij g j y := by
  have h : peg_tpow hbij g j x
      = peg_tpow hbij g j (x - y) + peg_tpow hbij g j y := by
    rw [← peg_tpow_add hadd hbij]
    congr 1
    abel
  rw [h]
  abel

include hadd hbij in
omit [Group G] [Fintype G] in
/-- 非零元的 `peg_tpow` 非零（固定 `0` 的双射）。 -/
theorem peg_tpow_ne_zero (g : G) (j : ℤ) {x : A} (hx : x ≠ 0) :
    peg_tpow hbij g j x ≠ 0 := by
  intro h
  apply hx
  have hinj : Function.Injective
      (Equiv.ofBijective (T g) (hbij g) ^ j) :=
    Equiv.injective _
  apply hinj
  show peg_tpow hbij g j x = peg_tpow hbij g j 0
  rw [h, peg_tpow_zero hadd hbij]

include hadd hbij in
omit [Group G] [Fintype G] in
theorem peg_tpow_sum {ι : Type*} (g : G) (j : ℤ) (s : Finset ι) (f : ι → A) :
    peg_tpow hbij g j (∑ i ∈ s, f i) = ∑ i ∈ s, peg_tpow hbij g j (f i) := by
  induction s using Finset.induction with
  | empty => simp [peg_tpow_zero hadd hbij]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, peg_tpow_add hadd hbij, ih]

end peg_tpowProperties

/-- 原文的 `F(g) = Σ_{j∈J} T_g^j a_j`。 -/
noncomputable def peg_F (hbij : ∀ g, Function.Bijective (T g))
    (J : Finset ℤ) (a : ℤ → A) (g : G) : A :=
  ∑ j ∈ J, peg_tpow hbij g j (a j)

/-- `F J a` 的 support（有限集）。 -/
noncomputable def peg_supp (hbij : ∀ g, Function.Bijective (T g))
    (J : Finset ℤ) (a : ℤ → A) : Finset G :=
  Finset.univ.filter (fun g => peg_F hbij J a g ≠ 0)

section SupportLemma

variable (hadd : ∀ g x y, T g (x + y) = T g x + T g y)
  (hcomp : ∀ g b x, T (g * b) x = T b (T g x))
  (hcomm : ∀ g b x, T g (T b x) = T b (T g x))
  (hbij : ∀ g, Function.Bijective (T g))

include hadd hcomp hcomm hbij in
omit [Fintype G] in
/-- 扭曲差分 `Δ_{b,s}F(g) = F(gb) − T_b^s F(g)` 仍同形：
去掉指标 `s`，新系数 `a'_j = T_b^j a_j − T_b^s a_j`，`j = s` 项消失。 -/
theorem peg_twisted_difference (J : Finset ℤ) (a : ℤ → A) (b : G)
    {s : ℤ} (hs : s ∈ J) (g : G) :
    peg_F hbij J a (g * b) - peg_tpow hbij b s (peg_F hbij J a g)
      = peg_F hbij (J.erase s)
          (fun j => peg_tpow hbij b j (a j) - peg_tpow hbij b s (a j)) g := by
  have hterm : ∀ j : ℤ,
      peg_tpow hbij b j (peg_tpow hbij g j (a j))
          - peg_tpow hbij b s (peg_tpow hbij g j (a j))
        = peg_tpow hbij g j
            (peg_tpow hbij b j (a j) - peg_tpow hbij b s (a j)) := by
    intro j
    rw [peg_tpow_sub hadd hbij, peg_tpow_commute hcomm hbij g b j j,
      peg_tpow_commute hcomm hbij g b j s]
  unfold peg_F
  show (∑ j ∈ J, peg_tpow hbij (g * b) j (a j))
        - peg_tpow hbij b s (∑ j ∈ J, peg_tpow hbij g j (a j))
      = ∑ j ∈ J.erase s, peg_tpow hbij g j
          (peg_tpow hbij b j (a j) - peg_tpow hbij b s (a j))
  rw [peg_tpow_sum hadd hbij, ← Finset.sum_sub_distrib]
  have hsum : (∑ j ∈ J,
        (peg_tpow hbij (g * b) j (a j)
          - peg_tpow hbij b s (peg_tpow hbij g j (a j))))
      = ∑ j ∈ J, peg_tpow hbij g j
          (peg_tpow hbij b j (a j) - peg_tpow hbij b s (a j)) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [peg_tpow_mul hcomp hcomm hbij]
    exact hterm j
  rw [hsum, ← Finset.add_sum_erase J _ hs]
  simp [peg_tpow_zero hadd hbij]

include hadd hcomp hcomm hbij in
/-- support 引理辅助形式（指数移一位使归纳步统一）：
`2|G| ≤ 2^{|J|} · |supp F|`。 -/
theorem peg_support_aux : ∀ k : ℕ, ∀ J : Finset ℤ, J.card = k →
    ∀ a : ℤ → A, (∃ g, peg_F hbij J a g ≠ 0) →
    2 * Fintype.card G ≤ 2 ^ J.card * (peg_supp hbij J a).card := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro J hJ a hF
    -- `J` 非空，否则 `F` 恒零。
    obtain ⟨s, hs⟩ : J.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      obtain ⟨g, hg⟩ := hF
      apply hg
      simp [peg_F, hne]
    by_cases hall : ∀ b g : G,
        peg_F hbij J a (g * b) - peg_tpow hbij b s (peg_F hbij J a g) = 0
    · -- 扭曲差分全零：则
      -- `F(b) = T_b^s F(1)` 且 `F(1) ≠ 0`，故 `F` 处处非零，
      -- support 为全 `G`。
      have hF1 : peg_F hbij J a 1 ≠ 0 := by
        intro h1
        obtain ⟨g, hg⟩ := hF
        apply hg
        have h := hall g 1
        simpa [h1, peg_tpow_zero hadd hbij] using h
      have hsupp : peg_supp hbij J a = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro b
        simp only [peg_supp, Finset.mem_filter, Finset.mem_univ, true_and]
        have h := hall b 1
        simp only [one_mul] at h
        have hFb : peg_F hbij J a b = peg_tpow hbij b s (peg_F hbij J a 1) :=
          sub_eq_zero.mp h
        rw [hFb]
        exact peg_tpow_ne_zero hadd hbij b s hF1
      rw [hsupp, Finset.card_univ]
      have hcard : 1 ≤ J.card := Finset.card_pos.mpr ⟨s, hs⟩
      have h2 : 2 ≤ 2 ^ J.card := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ J.card :=
            Nat.pow_le_pow_right (by norm_num) hcard
      exact Nat.mul_le_mul_right _ h2
    · -- 某扭曲差分非零，对它归纳。其
      -- support 含于 `supp F ∪ supp(F)b⁻¹`，至多
      -- 两倍大小。
      push Not at hall
      obtain ⟨b, g₀, hg₀⟩ := hall
      set a' : ℤ → A :=
        fun j => peg_tpow hbij b j (a j) - peg_tpow hbij b s (a j) with ha'
      have hΔ : ∀ g : G, peg_F hbij (J.erase s) a' g
          = peg_F hbij J a (g * b) - peg_tpow hbij b s (peg_F hbij J a g) :=
        fun g => (peg_twisted_difference hadd hcomp hcomm hbij J a b hs g).symm
      have hcard_erase : (J.erase s).card = J.card - 1 :=
        Finset.card_erase_of_mem hs
      have hlt : (J.erase s).card < k := by
        rw [hcard_erase, ← hJ]
        exact Nat.sub_lt (Finset.card_pos.mpr ⟨s, hs⟩) one_pos
      have ih' := ih (J.erase s).card hlt (J.erase s) rfl a'
        ⟨g₀, by rw [hΔ]; exact hg₀⟩
      -- 差分的 support 至多 `|supp F|` 两倍。
      have hsupp_le : (peg_supp hbij (J.erase s) a').card
          ≤ 2 * (peg_supp hbij J a).card := by
        have hsub : peg_supp hbij (J.erase s) a'
            ⊆ peg_supp hbij J a ∪ (peg_supp hbij J a).image (· * b⁻¹) := by
          intro g hg
          simp only [peg_supp, Finset.mem_filter, Finset.mem_univ,
            true_and] at hg
          rw [hΔ] at hg
          by_cases hgb : peg_F hbij J a (g * b) ≠ 0
          · apply Finset.mem_union_right
            apply Finset.mem_image.mpr
            exact ⟨g * b, by
              simp only [peg_supp, Finset.mem_filter, Finset.mem_univ,
                true_and]
              exact hgb, by group⟩
          · apply Finset.mem_union_left
            simp only [peg_supp, Finset.mem_filter, Finset.mem_univ,
              true_and]
            intro hg0
            apply hg
            simp [not_not.mp hgb, hg0, peg_tpow_zero hadd hbij]
        calc (peg_supp hbij (J.erase s) a').card
            ≤ (peg_supp hbij J a ∪ (peg_supp hbij J a).image (· * b⁻¹)).card :=
              Finset.card_le_card hsub
          _ ≤ (peg_supp hbij J a).card
                + ((peg_supp hbij J a).image (· * b⁻¹)).card :=
              Finset.card_union_le _ _
          _ ≤ (peg_supp hbij J a).card + (peg_supp hbij J a).card :=
              Nat.add_le_add_left Finset.card_image_le _
          _ = 2 * (peg_supp hbij J a).card := by ring
      -- 合并：`2|G| ≤ 2^{|J|-1} · |supp Δ| ≤ 2^{|J|} · |supp F|`。
      have hpow : 2 ^ (J.erase s).card * 2 = 2 ^ J.card := by
        rw [hcard_erase]
        have hcard : 1 ≤ J.card := Finset.card_pos.mpr ⟨s, hs⟩
        conv_rhs => rw [← Nat.sub_add_cancel hcard]
        rw [pow_succ]
      calc 2 * Fintype.card G
          ≤ 2 ^ (J.erase s).card * (peg_supp hbij (J.erase s) a').card := ih'
        _ ≤ 2 ^ (J.erase s).card * (2 * (peg_supp hbij J a).card) :=
            Nat.mul_le_mul_left _ hsupp_le
        _ = 2 ^ J.card * (peg_supp hbij J a).card := by
            rw [← mul_assoc, hpow]

include hadd hcomp hcomm hbij in
/-- **Support 引理**（整数形式）：`F(g) = Σ_{j∈J} T_g^j a_j`
不恒零则 `|G| ≤ 2^{|J|-1} · |supp F|`。 -/
theorem peg_support_lemma (J : Finset ℤ) (a : ℤ → A)
    (hF : ∃ g, peg_F hbij J a g ≠ 0) :
    Fintype.card G ≤ 2 ^ (J.card - 1) * (peg_supp hbij J a).card := by
  have hJ : J.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    obtain ⟨g, hg⟩ := hF
    apply hg
    simp [peg_F, hne]
  have hcard : 1 ≤ J.card := Finset.card_pos.mpr hJ
  have h := peg_support_aux hadd hcomp hcomm hbij J.card J rfl a hF
  have hpow : 2 ^ J.card = 2 * 2 ^ (J.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hcard]
    rw [pow_succ]
    ring
  rw [hpow, mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (by norm_num)

end SupportLemma


section PegGen

variable (hadd : ∀ g x y, T g (x + y) = T g x + T g y)
  (hcomp : ∀ g b x, T (g * b) x = T b (T g x))
  (hcomm : ∀ g b x, T g (T b x) = T b (T g x))
  (hbij : ∀ g, Function.Bijective (T g))

/-- 同一 `T g` 的幂复合：`T_g^{j+k} = T_g^j ∘ T_g^k`。 -/
theorem peg_tpow_comp_same (g : G) (j k : ℤ) (x : A) :
    peg_tpow hbij g (j + k) x = peg_tpow hbij g j (peg_tpow hbij g k x) := by
  unfold peg_tpow
  rw [zpow_add]
  rfl

/-- `T_g^1 = T g`。 -/
theorem peg_tpow_one (g : G) (x : A) : peg_tpow hbij g 1 x = T g x := by
  simp [peg_tpow]

/-- `T_g^0 = id`（自然数指数写法）。 -/
theorem peg_tpow_nat_zero (g : G) (x : A) :
    peg_tpow hbij g ((0 : ℕ) : ℤ) x = x := by
  simp [peg_tpow]

/-- 自然数指数递推：`T_g^{j+1} = T g ∘ T_g^j`。 -/
theorem peg_tpow_nat_succ (g : G) (j : ℕ) (x : A) :
    peg_tpow hbij g (((j + 1 : ℕ)) : ℤ) x
      = T g (peg_tpow hbij g (j : ℤ) x) := by
  have hcast : (((j + 1 : ℕ)) : ℤ) = 1 + (j : ℤ) := by push_cast; ring
  rw [hcast, peg_tpow_comp_same, peg_tpow_one]

/-- 广义函数（原文 §1 末段）：cocycle 项加纯项，
`F(g)=Σ_{i∈I} T_g^i B_i c(g) + Σ_{j∈J} T_g^j a_j`，指标取自然数。 -/
noncomputable def peg_gF (c : G → A) (I J : Finset ℕ) (B : ℕ → A → A)
    (a : ℕ → A) (g : G) : A :=
  ∑ i ∈ I, peg_tpow hbij g (i : ℤ) (B i (c g))
    + ∑ j ∈ J, peg_tpow hbij g (j : ℤ) (a j)

/-- 广义函数的 support。 -/
noncomputable def peg_gsupp (c : G → A) (I J : Finset ℕ) (B : ℕ → A → A)
    (a : ℕ → A) : Finset G :=
  Finset.univ.filter (fun g => peg_gF hbij c I J B a g ≠ 0)

include hadd hcomp hcomm hbij in
/-- 广义扭曲差分：取 `s=i+1`（`i∈I⊆J`）消去第 `i` 个 cocycle 项，
其余 cocycle 项的 `B` 换成 `(T_b^{i'+1}-T_b^s)B_{i'}`，
多出的纯项指数仍在 `J` 内。 -/
theorem peg_gF_twisted {c : G → A} {I J : Finset ℕ} {B : ℕ → A → A}
    {a : ℕ → A}
    (hcoc : ∀ g b, c (g * b) = peg_tpow hbij b 1 (c g) + c b)
    (hBadd : ∀ i x y, B i (x + y) = B i x + B i y)
    (hBcomm : ∀ i g (k : ℤ) x,
      B i (peg_tpow hbij g k x) = peg_tpow hbij g k (B i x))
    (hIJ : I ⊆ J) {i : ℕ} (hi : i ∈ I) (b g : G) :
    peg_gF hbij c I J B a (g * b)
        - peg_tpow hbij b (((i + 1 : ℕ)) : ℤ) (peg_gF hbij c I J B a g)
      = peg_gF hbij c (I.erase i) J
          (fun i' x => peg_tpow hbij b (((i' + 1 : ℕ)) : ℤ) (B i' x)
            - peg_tpow hbij b (((i + 1 : ℕ)) : ℤ) (B i' x))
          (fun j => (peg_tpow hbij b (j : ℤ) (a j)
              - peg_tpow hbij b (((i + 1 : ℕ)) : ℤ) (a j))
            + (if j ∈ I then peg_tpow hbij b (j : ℤ) (B j (c b)) else 0))
          g := by
  set s : ℤ := (((i + 1 : ℕ)) : ℤ) with hsdef
  set B' : ℕ → A → A := fun i' x =>
    peg_tpow hbij b (((i' + 1 : ℕ)) : ℤ) (B i' x)
      - peg_tpow hbij b s (B i' x) with hB'
  set a' : ℕ → A := fun j =>
    (peg_tpow hbij b (j : ℤ) (a j) - peg_tpow hbij b s (a j))
      + (if j ∈ I then peg_tpow hbij b (j : ℤ) (B j (c b)) else 0) with ha'
  -- cocycle 项的差分恒等式
  have htermC : ∀ i' : ℕ,
      peg_tpow hbij (g * b) (i' : ℤ) (B i' (c (g * b)))
          - peg_tpow hbij b s (peg_tpow hbij g (i' : ℤ) (B i' (c g)))
        = peg_tpow hbij g (i' : ℤ) (B' i' (c g))
          + peg_tpow hbij g (i' : ℤ)
              (peg_tpow hbij b (i' : ℤ) (B i' (c b))) := by
    intro i'
    have hB : B i' (c (g * b))
        = peg_tpow hbij b 1 (B i' (c g)) + B i' (c b) := by
      rw [hcoc g b, hBadd, hBcomm]
    have h1 : peg_tpow hbij (g * b) (i' : ℤ) (B i' (c (g * b)))
        = peg_tpow hbij g (i' : ℤ)
            (peg_tpow hbij b (((i' + 1 : ℕ)) : ℤ) (B i' (c g))
              + peg_tpow hbij b (i' : ℤ) (B i' (c b))) := by
      rw [peg_tpow_mul hcomp hcomm hbij,
        peg_tpow_commute hcomm hbij b g, hB,
        peg_tpow_add hadd hbij, peg_tpow_add hadd hbij,
        ← peg_tpow_comp_same, ← peg_tpow_add hadd hbij]
      simp only [Nat.cast_add, Nat.cast_one]
    have h2 : peg_tpow hbij b s (peg_tpow hbij g (i' : ℤ) (B i' (c g)))
        = peg_tpow hbij g (i' : ℤ) (peg_tpow hbij b s (B i' (c g))) :=
      peg_tpow_commute hcomm hbij b g s (i' : ℤ) (B i' (c g))
    rw [h1, h2, peg_tpow_add hadd hbij]
    simp only [hB']
    rw [peg_tpow_sub hadd hbij]
    abel
  -- 纯项的差分恒等式
  have htermP : ∀ j : ℕ,
      peg_tpow hbij (g * b) (j : ℤ) (a j)
          - peg_tpow hbij b s (peg_tpow hbij g (j : ℤ) (a j))
        = peg_tpow hbij g (j : ℤ)
            (peg_tpow hbij b (j : ℤ) (a j) - peg_tpow hbij b s (a j)) := by
    intro j
    rw [peg_tpow_mul hcomp hcomm hbij, peg_tpow_sub hadd hbij,
      peg_tpow_commute hcomm hbij g b (j : ℤ) (j : ℤ),
      peg_tpow_commute hcomm hbij g b (j : ℤ) s]
  have hCsum : (∑ i' ∈ I,
        (peg_tpow hbij (g * b) (i' : ℤ) (B i' (c (g * b)))
          - peg_tpow hbij b s (peg_tpow hbij g (i' : ℤ) (B i' (c g)))))
      = ∑ i' ∈ I, (peg_tpow hbij g (i' : ℤ) (B' i' (c g))
          + peg_tpow hbij g (i' : ℤ)
              (peg_tpow hbij b (i' : ℤ) (B i' (c b)))) :=
    Finset.sum_congr rfl fun i' _ => htermC i'
  have hPsum : (∑ j ∈ J,
        (peg_tpow hbij (g * b) (j : ℤ) (a j)
          - peg_tpow hbij b s (peg_tpow hbij g (j : ℤ) (a j))))
      = ∑ j ∈ J, peg_tpow hbij g (j : ℤ)
          (peg_tpow hbij b (j : ℤ) (a j) - peg_tpow hbij b s (a j)) :=
    Finset.sum_congr rfl fun j _ => htermP j
  -- 新纯系数和拆开：多出部分正好是 cocycle 差分的余项
  have hPure : (∑ j ∈ J, peg_tpow hbij g (j : ℤ) (a' j))
      = (∑ j ∈ J, peg_tpow hbij g (j : ℤ)
            (peg_tpow hbij b (j : ℤ) (a j) - peg_tpow hbij b s (a j)))
        + ∑ i' ∈ I, peg_tpow hbij g (i' : ℤ)
            (peg_tpow hbij b (i' : ℤ) (B i' (c b))) := by
    have hsplit : ∀ j ∈ J, peg_tpow hbij g (j : ℤ) (a' j)
        = peg_tpow hbij g (j : ℤ)
              (peg_tpow hbij b (j : ℤ) (a j) - peg_tpow hbij b s (a j))
          + (if j ∈ I then peg_tpow hbij g (j : ℤ)
                (peg_tpow hbij b (j : ℤ) (B j (c b))) else 0) := by
      intro j _
      simp only [ha']
      by_cases hj : j ∈ I <;>
        simp [hj, peg_tpow_add hadd hbij]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_subset hIJ (fun j _ hj => by simp [hj])]
    apply Finset.sum_congr rfl
    intro j hj
    simp [hj]
  -- 第 `i` 个新 cocycle 系数为零，和可缩到 `I.erase i`
  have hErase : (∑ i' ∈ I, peg_tpow hbij g (i' : ℤ) (B' i' (c g)))
      = ∑ i' ∈ I.erase i, peg_tpow hbij g (i' : ℤ) (B' i' (c g)) := by
    rw [← Finset.add_sum_erase I _ hi]
    simp [hB', hsdef, peg_tpow_zero hadd hbij]
  calc peg_gF hbij c I J B a (g * b)
        - peg_tpow hbij b s (peg_gF hbij c I J B a g)
      = (∑ i' ∈ I,
            (peg_tpow hbij (g * b) (i' : ℤ) (B i' (c (g * b)))
              - peg_tpow hbij b s
                  (peg_tpow hbij g (i' : ℤ) (B i' (c g)))))
        + ∑ j ∈ J,
            (peg_tpow hbij (g * b) (j : ℤ) (a j)
              - peg_tpow hbij b s (peg_tpow hbij g (j : ℤ) (a j))) := by
        unfold peg_gF
        rw [peg_tpow_add hadd hbij, peg_tpow_sum hadd hbij,
          peg_tpow_sum hadd hbij, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib]
        abel
    _ = peg_gF hbij c (I.erase i) J B' a' g := by
        rw [hCsum, hPsum, Finset.sum_add_distrib, hErase]
        unfold peg_gF
        rw [hPure]
        abel

include hadd hcomp hcomm hbij in
/-- **广义 support 引理**（原文 §1）：`I⊆J`、`B_i` 加性且与 `T` 交换、
`c` 满足 cocycle 恒等式时，非零广义函数 support 比例
至少 `2^{-(|I|+|J|-1)}`（整数形式）。`I` 空时用纯 support 引理。 -/
theorem peg_gsupport {c : G → A}
    (hcoc : ∀ g b, c (g * b) = peg_tpow hbij b 1 (c g) + c b) :
    ∀ k : ℕ, ∀ I J : Finset ℕ, ∀ B : ℕ → A → A, ∀ a : ℕ → A,
      I.card = k → I ⊆ J →
      (∀ i x y, B i (x + y) = B i x + B i y) →
      (∀ i g (k : ℤ) x,
        B i (peg_tpow hbij g k x) = peg_tpow hbij g k (B i x)) →
      (∃ g, peg_gF hbij c I J B a g ≠ 0) →
      Fintype.card G
        ≤ 2 ^ (I.card + J.card - 1) * (peg_gsupp hbij c I J B a).card := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro I J B a hk hIJ hBadd hBcomm hF
    by_cases hI : I = ∅
    · -- `I` 空：化为纯 support 引理（指标经 `ℕ → ℤ` 嵌入）
      subst hI
      obtain ⟨g₀, hg₀⟩ := hF
      have hfun : ∀ g, peg_gF hbij c ∅ J B a g
          = peg_F hbij (J.image fun j : ℕ => (j : ℤ)) (fun z => a z.toNat) g := by
        intro g
        unfold peg_gF peg_F
        simp only [Finset.sum_empty, zero_add]
        rw [Finset.sum_image (fun x _ y _ h => by exact_mod_cast h)]
        apply Finset.sum_congr rfl
        intro j _
        simp
      have hsupp : peg_gsupp hbij c ∅ J B a
          = peg_supp hbij (J.image fun j : ℕ => (j : ℤ))
              (fun z => a z.toNat) := by
        ext g
        simp [peg_gsupp, peg_supp, hfun]
      have h := peg_support_lemma hadd hcomp hcomm hbij
        (J.image fun j : ℕ => (j : ℤ)) (fun z => a z.toNat)
        ⟨g₀, by rw [← hfun]; exact hg₀⟩
      rw [Finset.card_image_of_injective J
        (fun x y h => by exact_mod_cast h)] at h
      simpa [hsupp] using h
    · obtain ⟨i, hi⟩ : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI
      have hcardI : 1 ≤ I.card := Finset.card_pos.mpr ⟨i, hi⟩
      have hcardJ : 1 ≤ J.card := Finset.card_pos.mpr ⟨i, hIJ hi⟩
      by_cases hall : ∀ b g : G, peg_gF hbij c I J B a (g * b)
          - peg_tpow hbij b (((i + 1 : ℕ)) : ℤ)
              (peg_gF hbij c I J B a g) = 0
      · -- 差分全零：`F` 处处非零
        have hF1 : peg_gF hbij c I J B a 1 ≠ 0 := by
          intro h1
          obtain ⟨g, hg⟩ := hF
          apply hg
          have h := hall g 1
          simpa [h1, peg_tpow_zero hadd hbij] using h
        have hsupp : peg_gsupp hbij c I J B a = Finset.univ := by
          apply Finset.eq_univ_of_forall
          intro b
          simp only [peg_gsupp, Finset.mem_filter, Finset.mem_univ, true_and]
          have h := hall b 1
          simp only [one_mul] at h
          have hFb : peg_gF hbij c I J B a b
              = peg_tpow hbij b (((i + 1 : ℕ)) : ℤ)
                  (peg_gF hbij c I J B a 1) := sub_eq_zero.mp h
          rw [hFb]
          exact peg_tpow_ne_zero hadd hbij b _ hF1
        rw [hsupp, Finset.card_univ]
        calc Fintype.card G = 1 * Fintype.card G := by ring
          _ ≤ 2 ^ (I.card + J.card - 1) * Fintype.card G :=
              Nat.mul_le_mul_right _ Nat.one_le_two_pow
      · -- 某差分非零：对消去一指标后的广义函数归纳
        push Not at hall
        obtain ⟨b, g₀, hg₀⟩ := hall
        set B' : ℕ → A → A := fun i' x =>
          peg_tpow hbij b (((i' + 1 : ℕ)) : ℤ) (B i' x)
            - peg_tpow hbij b (((i + 1 : ℕ)) : ℤ) (B i' x) with hB'
        set a' : ℕ → A := fun j =>
          (peg_tpow hbij b (j : ℤ) (a j)
              - peg_tpow hbij b (((i + 1 : ℕ)) : ℤ) (a j))
            + (if j ∈ I then peg_tpow hbij b (j : ℤ) (B j (c b)) else 0)
          with ha'
        have hΔ : ∀ g : G, peg_gF hbij c (I.erase i) J B' a' g
            = peg_gF hbij c I J B a (g * b)
              - peg_tpow hbij b (((i + 1 : ℕ)) : ℤ)
                  (peg_gF hbij c I J B a g) :=
          fun g => (peg_gF_twisted hadd hcomp hcomm hbij hcoc hBadd
            hBcomm hIJ hi b g).symm
        have hB'add : ∀ i' x y, B' i' (x + y) = B' i' x + B' i' y := by
          intro i' x y
          simp only [hB']
          rw [hBadd, peg_tpow_add hadd hbij, peg_tpow_add hadd hbij]
          abel
        have hB'comm : ∀ i' g (k : ℤ) x,
            B' i' (peg_tpow hbij g k x)
              = peg_tpow hbij g k (B' i' x) := by
          intro i' g k x
          simp only [hB']
          rw [hBcomm,
            peg_tpow_commute hcomm hbij b g,
            peg_tpow_commute hcomm hbij b g, peg_tpow_sub hadd hbij]
        have ih' := ih (I.erase i).card
          (by rw [Finset.card_erase_of_mem hi, ← hk]; omega)
          (I.erase i) J B' a' rfl
          ((Finset.erase_subset i I).trans hIJ) hB'add hB'comm
          ⟨g₀, by rw [hΔ]; exact hg₀⟩
        -- 差分 support 至多原 support 两倍
        have hsupp_le : (peg_gsupp hbij c (I.erase i) J B' a').card
            ≤ 2 * (peg_gsupp hbij c I J B a).card := by
          have hsub : peg_gsupp hbij c (I.erase i) J B' a'
              ⊆ peg_gsupp hbij c I J B a
                ∪ (peg_gsupp hbij c I J B a).image (· * b⁻¹) := by
            intro g hg
            simp only [peg_gsupp, Finset.mem_filter, Finset.mem_univ,
              true_and] at hg
            rw [hΔ] at hg
            by_cases hgb : peg_gF hbij c I J B a (g * b) ≠ 0
            · apply Finset.mem_union_right
              apply Finset.mem_image.mpr
              exact ⟨g * b, by
                simp only [peg_gsupp, Finset.mem_filter, Finset.mem_univ,
                  true_and]
                exact hgb, by group⟩
            · apply Finset.mem_union_left
              simp only [peg_gsupp, Finset.mem_filter, Finset.mem_univ,
                true_and]
              intro hg0
              apply hg
              simp [not_not.mp hgb, hg0, peg_tpow_zero hadd hbij]
          calc (peg_gsupp hbij c (I.erase i) J B' a').card
              ≤ (peg_gsupp hbij c I J B a
                  ∪ (peg_gsupp hbij c I J B a).image (· * b⁻¹)).card :=
                Finset.card_le_card hsub
            _ ≤ (peg_gsupp hbij c I J B a).card
                  + ((peg_gsupp hbij c I J B a).image (· * b⁻¹)).card :=
                Finset.card_union_le _ _
            _ ≤ (peg_gsupp hbij c I J B a).card
                  + (peg_gsupp hbij c I J B a).card :=
                Nat.add_le_add_left Finset.card_image_le _
            _ = 2 * (peg_gsupp hbij c I J B a).card := by ring
        calc Fintype.card G
            ≤ 2 ^ ((I.erase i).card + J.card - 1)
                * (peg_gsupp hbij c (I.erase i) J B' a').card := ih'
          _ ≤ 2 ^ ((I.erase i).card + J.card - 1)
                * (2 * (peg_gsupp hbij c I J B a).card) :=
              Nat.mul_le_mul_left _ hsupp_le
          _ = 2 ^ (I.card + J.card - 1)
                * (peg_gsupp hbij c I J B a).card := by
              rw [Finset.card_erase_of_mem hi, ← mul_assoc, ← pow_succ,
                show (I.card - 1 + J.card - 1) + 1 = I.card + J.card - 1
                  by omega]

end PegGen


end Peg
