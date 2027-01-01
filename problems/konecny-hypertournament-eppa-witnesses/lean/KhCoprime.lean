import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-!
# 互素作用生成引理（Konečný Lemma 5.2 的特例）

奇阶有限群 `K` 被两个交换的对合自同构作用时，`K` 由三个对合的
固定点集生成。证明：先在交换情形用平方根分解直接验证；一般情形
取对合不变的 Sylow 子群化到 `p`-群，再对中心作归纳（商群的固定点
用平方根技巧提升，中心本身用交换情形）。
-/

namespace Kh

/-- 奇阶群中平方映射单射：阶与 2 互素，幂映射双射。 -/
theorem kh_sq_inj {K : Type*} [Group K] (hodd : Odd (Nat.card K)) {a b : K}
    (h : a * a = b * b) : a = b :=
  (Nat.Coprime.pow_left_bijective hodd.coprime_two_right).1 (by simpa [pow_two] using h)

/-- 奇阶群中每元有平方根。 -/
theorem kh_exists_sq {K : Type*} [Group K] (hodd : Odd (Nat.card K)) (y : K) :
    ∃ d, d * d = y := by
  obtain ⟨d, hd⟩ := (Nat.Coprime.pow_left_bijective hodd.coprime_two_right).2 y
  exact ⟨d, by simpa [pow_two] using hd⟩

/-- 奇数的因子仍为奇数。 -/
theorem kh_odd_of_dvd {m n : ℕ} (hn : Odd n) (h : m ∣ n) : Odd m := by
  obtain ⟨k, rfl⟩ := h
  exact (Nat.odd_mul.mp hn).1

/-- 对合分解：`k = c * d`，`c` 被 `θ` 固定，`d` 被 `θ` 反演，
且构造给出 `d * d = (k⁻¹ * θ k)⁻¹`。 -/
theorem kh_decomp {K : Type*} [Group K] (hodd : Odd (Nat.card K)) (θ : K ≃* K)
    (hθ : ∀ x, θ (θ x) = x) (k : K) :
    ∃ c d, k = c * d ∧ θ c = c ∧ θ d = d⁻¹ ∧ d * d = (k⁻¹ * θ k)⁻¹ := by
  set φ := k⁻¹ * θ k with hφ
  obtain ⟨d, hd⟩ := kh_exists_sq hodd φ⁻¹
  have hθφ : θ φ = φ⁻¹ := by
    rw [hφ]
    simp [map_mul, map_inv, mul_inv_rev, hθ]
  have hdinv : θ d = d⁻¹ := by
    apply kh_sq_inj hodd
    calc θ d * θ d = θ (d * d) := (map_mul θ d d).symm
      _ = θ φ⁻¹ := by rw [hd]
      _ = φ := by rw [map_inv, hθφ, inv_inv]
      _ = d⁻¹ * d⁻¹ := by rw [← mul_inv_rev, hd, inv_inv]
  refine ⟨k * d⁻¹, d, by group, ?_, hdinv, hd⟩
  rw [map_mul, map_inv, hdinv, inv_inv]
  have h2 : θ k * (d * d) = k := by
    rw [hd, hφ]
    group
  calc θ k * d = (θ k * (d * d)) * d⁻¹ := by group
    _ = k * d⁻¹ := by rw [h2]

/-- 交换情形：分解两次，第二个反演部分被第一个对合反演
（此处用到交换性），故被乘积对合固定。 -/
theorem kh_gen_abelian {K : Type*} [Group K] (hodd : Odd (Nat.card K))
    (hcommK : ∀ a b : K, a * b = b * a)
    (θ₁ θ₂ : K ≃* K) (h₁ : ∀ x, θ₁ (θ₁ x) = x) (h₂ : ∀ x, θ₂ (θ₂ x) = x)
    (hcomm : ∀ x, θ₁ (θ₂ x) = θ₂ (θ₁ x)) (k : K) :
    k ∈ Subgroup.closure {x | θ₁ x = x ∨ θ₂ x = x ∨ θ₁ (θ₂ x) = x} := by
  obtain ⟨c, d, hk, hc, hd, -⟩ := kh_decomp hodd θ₁ h₁ k
  obtain ⟨c₂, d₂, hd_eq, hc₂, hd₂, hd₂sq⟩ := kh_decomp hodd θ₂ h₂ d
  have hd₂inv₁ : θ₁ d₂ = d₂⁻¹ := by
    apply kh_sq_inj hodd
    calc θ₁ d₂ * θ₁ d₂ = θ₁ (d₂ * d₂) := (map_mul θ₁ d₂ d₂).symm
      _ = θ₁ (d⁻¹ * θ₂ d)⁻¹ := by rw [hd₂sq]
      _ = d⁻¹ * θ₂ d := by
        rw [map_inv, map_mul, map_inv, hd, inv_inv, hcomm, hd, map_inv,
          mul_inv_rev, inv_inv, hcommK]
      _ = d₂⁻¹ * d₂⁻¹ := by rw [← mul_inv_rev, hd₂sq, inv_inv]
  have hd₂fix : θ₁ (θ₂ d₂) = d₂ := by rw [hd₂, map_inv, hd₂inv₁, inv_inv]
  rw [hk, hd_eq, ← mul_assoc]
  exact mul_mem (mul_mem
    (Subgroup.subset_closure (Or.inl hc))
    (Subgroup.subset_closure (Or.inr (Or.inl hc₂))))
    (Subgroup.subset_closure (Or.inr (Or.inr hd₂fix)))

/-- 对合自同构限制到不变子群（逆映射即自身）。 -/
def kh_restrict {K : Type*} [Group K] (θ : K ≃* K) (hθ : ∀ x, θ (θ x) = x)
    (P : Subgroup K) (hP : ∀ x ∈ P, θ x ∈ P) : P ≃* P where
  toFun x := ⟨θ (x : K), hP (x : K) x.2⟩
  invFun x := ⟨θ (x : K), hP (x : K) x.2⟩
  left_inv x := Subtype.ext (hθ (x : K))
  right_inv x := Subtype.ext (hθ (x : K))
  map_mul' x y := Subtype.ext (map_mul θ (x : K) (y : K))

theorem kh_coe_restrict {K : Type*} [Group K] (θ : K ≃* K) (hθ : ∀ x, θ (θ x) = x)
    (P : Subgroup K) (hP : ∀ x ∈ P, θ x ∈ P) (x : P) :
    ((kh_restrict θ hθ P hP x : P) : K) = θ (x : K) := rfl

theorem kh_restrict_invol {K : Type*} [Group K] (θ : K ≃* K) (hθ : ∀ x, θ (θ x) = x)
    (P : Subgroup K) (hP : ∀ x ∈ P, θ x ∈ P) (x : P) :
    kh_restrict θ hθ P hP (kh_restrict θ hθ P hP x) = x :=
  Subtype.ext (hθ (x : K))

theorem kh_restrict_comm {K : Type*} [Group K] (θ₁ θ₂ : K ≃* K)
    (h₁ : ∀ x, θ₁ (θ₁ x) = x) (h₂ : ∀ x, θ₂ (θ₂ x) = x)
    (hcomm : ∀ x, θ₁ (θ₂ x) = θ₂ (θ₁ x))
    (P : Subgroup K) (hP₁ : ∀ x ∈ P, θ₁ x ∈ P) (hP₂ : ∀ x ∈ P, θ₂ x ∈ P) (x : P) :
    kh_restrict θ₁ h₁ P hP₁ (kh_restrict θ₂ h₂ P hP₂ x)
      = kh_restrict θ₂ h₂ P hP₂ (kh_restrict θ₁ h₁ P hP₁ x) :=
  Subtype.ext (hcomm (x : K))

/-- 对合自同构诱导到不变正规子群的商群（逆映射即自身）。 -/
noncomputable def kh_quotient {K : Type*} [Group K] (θ : K ≃* K) (hθ : ∀ x, θ (θ x) = x)
    (Z : Subgroup K) [Z.Normal] (hZ : ∀ x ∈ Z, θ x ∈ Z) : (K ⧸ Z) ≃* (K ⧸ Z) :=
  MulEquiv.ofBijective (QuotientGroup.map Z Z θ.toMonoidHom (fun x hx => hZ x hx))
    (Function.bijective_iff_has_inverse.mpr
      ⟨QuotientGroup.map Z Z θ.toMonoidHom (fun x hx => hZ x hx),
        fun y => QuotientGroup.induction_on y (fun x => by
          simp [QuotientGroup.map_mk, hθ]),
        fun y => QuotientGroup.induction_on y (fun x => by
          simp [QuotientGroup.map_mk, hθ])⟩)

theorem kh_quotient_mk {K : Type*} [Group K] (θ : K ≃* K) (hθ : ∀ x, θ (θ x) = x)
    (Z : Subgroup K) [Z.Normal] (hZ : ∀ x ∈ Z, θ x ∈ Z) (x : K) :
    kh_quotient θ hθ Z hZ (QuotientGroup.mk x) = QuotientGroup.mk (θ x) :=
  QuotientGroup.map_mk Z Z θ.toMonoidHom (fun x hx => hZ x hx) x

theorem kh_quotient_invol {K : Type*} [Group K] (θ : K ≃* K) (hθ : ∀ x, θ (θ x) = x)
    (Z : Subgroup K) [Z.Normal] (hZ : ∀ x ∈ Z, θ x ∈ Z) (y : K ⧸ Z) :
    kh_quotient θ hθ Z hZ (kh_quotient θ hθ Z hZ y) = y :=
  QuotientGroup.induction_on y (fun x => by simp [kh_quotient_mk, hθ])

theorem kh_quotient_comm {K : Type*} [Group K] (θ₁ θ₂ : K ≃* K)
    (h₁ : ∀ x, θ₁ (θ₁ x) = x) (h₂ : ∀ x, θ₂ (θ₂ x) = x)
    (hcomm : ∀ x, θ₁ (θ₂ x) = θ₂ (θ₁ x))
    (Z : Subgroup K) [Z.Normal] (hZ₁ : ∀ x ∈ Z, θ₁ x ∈ Z) (hZ₂ : ∀ x ∈ Z, θ₂ x ∈ Z)
    (y : K ⧸ Z) :
    kh_quotient θ₁ h₁ Z hZ₁ (kh_quotient θ₂ h₂ Z hZ₂ y)
      = kh_quotient θ₂ h₂ Z hZ₂ (kh_quotient θ₁ h₁ Z hZ₁ y) :=
  QuotientGroup.induction_on y (fun x => by simp [kh_quotient_mk, hcomm])

/-- 商群固定点提升：`θ x ≡ x (mod Z)` 时，同陪集中有 `θ` 的固定点。
取 `u = (θ x)⁻¹ * x ∈ Z`，`w ∈ Z` 使 `w * w = u⁻¹`，则 `x * w` 被固定。 -/
theorem kh_lift_fixed {K : Type*} [Group K] (hodd : Odd (Nat.card K))
    (θ : K ≃* K) (hθ : ∀ x, θ (θ x) = x)
    (Z : Subgroup K) [Z.Normal] (hoddZ : Odd (Nat.card Z))
    (x : K) (hx : (QuotientGroup.mk (θ x) : K ⧸ Z) = QuotientGroup.mk x) :
    ∃ y, (QuotientGroup.mk y : K ⧸ Z) = QuotientGroup.mk x ∧ θ y = y := by
  set u := (θ x)⁻¹ * x with hu
  have huZ : u ∈ Z := QuotientGroup.eq.mp hx
  have hθu : θ u = u⁻¹ := by
    rw [hu]
    simp [map_mul, map_inv, hθ, mul_inv_rev]
  obtain ⟨⟨w, hwZ⟩, hw⟩ := kh_exists_sq hoddZ ⟨u⁻¹, Z.inv_mem huZ⟩
  have hww : w * w = u⁻¹ := congrArg Subtype.val hw
  have hθw : θ w = w⁻¹ := by
    apply kh_sq_inj hodd
    calc θ w * θ w = θ (w * w) := (map_mul θ w w).symm
      _ = u := by rw [hww, map_inv, hθu, inv_inv]
      _ = w⁻¹ * w⁻¹ := by rw [← mul_inv_rev, hww, inv_inv]
  refine ⟨x * w, ?_, ?_⟩
  · apply QuotientGroup.eq.mpr
    have : (x * w)⁻¹ * x = w⁻¹ := by group
    rw [this]
    exact Z.inv_mem hwZ
  · rw [map_mul, hθw]
    have hθx : θ x = x * u⁻¹ := by
      rw [hu]
      group
    have hu' : u⁻¹ = w * w := by rw [← hww]
    rw [hθx, hu']
    group

/-- `p`-群情形：对阶作强归纳，中心非平凡；商群用归纳假设，
固定点提升，中心用交换情形。 -/
theorem kh_gen_pgroup {p : ℕ} (hp : p.Prime) :
    ∀ (n : ℕ) (K : Type*) [Group K] [Finite K], Nat.card K = n → IsPGroup p K →
      Odd (Nat.card K) → ∀ θ₁ θ₂ : K ≃* K, (∀ x, θ₁ (θ₁ x) = x) →
        (∀ x, θ₂ (θ₂ x) = x) → (∀ x, θ₁ (θ₂ x) = θ₂ (θ₁ x)) →
        ∀ x, x ∈ Subgroup.closure {x | θ₁ x = x ∨ θ₂ x = x ∨ θ₁ (θ₂ x) = x} := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro K _ _ hcard hpK hodd θ₁ θ₂ h₁ h₂ hcomm x
    by_cases htriv : Subsingleton K
    · rw [Subsingleton.elim x 1]
      exact Subgroup.one_mem _
    haveI : Nontrivial K := not_subsingleton_iff_nontrivial.mp htriv
    set Z := Subgroup.center K with hZdef
    haveI : Nontrivial Z := hpK.center_nontrivial
    have hZinv : ∀ (θ : K ≃* K), ∀ z ∈ Z, θ z ∈ Z := by
      intro θ z hz
      rw [Subgroup.mem_center_iff]
      intro g
      obtain ⟨g', rfl⟩ := θ.surjective g
      rw [← map_mul, ← map_mul]
      exact congrArg θ (Subgroup.mem_center_iff.mp hz g')
    have hoddZ : Odd (Nat.card Z) := kh_odd_of_dvd hodd Z.card_subgroup_dvd_card
    have hoddQ : Odd (Nat.card (K ⧸ Z)) :=
      kh_odd_of_dvd hodd Z.card_quotient_dvd_card
    have hlt : Nat.card (K ⧸ Z) < n := by
      have hZcard : 1 < Nat.card Z := Finite.one_lt_card
      have hQpos : 0 < Nat.card (K ⧸ Z) := Nat.card_pos
      have h := Z.card_eq_card_quotient_mul_card_subgroup
      rw [← hcard, h]
      nlinarith [hQpos, hZcard]
    have hquot := IH (Nat.card (K ⧸ Z)) hlt (K ⧸ Z) rfl
      (hpK.of_surjective (QuotientGroup.mk' Z) (QuotientGroup.mk'_surjective Z)) hoddQ
      (kh_quotient θ₁ h₁ Z (hZinv θ₁)) (kh_quotient θ₂ h₂ Z (hZinv θ₂))
      (kh_quotient_invol θ₁ h₁ Z (hZinv θ₁)) (kh_quotient_invol θ₂ h₂ Z (hZinv θ₂))
      (kh_quotient_comm θ₁ θ₂ h₁ h₂ hcomm Z (hZinv θ₁) (hZinv θ₂))
      (QuotientGroup.mk x)
    -- 商群生成元逐个提升为 `K` 中固定点
    have key : ∀ y ∈ Subgroup.closure
        {y : K ⧸ Z | kh_quotient θ₁ h₁ Z (hZinv θ₁) y = y
          ∨ kh_quotient θ₂ h₂ Z (hZinv θ₂) y = y
          ∨ kh_quotient θ₁ h₁ Z (hZinv θ₁) (kh_quotient θ₂ h₂ Z (hZinv θ₂) y) = y},
        ∃ z ∈ Subgroup.closure {x | θ₁ x = x ∨ θ₂ x = x ∨ θ₁ (θ₂ x) = x},
          QuotientGroup.mk z = y := by
      intro y hy
      induction hy using Subgroup.closure_induction with
      | mem y hy =>
        obtain ⟨x₀, rfl⟩ := QuotientGroup.mk'_surjective Z y
        simp only [QuotientGroup.mk'_apply] at hy ⊢
        rcases hy with h | h | h
        · rw [kh_quotient_mk] at h
          obtain ⟨z, hz_mk, hz_fix⟩ := kh_lift_fixed hodd θ₁ h₁ Z hoddZ x₀ h
          exact ⟨z, Subgroup.subset_closure (Or.inl hz_fix), hz_mk⟩
        · rw [kh_quotient_mk] at h
          obtain ⟨z, hz_mk, hz_fix⟩ := kh_lift_fixed hodd θ₂ h₂ Z hoddZ x₀ h
          exact ⟨z, Subgroup.subset_closure (Or.inr (Or.inl hz_fix)), hz_mk⟩
        · rw [kh_quotient_mk, kh_quotient_mk] at h
          have h₁₂ : ∀ t, (θ₂.trans θ₁) ((θ₂.trans θ₁) t) = t := by
            intro t
            simp only [MulEquiv.trans_apply]
            rw [← hcomm (θ₂ t), h₂, h₁]
          obtain ⟨z, hz_mk, hz_fix⟩ :=
            kh_lift_fixed hodd (θ₂.trans θ₁) h₁₂ Z hoddZ x₀ h
          exact ⟨z, Subgroup.subset_closure (Or.inr (Or.inr hz_fix)), hz_mk⟩
      | one => exact ⟨1, Subgroup.one_mem _, QuotientGroup.mk_one Z⟩
      | mul a b _ _ iha ihb =>
        obtain ⟨z₁, hz₁, rfl⟩ := iha
        obtain ⟨z₂, hz₂, rfl⟩ := ihb
        exact ⟨z₁ * z₂, mul_mem hz₁ hz₂, QuotientGroup.mk_mul Z z₁ z₂⟩
      | inv a _ iha =>
        obtain ⟨z, hz, rfl⟩ := iha
        exact ⟨z⁻¹, Subgroup.inv_mem _ hz, QuotientGroup.mk_inv Z z⟩
    obtain ⟨y, hy, hymk⟩ := key _ hquot
    have hzZ : y⁻¹ * x ∈ Z := QuotientGroup.eq.mp hymk
    -- 中心部分用交换情形
    have hZgen := kh_gen_abelian hoddZ
      (fun a b => Subtype.ext (Subgroup.mem_center_iff.mp a.2 b).symm)
      (kh_restrict θ₁ h₁ Z (hZinv θ₁)) (kh_restrict θ₂ h₂ Z (hZinv θ₂))
      (kh_restrict_invol θ₁ h₁ Z (hZinv θ₁)) (kh_restrict_invol θ₂ h₂ Z (hZinv θ₂))
      (kh_restrict_comm θ₁ θ₂ h₁ h₂ hcomm Z (hZinv θ₁) (hZinv θ₂))
      ⟨y⁻¹ * x, hzZ⟩
    have keyZ : ∀ z ∈ Subgroup.closure
        {z : Z | kh_restrict θ₁ h₁ Z (hZinv θ₁) z = z
          ∨ kh_restrict θ₂ h₂ Z (hZinv θ₂) z = z
          ∨ kh_restrict θ₁ h₁ Z (hZinv θ₁) (kh_restrict θ₂ h₂ Z (hZinv θ₂) z) = z},
        (z : K) ∈ Subgroup.closure {x | θ₁ x = x ∨ θ₂ x = x ∨ θ₁ (θ₂ x) = x} := by
      intro z hz
      induction hz using Subgroup.closure_induction with
      | mem z hz =>
        apply Subgroup.subset_closure
        rcases hz with h | h | h
        · exact Or.inl (by
            have := congrArg Subtype.val h
            simpa [kh_coe_restrict] using this)
        · exact Or.inr (Or.inl (by
            have := congrArg Subtype.val h
            simpa [kh_coe_restrict] using this))
        · exact Or.inr (Or.inr (by
            have := congrArg Subtype.val h
            simpa [kh_coe_restrict] using this))
      | one => simpa using Subgroup.one_mem _
      | mul a b _ _ iha ihb => simpa using mul_mem iha ihb
      | inv a _ iha => simpa using Subgroup.inv_mem _ iha
    have hzS : y⁻¹ * x ∈ Subgroup.closure {x | θ₁ x = x ∨ θ₂ x = x ∨ θ₁ (θ₂ x) = x} :=
      keyZ _ hZgen
    have hx_eq : x = y * (y⁻¹ * x) := by group
    rw [hx_eq]
    exact mul_mem hy hzS

/-- 自同构作用在 Sylow 子群上：取像。 -/
def kh_sylow_smul {K : Type*} [Group K] [Finite K] {p : ℕ} [Fact p.Prime]
    (φ : MulAut K) (P : Sylow p K) : Sylow p K :=
  Sylow.ofCard ((P : Subgroup K).map φ.toMonoidHom) (by
    rw [Subgroup.card_map_of_injective φ.injective]
    exact P.card_eq_multiplicity)

instance kh_sylow_smul_inst {K : Type*} [Group K] [Finite K] {p : ℕ} [Fact p.Prime] :
    SMul (MulAut K) (Sylow p K) := ⟨kh_sylow_smul⟩

theorem kh_coe_smul {K : Type*} [Group K] [Finite K] {p : ℕ} [Fact p.Prime]
    (φ : MulAut K) (P : Sylow p K) :
    ((φ • P : Sylow p K) : Subgroup K) = (P : Subgroup K).map φ.toMonoidHom := rfl

instance kh_sylow_action {K : Type*} [Group K] [Finite K] {p : ℕ} [Fact p.Prime] :
    MulAction (MulAut K) (Sylow p K) where
  one_smul P := by
    apply Sylow.ext
    rw [kh_coe_smul]
    ext x
    simp [Subgroup.mem_map, eq_comm]
  mul_smul φ ψ P := by
    apply Sylow.ext
    rw [kh_coe_smul, kh_coe_smul, kh_coe_smul, Subgroup.map_map]
    rfl

/-- 存在被两个对合同时保持的 Sylow `p`-子群：两对合生成的 2-群
作用在 Sylow 子群集合上，其基数整除奇数 `|K|`，故有不动点。 -/
theorem kh_exists_invariant_sylow {K : Type*} [Group K] [Finite K]
    (hodd : Odd (Nat.card K)) {p : ℕ} (hp : p.Prime)
    (θ₁ θ₂ : K ≃* K) (h₁ : ∀ x, θ₁ (θ₁ x) = x) (h₂ : ∀ x, θ₂ (θ₂ x) = x)
    (hcomm : ∀ x, θ₁ (θ₂ x) = θ₂ (θ₁ x)) :
    ∃ P : Sylow p K, (∀ x ∈ (P : Subgroup K), θ₁ x ∈ P)
      ∧ (∀ x ∈ (P : Subgroup K), θ₂ x ∈ P) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hθ₁sq : θ₁ * θ₁ = 1 := MulEquiv.ext fun x => h₁ x
  have hθ₂sq : θ₂ * θ₂ = 1 := MulEquiv.ext fun x => h₂ x
  have hθcomm : θ₁ * θ₂ = θ₂ * θ₁ := MulEquiv.ext fun x => hcomm x
  have hcomm_closure : ∀ φ ∈ Subgroup.closure {θ₁, θ₂},
      φ * θ₁ = θ₁ * φ ∧ φ * θ₂ = θ₂ * φ := by
    intro φ hφ
    induction hφ using Subgroup.closure_induction with
    | mem φ hφ =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
      rcases hφ with rfl | rfl
      · exact ⟨rfl, hθcomm⟩
      · exact ⟨hθcomm.symm, rfl⟩
    | one => simp
    | mul a b _ _ iha ihb =>
      exact ⟨by rw [mul_assoc, ihb.1, ← mul_assoc, iha.1, mul_assoc],
        by rw [mul_assoc, ihb.2, ← mul_assoc, iha.2, mul_assoc]⟩
    | inv a _ iha =>
      refine ⟨?_, ?_⟩
      · have h := congrArg Inv.inv iha.1
        simp only [mul_inv_rev, inv_eq_of_mul_eq_one_left hθ₁sq] at h
        exact h.symm
      · have h := congrArg Inv.inv iha.2
        simp only [mul_inv_rev, inv_eq_of_mul_eq_one_left hθ₂sq] at h
        exact h.symm
  have hcomm2 : ∀ φ ∈ Subgroup.closure {θ₁, θ₂},
      ∀ ψ ∈ Subgroup.closure {θ₁, θ₂}, φ * ψ = ψ * φ := by
    intro φ hφ
    induction hφ using Subgroup.closure_induction with
    | mem φ hφ =>
      intro ψ hψ
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
      rcases hφ with rfl | rfl
      · exact (hcomm_closure ψ hψ).1.symm
      · exact (hcomm_closure ψ hψ).2.symm
    | one => intro ψ _; simp
    | mul a b _ _ iha ihb =>
      intro ψ hψ
      rw [mul_assoc, ihb ψ hψ, ← mul_assoc, iha ψ hψ, mul_assoc]
    | inv a _ iha =>
      intro ψ hψ
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, iha ψ hψ, mul_assoc,
        mul_inv_cancel, mul_one]
  have hV : IsPGroup 2 (Subgroup.closure {θ₁, θ₂}) := by
    intro ⟨φ, hφ⟩
    refine ⟨1, ?_⟩
    have hsq : φ * φ = 1 := by
      induction hφ using Subgroup.closure_induction with
      | mem φ hφ =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
        rcases hφ with rfl | rfl
        · exact hθ₁sq
        · exact hθ₂sq
      | one => simp
      | mul a b ha hb iha ihb =>
        calc (a * b) * (a * b) = a * (b * a) * b := by group
          _ = a * (a * b) * b := by rw [← hcomm2 a ha b hb]
          _ = (a * a) * (b * b) := by group
          _ = 1 := by rw [iha, ihb, mul_one]
      | inv a _ iha => rw [← mul_inv_rev, iha, inv_one]
    apply Subtype.ext
    show φ ^ (2 ^ 1) = 1
    rw [pow_one, pow_two]
    exact hsq
  obtain ⟨P₀⟩ : Nonempty (Sylow p K) := inferInstance
  have hnotdvd : ¬ 2 ∣ Nat.card (Sylow p K) := by
    intro h2
    have hdvd : Nat.card (Sylow p K) ∣ Nat.card K :=
      (Sylow.card_dvd_index P₀).trans (Subgroup.index_dvd_card _)
    exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (h2.trans hdvd))
  obtain ⟨P, hP⟩ := hV.nonempty_fixed_point_of_prime_not_dvd_card (Sylow p K) hnotdvd
  refine ⟨P, ?_, ?_⟩
  · intro x hx
    have hfix : θ₁ • P = P :=
      hP ⟨θ₁, Subgroup.subset_closure (by simp)⟩
    have hmem : θ₁ x ∈ ((θ₁ • P : Sylow p K) : Subgroup K) := by
      rw [kh_coe_smul]
      exact Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
    rwa [hfix] at hmem
  · intro x hx
    have hfix : θ₂ • P = P :=
      hP ⟨θ₂, Subgroup.subset_closure (by simp)⟩
    have hmem : θ₂ x ∈ ((θ₂ • P : Sylow p K) : Subgroup K) := by
      rw [kh_coe_smul]
      exact Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
    rwa [hfix] at hmem

/-- 一般情形：每个素数幂部分由不变 Sylow 子群（用 `p`-群情形）
包含于生成子群，故生成子群的阶被 `|K|` 整除。 -/
theorem kh_gen {K : Type*} [Group K] [Finite K] (hodd : Odd (Nat.card K))
    (θ₁ θ₂ : K ≃* K) (h₁ : ∀ x, θ₁ (θ₁ x) = x) (h₂ : ∀ x, θ₂ (θ₂ x) = x)
    (hcomm : ∀ x, θ₁ (θ₂ x) = θ₂ (θ₁ x)) (x : K) :
    x ∈ Subgroup.closure {x | θ₁ x = x ∨ θ₂ x = x ∨ θ₁ (θ₂ x) = x} := by
  set H := Subgroup.closure {x | θ₁ x = x ∨ θ₂ x = x ∨ θ₁ (θ₂ x) = x} with hHdef
  suffices hH : H = ⊤ by
    rw [hH]
    exact Subgroup.mem_top x
  apply Subgroup.eq_top_of_card_eq
  apply Nat.dvd_antisymm H.card_subgroup_dvd_card
  rw [← Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne']
  intro p
  by_cases hp0 : (Nat.card K).factorization p = 0
  · rw [hp0]
    exact Nat.zero_le _
  have hp : p.Prime := by
    by_contra hnp
    exact hp0 (Nat.factorization_eq_zero_of_not_prime _ hnp)
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP₁, hP₂⟩ := kh_exists_invariant_sylow hodd hp θ₁ θ₂ h₁ h₂ hcomm
  have hPH : (P : Subgroup K) ≤ H := by
    intro y hy
    have hgen := kh_gen_pgroup hp (Nat.card P) P rfl P.isPGroup
      (kh_odd_of_dvd hodd (P : Subgroup K).card_subgroup_dvd_card)
      (kh_restrict θ₁ h₁ (P : Subgroup K) hP₁) (kh_restrict θ₂ h₂ (P : Subgroup K) hP₂)
      (kh_restrict_invol θ₁ h₁ (P : Subgroup K) hP₁)
      (kh_restrict_invol θ₂ h₂ (P : Subgroup K) hP₂)
      (kh_restrict_comm θ₁ θ₂ h₁ h₂ hcomm (P : Subgroup K) hP₁ hP₂)
      ⟨y, hy⟩
    have key : ∀ z ∈ Subgroup.closure
        {z : P | kh_restrict θ₁ h₁ (P : Subgroup K) hP₁ z = z
          ∨ kh_restrict θ₂ h₂ (P : Subgroup K) hP₂ z = z
          ∨ kh_restrict θ₁ h₁ (P : Subgroup K) hP₁
              (kh_restrict θ₂ h₂ (P : Subgroup K) hP₂ z) = z},
        (z : K) ∈ H := by
      intro z hz
      induction hz using Subgroup.closure_induction with
      | mem z hz =>
        apply Subgroup.subset_closure
        rcases hz with h | h | h
        · exact Or.inl (by
            have := congrArg Subtype.val h
            simpa [kh_coe_restrict] using this)
        · exact Or.inr (Or.inl (by
            have := congrArg Subtype.val h
            simpa [kh_coe_restrict] using this))
        · exact Or.inr (Or.inr (by
            have := congrArg Subtype.val h
            simpa [kh_coe_restrict] using this))
      | one => simpa using Subgroup.one_mem _
      | mul a b _ _ iha ihb => simpa using mul_mem iha ihb
      | inv a _ iha => simpa using Subgroup.inv_mem _ iha
    exact key _ hgen
  have hdvd : p ^ ((Nat.card K).factorization p) ∣ Nat.card H := by
    rw [← P.card_eq_multiplicity]
    exact Subgroup.card_dvd_of_le hPH
  exact (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvd

/-- 互素作用生成引理：奇阶子群 `K` 被两个交换对合正规化时，
`K` 中每元属于三个中心化子在 `K` 中的并生成的子群。 -/
theorem coprime_generate {G : Type*} [Group G] [Fintype G]
    (K : Subgroup G) (hKodd : Odd (Nat.card K))
    {e₁ e₂ : G} (h₁ : e₁ * e₁ = 1) (h₂ : e₂ * e₂ = 1) (hcomm : e₁ * e₂ = e₂ * e₁)
    (hnorm₁ : ∀ k ∈ K, e₁ * k * e₁⁻¹ ∈ K) (hnorm₂ : ∀ k ∈ K, e₂ * k * e₂⁻¹ ∈ K)
    {k : G} (hk : k ∈ K) :
    k ∈ Subgroup.closure {x : G | x ∈ K ∧
      (e₁ * x = x * e₁ ∨ e₂ * x = x * e₂ ∨ (e₁ * e₂) * x = x * (e₁ * e₂))} := by
  have he₁inv : e₁⁻¹ = e₁ := inv_eq_of_mul_eq_one_left h₁
  have he₂inv : e₂⁻¹ = e₂ := inv_eq_of_mul_eq_one_left h₂
  have hconj₁ : ∀ x : G, MulAut.conj e₁ (MulAut.conj e₁ x) = x := by
    intro x
    simp only [MulAut.conj_apply, he₁inv]
    calc e₁ * (e₁ * x * e₁) * e₁ = (e₁ * e₁) * x * (e₁ * e₁) := by group
      _ = x := by rw [h₁]; group
  have hconj₂ : ∀ x : G, MulAut.conj e₂ (MulAut.conj e₂ x) = x := by
    intro x
    simp only [MulAut.conj_apply, he₂inv]
    calc e₂ * (e₂ * x * e₂) * e₂ = (e₂ * e₂) * x * (e₂ * e₂) := by group
      _ = x := by rw [h₂]; group
  have hconjcomm : ∀ x : G, MulAut.conj e₁ (MulAut.conj e₂ x)
      = MulAut.conj e₂ (MulAut.conj e₁ x) := by
    intro x
    simp only [MulAut.conj_apply, he₁inv, he₂inv]
    calc e₁ * (e₂ * x * e₂) * e₁ = (e₁ * e₂) * x * (e₂ * e₁) := by group
      _ = (e₂ * e₁) * x * (e₁ * e₂) := by rw [hcomm, ← hcomm]
      _ = e₂ * (e₁ * x * e₁) * e₂ := by group
  have hgen := kh_gen hKodd
    (kh_restrict (MulAut.conj e₁) hconj₁ K hnorm₁)
    (kh_restrict (MulAut.conj e₂) hconj₂ K hnorm₂)
    (kh_restrict_invol (MulAut.conj e₁) hconj₁ K hnorm₁)
    (kh_restrict_invol (MulAut.conj e₂) hconj₂ K hnorm₂)
    (kh_restrict_comm (MulAut.conj e₁) (MulAut.conj e₂) hconj₁ hconj₂ hconjcomm
      K hnorm₁ hnorm₂)
    ⟨k, hk⟩
  have key : ∀ z ∈ Subgroup.closure
      {z : K | kh_restrict (MulAut.conj e₁) hconj₁ K hnorm₁ z = z
        ∨ kh_restrict (MulAut.conj e₂) hconj₂ K hnorm₂ z = z
        ∨ kh_restrict (MulAut.conj e₁) hconj₁ K hnorm₁
            (kh_restrict (MulAut.conj e₂) hconj₂ K hnorm₂ z) = z},
      (z : G) ∈ Subgroup.closure {x : G | x ∈ K ∧
        (e₁ * x = x * e₁ ∨ e₂ * x = x * e₂ ∨ (e₁ * e₂) * x = x * (e₁ * e₂))} := by
    intro z hz
    induction hz using Subgroup.closure_induction with
    | mem z hz =>
      apply Subgroup.subset_closure
      refine ⟨z.2, ?_⟩
      rcases hz with h | h | h
      · have h' : e₁ * (z : G) * e₁⁻¹ = z := by
          have hcoe := kh_coe_restrict (MulAut.conj e₁) hconj₁ K hnorm₁ z
          rw [h, MulAut.conj_apply] at hcoe
          exact hcoe.symm
        exact Or.inl (by
          calc e₁ * (z : G) = (e₁ * (z : G) * e₁⁻¹) * e₁ := by group
            _ = (z : G) * e₁ := by rw [h'])
      · have h' : e₂ * (z : G) * e₂⁻¹ = z := by
          have hcoe := kh_coe_restrict (MulAut.conj e₂) hconj₂ K hnorm₂ z
          rw [h, MulAut.conj_apply] at hcoe
          exact hcoe.symm
        exact Or.inr (Or.inl (by
          calc e₂ * (z : G) = (e₂ * (z : G) * e₂⁻¹) * e₂ := by group
            _ = (z : G) * e₂ := by rw [h']))
      · have h' : e₁ * (e₂ * (z : G) * e₂⁻¹) * e₁⁻¹ = z := by
          have hcoe := kh_coe_restrict (MulAut.conj e₁) hconj₁ K hnorm₁
            (kh_restrict (MulAut.conj e₂) hconj₂ K hnorm₂ z)
          have hcoe₂ := kh_coe_restrict (MulAut.conj e₂) hconj₂ K hnorm₂ z
          rw [h, hcoe₂, MulAut.conj_apply, MulAut.conj_apply] at hcoe
          exact hcoe.symm
        exact Or.inr (Or.inr (by
          calc (e₁ * e₂) * (z : G)
              = (e₁ * (e₂ * (z : G) * e₂⁻¹) * e₁⁻¹) * (e₁ * e₂) := by group
            _ = (z : G) * (e₁ * e₂) := by rw [h']))
    | one => simpa using Subgroup.one_mem _
    | mul a b _ _ iha ihb => simpa using mul_mem iha ihb
    | inv a _ iha => simpa using Subgroup.inv_mem _ iha
  exact key _ hgen

end Kh
