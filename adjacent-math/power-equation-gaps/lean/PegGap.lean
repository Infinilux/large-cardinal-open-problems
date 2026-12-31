import Mathlib.Tactic
import MathlibEnv.PegSupport

/-!
# Metabelian 均匀 gap（原文 §1）

`A = G' = derivedSeries G 1` 加法记号（`Additive A`），
`T_g(a) = g⁻¹ag`。三情形：`exp (G/A) ∤ n` 时失败比例至少 `1/2`；
否则 `g^n ∈ A`，范数算子 `N_n(T_g)` 非零时 support 引理用在
`End(A)` 得失败至少 `2^{-n}`；范数全零时展开
`f(gy)-f(g)` 并用广义 support 引理得至少 `2^{-(2n-2)}`。
编码说明：范数取 `Σ_{i<n} T_g^{-i}`（与原文 `Σ T_g^i` 在
`T_g^n=id` 时相同，收集公式 `(vg)^n` 直接给出负指数版）；
`End(A)` 作用取 `E ↦ T_{g⁻¹} ∘ E`，使其 `i` 次幂作用在 `id`
上正是 `T_g^{-i}`。计数用平移单射代替陪集/子群指数。
-/

namespace Peg

open scoped commutatorElement

attribute [local instance] Classical.propDecidable

variable {G : Type*} [Group G]

/-- 换位子落在导出子群 `A = G'`。 -/
theorem peg_comm_mem (x y : G) : ⁅x, y⁆ ∈ Subgroup.derivedSeries G 1 := by
  have h := Subgroup.commutator_mem_commutator (H₁ := (⊤ : Subgroup G))
    (H₂ := (⊤ : Subgroup G)) (Subgroup.mem_top x) (Subgroup.mem_top y)
  have h1 : Subgroup.derivedSeries G 1 = ⁅(⊤ : Subgroup G), ⊤⁆ := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Subgroup.derivedSeries_succ,
      Subgroup.derivedSeries_zero]
  rw [h1]
  exact h

/-- `dl ≤ 2` 时 `A = G'` 交换：`A` 中换位子落在
`derivedSeries G 2 = ⊥`。 -/
theorem peg_derived_comm (hdl : peg_dl_le 2 G)
    (a b : Subgroup.derivedSeries G 1) : a * b = b * a := by
  have hmem : ⁅(a : G), (b : G)⁆ ∈ Subgroup.derivedSeries G 2 := by
    have h := Subgroup.commutator_mem_commutator a.2 b.2
    simpa [Subgroup.derivedSeries_succ] using h
  have h2 : Subgroup.derivedSeries G 2 = ⊥ := hdl
  rw [h2] at hmem
  have h1 : ⁅(a : G), (b : G)⁆ = 1 := Subgroup.mem_bot.mp hmem
  apply Subtype.ext
  show (a : G) * (b : G) = (b : G) * (a : G)
  calc (a : G) * (b : G) = ⁅(a : G), (b : G)⁆ * ((b : G) * (a : G)) := by
        rw [commutatorElement_def]; group
    _ = (b : G) * (a : G) := by rw [h1, one_mul]

/-- 商 `G/A` 交换：`xy` 与 `yx` 差一个换位子。 -/
theorem peg_quotient_comm (a b : G ⧸ Subgroup.derivedSeries G 1) :
    a * b = b * a := by
  refine QuotientGroup.induction_on a fun x =>
    QuotientGroup.induction_on b fun y => ?_
  show ((x : G ⧸ Subgroup.derivedSeries G 1)
      * (y : G ⧸ Subgroup.derivedSeries G 1))
    = (y : G ⧸ Subgroup.derivedSeries G 1)
      * (x : G ⧸ Subgroup.derivedSeries G 1)
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
  have heq : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by
    rw [commutatorElement_def]; group
  rw [heq]
  exact peg_comm_mem y⁻¹ x⁻¹

section Conj

variable {A : Subgroup G} [A.Normal]

/-- 共轭作用 `T_g(a) = g⁻¹ag`，`A` 取加法记号。 -/
def peg_conj (g : G) : Additive A → Additive A :=
  fun x => Additive.ofMul ⟨g⁻¹ * ((Additive.toMul x : A) : G) * g,
    by simpa using Subgroup.Normal.conj_mem _ (Additive.toMul x).2 g⁻¹⟩

/-- `T_g` 在 `G` 中的像。 -/
theorem peg_conj_coe (g : G) (x : Additive A) :
    ((Additive.toMul (peg_conj g x) : A) : G)
      = g⁻¹ * ((Additive.toMul x : A) : G) * g := rfl

/-- 加法记号元素由其在 `G` 中的像决定。 -/
theorem peg_add_ext {x y : Additive A}
    (h : ((Additive.toMul x : A) : G) = ((Additive.toMul y : A) : G)) :
    x = y :=
  Additive.toMul.injective (Subtype.ext h)

/-- 和的像等于像的积。 -/
theorem peg_coe_add (x y : Additive A) :
    ((Additive.toMul (x + y) : A) : G)
      = ((Additive.toMul x : A) : G) * ((Additive.toMul y : A) : G) := rfl

theorem peg_conj_one (x : Additive A) : peg_conj (1 : G) x = x := by
  apply peg_add_ext
  simp [peg_conj_coe]

/-- `T_g` 加性（共轭是同态）。 -/
theorem peg_conj_add (g : G) (x y : Additive A) :
    peg_conj g (x + y) = peg_conj g x + peg_conj g y := by
  apply peg_add_ext
  rw [peg_conj_coe, peg_coe_add, peg_coe_add, peg_conj_coe, peg_conj_coe]
  group

/-- `T_{gb} = T_b ∘ T_g`。 -/
theorem peg_conj_mul (g b : G) (x : Additive A) :
    peg_conj (g * b) x = peg_conj b (peg_conj g x) := by
  apply peg_add_ext
  rw [peg_conj_coe, peg_conj_coe, peg_conj_coe]
  group

/-- `T_g` 双射，逆为 `T_{g⁻¹}`。 -/
theorem peg_conj_bij (g : G) : Function.Bijective (peg_conj (A := A) g) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨peg_conj g⁻¹, fun x => ?_, fun x => ?_⟩ <;>
    · rw [← peg_conj_mul]
      simp [peg_conj_one]

/-- `T_g^{-1} = T_{g⁻¹}`（`peg_tpow` 记号）。 -/
theorem peg_tpow_neg_one_conj [Fintype G] [CommGroup A]
    (hbij : ∀ g, Function.Bijective (peg_conj (A := A) g)) (g : G)
    (x : Additive A) :
    peg_tpow hbij g (-1) x = peg_conj g⁻¹ x := by
  apply (hbij g).injective
  have h1 : peg_conj g (peg_tpow hbij g (-1) x) = x := by
    rw [← peg_tpow_one hbij g, ← peg_tpow_comp_same hbij]
    simp [peg_tpow]
  have h2 : peg_conj g (peg_conj g⁻¹ x) = x := by
    rw [← peg_conj_mul]
    simp [peg_conj_one]
  rw [h1, h2]

/-- `T_g^m` 在 `G` 中的像：`(g^m)⁻¹ x g^m`。 -/
theorem peg_tpow_nat_coe_conj [Fintype G] [CommGroup A]
    (hbij : ∀ g, Function.Bijective (peg_conj (A := A) g)) (g : G) :
    ∀ (m : ℕ) (x : Additive A),
      ((Additive.toMul (peg_tpow hbij g (m : ℤ) x) : A) : G)
        = (g ^ m)⁻¹ * ((Additive.toMul x : A) : G) * g ^ m := by
  intro m
  induction m with
  | zero =>
    intro x
    simpa using congrArg (fun z : Additive A => ((Additive.toMul z : A) : G))
      (peg_tpow_nat_zero hbij g x)
  | succ m ih =>
    intro x
    rw [peg_tpow_nat_succ hbij, peg_conj_coe, ih,
      pow_succ]
    group

/-- `T_g^{-m}` 在 `G` 中的像：`g^m x (g^m)⁻¹`。 -/
theorem peg_tpow_neg_nat_coe_conj [Fintype G] [CommGroup A]
    (hbij : ∀ g, Function.Bijective (peg_conj (A := A) g)) (g : G) :
    ∀ (m : ℕ) (x : Additive A),
      ((Additive.toMul (peg_tpow hbij g (-(m : ℤ)) x) : A) : G)
        = g ^ m * ((Additive.toMul x : A) : G) * (g ^ m)⁻¹ := by
  intro m
  induction m with
  | zero =>
    intro x
    simpa using congrArg (fun z : Additive A => ((Additive.toMul z : A) : G))
      (peg_tpow_nat_zero hbij g x)
  | succ m ih =>
    intro x
    have hcast : (-(((m + 1 : ℕ)) : ℤ)) = (-1) + (-(m : ℤ)) := by
      push_cast; ring
    rw [hcast, peg_tpow_comp_same hbij, peg_tpow_neg_one_conj hbij,
      peg_conj_coe, ih, pow_succ']
    group

end Conj

/-- 各 `T_g` 互交换（`dl ≤ 2`）：`gb` 与 `bg` 差 `A` 中元素，
而 `A` 交换故其共轭作用平凡。 -/
theorem peg_conj_comm (hdl : peg_dl_le 2 G) (g b : G)
    (x : Additive (Subgroup.derivedSeries G 1)) :
    peg_conj g (peg_conj b x) = peg_conj b (peg_conj g x) := by
  haveI : (Subgroup.derivedSeries G 1).Normal :=
    Subgroup.derivedSeries_normal G 1
  apply peg_add_ext
  have e1 : ((Additive.toMul (peg_conj g (peg_conj b x))
        : Subgroup.derivedSeries G 1) : G)
      = (b * g)⁻¹ * ((Additive.toMul x : Subgroup.derivedSeries G 1) : G)
        * (b * g) := by
    rw [peg_conj_coe, peg_conj_coe]; group
  have e2 : ((Additive.toMul (peg_conj b (peg_conj g x))
        : Subgroup.derivedSeries G 1) : G)
      = (g * b)⁻¹ * ((Additive.toMul x : Subgroup.derivedSeries G 1) : G)
        * (g * b) := by
    rw [peg_conj_coe, peg_conj_coe]; group
  rw [e1, e2]
  -- `bg = (gb)·d`，`d ∈ A`，且 `d` 与共轭像交换
  have hd : (g * b)⁻¹ * (b * g) ∈ Subgroup.derivedSeries G 1 := by
    have heq : (g * b)⁻¹ * (b * g) = ⁅b⁻¹, g⁻¹⁆ := by
      rw [commutatorElement_def]; group
    rw [heq]
    exact peg_comm_mem b⁻¹ g⁻¹
  set d : Subgroup.derivedSeries G 1 := ⟨(g * b)⁻¹ * (b * g), hd⟩ with hddef
  have hbg : b * g = (g * b) * (d : G) := by
    simp only [hddef]; group
  set u : G := (g * b)⁻¹
    * ((Additive.toMul x : Subgroup.derivedSeries G 1) : G) * (g * b) with hudef
  have hu : u ∈ Subgroup.derivedSeries G 1 := by
    rw [hudef]
    simpa using (Subgroup.derivedSeries_normal G 1).conj_mem _
      (Additive.toMul x).2 (g * b)⁻¹
  have hdu : (d : G) * u = u * (d : G) := by
    have h := congrArg (fun z : Subgroup.derivedSeries G 1 => (z : G))
      (peg_derived_comm hdl d ⟨u, hu⟩)
    simpa only [Subgroup.coe_mul] using h
  rw [hbg]
  have h3 : ((g * b) * (d : G))⁻¹
        * ((Additive.toMul x : Subgroup.derivedSeries G 1) : G)
        * ((g * b) * (d : G))
      = (d : G)⁻¹ * u * (d : G) := by
    rw [hudef]; group
  rw [h3]
  calc (d : G)⁻¹ * u * (d : G) = (d : G)⁻¹ * (u * (d : G)) := by group
    _ = (d : G)⁻¹ * ((d : G) * u) := by rw [← hdu]
    _ = u := by group


/-- **Metabelian 均匀 gap**（原文 §1）：导出长度至多 `2`、
指数不整除 `n`（`n ≥ 2`）的有限群失败比例至少 `2^{-(2n-2)}`，
整数形式。 -/
theorem peg_gap {G : Type*} [Group G] [Fintype G] (n : ℕ) (hn : 2 ≤ n)
    (hdl : peg_dl_le 2 G) (hexp : ¬ Monoid.exponent G ∣ n) :
    Fintype.card G ≤ 2 ^ (2 * n - 2) * peg_fail n G := by
  set A : Subgroup G := Subgroup.derivedSeries G 1 with hAdef
  haveI : A.Normal := Subgroup.derivedSeries_normal G 1
  have hAcomm : ∀ a b : A, a * b = b * a :=
    fun a b => peg_derived_comm hdl a b
  letI : CommGroup A :=
    { (inferInstance : Group A) with mul_comm := hAcomm }
  letI : CommGroup (G ⧸ A) :=
    { (inferInstance : Group (G ⧸ A)) with
      mul_comm := fun a b => peg_quotient_comm a b }
  have hadd : ∀ g x y, peg_conj (A := A) g (x + y)
      = peg_conj g x + peg_conj g y :=
    fun g x y => peg_conj_add g x y
  have hcomp : ∀ g b x, peg_conj (A := A) (g * b) x
      = peg_conj b (peg_conj g x) :=
    fun g b x => peg_conj_mul g b x
  have hcomm : ∀ g b x, peg_conj (A := A) g (peg_conj b x)
      = peg_conj b (peg_conj g x) :=
    fun g b x => peg_conj_comm hdl g b x
  have hbij : ∀ g, Function.Bijective (peg_conj (A := A) g) :=
    fun g => peg_conj_bij g
  by_cases hcase1 : ∃ g, g ^ n ∉ A
  · -- 情形 1：`exp (G/A) ∤ n`，幂映射核真子群，失败至少一半
    obtain ⟨g0, hg0⟩ := hcase1
    have hcomp_le : (Finset.univ.filter fun g : G => ¬ g ^ n ∈ A).card
        ≤ peg_fail n G := by
      apply Finset.card_le_card
      intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro h1
      apply hg
      rw [h1]
      exact A.one_mem
    have hK_le : (Finset.univ.filter fun g : G => g ^ n ∈ A).card
        ≤ peg_fail n G := by
      apply Finset.card_le_card_of_injOn (fun g => g * g0)
      · intro g hg
        simp only [Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq] at hg
        simp only [Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq]
        intro hcontra
        apply hg0
        have hq : ((g0 ^ n : G) : G ⧸ A) = 1 := by
          have e1 : (((g * g0) ^ n : G) : G ⧸ A) = 1 := by
            rw [hcontra]; simp
          have e2 : (((g * g0) ^ n : G) : G ⧸ A)
              = ((g ^ n : G) : G ⧸ A) * ((g0 ^ n : G) : G ⧸ A) := by
            simp [mul_pow]
          have e3 : ((g ^ n : G) : G ⧸ A) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr hg
          rw [e2, e3, one_mul] at e1
          exact e1
        exact (QuotientGroup.eq_one_iff _).mp hq
      · intro x _ y _ h
        exact mul_right_cancel h
    have hcard : Fintype.card G ≤ 2 * peg_fail n G := by
      have hsum := Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (fun g : G => g ^ n ∈ A)
      rw [Finset.card_univ] at hsum
      omega
    calc Fintype.card G ≤ 2 * peg_fail n G := hcard
      _ ≤ 2 ^ (2 * n - 2) * peg_fail n G :=
          Nat.mul_le_mul_right _ (by
            calc (2 : ℕ) = 2 ^ 1 := rfl
              _ ≤ 2 ^ (2 * n - 2) :=
                  Nat.pow_le_pow_right (by norm_num) (by omega))
  · -- 以下 `g^n ∈ A` 对一切 `g`
    push Not at hcase1
    have hpowA : ∀ g : G, g ^ n ∈ A := hcase1
    set f : G → Additive A := fun g => Additive.ofMul ⟨g ^ n, hpowA g⟩
      with hfdef
    have hf_coe : ∀ g, ((Additive.toMul (f g) : A) : G) = g ^ n :=
      fun g => rfl
    have hf_ne : ∀ g, f g ≠ 0 ↔ g ^ n ≠ 1 := by
      intro g
      constructor
      · intro h h1
        apply h
        apply peg_add_ext
        simp [hf_coe, h1]
      · intro h h0
        apply h
        have h2 := congrArg
          (fun z : Additive A => ((Additive.toMul z : A) : G)) h0
        simpa [hf_coe] using h2
    -- 范数算子 `N_g(v) = Σ_{i<n} T_g^{-i} v`
    set N : G → Additive A → Additive A :=
      fun g v => ∑ i ∈ Finset.range n, peg_tpow hbij g (-(i : ℤ)) v
      with hNdef
    have hNadd : ∀ g x y, N g (x + y) = N g x + N g y := by
      intro g x y
      simp [hNdef, peg_tpow_add hadd hbij, Finset.sum_add_distrib]
    by_cases hcase2 : ∃ g v, N g v ≠ 0
    · -- 情形 2：范数非零，support 引理用在 `End(A)`
      obtain ⟨g0, v0, hv0⟩ := hcase2
      set TEnd : G → (Additive A → Additive A) → (Additive A → Additive A) :=
        fun g E => peg_conj g⁻¹ ∘ E with hTEnd
      have haddE : ∀ g E₁ E₂, TEnd g (E₁ + E₂) = TEnd g E₁ + TEnd g E₂ := by
        intro g E₁ E₂
        funext v
        simp [hTEnd, Pi.add_apply, hadd]
      have hcompE : ∀ g b E, TEnd (g * b) E = TEnd b (TEnd g E) := by
        intro g b E
        funext v
        show peg_conj (g * b)⁻¹ (E v) = peg_conj b⁻¹ (peg_conj g⁻¹ (E v))
        rw [mul_inv_rev, hcomp, hcomm]
      have hcommE : ∀ g b E, TEnd g (TEnd b E) = TEnd b (TEnd g E) := by
        intro g b E
        funext v
        show peg_conj g⁻¹ (peg_conj b⁻¹ (E v))
          = peg_conj b⁻¹ (peg_conj g⁻¹ (E v))
        exact hcomm g⁻¹ b⁻¹ (E v)
      have hbijE : ∀ g, Function.Bijective (TEnd g) := by
        intro g
        apply Function.bijective_iff_has_inverse.mpr
        refine ⟨TEnd g⁻¹, fun E => ?_, fun E => ?_⟩
        · funext v
          simp only [hTEnd, Function.comp_apply, inv_inv]
          show peg_conj g (peg_conj g⁻¹ (E v)) = E v
          rw [← hcomp]
          simp [peg_conj_one]
        · funext v
          simp only [hTEnd, Function.comp_apply, inv_inv]
          show peg_conj g⁻¹ (peg_conj g (E v)) = E v
          rw [← hcomp]
          simp [peg_conj_one]
      -- `End(A)` 作用的 `i` 次幂作用在 `id` 上即 `T_g^{-i}`
      have hEnd_term : ∀ (g : G) (i : ℕ),
          peg_tpow hbijE g (i : ℤ) (id : Additive A → Additive A)
            = fun v => peg_tpow hbij g (-(i : ℤ)) v := by
        intro g i
        induction i with
        | zero => funext v; simp [peg_tpow]
        | succ i ih =>
          funext v
          rw [peg_tpow_nat_succ hbijE]
          show peg_conj g⁻¹ (peg_tpow hbijE g (i : ℤ)
              (id : Additive A → Additive A) v)
            = peg_tpow hbij g (-(((i + 1 : ℕ)) : ℤ)) v
          rw [ih]
          have hcast : (-(((i + 1 : ℕ)) : ℤ)) = (-1) + (-(i : ℤ)) := by
            push_cast; ring
          rw [hcast, peg_tpow_comp_same hbij, peg_tpow_neg_one_conj hbij]
      have hFEnd : ∀ g, peg_F hbijE
            ((Finset.range n).image fun i : ℕ => (i : ℤ)) (fun _ => id) g
          = fun v => N g v := by
        intro g
        funext v
        simp only [hNdef]
        unfold peg_F
        rw [Finset.sum_image (fun x _ y _ h => by exact_mod_cast h),
          Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [hEnd_term]
      have hSbound : Fintype.card G ≤ 2 ^ (n - 1)
          * (peg_supp hbijE ((Finset.range n).image fun i : ℕ => (i : ℤ))
              (fun _ => id)).card := by
        have h := peg_support_lemma haddE hcompE hcommE hbijE
          ((Finset.range n).image fun i : ℕ => (i : ℤ)) (fun _ => id)
          ⟨g0, by
            rw [hFEnd]
            intro hzero
            apply hv0
            have h2 := congrFun hzero v0
            simpa using h2⟩
        rw [Finset.card_image_of_injective _
          (fun x y h => by exact_mod_cast h), Finset.card_range] at h
        exact h
      set S := peg_supp hbijE ((Finset.range n).image fun i : ℕ => (i : ℤ))
        (fun _ => id) with hSdef
      -- 收集公式 `(vg)^m = (Σ_{i<m} T_g^{-i}v) · g^m`
      have hform : ∀ (v : A) (g : G) (m : ℕ), ((v : G) * g) ^ m
          = ((Additive.toMul
              (∑ i ∈ Finset.range m,
                peg_tpow hbij g (-(i : ℤ)) (Additive.ofMul v)) : A) : G)
            * g ^ m := by
        intro v g m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, peg_coe_add,
            peg_tpow_neg_nat_coe_conj hbij, pow_succ, pow_succ, ih]
          simp only [toMul_ofMul]
          group
      have hsol : ∀ (g : G) (v : A),
          ((v : G) * g) ^ n = 1 ↔ N g (Additive.ofMul v) = -f g := by
        intro g v
        have heq : ((v : G) * g) ^ n
            = ((Additive.toMul (f g + N g (Additive.ofMul v)) : A) : G) := by
          rw [hform v g n, peg_coe_add, hf_coe]
          show ((Additive.toMul (N g (Additive.ofMul v)) : A) : G) * g ^ n
            = g ^ n * ((Additive.toMul (N g (Additive.ofMul v)) : A) : G)
          have hswap := congrArg (fun z : A => (z : G))
            (hAcomm (Additive.toMul (N g (Additive.ofMul v)))
              ⟨g ^ n, hpowA g⟩)
          simpa only [Subgroup.coe_mul] using hswap
        rw [heq]
        constructor
        · intro h
          have h0 : f g + N g (Additive.ofMul v) = 0 := by
            apply peg_add_ext
            simpa using h
          calc N g (Additive.ofMul v)
              = (f g + N g (Additive.ofMul v)) - f g := by abel
            _ = -f g := by rw [h0]; simp
        · intro h
          rw [h]
          simp
      -- 范数非零的陪集上仿射方程解至多一半（平移单射）
      have hcoset : ∀ g ∈ S, Fintype.card A
          ≤ 2 * (Finset.univ.filter
              fun v : A => ((v : G) * g) ^ n ≠ 1).card := by
        intro g hg
        have hgF : peg_F hbijE
            ((Finset.range n).image fun i : ℕ => (i : ℤ)) (fun _ => id) g
            ≠ 0 := by
          rw [hSdef] at hg
          simpa [peg_supp] using hg
        rw [hFEnd] at hgF
        obtain ⟨u, hu⟩ : ∃ u, N g u ≠ 0 := by
          by_contra hcon
          apply hgF
          push Not at hcon
          funext v
          simp [hcon v]
        set u0 : A := Additive.toMul u with hu0
        have hu' : N g (Additive.ofMul u0) ≠ 0 := by
          simpa [hu0] using hu
        have hle : (Finset.univ.filter
              fun v : A => ((v : G) * g) ^ n = 1).card
            ≤ (Finset.univ.filter
              fun v : A => ((v : G) * g) ^ n ≠ 1).card := by
          apply Finset.card_le_card_of_injOn (fun v => v * u0)
          · intro v hv
            simp only [Finset.coe_filter, Finset.mem_univ, true_and,
              Set.mem_ofPred_eq] at hv ⊢
            intro hcontra
            apply hu'
            have h1 := (hsol g v).mp hv
            have h2 := (hsol g (v * u0)).mp hcontra
            rw [show Additive.ofMul (v * u0)
                = Additive.ofMul v + Additive.ofMul u0 from rfl,
              hNadd, h1] at h2
            calc N g (Additive.ofMul u0)
                = (-f g + N g (Additive.ofMul u0)) - (-f g) := by abel
              _ = 0 := by rw [h2]; simp
          · intro x _ y _ h
            exact mul_right_cancel h
        have hsum := Finset.card_filter_add_card_filter_not
          (s := Finset.univ) (fun v : A => ((v : G) * g) ^ n = 1)
        rw [Finset.card_univ] at hsum
        simp only [ne_eq] at hle ⊢
        omega
      -- 双计数：`S` 中每陪集至少一半失败，每失败元至多被数 `|A|` 次
      have hScard : S.card ≤ 2 * peg_fail n G := by
        have hPlower : S.card * Fintype.card A
            ≤ 2 * (S.sigma fun g => Finset.univ.filter
                fun v : A => ((v : G) * g) ^ n ≠ 1).card := by
          rw [Finset.card_sigma]
          calc S.card * Fintype.card A
              = ∑ g ∈ S, Fintype.card A := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ g ∈ S, 2 * (Finset.univ.filter
                  fun v : A => ((v : G) * g) ^ n ≠ 1).card :=
                Finset.sum_le_sum hcoset
            _ = 2 * ∑ g ∈ S, (Finset.univ.filter
                  fun v : A => ((v : G) * g) ^ n ≠ 1).card := by
                rw [Finset.mul_sum]
        have hPupper : (S.sigma fun g => Finset.univ.filter
              fun v : A => ((v : G) * g) ^ n ≠ 1).card
            ≤ peg_fail n G * Fintype.card A := by
          have hprod : ((Finset.univ.filter fun g : G => g ^ n ≠ 1)
                ×ˢ (Finset.univ : Finset A)).card
              = peg_fail n G * Fintype.card A := by
            rw [Finset.card_product, Finset.card_univ]
            unfold peg_fail
            congr 2
          rw [← hprod]
          apply Finset.card_le_card_of_injOn
            (fun p : Sigma (fun _ : G => ↥A) => (((p.2 : G) * p.1), p.2))
          · rintro ⟨g, v⟩ hp
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
              Finset.mem_univ, true_and] at hp
            refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ v⟩
            show ((v : G) * g) ∈ Finset.univ.filter fun g : G => g ^ n ≠ 1
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hp.2
          · rintro ⟨g, v⟩ _ ⟨g', v'⟩ _ h
            simp only [Prod.mk.injEq] at h
            obtain ⟨h1, h2⟩ := h
            subst h2
            have hg : g = g' := mul_left_cancel h1
            subst hg
            rfl
        have hApos : 0 < Fintype.card A := Fintype.card_pos
        apply Nat.le_of_mul_le_mul_right (c := Fintype.card A) _ hApos
        calc S.card * Fintype.card A
            ≤ 2 * (S.sigma fun g => Finset.univ.filter
                fun v : A => ((v : G) * g) ^ n ≠ 1).card := hPlower
          _ ≤ 2 * (peg_fail n G * Fintype.card A) :=
              Nat.mul_le_mul_left 2 hPupper
          _ = (2 * peg_fail n G) * Fintype.card A := by ring
      calc Fintype.card G ≤ 2 ^ (n - 1) * S.card := hSbound
        _ ≤ 2 ^ (n - 1) * (2 * peg_fail n G) :=
            Nat.mul_le_mul_left _ hScard
        _ = 2 ^ n * peg_fail n G := by
            rw [← mul_assoc, ← pow_succ, show n - 1 + 1 = n by omega]
        _ ≤ 2 ^ (2 * n - 2) * peg_fail n G :=
            Nat.mul_le_mul_right _
              (Nat.pow_le_pow_right (by norm_num) (by omega))
    · -- 情形 3：范数全零，展开 `f(gy)-f(g)` 用广义 support 引理
      obtain ⟨y, hy⟩ : ∃ y : G, y ^ n ≠ 1 := by
        by_contra hcon
        apply hexp
        rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
        intro g
        by_contra hg
        exact hcon ⟨g, hg⟩
      set c : G → Additive A := fun g => Additive.ofMul
        ⟨y⁻¹ * g⁻¹ * y * g, by
          have heq : y⁻¹ * g⁻¹ * y * g = ⁅y⁻¹, g⁻¹⁆ := by
            rw [commutatorElement_def]; group
          rw [heq]
          exact peg_comm_mem y⁻¹ g⁻¹⟩ with hcdef
      have hc_coe : ∀ g, ((Additive.toMul (c g) : A) : G)
          = y⁻¹ * g⁻¹ * y * g := fun g => rfl
      have hcoc : ∀ g b, c (g * b) = peg_tpow hbij b 1 (c g) + c b := by
        intro g b
        apply peg_add_ext
        have hswap : ((Additive.toMul (peg_tpow hbij b 1 (c g)) : A) : G)
              * ((Additive.toMul (c b) : A) : G)
            = ((Additive.toMul (c b) : A) : G)
              * ((Additive.toMul (peg_tpow hbij b 1 (c g)) : A) : G) := by
          have h := congrArg (fun z : A => (z : G))
            (hAcomm (Additive.toMul (peg_tpow hbij b 1 (c g)))
              (Additive.toMul (c b)))
          simpa only [Subgroup.coe_mul] using h
        rw [hc_coe, peg_coe_add, hswap, peg_tpow_one hbij, peg_conj_coe,
          hc_coe, hc_coe]
        group
      set B : ℕ → Additive A → Additive A :=
        fun i x => ∑ j ∈ Finset.range (n - 1 - i),
          peg_tpow hbij y ((i + 1 + j : ℕ) : ℤ) x with hBdef
      have hBadd : ∀ i x₁ x₂, B i (x₁ + x₂) = B i x₁ + B i x₂ := by
        intro i x₁ x₂
        simp [hBdef, peg_tpow_add hadd hbij, Finset.sum_add_distrib]
      have hBcomm : ∀ i g (k : ℤ) x,
          B i (peg_tpow hbij g k x) = peg_tpow hbij g k (B i x) := by
        intro i g k x
        simp only [hBdef, peg_tpow_sum hadd hbij]
        apply Finset.sum_congr rfl
        intro j _
        exact peg_tpow_commute hcomm hbij y g _ k x
      -- 展开式 `f(gy)-f(g) = f(y) + Σ_{i<n-1} T_g^i B_i c(g)`
      have hexpansion : ∀ g, f (g * y) - f g
          = peg_gF hbij c (Finset.range (n - 1)) (Finset.range (n - 1)) B
              (fun j => if j = 0 then f y else 0) g := by
        intro g
        -- `[y^m,g] = Σ_{j<m} T_y^j c(g)`（加法记号，`G` 中像）
        have hD : ∀ m, ((Additive.toMul
              (∑ j ∈ Finset.range m, peg_tpow hbij y (j : ℤ) (c g)) : A) : G)
            = (y ^ m)⁻¹ * g⁻¹ * y ^ m * g := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            have hswap : ((Additive.toMul
                  (∑ j ∈ Finset.range m,
                    peg_tpow hbij y (j : ℤ) (c g)) : A) : G)
                  * ((Additive.toMul
                    (peg_tpow hbij y (m : ℤ) (c g)) : A) : G)
                = ((Additive.toMul
                    (peg_tpow hbij y (m : ℤ) (c g)) : A) : G)
                  * ((Additive.toMul
                    (∑ j ∈ Finset.range m,
                      peg_tpow hbij y (j : ℤ) (c g)) : A) : G) := by
              have h := congrArg (fun z : A => (z : G))
                (hAcomm (Additive.toMul
                    (∑ j ∈ Finset.range m,
                      peg_tpow hbij y (j : ℤ) (c g)))
                  (Additive.toMul (peg_tpow hbij y (m : ℤ) (c g))))
              simpa only [Subgroup.coe_mul] using h
            rw [Finset.sum_range_succ, peg_coe_add, hswap, ih,
              peg_tpow_nat_coe_conj hbij, hc_coe, pow_succ]
            group
        -- `R_m` 递推展开（指标移一位避开 `m-1`）
        have hRind : ∀ m, ∃ R : Additive A,
            (g * y) ^ (m + 1)
              = g ^ (m + 1) * y ^ (m + 1)
                * ((Additive.toMul R : A) : G)
            ∧ R = ∑ i ∈ Finset.range m, peg_tpow hbij g (i : ℤ)
                (∑ j ∈ Finset.range (m - i),
                  peg_tpow hbij y ((i + 1 + j : ℕ) : ℤ) (c g)) := by
          intro m
          induction m with
          | zero => exact ⟨0, by simp, by simp⟩
          | succ m ih =>
            obtain ⟨R, hReq, hRsum⟩ := ih
            refine ⟨peg_tpow hbij g 1 (peg_tpow hbij y 1 R)
              + ∑ j ∈ Finset.range (m + 1),
                  peg_tpow hbij y ((j + 1 : ℕ) : ℤ) (c g), ?_, ?_⟩
            · have hR' : peg_tpow hbij g 1 (peg_tpow hbij y 1 R)
                  + ∑ j ∈ Finset.range (m + 1),
                      peg_tpow hbij y ((j + 1 : ℕ) : ℤ) (c g)
                = peg_tpow hbij y 1
                    ((∑ j ∈ Finset.range (m + 1),
                        peg_tpow hbij y (j : ℤ) (c g))
                      + peg_tpow hbij g 1 R) := by
                rw [peg_tpow_add hadd hbij]
                have hsum : peg_tpow hbij y 1
                      (∑ j ∈ Finset.range (m + 1),
                        peg_tpow hbij y (j : ℤ) (c g))
                    = ∑ j ∈ Finset.range (m + 1),
                        peg_tpow hbij y ((j + 1 : ℕ) : ℤ) (c g) := by
                  rw [peg_tpow_sum hadd hbij]
                  apply Finset.sum_congr rfl
                  intro j _
                  rw [← peg_tpow_comp_same hbij]
                  congr 1
                  push_cast
                  ring
                rw [hsum, peg_tpow_commute hcomm hbij y g 1 1 R]
                exact add_comm _ _
              rw [hR', pow_succ, hReq, peg_tpow_one hbij, peg_conj_coe,
                peg_coe_add, hD (m + 1), peg_tpow_one hbij, peg_conj_coe,
                pow_succ, pow_succ]
              group
            · rw [hRsum]
              conv_rhs => rw [Finset.sum_range_succ']
              have hterm : ∀ i : ℕ, peg_tpow hbij g 1 (peg_tpow hbij y 1
                    (peg_tpow hbij g (i : ℤ)
                      (∑ j ∈ Finset.range (m - i),
                        peg_tpow hbij y ((i + 1 + j : ℕ) : ℤ) (c g))))
                  = peg_tpow hbij g (((i + 1 : ℕ)) : ℤ)
                      (∑ j ∈ Finset.range (m + 1 - (i + 1)),
                        peg_tpow hbij y (((i + 1) + 1 + j : ℕ) : ℤ)
                          (c g)) := by
                intro i
                rw [show m + 1 - (i + 1) = m - i by omega,
                  peg_tpow_commute hcomm hbij y g 1 (i : ℤ),
                  peg_tpow_sum hadd hbij]
                have hinner : (∑ j ∈ Finset.range (m - i),
                      peg_tpow hbij y 1
                        (peg_tpow hbij y ((i + 1 + j : ℕ) : ℤ) (c g)))
                    = ∑ j ∈ Finset.range (m - i),
                        peg_tpow hbij y (((i + 1) + 1 + j : ℕ) : ℤ)
                          (c g) := by
                  apply Finset.sum_congr rfl
                  intro j _
                  rw [← peg_tpow_comp_same hbij]
                  congr 1
                  push_cast
                  ring
                rw [hinner, ← peg_tpow_comp_same hbij]
                congr 1
                push_cast
                ring
              have hleft : peg_tpow hbij g 1 (peg_tpow hbij y 1
                    (∑ i ∈ Finset.range m, peg_tpow hbij g (i : ℤ)
                      (∑ j ∈ Finset.range (m - i),
                        peg_tpow hbij y ((i + 1 + j : ℕ) : ℤ) (c g))))
                  = ∑ i ∈ Finset.range m,
                      peg_tpow hbij g (((i + 1 : ℕ)) : ℤ)
                        (∑ j ∈ Finset.range (m + 1 - (i + 1)),
                          peg_tpow hbij y (((i + 1) + 1 + j : ℕ) : ℤ)
                            (c g)) := by
                rw [peg_tpow_sum hadd hbij, peg_tpow_sum hadd hbij]
                exact Finset.sum_congr rfl fun i _ => hterm i
              rw [hleft]
              have hzero : peg_tpow hbij g (((0 : ℕ)) : ℤ)
                    (∑ j ∈ Finset.range (m + 1 - 0),
                      peg_tpow hbij y ((0 + 1 + j : ℕ) : ℤ) (c g))
                  = ∑ j ∈ Finset.range (m + 1),
                      peg_tpow hbij y ((j + 1 : ℕ) : ℤ) (c g) := by
                rw [peg_tpow_nat_zero hbij]
                apply Finset.sum_congr (by simp)
                intro j _
                congr 1
                push_cast
                ring
              rw [hzero, add_comm]
        obtain ⟨R, hReq, hRsum⟩ := hRind (n - 1)
        rw [show n - 1 + 1 = n by omega] at hReq
        have hfgy : f (g * y) = f g + f y + R := by
          apply peg_add_ext
          rw [hf_coe, peg_coe_add, peg_coe_add, hf_coe, hf_coe]
          exact hReq
        have hRHS : peg_gF hbij c (Finset.range (n - 1))
              (Finset.range (n - 1)) B
              (fun j => if j = 0 then f y else 0) g
            = R + f y := by
          unfold peg_gF
          have hC : (∑ i ∈ Finset.range (n - 1),
                peg_tpow hbij g (i : ℤ) (B i (c g))) = R := by
            rw [hRsum]
          have hP : (∑ j ∈ Finset.range (n - 1),
                peg_tpow hbij g (j : ℤ)
                  ((fun j => if j = 0 then f y else 0) j)) = f y := by
            rw [Finset.sum_eq_single 0]
            · simp [peg_tpow]
            · intro j _ hj
              simp [hj, peg_tpow_zero hadd hbij]
            · intro h0
              exact absurd (Finset.mem_range.mpr (by omega)) h0
          rw [hC, hP]
        rw [hRHS, hfgy]
        abel
      have hgbound : Fintype.card G
          ≤ 2 ^ ((n - 1) + (n - 1) - 1)
            * (peg_gsupp hbij c (Finset.range (n - 1))
                (Finset.range (n - 1)) B
                (fun j => if j = 0 then f y else 0)).card := by
        have h := peg_gsupport hadd hcomp hcomm hbij hcoc (n - 1)
          (Finset.range (n - 1)) (Finset.range (n - 1)) B
          (fun j => if j = 0 then f y else 0) (Finset.card_range _) (Finset.Subset.refl _)
          hBadd hBcomm ⟨1, by
            rw [← hexpansion 1]
            have hf1 : f 1 = 0 := by
              apply peg_add_ext
              simp [hf_coe]
            simp only [one_mul, hf1, sub_zero]
            exact (hf_ne y).mpr hy⟩
        simpa [Finset.card_range] using h
      set SΔ := peg_gsupp hbij c (Finset.range (n - 1))
        (Finset.range (n - 1)) B (fun j => if j = 0 then f y else 0)
        with hSΔdef
      have hsupp_le : SΔ.card ≤ 2 * peg_fail n G := by
        have hsub : SΔ ⊆ (Finset.univ.filter fun g : G => g ^ n ≠ 1)
            ∪ (Finset.univ.filter fun g : G => g ^ n ≠ 1).image
              (· * y⁻¹) := by
          intro g hg
          rw [hSΔdef] at hg
          simp only [peg_gsupp, Finset.mem_filter, Finset.mem_univ,
            true_and] at hg
          rw [← hexpansion g] at hg
          by_cases hgy : f (g * y) ≠ 0
          · apply Finset.mem_union_right
            apply Finset.mem_image.mpr
            refine ⟨g * y, ?_, by group⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact (hf_ne (g * y)).mp hgy
          · apply Finset.mem_union_left
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            apply (hf_ne g).mp
            intro hg0
            apply hg
            simp [not_not.mp hgy, hg0]
        calc SΔ.card
            ≤ ((Finset.univ.filter fun g : G => g ^ n ≠ 1)
                ∪ (Finset.univ.filter fun g : G => g ^ n ≠ 1).image
                  (· * y⁻¹)).card := Finset.card_le_card hsub
          _ ≤ (Finset.univ.filter fun g : G => g ^ n ≠ 1).card
                + ((Finset.univ.filter fun g : G => g ^ n ≠ 1).image
                    (· * y⁻¹)).card := Finset.card_union_le _ _
          _ ≤ (Finset.univ.filter fun g : G => g ^ n ≠ 1).card
                + (Finset.univ.filter fun g : G => g ^ n ≠ 1).card :=
              Nat.add_le_add_left Finset.card_image_le _
          _ = 2 * peg_fail n G := by
              unfold peg_fail
              ring
      calc Fintype.card G
          ≤ 2 ^ ((n - 1) + (n - 1) - 1) * SΔ.card := hgbound
        _ ≤ 2 ^ ((n - 1) + (n - 1) - 1) * (2 * peg_fail n G) :=
            Nat.mul_le_mul_left _ hsupp_le
        _ = 2 ^ (2 * n - 2) * peg_fail n G := by
            rw [← mul_assoc, ← pow_succ,
              show (n - 1 + (n - 1) - 1) + 1 = 2 * n - 2 by omega]


end Peg
