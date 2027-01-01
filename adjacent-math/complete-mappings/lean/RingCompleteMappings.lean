module
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases

open Function Finset

namespace CmRing

/-- 同时完全映射：置换本身、逐点和及逐点积都是双射。 -/
@[expose] public def cm_sim (R : Type*) [Add R] [Mul R] : Prop :=
  ∃ a : R → R, Bijective a ∧ Bijective (fun x => x + a x) ∧
    Bijective (fun x => x * a x)

-- 有限集合在单射下封闭，便恰好被置换。
private theorem cm_mem_iff {X : Type*} [Finite X] {s : Set X} {f : X → X}
    (hf : Injective f) (h : ∀ x ∈ s, f x ∈ s) (x : X) : f x ∈ s ↔ x ∈ s := by
  let g : s → s := fun y => ⟨f y, h y y.2⟩
  have hg : Injective g := fun y z e => Subtype.ext (hf (congrArg Subtype.val e))
  refine ⟨fun hx => ?_, h x⟩
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hg ⟨_, hx⟩
  have e : y.1 = x := hf (congrArg Subtype.val hy)
  exact e ▸ y.2

private theorem cm_preserve {R : Type*} [CommRing R] [Finite R]
    (I : Ideal R) {a : R → R} (ha : Injective a)
    (h : Injective (fun x => x * a x)) (x : R) : a x ∈ I ↔ x ∈ I := by
  have hl : ∀ y, a y ∈ I → y ∈ I :=
    fun y hy => (cm_mem_iff (s := (I : Set R)) h
      (fun z hz => I.mul_mem_right _ hz) y).mp (I.mul_mem_left _ hy)
  have hc := cm_mem_iff (s := (I : Set R)ᶜ) ha (fun y hy => mt (hl y) hy) x
  exact not_iff_not.mp hc

-- 对主理想 (x) 使用乘积置换及理想保持性，排除非零平方零元。
private theorem cm_reduced {R : Type*} [CommRing R] [Finite R]
    (h : cm_sim R) : IsReduced R := by
  obtain ⟨a, ha, _, hm⟩ := h
  rw [isReduced_iff_pow_one_lt 2 (by decide)]
  intro x hx
  obtain ⟨y, hy⟩ := hm.2 x
  change y * a y = x at hy
  let I : Ideal R := Ideal.span {x}
  have hyI : y ∈ I := (cm_mem_iff (s := (I : Set R)) hm.1
    (fun z hz => I.mul_mem_right _ hz) y).mp (by rw [hy]; exact Ideal.mem_span_singleton_self x)
  have haI : a y ∈ I := (cm_preserve I ha.1 hm.1 y).mpr hyI
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hyI
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp haI
  calc
    x = y * a y := hy.symm
    _ = (u * x) * (v * x) := congrArg₂ (· * ·) hu.symm hv.symm
    _ = u * v * x ^ 2 := by rw [mul_mul_mul_comm, pow_two]
    _ = 0 := by rw [hx, mul_zero]

-- 在有限整环中，无需给出逆元运算实例：非零元由有限性即为单位。
private theorem cm_unit {K : Type*} [CommRing K] [IsDomain K] [Finite K]
    {x : K} (hx : x ≠ 0) : IsUnit x :=
  isUnit_iff_mem_nonZeroDivisors_of_finite.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hx)

private theorem cm_domain_iff (K : Type*) [CommRing K] [IsDomain K] [Finite K] :
    cm_sim K ↔ (2 : K) = 0 ∧ 2 < Nat.card K := by
  classical
  constructor
  · rintro ⟨a, ha, hs, hm⟩
    have h0 : a 0 = 0 := by
      have h := (cm_preserve (⊥ : Ideal K) ha.1 hm.1 (0 : K)).mpr (by simp)
      simpa using h
    have hn (x : K) (hx : x ≠ 0) : a x ≠ 0 := fun e => hx (ha.1 (e.trans h0.symm))
    -- 非零元的置换提升到单位群；其乘积等于 -1，同时等于自身的平方。
    let f : Kˣ → Kˣ := fun u => (cm_unit (hn u.val u.ne_zero)).unit
    have hf (u : Kˣ) : (f u).val = a u.val := IsUnit.unit_spec _
    have hfi : Injective f := fun u v e => Units.ext <| ha.1 (by
      simpa only [hf] using congrArg Units.val e)
    let g : Kˣ → Kˣ := fun u => u * f u
    have hg : Injective g := fun u v e => Units.ext <| hm.1 (by
      simpa only [g, Units.val_mul, hf] using congrArg Units.val e)
    let : Fintype Kˣ := Fintype.ofFinite Kˣ
    have hprod₁ := Fintype.prod_bijective f (Finite.injective_iff_bijective.mp hfi)
      (fun u => f u) (fun u => u) (fun _ => rfl)
    have hprod₂ := Fintype.prod_bijective g (Finite.injective_iff_bijective.mp hg)
      (fun u => g u) (fun u => u) (fun _ => rfl)
    have hP : (∏ u : Kˣ, u) * (∏ u : Kˣ, u) = ∏ u : Kˣ, u := calc
      _ = (∏ u : Kˣ, u) * (∏ u : Kˣ, f u) := by rw [hprod₁]
      _ = ∏ u : Kˣ, g u := (Finset.prod_mul_distrib).symm
      _ = _ := hprod₂
    have h1 : (∏ u : Kˣ, u) = 1 := by
      exact mul_left_cancel (hP.trans (mul_one _).symm)
    have hneg : (-1 : Kˣ) = 1 := (FiniteField.prod_univ_units_id_eq_neg_one).symm.trans h1
    have hz : (2 : K) = 0 := by
      have h := congrArg Units.val hneg
      change -(1 : K) = 1 at h
      calc
        (2 : K) = 1 + 1 := one_add_one_eq_two.symm
        _ = -1 + 1 := congrArg (· + 1) h.symm
        _ = 0 := neg_add_cancel 1
    have h01 : a 1 ≠ 0 := hn _ one_ne_zero
    have h11 : a 1 ≠ 1 := by
      intro e
      apply one_ne_zero (hs.1 ?_)
      simp [e, h0, one_add_one_eq_two, hz]
    have hinj : Injective (fun i : Fin 3 => if i = 0 then (0 : K) else
        if i = 1 then 1 else a 1) := by
      intro i j e
      fin_cases i <;> fin_cases j <;> simp [h01, h11, Ne.symm h01, Ne.symm h11] at e ⊢
    exact ⟨hz, by
      have h := Nat.card_le_card_of_injective _ hinj
      simp at h
      omega⟩
  · rintro ⟨hz, hcard⟩
    have hc : ∃ c : K, c ≠ 0 ∧ c ≠ 1 := by
      by_contra h
      push Not at h
      have h' (x : K) : x = 0 ∨ x = 1 := by
        by_cases hx : x = 0
        · exact Or.inl hx
        · exact Or.inr (h x hx)
      have hinj : Injective (fun x : K => if x = 0 then (0 : Fin 2) else 1) := by
        intro x y he
        rcases h' x with hx | hx <;> rcases h' y with hy | hy <;> simp_all
      have hle := Nat.card_le_card_of_injective _ hinj
      simp at hle
      omega
    obtain ⟨c, hc0, hc1⟩ := hc
    let : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 hz
    have hc' : 1 + c ≠ 0 := by
      intro h
      apply hc1
      have h' : (1 : K) + 1 = 0 := by simpa only [one_add_one_eq_two] using hz
      exact add_left_cancel (h.trans h'.symm)
    refine ⟨fun x => c * x, Finite.injective_iff_bijective.mp (mul_right_injective₀ hc0), ?_, ?_⟩
    · apply Finite.injective_iff_bijective.mp
      intro x y h
      apply mul_right_injective₀ hc'
      simpa only [add_mul, one_mul] using h
    · apply Finite.injective_iff_bijective.mp
      intro x y h
      have he : c * x ^ 2 = c * y ^ 2 := by
        simpa only [pow_two, mul_left_comm] using h
      exact CharTwo.sq_injective (mul_right_injective₀ hc0 he)

-- 特征二的有限整环是 F₂ 上有限向量空间；其基数恰为 2 的幂。
private theorem cm_card_pow (K : Type*) [CommRing K] [IsDomain K] [Finite K]
    (hz : (2 : K) = 0) (hcard : 2 < Nat.card K) :
    ∃ n : ℕ, 2 ≤ n ∧ Nat.card K = 2 ^ n := by
  let : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 hz
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Module (ZMod 2) K := (ZMod.castHom dvd_rfl K).toModule
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨n, hn⟩ := VectorSpace.card_fintype (ZMod 2) K
  rw [ZMod.card, ← Nat.card_eq_fintype_card] at hn
  refine ⟨n, ?_, hn⟩
  by_contra h
  have h' : n = 0 ∨ n = 1 := by omega
  rcases h' with rfl | rfl <;> simp_all

-- 通过实际环同构运输两个逐点运算。
private theorem cm_equiv_forward {R S : Type*} [CommRing R] [CommRing S]
    (f : R ≃+* S) (h : cm_sim R) : cm_sim S := by
  obtain ⟨a, ha, hs, hm⟩ := h
  refine ⟨fun y => f (a (f.symm y)), f.bijective.comp (ha.comp f.symm.bijective), ?_, ?_⟩
  · simpa [Function.comp_def] using f.bijective.comp (hs.comp f.symm.bijective)
  · simpa [Function.comp_def] using f.bijective.comp (hm.comp f.symm.bijective)

private theorem cm_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : cm_sim R ↔ cm_sim S :=
  ⟨cm_equiv_forward e, cm_equiv_forward e.symm⟩

section Product

variable {ι : Type*} (K : ι → Type*) [∀ i, CommRing (K i)]

-- 第 i 条坐标轴本身是积环的理想。
private def cm_axis (i : ι) : Ideal (∀ j, K j) where
  carrier := {x | ∀ j ≠ i, x j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy j hj => by change x j + y j = 0; rw [hx j hj, hy j hj, add_zero]
  smul_mem' := fun r x hx j hj => by change r j * x j = 0; rw [hx j hj, mul_zero]

private theorem cm_product [Finite ι] [∀ i, Finite (K i)] :
    cm_sim (∀ i, K i) ↔ ∀ i, cm_sim (K i) := by
  classical
  constructor
  · rintro ⟨a, ha, hs, hm⟩ i
    have haxis (x : K i) : a (Pi.single i x) =
        Pi.single i (a (Pi.single i x) i) := by
      have hx : Pi.single i x ∈ cm_axis K i := fun j hj => Pi.single_eq_of_ne hj x
      have h := (cm_preserve (cm_axis K i) ha.1 hm.1 (Pi.single i x)).mpr hx
      ext j
      by_cases e : j = i
      · subst j; simp
      · rw [Pi.single_eq_of_ne e]
        exact h j e
    let b : K i → K i := fun x => a (Pi.single i x) i
    refine ⟨b, Finite.injective_iff_bijective.mp ?_, Finite.injective_iff_bijective.mp ?_,
      Finite.injective_iff_bijective.mp ?_⟩
    · intro x y e
      have h : Pi.single i x = Pi.single i y := ha.1 (by rw [haxis x, haxis y]; exact congrArg _ e)
      simpa using congrFun h i
    · intro x y e
      have h : Pi.single i x = Pi.single i y := hs.1 (by
        change Pi.single i x + a (Pi.single i x) = Pi.single i y + a (Pi.single i y)
        rw [haxis x, haxis y, ← Pi.single_add, ← Pi.single_add]
        exact congrArg _ e)
      simpa using congrFun h i
    · intro x y e
      have h : Pi.single i x = Pi.single i y := hm.1 (by
        change Pi.single i x * a (Pi.single i x) = Pi.single i y * a (Pi.single i y)
        rw [haxis x, haxis y, ← Pi.single_mul, ← Pi.single_mul]
        exact congrArg _ e)
      simpa using congrFun h i
  · intro h
    choose a ha hs hm using h
    exact ⟨fun x i => a i (x i), Bijective.piMap ha, Bijective.piMap hs, Bijective.piMap hm⟩

end Product

/-- §2 主定理：有限交换环有同时完全映射，当且仅当它是若干个
特征二且基数至少四的有限域的积。右侧以内在的约化性与极大理想商域表述；
Artinian 环的 equivPi 是所需的实际积环分解（空积包括零环）。 -/
public theorem cm_ring_classification (R : Type*) [CommRing R] [Finite R] :
    cm_sim R ↔ IsReduced R ∧ ∀ I : MaximalSpectrum R,
      (2 : R ⧸ I.asIdeal) = 0 ∧ ∃ n : ℕ, 2 ≤ n ∧ Nat.card (R ⧸ I.asIdeal) = 2 ^ n := by
  let : IsArtinianRing R := isArtinian_of_finite
  let : ∀ I : MaximalSpectrum R, Finite (R ⧸ I.asIdeal) := fun I =>
    Finite.of_surjective (Ideal.Quotient.mk I.asIdeal) Ideal.Quotient.mk_surjective
  constructor
  · intro h
    have hr := cm_reduced h
    let e := (IsArtinianRing.equivPi R).toRingEquiv
    have hp := (cm_product (fun I : MaximalSpectrum R => R ⧸ I.asIdeal)).1
      ((cm_equiv e).1 h)
    refine ⟨hr, fun I => ?_⟩
    obtain ⟨hz, hc⟩ := (cm_domain_iff (R ⧸ I.asIdeal)).1 (hp I)
    exact ⟨hz, cm_card_pow _ hz hc⟩
  · rintro ⟨hr, h⟩
    let e := (IsArtinianRing.equivPi R).toRingEquiv
    apply (cm_equiv e).2
    apply (cm_product (fun I : MaximalSpectrum R => R ⧸ I.asIdeal)).2
    intro I
    obtain ⟨hz, n, hn, hc⟩ := h I
    apply (cm_domain_iff _).2
    refine ⟨hz, ?_⟩
    rw [hc]
    have hh : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    omega

/-- 等价的原文积环形式：同构到有限多个基数为 2^n（n≥2）的域的积。
商环为域只用 IsField 命题，不额外构造任何逆元运算。 -/
public theorem cm_ring_product (R : Type*) [CommRing R] [Finite R] :
    cm_sim R ↔ Finite (MaximalSpectrum R) ∧
      Nonempty (R ≃+* (∀ I : MaximalSpectrum R, R ⧸ I.asIdeal)) ∧
      ∀ I : MaximalSpectrum R, IsField (R ⧸ I.asIdeal) ∧
        (2 : R ⧸ I.asIdeal) = 0 ∧ ∃ n : ℕ, 2 ≤ n ∧ Nat.card (R ⧸ I.asIdeal) = 2 ^ n := by
  let : IsArtinianRing R := isArtinian_of_finite
  let : ∀ I : MaximalSpectrum R, Finite (R ⧸ I.asIdeal) := fun I =>
    Finite.of_surjective (Ideal.Quotient.mk I.asIdeal) Ideal.Quotient.mk_surjective
  constructor
  · intro h
    obtain ⟨hr, hq⟩ := (cm_ring_classification R).1 h
    exact ⟨inferInstance, ⟨(IsArtinianRing.equivPi R).toRingEquiv⟩, fun I =>
      ⟨Finite.isField_of_domain _, hq I⟩⟩
  · rintro ⟨_, ⟨e⟩, h⟩
    exact (cm_ring_classification R).2
      ⟨isReduced_of_injective e.toRingHom e.injective, fun I => (h I).2⟩

end CmRing
