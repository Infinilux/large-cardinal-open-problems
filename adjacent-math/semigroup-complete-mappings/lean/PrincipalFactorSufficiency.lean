import Mathlib.Algebra.Group.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# 主因子充分性（整题补齐之一）

形式化 `paper/InfiniteReesAndPrincipalFactors.md` §2 的充分方向：
任意半群 `S`，若每个 Green `J` 类的主因子 `J⁰` 都有完全映射，则 `S` 有完全映射。
必要方向失败的反例在 `PrincipalFactorCounterexample.lean`。

主因子用非依赖编码：`Option S`，零元为 `none`，乘法截断——
两因子都在该 `J` 类内且乘积也落在类内时取乘积，否则为零。
完全映射的零元论证迫使每个因子的映射把类内元映到类内元、所选乘积也在类内，
逐类取并即得 `S` 的完全映射及其乘积双射。
-/

namespace PrincipalFactorSufficiency

open Classical

universe u
variable {S : Type u} [Semigroup S]

/-- 一般乘法结构的完全映射：置换 `perm` 使乘积映射 `x ↦ x * perm x` 也是双射。 -/
structure GenCM (S : Type u) (mul : S → S → S) where
  perm : S ≃ S
  bijective_mul : Function.Bijective fun x => mul x (perm x)

/-- 主理想 `S¹xS¹`。 -/
def principalIdeal (x : S) : Set S :=
  {z | z = x ∨ (∃ a, z = a * x) ∨ (∃ a, z = x * a) ∨ ∃ a b, z = a * x * b}

/-- Green `J` 关系：主理想相等。 -/
def JRel (x y : S) : Prop := principalIdeal x = principalIdeal y

instance : Setoid S where
  r := JRel
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- `J` 类的商类型。 -/
abbrev JClass (S : Type u) [Semigroup S] := Quotient (inferInstance : Setoid S)

/-- 元素所在的 `J` 类。 -/
def jmk (x : S) : JClass S := Quotient.mk _ x

/-- 主因子 `J⁰` 的乘法（`Option S` 编码，`none` 为零元，类外乘积截断为零）。 -/
noncomputable def factorMul (q : JClass S) : Option S → Option S → Option S
  | some a, some b =>
    if jmk a = q ∧ jmk b = q ∧ jmk (a * b) = q then some (a * b) else none
  | _, _ => none

/-- 主因子作为乘法结构。 -/
abbrev Factor (q : JClass S) := Option S


@[simp] theorem none_mul (q : JClass S) (a : Factor q) :
    factorMul q none a = none := by cases a <;> rfl

@[simp] theorem mul_none (q : JClass S) (a : Factor q) :
    factorMul q a none = none := by cases a <;> rfl

/-- 零元论证：因子的完全映射固定零元。 -/
theorem perm_none {q : JClass S} (m : GenCM (Factor q) (factorMul q)) : m.perm none = none := by
  have h : (fun x => factorMul q x (m.perm x)) (m.perm.symm none)
      = (fun x => factorMul q x (m.perm x)) none := by
    show factorMul q (m.perm.symm none) (m.perm (m.perm.symm none)) = factorMul q none _
    rw [Equiv.apply_symm_apply]
    cases m.perm.symm none <;> simp [factorMul]
  have := m.bijective_mul.1 h
  have he := congrArg m.perm this
  rwa [Equiv.apply_symm_apply, eq_comm] at he

/-- 类内元 `x` 的像与所选乘积都在类内，且乘积就是 `S` 中的乘积。 -/
theorem perm_class {q : JClass S} (m : GenCM (Factor q) (factorMul q)) {x : S} (hx : jmk x = q) :
    ∃ y, m.perm (some x) = some y ∧ jmk y = q ∧ jmk (x * y) = q := by
  obtain ⟨y, hy⟩ : ∃ y, m.perm (some x) = some y := by
    cases h : m.perm (some x) with
    | none =>
      exfalso
      exact Option.some_ne_none x (m.perm.injective (h.trans (perm_none m).symm))
    | some y => exact ⟨y, rfl⟩
  have hprod : factorMul q (some x) (m.perm (some x)) ≠ none := by
    intro h
    have he : (fun a => factorMul q a (m.perm a)) (some x) = (fun a => factorMul q a (m.perm a)) none := by
      show factorMul q (some x) (m.perm (some x)) = factorMul q none (m.perm none)
      rw [none_mul]
      exact h
    exact Option.some_ne_none x (m.bijective_mul.1 he)
  rw [hy] at hprod
  change factorMul q (some x) (some y) ≠ none at hprod
  by_cases hc : jmk x = q ∧ jmk y = q ∧ jmk (x * y) = q
  · exact ⟨y, hy, hc.2.1, hc.2.2⟩
  · simp [factorMul, hc] at hprod

/-- 主因子充分性：每个 `J` 类的主因子都有完全映射，则 `S` 有完全映射。 -/
noncomputable def ofFactors (h : ∀ q : JClass S, Nonempty (GenCM (Factor q) (factorMul q))) :
    GenCM S (· * ·) := by
  let m : ∀ q : JClass S, GenCM (Factor q) (factorMul q) := fun q => Classical.choice (h q)
  -- α 逐类由因子置换给出
  have α_spec : ∀ x, ∃ y, (m (jmk x)).perm (some x) = some y
      ∧ jmk y = jmk x ∧ jmk (x * y) = jmk x :=
    fun x => perm_class (m (jmk x)) rfl
  let α : S → S := fun x => Classical.choose (α_spec x)
  have α_perm : ∀ x, (m (jmk x)).perm (some x) = some (α x) :=
    fun x => (Classical.choose_spec (α_spec x)).1
  have α_class : ∀ x, jmk (α x) = jmk x :=
    fun x => (Classical.choose_spec (α_spec x)).2.1
  have θ_class : ∀ x, jmk (x * α x) = jmk x :=
    fun x => (Classical.choose_spec (α_spec x)).2.2
  have α_bij : Function.Bijective α := by
    constructor
    · intro x₁ x₂ he
      have hq : jmk x₁ = jmk x₂ := by rw [← α_class x₁, ← α_class x₂, he]
      have key : (m (jmk x₁)).perm (some x₁) = (m (jmk x₁)).perm (some x₂) := by
        rw [α_perm x₁]
        have h2 := α_perm x₂
        rw [← hq] at h2
        rw [h2, he]
      exact Option.some.inj ((m (jmk x₁)).perm.injective key)
    · intro y
      obtain ⟨a, ha⟩ := (m (jmk y)).perm.surjective (some y)
      cases a with
      | none => rw [perm_none] at ha; simp at ha
      | some x =>
        refine ⟨x, ?_⟩
        have hq : jmk x = jmk y := by
          by_contra hne
          have hprod : factorMul (jmk y) (some x) ((m (jmk y)).perm (some x)) = none := by
            rw [ha]
            show factorMul (jmk y) (some x) (some y) = none
            simp [factorMul, hne]
          have he : (fun a => factorMul (jmk y) a ((m (jmk y)).perm a)) (some x)
              = (fun a => factorMul (jmk y) a ((m (jmk y)).perm a)) none := by
            show factorMul (jmk y) (some x) ((m (jmk y)).perm (some x))
                = factorMul (jmk y) none ((m (jmk y)).perm none)
            rw [none_mul]; exact hprod
          exact Option.some_ne_none x ((m (jmk y)).bijective_mul.1 he)
        have key : (m (jmk x)).perm (some x) = some y := by rw [hq]; exact ha
        rw [α_perm x] at key
        exact Option.some.inj key
  refine ⟨Equiv.ofBijective α α_bij, ?_⟩
  show Function.Bijective fun x => x * α x
  constructor
  · intro x₁ x₂ he
    change x₁ * α x₁ = x₂ * α x₂ at he
    have hq : jmk x₁ = jmk x₂ := by rw [← θ_class x₁, ← θ_class x₂, he]
    have key : (fun a => factorMul (jmk x₁) a ((m (jmk x₁)).perm a)) (some x₁)
        = (fun a => factorMul (jmk x₁) a ((m (jmk x₁)).perm a)) (some x₂) := by
      show factorMul (jmk x₁) (some x₁) ((m (jmk x₁)).perm (some x₁))
          = factorMul (jmk x₁) (some x₂) ((m (jmk x₁)).perm (some x₂))
      rw [α_perm x₁]
      have h2 := α_perm x₂
      rw [← hq] at h2
      rw [h2]
      simp [factorMul, α_class x₁, α_class x₂, θ_class x₁, θ_class x₂, he, hq]
    exact Option.some.inj ((m (jmk x₁)).bijective_mul.1 key)
  · intro y
    obtain ⟨a, ha⟩ := (m (jmk y)).bijective_mul.2 (some y)
    cases a with
    | none =>
      have : factorMul (jmk y) none ((m (jmk y)).perm none) = some y := ha
      rw [none_mul] at this; simp at this
    | some x =>
      refine ⟨x, ?_⟩
      have hprod : factorMul (jmk y) (some x) ((m (jmk y)).perm (some x)) = some y := ha
      obtain ⟨z, hz, hzq, -⟩ : ∃ z, (m (jmk y)).perm (some x) = some z
          ∧ jmk z = jmk y ∧ jmk (x * z) = jmk y := by
        cases hz : (m (jmk y)).perm (some x) with
        | none =>
          rw [hz, mul_none] at hprod; simp at hprod
        | some z =>
          rw [hz] at hprod
          change factorMul (jmk y) (some x) (some z) = some y at hprod
          simp only [factorMul, Option.ite_none_right_eq_some] at hprod
          obtain ⟨⟨-, hzq, hxzq⟩, -⟩ := hprod
          exact ⟨z, rfl, hzq, hxzq⟩
      have hq : jmk x = jmk y := by
        rw [hz] at hprod
        change factorMul (jmk y) (some x) (some z) = some y at hprod
        simp only [factorMul, Option.ite_none_right_eq_some] at hprod
        exact hprod.1.1
      have key : (m (jmk x)).perm (some x) = some z := by rw [hq]; exact hz
      rw [α_perm x] at key
      have hα : α x = z := Option.some.inj key
      rw [hz] at hprod
      change factorMul (jmk y) (some x) (some z) = some y at hprod
      simp only [factorMul, Option.ite_none_right_eq_some, hq, hzq] at hprod
      obtain ⟨⟨-, -, -⟩, hxy⟩ := hprod
      show x * α x = y
      rw [hα]
      exact Option.some.inj hxy

#print axioms ofFactors

end PrincipalFactorSufficiency
