module

public import Mathlib.LinearAlgebra.FreeAlgebra
public import Mathlib.RingTheory.Finiteness.Subalgebra
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.SetTheory.Cardinal.Free

/-! Bahturin–Olshanskii 问题 4：在所有 skinny 子代数上局部有限必使循环右子模有限维。
纸面证明见 `../paper/SkinnySubalgebrasAndFixedRankGrowth.md` §1。 -/

public section

open Submodule MulOpposite
namespace SkinnyActions

variable {k X : Type*} [Field k]
local notation "A" => FreeAlgebra k X
local notation "ι" => FreeAlgebra.ι k

/-- 非 fat 的定义：不存在有限维 U,V 使 UBV 的线性张成等于全代数。 -/
@[expose] def sk_skinny (B : Subalgebra k A) : Prop :=
  ¬ ∃ U V : Submodule k A, Module.Finite k U ∧ Module.Finite k V ∧ U * B.toSubmodule * V = ⊤

/-- 以固定首字母开始的所有词连同标量构成含幺子代数。 -/
def sk_pref (i : X) : Subalgebra k A where
  carrier := {z | ∃ r : k, ∃ a : A, z = algebraMap k A r + ι i * a}
  algebraMap_mem' r := ⟨r, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨r, a, rfl⟩ ⟨s, b, rfl⟩
    exact ⟨r+s, a+b, by simp [map_add, mul_add, add_add_add_comm]⟩
  mul_mem' := by
    rintro _ _ ⟨r, a, rfl⟩ ⟨s, b, rfl⟩
    refine ⟨r*s, algebraMap k A r*b+a*algebraMap k A s+a*ι i*b, ?_⟩
    simp only [map_mul, add_mul, mul_add]
    rw [← mul_assoc (algebraMap k A r) (ι i) b, Algebra.commutes r (ι i)]
    noncomm_ring

/-- 杀去第 i 个生成元的满射把 B_i 压至标量；有限维两侧因子不可能张成其无限维像。 -/
theorem sk_pref_skinny [Nontrivial X] (i : X) : sk_skinny (sk_pref (k := k) i) := by
  classical
  obtain ⟨j, hj⟩ := exists_ne i
  let Y := {j : X // j ≠ i}
  have : Nonempty Y := ⟨⟨j, hj⟩⟩
  let D := FreeAlgebra k Y
  let p : A →ₐ[k] D := FreeAlgebra.lift k fun x =>
    if hx : x = i then 0 else FreeAlgebra.ι k (⟨x, hx⟩ : Y)
  let q : D →ₐ[k] A := FreeAlgebra.lift k fun x => ι x.1
  have hpq : p.comp q = AlgHom.id k D := by
    apply FreeAlgebra.hom_ext
    funext x
    change p (q (FreeAlgebra.ι k x)) = FreeAlgebra.ι k x
    rw [show q (FreeAlgebra.ι k x) = ι x.1 from FreeAlgebra.lift_ι_apply _ _,
      show p (ι x.1) = FreeAlgebra.ι k x from
        (FreeAlgebra.lift_ι_apply _ _).trans (dite_eq_right x.2)]
  have hp : Function.Surjective p := fun x => ⟨q x, DFunLike.congr_fun hpq x⟩
  have hb : (sk_pref (k := k) i).toSubmodule.map p.toLinearMap ≤ 1 := by
    rintro _ ⟨z,⟨r, a, rfl⟩,rfl⟩
    apply Submodule.mem_one.mpr
    exact ⟨r, by simp [p]⟩
  rintro ⟨U, V, hU, hV, hUV⟩
  have ht : (⊤ : Submodule k A).map p.toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top]
    exact hp
  have h : (⊤ : Submodule k D) ≤ U.map p.toLinearMap * V.map p.toLinearMap := by
    rw [← ht, ← hUV, Submodule.map_mul, Submodule.map_mul]
    simpa only [Submodule.mul_one] using
      (mul_le_mul' (mul_le_mul' le_rfl hb) le_rfl :
        U.map p.toLinearMap * (sk_pref (k := k) i).toSubmodule.map p.toLinearMap * V.map p.toLinearMap ≤
        U.map p.toLinearMap * 1 * V.map p.toLinearMap)
  have f := ((Module.Finite.iff_fg.mp hU).map p.toLinearMap).mul
    ((Module.Finite.iff_fg.mp hV).map p.toLinearMap)
  have : Module.Finite k D := Module.Finite.of_fg_top (top_unique h ▸ f)
  exact Module.Finite.not_linearIndependent_of_infinite _
    (FreeAlgebra.basisFreeMonoid k Y).linearIndependent

/-- 词的首字母分解：全自由代数是所有 B_i 的线性和。 -/
theorem sk_pref_cover [Nonempty X] : (⨆ i : X, (sk_pref (k := k) i).toSubmodule) = ⊤ := by
  let S := ⨆ i : X, (sk_pref (k := k) i).toSubmodule
  have hi (i : X) (a : A) : ι i * a ∈ S :=
    (le_iSup (fun i => (sk_pref (k := k) i).toSubmodule) i)
      (show ι i * a ∈ (sk_pref (k := k) i).toSubmodule from ⟨0, a, by simp⟩)
  have hz (a : A) : ∀ b : A, b ∈ S → a*b ∈ S := by
    induction a using FreeAlgebra.induction with
    | grade0 r =>
      intro b hb
      simpa only [Algebra.smul_def] using S.smul_mem r hb
    | grade1 i => exact fun b _ => hi i b
    | mul a b ha hb =>
      intro c hc
      simpa only [mul_assoc] using ha _ (hb _ hc)
    | add a b ha hb =>
      intro c hc
      simpa only [add_mul] using S.add_mem (ha _ hc) (hb _ hc)
  obtain ⟨i⟩ := ‹Nonempty X›
  have hone : (1 : A) ∈ S :=
    (le_iSup (fun i => (sk_pref (k := k) i).toSubmodule) i) (Subalgebra.one_mem _)
  exact top_unique fun a _ => by simpa only [mul_one] using hz a 1 hone

variable {M : Type*} [AddCommGroup M] [Module k M] [Module (FreeAlgebra k X)ᵐᵒᵖ M]
  [IsScalarTower k (FreeAlgebra k X)ᵐᵒᵖ M]

/-- 右作用 a ↦ u a 作为底域线性映射；其限制像就是循环轨道子空间。 -/
@[expose] def sk_orbit (u : M) : A →ₗ[k] M where
  toFun a := op a • u
  map_add' _ _ := by rw [op_add, add_smul]
  map_smul' r a := by rw [op_smul, smul_assoc]; rfl

/-- 主结论：至少两个、有限多个生成元；无无限维循环右模满足所问条件。 -/
theorem sk_all_cyclic_finite [Finite X] [Nontrivial X]
    (h : ∀ B : Subalgebra k A, sk_skinny B →
      ∀ u : M, Module.Finite k (B.toSubmodule.map (sk_orbit (k := k) (X := X) u))) :
    ∀ u : M, Module.Finite k (LinearMap.range (sk_orbit (k := k) (X := X) u)) := by
  intro u
  have (i : X) := h _ (sk_pref_skinny (k := k) i) u
  rw [← Submodule.map_top, ← sk_pref_cover, Submodule.map_iSup]
  infer_instance

/-- 因而任意有限个向量生成的右子模也是有限维的，不可能有最大增长。 -/
theorem sk_finite_generated [Finite X] [Nontrivial X]
    (h : ∀ B : Subalgebra k A, sk_skinny B →
      ∀ u : M, Module.Finite k (B.toSubmodule.map (sk_orbit (k := k) (X := X) u)))
    (S : Finset M) : Module.Finite k ↥(⨆ u : ↥S, (LinearMap.range (sk_orbit (k := k) (X := X) u.1) : Submodule k M)) := by
  have (u : ↥S) := sk_all_cyclic_finite h u.1
  infer_instance

end SkinnyActions
