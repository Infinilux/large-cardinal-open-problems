/-
Formalization of §4 (the `t = 1` boundary case) of
`adjacent-math/commutative-circuit-expressiveness/paper/CollisionCountingComplexity.md`
in Infinilux/xiaoti-kuangzuo.

Scope: only the `t = 1` counting statement is formalized.  Given masks
`a₁, …, a_m ∈ 𝔽₂ⁿ` of rank `r`, the number of ordered pairs `(X, Y)` with
`⟨a_i, X⟩ = ⟨a_i, Y⟩` for every `i` is exactly `2 ^ (2n - r)`, so the
collision probability is `2 ^ (-r)`.  The graph-homomorphism encoding (§2),
the #P-hardness for `t ≥ 2` (§3), and the complexity discussion are not
formalized.

Here the rank `r` is the dimension of the range of the linear map
`x ↦ (⟨a_i, x⟩)_i`, i.e. the rank of the mask matrix over `𝔽₂`.
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open Module

namespace CollisionCounting

variable {m n : ℕ} (a : Fin m → Fin n → ZMod 2)

/-- The linear map sending `x` to the vector of mask inner products
`(⟨a_i, x⟩)_i` over `𝔽₂`. -/
def maskMap : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
  Matrix.mulVecLin (Matrix.of fun i j => a i j)

theorem maskMap_apply (x : Fin n → ZMod 2) (i : Fin m) :
    maskMap a x i = ∑ j, a i j * x j := by
  simp only [maskMap, Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.of_apply]
  rfl

/-- The rank of the mask family: dimension of the range of `maskMap`. -/
noncomputable def rank : ℕ := finrank (ZMod 2) (LinearMap.range (maskMap a))

theorem rank_le (a : Fin m → Fin n → ZMod 2) : rank a ≤ n := by
  have h := LinearMap.finrank_range_add_finrank_ker (maskMap a)
  simp [rank] at h ⊢
  omega

/-- The kernel of the mask map has `2 ^ (n - r)` elements, by rank-nullity. -/
theorem card_ker :
    Nat.card (LinearMap.ker (maskMap a)) = 2 ^ (n - rank a) := by
  have h := LinearMap.finrank_range_add_finrank_ker (maskMap a)
  rw [finrank_fintype_fun_eq_card] at h
  simp only [Fintype.card_fin] at h
  have hker : finrank (ZMod 2) (LinearMap.ker (maskMap a)) = n - rank a := by
    unfold rank; omega
  letI : Fintype (LinearMap.ker (maskMap a)) := Fintype.ofFinite _
  have hcard := Module.card_eq_pow_finrank (K := ZMod 2)
    (V := LinearMap.ker (maskMap a))
  rw [hker] at hcard
  simpa using hcard

/-- Pairs `(X, Y)` with equal mask inner products are in bijection with
`X` together with a kernel element `Y - X`. -/
def pairEquiv :
    {p : (Fin n → ZMod 2) × (Fin n → ZMod 2) // maskMap a p.1 = maskMap a p.2} ≃
      (Fin n → ZMod 2) × LinearMap.ker (maskMap a) where
  toFun p := (p.1.1, ⟨p.1.2 - p.1.1, by
    rw [LinearMap.mem_ker, map_sub, p.2, sub_self]⟩)
  invFun q := (⟨(q.1, q.1 + q.2.1), by
    simp [map_add, LinearMap.mem_ker.mp q.2.2]⟩)
  left_inv p := by
    ext <;> simp
  right_inv q := by
    ext <;> simp

/-- **Main theorem (§4, `t = 1`).**  The number of ordered pairs `(X, Y)`
with `⟨a_i, X⟩ = ⟨a_i, Y⟩` for all `i` is `2 ^ (2n - r)`, where `r` is the
rank of the masks. -/
theorem card_pairs :
    Nat.card {p : (Fin n → ZMod 2) × (Fin n → ZMod 2) //
        ∀ i, (∑ j, a i j * p.1 j) = ∑ j, a i j * p.2 j} = 2 ^ (2 * n - rank a) := by
  have hequiv : {p : (Fin n → ZMod 2) × (Fin n → ZMod 2) //
        ∀ i, (∑ j, a i j * p.1 j) = ∑ j, a i j * p.2 j} ≃
      {p : (Fin n → ZMod 2) × (Fin n → ZMod 2) // maskMap a p.1 = maskMap a p.2} :=
    Equiv.subtypeEquivRight fun p => by
      constructor
      · intro h; funext i; rw [maskMap_apply, maskMap_apply]; exact h i
      · intro h i
        have := congrFun h i
        rwa [maskMap_apply, maskMap_apply] at this
  rw [Nat.card_congr hequiv, Nat.card_congr (pairEquiv a), Nat.card_prod, card_ker]
  have hcard : Nat.card (Fin n → ZMod 2) = 2 ^ n := by simp
  rw [hcard, ← pow_add]
  congr 1
  have hr := rank_le a
  omega

/-- The collision probability at `t = 1` is `2 ^ (-r)`. -/
theorem probability :
    (Nat.card {p : (Fin n → ZMod 2) × (Fin n → ZMod 2) //
        ∀ i, (∑ j, a i j * p.1 j) = ∑ j, a i j * p.2 j} : ℚ) / 2 ^ (2 * n)
      = (1 / 2) ^ rank a := by
  rw [card_pairs]
  have hr := rank_le a
  have h1 : (2 : ℚ) ^ (2 * n) = 2 ^ (2 * n - rank a) * 2 ^ rank a := by
    rw [← pow_add]
    congr 1
    omega
  push_cast
  have hx : ((2 : ℚ) ^ (2 * n - rank a)) ≠ 0 :=
    pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)
  rw [h1, div_mul_eq_div_div, div_self hx, one_div, div_pow, one_pow, one_div]

end CollisionCounting
