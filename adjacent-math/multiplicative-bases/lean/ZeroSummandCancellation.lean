import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic

/-!
# Cancellation of arbitrary zero-algebra direct summands

Formalization of the binary-operation case of the theorem in
`adjacent-math/multiplicative-bases/paper/ZeroSummandCancellation.md`
in Infinilux/xiaoti-kuangzuo: the complete zero-summand case of
Kaygorodov–Khudoyberdiyev–Yusupov, *Algebras with a multiplicative
basis*, Question 8 / Proposition 48.  This is a specified subcase,
not an answer to the whole of Conjecture 8; the nonzero
idempotent-summand case and general direct summands remain open.

**Theorem** (binary case).  Let `A` be a finite-dimensional algebra
over a field `K` (a bilinear multiplication) and `D` a
finite-dimensional zero algebra (all products zero).  If the
componentwise algebra `A × D` has a multiplicative basis — a basis
such that the product of any two basis vectors is zero or a nonzero
scalar multiple of a basis vector — then so does `A`.

The paper's statement allows any fixed finite list of multilinear
operations, all zero on `D`; only the single binary operation is
formalized here.  The proof is the paper's: every product in
`A × D` lies in `A × {0}`, so every basis vector arising as a
nonzero target of a product lies in `A × {0}`; collect those
targets into a linearly independent set `T`, and extend `T` to a
basis of `A` inside the spanning family of projections of the
original basis (`Module.Basis.extendLe`).  Products of the new
basis vectors are projections of products of original basis
vectors, hence zero or nonzero scalar multiples of members of `T`,
which belong to the new basis.

Finite-dimensionality is included in the statement for fidelity
with the paper; the argument does not use it.

No `sorry`, no custom axioms.
-/

namespace MultiplicativeBases

universe u v

variable {K : Type v} [Field K]
variable {V : Type u} [AddCommGroup V] [Module K V]

/-- A multiplicative basis for a binary operation `mul` on `V`:
a basis such that the product of any two basis vectors is zero or
a nonzero scalar multiple of a basis vector. -/
def HasMultiplicativeBasis (mul : V → V → V) : Prop :=
  ∃ (ι : Type u) (b : Module.Basis ι K V), ∀ i j,
    mul (b i) (b j) = 0 ∨
      ∃ k, ∃ c : K, c ≠ 0 ∧ mul (b i) (b j) = c • b k

variable {A D : Type u} [AddCommGroup A] [Module K A]
  [AddCommGroup D] [Module K D]
  [FiniteDimensional K A] [FiniteDimensional K D]

-- Finite-dimensionality is kept in the statement for fidelity with
-- the paper, although the argument does not use it.
set_option linter.unusedSectionVars false in
/-- **Zero-summand cancellation, binary case.**  If `A × D`, with
componentwise multiplication, has a multiplicative basis and `D`
is a zero algebra, then `A` has a multiplicative basis. -/
theorem hasMultiplicativeBasis_of_prod
    (mulA : A →ₗ[K] A →ₗ[K] A) (mulD : D →ₗ[K] D →ₗ[K] D)
    (hD : ∀ x y, mulD x y = 0)
    (h : HasMultiplicativeBasis (K := K)
      (fun x y : A × D => (mulA x.1 y.1, mulD x.2 y.2))) :
    HasMultiplicativeBasis (K := K) (fun x y => mulA x y) := by
  obtain ⟨ι, u, hu⟩ := h
  -- The componentwise product on `A × D`.
  set mulProd : (A × D) → (A × D) → (A × D) :=
    fun x y => (mulA x.1 y.1, mulD x.2 y.2) with hmulProd
  -- `T`: basis indices arising as nonzero targets of products.
  set T : Set ι := {k | ∃ i j, ∃ c : K, c ≠ 0 ∧ mulProd (u i) (u j) = c • u k}
    with hT
  -- Every target lies in `A × {0}`, since products have zero
  -- `D`-component.
  have hT_snd : ∀ k ∈ T, (u k).2 = 0 := by
    rintro k ⟨i, j, c, hc, hprod⟩
    have h2 := congrArg Prod.snd hprod
    simp only [hmulProd, hD, Prod.smul_snd] at h2
    rcases smul_eq_zero.mp h2.symm with hc' | hsnd
    · exact absurd hc' hc
    · exact hsnd
  -- The projections of the targets form a linearly independent
  -- set `s` in `A`: projection is injective on the span of the
  -- targets, which lies in `A × {0}`.
  set s : Set A := (fun i => (u i).1) '' T with hs_def
  have hspan_le : Submodule.span K (u '' T) ≤
      LinearMap.ker (LinearMap.snd K A D) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    simp [LinearMap.mem_ker, hT_snd k hk]
  have hinj : Set.InjOn (LinearMap.fst K A D)
      (Submodule.span K (u '' T)) := by
    intro x hx y hy hxy
    have hx2 : x.2 = 0 := by
      have := hspan_le hx
      simpa [LinearMap.mem_ker] using this
    have hy2 : y.2 = 0 := by
      have := hspan_le hy
      simpa [LinearMap.mem_ker] using this
    exact Prod.ext hxy (by rw [hx2, hy2])
  have hs : LinearIndepOn K id s :=
    ((u.linearIndependent.linearIndepOn T).map_injOn
      (LinearMap.fst K A D) hinj).id_image
  -- The projections of all basis vectors span `A`.
  set t : Set A := Set.range (fun i => (u i).1) with ht_def
  have hst : s ⊆ t := Set.image_subset_range _ _
  have hspan : ⊤ ≤ Submodule.span K t := by
    have ht : t = LinearMap.fst K A D '' Set.range u := by
      ext a
      simp [ht_def]
    rw [ht, ← Submodule.map_span, u.span_eq, Submodule.map_top]
    simp
  -- Extend `s` to a basis `b` of `A` inside the projections `t`.
  set b := Module.Basis.extendLe hs hst hspan with hb_def
  have hs_range : s ⊆ Set.range b :=
    Module.Basis.subset_extendLe hs hst hspan
  have hrange_t : Set.range b ⊆ t :=
    Module.Basis.extendLe_subset hs hst hspan
  -- Each new basis vector is the projection of an original one.
  have hrep : ∀ x, ∃ i, (u i).1 = b x :=
    fun x => hrange_t (Set.mem_range_self x)
  choose r hr using hrep
  refine ⟨_, b, fun x y => ?_⟩
  -- The product of new basis vectors is the projection of the
  -- product of the corresponding original basis vectors.
  have hprod_fst : mulA (b x) (b y) =
      (mulProd (u (r x)) (u (r y))).1 := by
    simp [hmulProd, ← hr x, ← hr y]
  rcases hu (r x) (r y) with hzero | ⟨k, c, hc, hprod⟩
  · left
    show mulA (b x) (b y) = 0
    rw [hprod_fst, hzero]
    rfl
  · right
    -- The target `u k` lies in `T`, so its projection is a member
    -- of `s`, hence one of the new basis vectors.
    have hkT : k ∈ T := ⟨r x, r y, c, hc, hprod⟩
    have hmem : (u k).1 ∈ s := ⟨k, hkT, rfl⟩
    obtain ⟨z, hz⟩ := hs_range hmem
    refine ⟨z, c, hc, ?_⟩
    show mulA (b x) (b y) = c • b z
    rw [hprod_fst, hprod]
    simp [← hz]

end MultiplicativeBases
