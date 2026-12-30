import Mathlib.Tactic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# Canonical well-ordered bases of subspaces (Lemma 1)

Formalization of Lemma 1 in
`problems/vector-space-mad-choice/paper/WellOrderedBasisNoCountableMAD.md`
in Infinilux/xiaoti-kuangzuo: if `V` has a basis indexed by an
ordinal `κ`, then every subspace `W ≤ V` has a basis defined
uniformly from `W` and the ambient basis, indexed by a subset of
`κ` (hence well-ordered), with no well-orderability assumption on
the field `F`.

Following the paper, `V` is identified with `F^(κ)` (finite-support
functions), `J(W)` is the set of leading (greatest support) indices
of nonzero vectors of `W`, and `P_W : W → F^(J(W))` is restriction
of coordinates.  `P_W` is injective (a kernel vector's leading
index lies in `J(W)` with nonzero coefficient) and surjective
(transfinite induction on `α ∈ J(W)`: normalize a vector with
leading index `α`, subtract the already-obtained smaller coordinate
vectors).  The basis vector at `α ∈ J(W)` is the unique preimage of
the coordinate unit vector.

Scope and encoding choices:
* The ordinal `κ` is encoded as an arbitrary linearly ordered type
  with well-founded `<` (`LinearOrder κ`, `WellFoundedLT κ`); the
  index type of the resulting basis is the subtype `J(W)`, which
  inherits the well-order.
* "Canonical / no choice": `canonicalBasis` below is a single
  definition taking only `W` (resp. `W` and the ambient basis `B`)
  as input; each basis vector is characterized as the *unique*
  preimage of a coordinate vector (`canonicalBasis_unique`), so no
  simultaneous choice of witnesses is involved.  (Lean's ambient
  logic is classical, so this formalizes the mathematical content
  of Lemma 1, not its ZF provability.)
* Only Lemma 1 is formalized.  The MAD1/MAD2 theorems of the paper
  are not.

No `sorry`, no custom axioms.
-/

namespace WellOrderedBasis

variable {F κ : Type*} [Field F] [LinearOrder κ] [WellFoundedLT κ]

/-- `J(W)`: the set of leading indices of `W`, i.e. indices `α`
that occur as the greatest support index of some vector of `W`.
Encoded directly: some `w ∈ W` has `w α ≠ 0` and vanishes above
`α`. -/
def J (W : Submodule F (κ →₀ F)) : Set κ :=
  {α | ∃ w ∈ W, w α ≠ 0 ∧ ∀ β, α < β → w β = 0}

/-- The restriction map `P_W : W → F^(J(W))`. -/
noncomputable def restrict (W : Submodule F (κ →₀ F)) :
    W →ₗ[F] (J W →₀ F) where
  toFun w := Finsupp.subtypeDomain (· ∈ J W) w.1
  map_add' x y := by
    ext i
    simp [Finsupp.subtypeDomain_apply]
  map_smul' c x := by
    ext i
    simp [Finsupp.subtypeDomain_apply]

@[simp]
theorem restrict_apply (W : Submodule F (κ →₀ F)) (w : W) (i : J W) :
    restrict W w i = w.1 i.1 :=
  Finsupp.subtypeDomain_apply

/-- `P_W` is injective: a nonzero `w ∈ W` has its leading index in
`J(W)`, where its coefficient is nonzero. -/
theorem restrict_eq_zero {W : Submodule F (κ →₀ F)} {w : W}
    (hw : restrict W w = 0) : w = 0 := by
  by_contra hw0
  -- The leading index of `w`.
  have hsupp : w.1.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    exact fun h => hw0 (Subtype.ext (by simpa using h))
  set α := w.1.support.max' hsupp with hα
  have hαmem : α ∈ w.1.support := Finset.max'_mem _ _
  have hwα : w.1 α ≠ 0 := Finsupp.mem_support_iff.mp hαmem
  have hαJ : α ∈ J W := by
    refine ⟨w.1, w.2, hwα, fun β hβ => ?_⟩
    by_contra hβ0
    have : β ∈ w.1.support := Finsupp.mem_support_iff.mpr hβ0
    exact absurd (Finset.le_max' _ _ this) (not_le.mpr hβ)
  have := congrFun (congrArg DFunLike.coe hw) ⟨α, hαJ⟩
  exact hwα this

/-- `P_W` is injective. -/
theorem restrict_injective (W : Submodule F (κ →₀ F)) :
    Function.Injective (restrict W) := by
  intro a b hab
  have h : restrict W (a - b) = 0 := by
    have hsub := (restrict W).map_sub a b
    rw [hab, sub_self] at hsub
    exact hsub
  have := restrict_eq_zero h
  exact sub_eq_zero.mp this

/-- Every coordinate unit vector at `α ∈ J(W)` lies in the range
of `P_W`, by well-founded induction on `α`: normalize a vector
with leading index `α` to have `α`-coefficient `1`, then subtract
the finitely many smaller coordinate vectors occurring in its
restriction, which are in the range by induction. -/
theorem single_mem_range_restrict (W : Submodule F (κ →₀ F)) :
    ∀ α : κ, ∀ hα : α ∈ J W,
      Finsupp.single ⟨α, hα⟩ (1 : F) ∈ LinearMap.range (restrict W) := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    have hα' := hα
    obtain ⟨w, hwW, hwα, hwabove⟩ := hα'
    -- Normalize the `α`-coefficient to `1`.
    set u : κ →₀ F := (w α)⁻¹ • w with hu
    have huW : u ∈ W := W.smul_mem _ hwW
    have huα : u α = 1 := by
      simp [hu, Finsupp.smul_apply, inv_mul_cancel₀ hwα]
    have huabove : ∀ β, α < β → u β = 0 := by
      intro β hβ
      simp [hu, Finsupp.smul_apply, hwabove β hβ]
    -- The remainder `P_W(u) - e_α` is supported on indices `< α`.
    set y : J W →₀ F :=
      restrict W ⟨u, huW⟩ - Finsupp.single ⟨α, hα⟩ (1 : F) with hy
    have hy_mem : y ∈ LinearMap.range (restrict W) := by
      nth_rewrite 1 [← Finsupp.sum_single y]
      apply Submodule.sum_mem
      intro β hβsupp
      have hyβ : y β ≠ 0 := Finsupp.mem_support_iff.mp hβsupp
      have hβne : β ≠ ⟨α, hα⟩ := by
        rintro rfl
        apply hyβ
        simp [hy, restrict_apply, huα]
      have hβlt : β.1 < α := by
        rcases lt_trichotomy β.1 α with h | h | h
        · exact h
        · exact absurd (Subtype.ext h) hβne
        · exfalso
          apply hyβ
          have hsingle : Finsupp.single ⟨α, hα⟩ (1 : F) β = 0 :=
            Finsupp.single_eq_of_ne hβne
          simp [hy, restrict_apply, huabove β.1 h, hsingle]
      have hsingle : Finsupp.single β (y β)
          = y β • Finsupp.single ⟨β.1, β.2⟩ (1 : F) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsingle]
      exact Submodule.smul_mem _ _ (ih β.1 hβlt β.2)
    have heq : Finsupp.single ⟨α, hα⟩ (1 : F)
        = restrict W ⟨u, huW⟩ - y := by
      simp [hy]
    rw [heq]
    exact Submodule.sub_mem _ ⟨⟨u, huW⟩, rfl⟩ hy_mem

/-- `P_W` is surjective: every finitely supported function on
`J(W)` is a finite sum of coordinate unit vectors. -/
theorem restrict_surjective (W : Submodule F (κ →₀ F)) :
    Function.Surjective (restrict W) := by
  intro x
  have hx : x ∈ LinearMap.range (restrict W) := by
    nth_rewrite 1 [← Finsupp.sum_single x]
    apply Submodule.sum_mem
    intro β _
    have hsingle : Finsupp.single β (x β)
        = x β • Finsupp.single ⟨β.1, β.2⟩ (1 : F) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsingle]
    exact Submodule.smul_mem _ _ (single_mem_range_restrict W β.1 β.2)
  exact hx

/-- `P_W` as a linear isomorphism `W ≃ F^(J(W))`. -/
noncomputable def restrictEquiv (W : Submodule F (κ →₀ F)) :
    W ≃ₗ[F] (J W →₀ F) :=
  LinearEquiv.ofBijective (restrict W)
    ⟨restrict_injective W, restrict_surjective W⟩

/-- **Lemma 1, coordinate form.**  The canonical basis of `W`,
indexed by the well-ordered subtype `J(W)`: the basis vector at
`α ∈ J(W)` is the unique preimage under `P_W` of the coordinate
unit vector at `α`.  Defined uniformly from `W` alone. -/
noncomputable def canonicalBasis (W : Submodule F (κ →₀ F)) :
    Module.Basis (J W) F W :=
  Finsupp.basisSingleOne.map (restrictEquiv W).symm

/-- The defining property of the canonical basis vectors:
`P_W` sends the `α`-th basis vector to the `α`-th coordinate
unit vector. -/
theorem restrict_canonicalBasis (W : Submodule F (κ →₀ F)) (α : J W) :
    restrict W (canonicalBasis W α) = Finsupp.single α (1 : F) := by
  simp only [canonicalBasis, Module.Basis.map_apply,
    Finsupp.basisSingleOne]
  exact LinearEquiv.apply_symm_apply (restrictEquiv W) _

/-- Uniqueness of the basis vectors: the `α`-th canonical basis
vector is the *only* vector of `W` restricting to the `α`-th
coordinate unit vector.  This is the sense in which the basis is
defined without choices. -/
theorem canonicalBasis_unique (W : Submodule F (κ →₀ F)) (α : J W)
    {w : W} (hw : restrict W w = Finsupp.single α (1 : F)) :
    w = canonicalBasis W α :=
  restrict_injective W (by rw [hw, restrict_canonicalBasis])

/-- **Lemma 1.**  Let `V` have a basis `B` indexed by a well-ordered
type `κ` (the paper's ordinal), over an arbitrary field `F`.  Then
every subspace `W ≤ V` has a basis indexed by a subset of `κ`
(hence well-ordered), defined uniformly from `W` and `B`: transport
`W` to `F^(κ)` along `B` and take the canonical basis there. -/
noncomputable def canonicalBasisOfBasis {V : Type*} [AddCommGroup V]
    [Module F V] (B : Module.Basis κ F V) (W : Submodule F V) :
    Module.Basis (J (W.map B.repr.toLinearMap)) F W :=
  (canonicalBasis (W.map B.repr.toLinearMap)).map
    (Submodule.equivMapOfInjective B.repr.toLinearMap
      B.repr.injective W).symm

end WellOrderedBasis
