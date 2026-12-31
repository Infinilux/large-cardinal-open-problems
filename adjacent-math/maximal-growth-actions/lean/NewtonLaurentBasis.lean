/-
Formalization of one elementary sub-result from
`adjacent-math/maximal-growth-actions/paper/TriangularFreeGroupModules.md`, §2
("Invertible triangular actions"), in the repository Infinilux/xiaoti-kuangzuo.

What is formalized here
-----------------------
The linear-algebra step on one generator line.  The paper works in
`A_line = k[z, z⁻¹] / ∏_{h=0}^{2L} (z - α_{i,j_h})` with distinct nonzero roots
`α_0, …, α_{2L}` and Newton–Laurent vectors
`u_q = z^{-⌊q/2⌋} ∏_{h<q} (z - α_h)`, and observes via the evaluation
isomorphism at the roots that:

* the `u_q` form a basis;
* `span{u_q, …, u_{2L}}` is exactly the space vanishing at the first `q` roots;
* this tail span is invariant under multiplication by both `z` and `z⁻¹`;
* on the successive quotient, `z` and `z⁻¹` act by `α_q` and `α_q⁻¹`.

We formalize exactly this, in the evaluation model: the algebra is
`Fin (n+1) → k` (functions on the roots, pointwise operations; we allow any
number `n+1` of roots instead of `2L+1`), multiplication by `z` is pointwise
multiplication by `α`, multiplication by `z⁻¹` is pointwise multiplication by
`α⁻¹`, and `newtonVec α q` is the vector of values of the paper's `u_q` at the
roots, i.e. `(α h)^{-⌊q/2⌋} ∏_{j<q} (α h - α j)` at the root `α h`.
The successive-quotient statement is expressed without quotient modules:
for `v` in the `q`-tail, `z·v - α_q • v` and `z⁻¹·v - α_q⁻¹ • v` lie in the
`(q+1)`-tail, and every `v` in the `q`-tail differs from a scalar multiple of
`u_q` by an element of the `(q+1)`-tail (so the successive quotient is
one-dimensional, spanned by the class of `u_q`, which is not in the
`(q+1)`-tail).

What is NOT formalized
----------------------
* The Laurent quotient ring `k[z, z⁻¹] / ∏ (z - α_h)` itself and the
  evaluation isomorphism identifying it with `Fin (n+1) → k`; we work directly
  in the evaluation model, as the paper's argument does after invoking that
  isomorphism.
* §1 (prefix tree of positive density, partition into finite generator lines).
* The assembly of the line actions into a right `kF_r`-module and triangularity
  of the basis-tail spans `E_j` in the global basis order (§2, second half).
* §3 (cyclic generation and maximal growth), §4 (residual intersection and
  residual finite dimensionality of every quotient), §5 (one-dimensional
  simple sections), and the companion note
  `SkinnySubalgebrasAndFixedRankGrowth.md` entirely.
-/

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

namespace MaximalGrowthActions

variable {k : Type*} [Field k] {n : ℕ} {α : Fin (n + 1) → k}

/-- The values at the roots `α h` of the paper's Newton–Laurent vector
`u_q = z^{-⌊q/2⌋} ∏_{j<q} (z - α_j)`. -/
def newtonVec (α : Fin (n + 1) → k) (q : Fin (n + 1)) : Fin (n + 1) → k :=
  fun h =>
    (α h ^ (q.val / 2))⁻¹ *
      ∏ j ∈ Finset.univ.filter (fun j => j.val < q.val), (α h - α j)

/-- `u_q` vanishes at the root `α h` exactly for `h < q`: it vanishes at the
first `q` roots and at no later root. -/
theorem newtonVec_apply_eq_zero_iff (hαinj : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) {q h : Fin (n + 1)} :
    newtonVec α q h = 0 ↔ h.val < q.val := by
  unfold newtonVec
  rw [mul_eq_zero, Finset.prod_eq_zero_iff]
  constructor
  · rintro (hinv | ⟨j, hj, hj0⟩)
    · exact absurd hinv (inv_ne_zero (pow_ne_zero _ (hα0 h)))
    · have : h = j := hαinj (sub_eq_zero.mp hj0)
      rw [Finset.mem_filter] at hj
      omega
  · intro hh
    refine Or.inr ⟨h, ?_, sub_self _⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ h, hh⟩

theorem newtonVec_apply_ne_zero_of_le (hαinj : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) {q h : Fin (n + 1)} (hle : q.val ≤ h.val) :
    newtonVec α q h ≠ 0 := by
  rw [ne_eq, newtonVec_apply_eq_zero_iff hαinj hα0]
  omega

/-- Key coefficient-vanishing step: if `v = ∑ c_j u_j` vanishes at the first
`m` roots, then `c_j = 0` for all `j < m` (evaluate successively at
`α_0, α_1, …`; later vectors vanish there and earlier coefficients are
already known to be zero). -/
theorem coeff_eq_zero_of_vanishing (hαinj : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) {m : ℕ} {c : Fin (n + 1) → k} {v : Fin (n + 1) → k}
    (hv : v = ∑ j, c j • newtonVec α j)
    (hvan : ∀ h, h.val < m → v h = 0) {j : Fin (n + 1)} (hj : j.val < m) :
    c j = 0 := by
  suffices key : ∀ t : ℕ, ∀ j : Fin (n + 1), j.val = t → j.val < m → c j = 0 from
    key j.val j rfl hj
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro j hjt hjm
    have hsum : v j = ∑ i, c i * newtonVec α i j := by
      rw [hv]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsingle : ∑ i, c i * newtonVec α i j = c j * newtonVec α j j := by
      apply Finset.sum_eq_single j
      · intro i _ hij
        rcases lt_trichotomy i.val j.val with hlt | heq | hgt
        · rw [ih i.val (by omega) i rfl (lt_trans hlt hjm), zero_mul]
        · exact absurd (Fin.ext heq) hij
        · rw [(newtonVec_apply_eq_zero_iff hαinj hα0).mpr hgt, mul_zero]
      · intro hjnot
        exact absurd (Finset.mem_univ j) hjnot
    have h0 : c j * newtonVec α j j = 0 := by
      rw [← hsingle, ← hsum]
      exact hvan j hjm
    rcases mul_eq_zero.mp h0 with hc | hu
    · exact hc
    · exact absurd hu (newtonVec_apply_ne_zero_of_le hαinj hα0 le_rfl)

/-- The Newton–Laurent vectors are linearly independent. -/
theorem linearIndependent_newtonVec (hαinj : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) :
    LinearIndependent k (newtonVec α) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  exact coeff_eq_zero_of_vanishing hαinj hα0 (v := 0) hc.symm
    (fun h _ => rfl) j.isLt

/-- The Newton–Laurent vectors form a basis (the paper's "these vectors form
a basis", via the evaluation isomorphism). -/
noncomputable def newtonBasis (hαinj : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) : Module.Basis (Fin (n + 1)) k (Fin (n + 1) → k) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_newtonVec hαinj hα0)
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])

/-- The tail span `span{u_q : q ≥ m}`. -/
def tail (α : Fin (n + 1) → k) (m : ℕ) : Submodule k (Fin (n + 1) → k) :=
  Submodule.span k {v | ∃ q, m ≤ q.val ∧ v = newtonVec α q}

/-- The tail span is exactly the space vanishing at the first `m` roots. -/
theorem mem_tail_iff (hαinj : Function.Injective α) (hα0 : ∀ i, α i ≠ 0)
    {m : ℕ} {v : Fin (n + 1) → k} :
    v ∈ tail α m ↔ ∀ h, h.val < m → v h = 0 := by
  constructor
  · intro hv h hh
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      exact (newtonVec_apply_eq_zero_iff hαinj hα0).mpr (lt_of_lt_of_le hh hq)
    | zero => rfl
    | add x y _ _ ihx ihy => simp [Pi.add_apply, ihx, ihy]
    | smul a x _ ih => simp [Pi.smul_apply, ih]
  · intro hvan
    have hv : v = ∑ j, (newtonBasis hαinj hα0).repr v j • newtonVec α j := by
      conv_lhs => rw [← (newtonBasis hαinj hα0).sum_repr v]
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      simp [newtonBasis]
    rw [hv]
    apply Submodule.sum_mem
    intro j _
    by_cases hjm : m ≤ j.val
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨j, hjm, rfl⟩
    · have hc : (newtonBasis hαinj hα0).repr v j = 0 :=
        coeff_eq_zero_of_vanishing hαinj hα0 hv hvan (Nat.lt_of_not_le hjm)
      rw [hc, zero_smul]
      exact Submodule.zero_mem _

theorem newtonVec_mem_tail (q : Fin (n + 1)) : newtonVec α q ∈ tail α q.val :=
  Submodule.subset_span ⟨q, le_rfl, rfl⟩

/-- `u_q` is not in the next tail, so the successive quotient is nonzero. -/
theorem newtonVec_notMem_tail_succ (hαinj : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) (q : Fin (n + 1)) :
    newtonVec α q ∉ tail α (q.val + 1) := by
  rw [mem_tail_iff hαinj hα0]
  push Not
  exact ⟨q, Nat.lt_succ_self q.val,
    newtonVec_apply_ne_zero_of_le hαinj hα0 le_rfl⟩

/-- Every element of the `q`-tail differs from a scalar multiple of `u_q` by
an element of the `(q+1)`-tail: the successive quotient is spanned by the
class of `u_q`. -/
theorem exists_sub_smul_mem_tail_succ (hαinj : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) {q : Fin (n + 1)} {v : Fin (n + 1) → k}
    (hv : v ∈ tail α q.val) :
    ∃ c : k, v - c • newtonVec α q ∈ tail α (q.val + 1) := by
  refine ⟨v q / newtonVec α q q, ?_⟩
  rw [mem_tail_iff hαinj hα0] at hv ⊢
  intro h hh
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | heq
  · rw [hv h hlt, (newtonVec_apply_eq_zero_iff hαinj hα0).mpr hlt]
    simp
  · have hhq : h = q := Fin.ext heq
    subst hhq
    rw [div_mul_cancel₀ _ (newtonVec_apply_ne_zero_of_le hαinj hα0 le_rfl),
      sub_self]

/-- The tail span is invariant under multiplication by `z`
(pointwise multiplication by `α`). -/
theorem mulZ_mem_tail (hαinj : Function.Injective α) (hα0 : ∀ i, α i ≠ 0)
    {m : ℕ} {v : Fin (n + 1) → k} (hv : v ∈ tail α m) :
    (fun h => α h * v h) ∈ tail α m := by
  rw [mem_tail_iff hαinj hα0] at hv ⊢
  intro h hh
  rw [hv h hh, mul_zero]

/-- The tail span is invariant under multiplication by `z⁻¹`
(pointwise multiplication by `α⁻¹`). -/
theorem mulZInv_mem_tail (hαinj : Function.Injective α) (hα0 : ∀ i, α i ≠ 0)
    {m : ℕ} {v : Fin (n + 1) → k} (hv : v ∈ tail α m) :
    (fun h => (α h)⁻¹ * v h) ∈ tail α m := by
  rw [mem_tail_iff hαinj hα0] at hv ⊢
  intro h hh
  rw [hv h hh, mul_zero]

/-- On the successive quotient `tail q / tail (q+1)`, multiplication by `z`
acts as the scalar `α_q`. -/
theorem mulZ_sub_smul_mem_tail_succ (hαinj : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) {q : Fin (n + 1)} {v : Fin (n + 1) → k}
    (hv : v ∈ tail α q.val) :
    (fun h => α h * v h) - α q • v ∈ tail α (q.val + 1) := by
  rw [mem_tail_iff hαinj hα0] at hv ⊢
  intro h hh
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | heq
  · rw [hv h hlt]
    simp
  · have hhq : h = q := Fin.ext heq
    subst hhq
    exact sub_self _

/-- On the successive quotient `tail q / tail (q+1)`, multiplication by `z⁻¹`
acts as the scalar `α_q⁻¹`. -/
theorem mulZInv_sub_smul_mem_tail_succ (hαinj : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) {q : Fin (n + 1)} {v : Fin (n + 1) → k}
    (hv : v ∈ tail α q.val) :
    (fun h => (α h)⁻¹ * v h) - (α q)⁻¹ • v ∈ tail α (q.val + 1) := by
  rw [mem_tail_iff hαinj hα0] at hv ⊢
  intro h hh
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | heq
  · rw [hv h hlt]
    simp
  · have hhq : h = q := Fin.ext heq
    subst hhq
    exact sub_self _

end MaximalGrowthActions
