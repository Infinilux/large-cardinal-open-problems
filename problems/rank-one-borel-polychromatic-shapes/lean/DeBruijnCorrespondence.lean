/-
Formalization of §1 (the combinatorial layer) of
`problems/rank-one-borel-polychromatic-shapes/PaperProof.md`
("Rank-one shapes: exact Borel polychromatic criterion and a non-tile example")
from the xiaoti-kuangzuo repository.

Scope: only the finite de Bruijn digraph construction and the two-way
correspondence, stated here for colorings of `ℤ` itself (the orbit of one
point under a free `ℤ`-action).  For a finite shape `T ⊆ ℤ` with `min T = 0`
and `L = max T ≥ 1`, the digraph `D_{T,k}` has vertices the words of length
`L` over a `k`-letter alphabet, and an edge
`(a₀,…,a_{L-1}) → (a₁,…,a_{L-1},b)` exactly when the extended word
`(a₀,…,a_{L-1},b)` uses all `k` letters at the positions indexed by `T`.
We prove that polychromatic `k`-colorings of `ℤ` for `T` are in bijection
with bi-infinite directed paths in `D_{T,k}`: forward by taking length-`L`
windows, backward by taking first letters (the overlap rule).

Not formalized: everything Borel/descriptive-set-theoretic (§2 exact
criterion for a fixed action, §3 universal threshold), strongly connected
components and periods, the SFT decidability discussion, and the §4 example
`T = {0,1,2,4}` with its finite SCC computation.
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Common

namespace RankOnePolychromatic

variable {T : Finset ℤ} {L k : ℕ}

/-- The shape hypotheses of §1: `min T = 0` and `L = max T`, with `L ≥ 1`. -/
structure ShapeHyp (T : Finset ℤ) (L : ℕ) : Prop where
  zero_mem : (0 : ℤ) ∈ T
  nonneg : ∀ t ∈ T, 0 ≤ t
  max_mem : (L : ℤ) ∈ T
  le_max : ∀ t ∈ T, t ≤ L
  one_le : 1 ≤ L

/-- A polychromatic `k`-coloring of `ℤ` for the shape `T`: every translate
`n + T` sees all `k` colors. -/
def IsPolychromatic (T : Finset ℤ) (k : ℕ) (c : ℤ → Fin k) : Prop :=
  ∀ n : ℤ, ∀ col : Fin k, ∃ t ∈ T, c (n + t) = col

/-- Vertices of the de Bruijn digraph `D_{T,k}`: words of length `L`. -/
abbrev Word (L k : ℕ) := Fin L → Fin k

/-- Edges of `D_{T,k}`: `a → b` when some extended word `w` of length
`L + 1` has `a` as its first `L` letters, `b` as its last `L` letters
(the overlap rule), and `w` uses all `k` letters at the positions in `T`. -/
def Edge (T : Finset ℤ) (L k : ℕ) (a b : Word L k) : Prop :=
  ∃ w : Fin (L + 1) → Fin k,
    (∀ i : Fin L, w i.castSucc = a i) ∧
    (∀ i : Fin L, w i.succ = b i) ∧
    ∀ col : Fin k, ∃ t ∈ T, ∃ ht : t.toNat < L + 1, w ⟨t.toNat, ht⟩ = col

/-- A bi-infinite directed path in `D_{T,k}`. -/
def IsPath (T : Finset ℤ) (L k : ℕ) (v : ℤ → Word L k) : Prop :=
  ∀ n : ℤ, Edge T L k (v n) (v (n + 1))

/-- Forward construction: the length-`L` windows of a coloring form a
bi-infinite directed path. -/
theorem isPath_windows (hT : ShapeHyp T L) {c : ℤ → Fin k} (hc : IsPolychromatic T k c) :
    IsPath T L k (fun n i => c (n + i.val)) := by
  intro n
  refine ⟨fun j => c (n + j.val), ?_, ?_, ?_⟩
  · intro i; rfl
  · intro i
    show c (n + (i.val + 1)) = c (n + 1 + i.val)
    congr 1; omega
  · intro col
    obtain ⟨t, htT, ht⟩ := hc n col
    refine ⟨t, htT, ?_, ?_⟩
    · have h1 := hT.nonneg t htT
      have h2 := hT.le_max t htT
      omega
    · show c (n + t.toNat) = col
      have hcast : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (hT.nonneg t htT)
      rw [hcast]
      exact ht

/-- Overlap propagation along a path: the `j`-th letter of the vertex at
time `n + m` equals the `(j + m)`-th letter of the vertex at time `n`,
as long as `j + m < L`. -/
theorem path_letter_add {v : ℤ → Word L k} (hv : IsPath T L k v)
    (n : ℤ) : ∀ m j : ℕ, ∀ hj : j + m < L,
      v (n + m) ⟨j, by omega⟩ = v n ⟨j + m, hj⟩ := by
  intro m
  induction m with
  | zero => intro j hj; simp
  | succ m ih =>
    intro j hj
    obtain ⟨w, hwa, hwb, -⟩ := hv (n + m)
    have step : v (n + m + 1) ⟨j, by omega⟩ = v (n + m) ⟨j + 1, by omega⟩ := by
      rw [← hwb ⟨j, by omega⟩, ← hwa ⟨j + 1, by omega⟩]
      congr 1
    have hcast : n + ((m + 1 : ℕ) : ℤ) = n + m + 1 := by omega
    rw [hcast, step, ih (j + 1) (by omega)]
    congr 1
    apply Fin.ext
    show j + 1 + m = j + (m + 1)
    omega

/-- Backward construction: the first letters of a bi-infinite directed path
form a polychromatic coloring. -/
theorem isPolychromatic_firstLetter (hT : ShapeHyp T L) {v : ℤ → Word L k} (hv : IsPath T L k v) :
    IsPolychromatic T k (fun n => v n ⟨0, hT.one_le⟩) := by
  intro n col
  have hL := hT.one_le
  obtain ⟨w, hwa, hwb, hwcol⟩ := hv n
  obtain ⟨t, htT, htlt, ht⟩ := hwcol col
  refine ⟨t, htT, ?_⟩
  have ht0 := hT.nonneg t htT
  have htL := hT.le_max t htT
  -- The first letter at time `n + t` equals the `t`-th letter of `w`.
  have key : v (n + t) ⟨0, hT.one_le⟩ = w ⟨t.toNat, htlt⟩ := by
    by_cases h : t.toNat < L
    · have e1 : v (n + t.toNat) ⟨0, hT.one_le⟩ = v n ⟨0 + t.toNat, by omega⟩ :=
        path_letter_add hv n t.toNat 0 (by omega)
      have e2 : n + t = n + (t.toNat : ℤ) := by
        rw [Int.toNat_of_nonneg ht0]
      rw [e2, e1, ← hwa ⟨0 + t.toNat, by omega⟩]
      congr 1
      apply Fin.ext
      simp
    · -- Here `t = L`: use the last letter of the overlap.
      have htL' : t.toNat = L := by omega
      have e1 : v (n + 1 + (L - 1 : ℕ)) ⟨0, hT.one_le⟩
          = v (n + 1) ⟨0 + (L - 1), by omega⟩ :=
        path_letter_add hv (n + 1) (L - 1) 0 (by omega)
      have e2 : n + t = n + 1 + ((L - 1 : ℕ) : ℤ) := by
        have : t = L := by omega
        rw [this]
        omega
      rw [e2, e1, ← hwb ⟨0 + (L - 1), by omega⟩]
      congr 1
      apply Fin.ext
      simp [htL']
      omega
  show v (n + t) ⟨0, hT.one_le⟩ = col
  rw [key, ht]

/-- The §1 correspondence: polychromatic `k`-colorings of `ℤ` for `T` are
in bijection with bi-infinite directed paths in the de Bruijn digraph
`D_{T,k}`, via length-`L` windows in one direction and first letters in
the other. -/
def coloringEquivPath (hT : ShapeHyp T L) :
    {c : ℤ → Fin k // IsPolychromatic T k c} ≃
      {v : ℤ → Word L k // IsPath T L k v} where
  toFun c := ⟨fun n i => c.1 (n + i.val), isPath_windows hT c.2⟩
  invFun v := ⟨fun n => v.1 n ⟨0, hT.one_le⟩, isPolychromatic_firstLetter hT v.2⟩
  left_inv c := by
    apply Subtype.ext
    funext n
    simp
  right_inv v := by
    apply Subtype.ext
    funext n i
    show v.1 (n + i.val) ⟨0, hT.one_le⟩ = v.1 n i
    have e := path_letter_add v.2 n i.val 0 (by simp [i.isLt])
    rw [show n + (i.val : ℤ) = n + i.val from rfl] at e
    rw [e]
    apply Fin.ext
    simp

/-- In particular, a polychromatic coloring exists iff a bi-infinite
directed path exists. -/
theorem exists_coloring_iff_exists_path (hT : ShapeHyp T L) :
    (∃ c : ℤ → Fin k, IsPolychromatic T k c) ↔
      ∃ v : ℤ → Word L k, IsPath T L k v :=
  ⟨fun ⟨c, hc⟩ => ⟨fun n i => c (n + i.val), isPath_windows hT hc⟩,
   fun ⟨v, hv⟩ => ⟨fun n => v n ⟨0, hT.one_le⟩,
     isPolychromatic_firstLetter hT hv⟩⟩

end RankOnePolychromatic
