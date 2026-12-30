/-
Formalization of §1 (definitions and elementary facts) of
"A choice-free topological Banach fixed-point theorem"
(problems/choice-free-j-contraction/PaperProof.md in Infinilux/xiaoti-kuangzuo).

Scope: the definition of a J-contraction (Steprāns–Watson–Just sense) on a
compact Hausdorff space, and the two elementary facts stated in §1:
  * every positive finite iterate of a J-contraction is a J-contraction;
  * the restriction of a J-contraction to a closed forward-invariant subset
    is a J-contraction.
The backward-limit lemma (§2), the connectedness argument (§3), the
fixed-point theorem (§4) and the characterization of onto J-contractions
(§5) are NOT formalized here.

Note on foundations: the paper works in ZF and audits choice usage. Lean's
logic includes choice, so this file verifies the mathematical content of §1,
not its choice-freeness.
-/
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Constructions

open Set

namespace JContraction

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- A continuous self-map `f` of a compact Hausdorff space is a
**J-contraction** if every open cover has a finite open refinement `𝒱`
covering `X` such that each `V ∈ 𝒱` satisfies `f '' closure V ⊆ W` for
some `W ∈ 𝒱`. (Paper, §1.) -/
def IsJContraction (f : X → X) : Prop :=
  Continuous f ∧
    ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
      ∃ 𝒱 : Set (Set X), 𝒱.Finite ∧ (∀ V ∈ 𝒱, IsOpen V) ∧ ⋃₀ 𝒱 = univ ∧
        (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) ∧
        ∀ V ∈ 𝒱, ∃ W ∈ 𝒱, f '' closure V ⊆ W

/-- Every positive finite iterate of a J-contraction is again a
J-contraction: a finite contractive cover for `f` is contractive for every
iterate, by iterating the successor operation. (Paper, §1.) -/
theorem isJContraction_iterate {f : X → X} (hf : IsJContraction f)
    {n : ℕ} (hn : 0 < n) : IsJContraction f^[n] := by
  refine ⟨hf.1.iterate n, fun 𝒰 h𝒰open h𝒰cover => ?_⟩
  obtain ⟨𝒱, h𝒱fin, h𝒱open, h𝒱cover, h𝒱ref, h𝒱contr⟩ := hf.2 𝒰 h𝒰open h𝒰cover
  refine ⟨𝒱, h𝒱fin, h𝒱open, h𝒱cover, h𝒱ref, fun V hV => ?_⟩
  -- Key step: for every `k ≥ 1` and `V ∈ 𝒱` there is `W ∈ 𝒱` with
  -- `f^[k] '' closure V ⊆ W`, by induction on `k`.
  have key : ∀ k : ℕ, 0 < k → ∀ V ∈ 𝒱, ∃ W ∈ 𝒱, f^[k] '' closure V ⊆ W := by
    intro k
    induction k with
    | zero => exact fun h => absurd h (lt_irrefl 0)
    | succ k ih =>
      intro _ V hV
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using h𝒱contr V hV
      · obtain ⟨W, hW, hVW⟩ := ih hk V hV
        obtain ⟨W', hW', hWW'⟩ := h𝒱contr W hW
        refine ⟨W', hW', ?_⟩
        -- `f^[k+1] '' closure V = f '' (f^[k] '' closure V)
        --   ⊆ f '' closure W ⊆ W'`.
        have himg : f^[k + 1] '' closure V = f '' (f^[k] '' closure V) := by
          have hcomp : f^[k + 1] = f ∘ f^[k] :=
            funext fun x => Function.iterate_succ_apply' f k x
          rw [hcomp]
          exact (image_image f f^[k] (closure V)).symm
        rw [himg]
        exact (image_mono (hVW.trans subset_closure)).trans hWW'
  exact key n hn V hV

/-- If `B` is a closed forward-invariant subset of `X`, then `f` restricted
to `B` is a J-contraction. (Paper, §1: for an open cover `𝒰` of `B`, cover
`X` by `X \ B` together with *all* open `O ⊆ X` with `O ∩ B ∈ 𝒰`; a finite
J-contractive refinement restricts to the desired finite cover of `B`,
dropping empty restrictions.) -/
theorem isJContraction_restrict {f : X → X} (hf : IsJContraction f)
    {B : Set X} (hBclosed : IsClosed B) (hBinv : ∀ x ∈ B, f x ∈ B) :
    IsJContraction (fun x : B => (⟨f x.1, hBinv x.1 x.2⟩ : B)) := by
  haveI : CompactSpace B := isCompact_iff_compactSpace.mp hBclosed.isCompact
  set fB : B → B := fun x => ⟨f x.1, hBinv x.1 x.2⟩ with hfB
  refine ⟨?_, fun 𝒰 h𝒰open h𝒰cover => ?_⟩
  · exact Continuous.subtype_mk (hf.1.comp continuous_subtype_val) _
  · -- The cover of `X` from the paper: `Bᶜ` plus all open `O` whose
    -- restriction to `B` lies in `𝒰`.
    set 𝒰' : Set (Set X) :=
      {O | IsOpen O ∧ Subtype.val ⁻¹' O ∈ 𝒰} ∪ {Bᶜ} with h𝒰'
    have h𝒰'open : ∀ O ∈ 𝒰', IsOpen O := by
      rintro O (⟨hO, -⟩ | rfl)
      · exact hO
      · exact hBclosed.isOpen_compl
    have h𝒰'cover : ⋃₀ 𝒰' = univ := by
      apply eq_univ_of_forall
      intro x
      by_cases hx : x ∈ B
      · -- `⟨x, hx⟩` lies in some `U ∈ 𝒰`; write `U = Subtype.val ⁻¹' O`.
        have hxU : (⟨x, hx⟩ : B) ∈ ⋃₀ 𝒰 := by rw [h𝒰cover]; trivial
        obtain ⟨U, hU𝒰, hxU'⟩ := mem_sUnion.mp hxU
        obtain ⟨O, hOopen, rfl⟩ := isOpen_induced_iff.mp (h𝒰open U hU𝒰)
        exact mem_sUnion.mpr ⟨O, Or.inl ⟨hOopen, hU𝒰⟩, hxU'⟩
      · exact mem_sUnion.mpr ⟨Bᶜ, Or.inr rfl, hx⟩
    obtain ⟨𝒱, h𝒱fin, h𝒱open, h𝒱cover, h𝒱ref, h𝒱contr⟩ :=
      hf.2 𝒰' h𝒰'open h𝒰'cover
    -- Restrict `𝒱` to `B`, dropping empty restrictions.
    set 𝒱B : Set (Set B) :=
      {S | ∃ V ∈ 𝒱, (Subtype.val ⁻¹' V).Nonempty ∧ S = Subtype.val ⁻¹' V} with h𝒱B
    have h𝒱Bfin : 𝒱B.Finite := by
      apply Set.Finite.subset (h𝒱fin.image (fun V => Subtype.val ⁻¹' V))
      rintro S ⟨V, hV, -, rfl⟩
      exact ⟨V, hV, rfl⟩
    refine ⟨𝒱B, h𝒱Bfin, ?_, ?_, ?_, ?_⟩
    · rintro S ⟨V, hV, -, rfl⟩
      exact (h𝒱open V hV).preimage continuous_subtype_val
    · apply eq_univ_of_forall
      intro x
      have hxV : x.1 ∈ ⋃₀ 𝒱 := by rw [h𝒱cover]; trivial
      obtain ⟨V, hV, hxV'⟩ := mem_sUnion.mp hxV
      exact mem_sUnion.mpr
        ⟨Subtype.val ⁻¹' V, ⟨V, hV, ⟨x, hxV'⟩, rfl⟩, hxV'⟩
    · rintro S ⟨V, hV, hVne, rfl⟩
      obtain ⟨O, hO𝒰', hVO⟩ := h𝒱ref V hV
      rcases hO𝒰' with ⟨-, hO𝒰⟩ | rfl
      · exact ⟨Subtype.val ⁻¹' O, hO𝒰, preimage_mono hVO⟩
      · -- `V ⊆ Bᶜ` contradicts the restriction being nonempty.
        obtain ⟨x, hx⟩ := hVne
        exact absurd (hVO hx) (fun h => h x.2)
    · rintro S ⟨V, hV, hVne, rfl⟩
      obtain ⟨W, hW, hVW⟩ := h𝒱contr V hV
      -- The restricted successor is nonempty: the image of a point of the
      -- restriction lands in it, by forward invariance.
      obtain ⟨x, hx⟩ := hVne
      have hWne : (Subtype.val ⁻¹' W).Nonempty :=
        ⟨fB x, hVW ⟨x.1, subset_closure hx, rfl⟩⟩
      refine ⟨Subtype.val ⁻¹' W, ⟨W, hW, hWne, rfl⟩, ?_⟩
      -- `closure (Subtype.val ⁻¹' V) ⊆ Subtype.val ⁻¹' closure V`, since the
      -- latter is closed in `B` and contains the restriction; then apply
      -- `f '' closure V ⊆ W`.
      have hclosure :
          closure ((Subtype.val : B → X) ⁻¹' V) ⊆ (Subtype.val : B → X) ⁻¹' closure V :=
        closure_minimal (preimage_mono subset_closure)
          (isClosed_closure.preimage continuous_subtype_val)
      rintro y ⟨z, hz, rfl⟩
      exact hVW ⟨z.1, hclosure hz, rfl⟩

end JContraction
