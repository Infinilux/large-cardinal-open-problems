import KYPortableGroundUltraSeed
import KYPortableCandidateLos

/-! Exact literal constants and seed in the candidate's actual
transitive-in-the-source collapse. The fixed-point induction uses
the source's pure diagonal formula, never an external choice of
a comparison table or external well-foundedness. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure (CompleteMeasure PressesDown)
open GlobalUltrapowerSentence (diagonalAt)
open InternalAtomic.PortableEaston
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 450000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {K U : A} (hU : CompleteMeasure R M K U) (C : PortableCandidate.Certificate R M K U)

noncomputable def literalReducedValue (x : ActualReduced R M K hU) : A :=
  (PortableCandidate.collapseMap R M C x).val

theorem literalReducedValue_mem (x y : ActualReduced R M K hU) :
    R (literalReducedValue R M hU C x) (literalReducedValue R M hU C y) ↔
      actualMem R M K hU x y :=
  PortableCandidate.collapseMap_mem R M C x y

theorem literalReducedValue_member (x : A) (y : ActualReduced R M K hU)
    (h : R x (literalReducedValue R M hU C y)) :
    ∃ z, literalReducedValue R M hU C z=x := by
  have hx := PortableCandidate.range_transitive R M K U h
    (PortableCandidate.collapseMap R M C y).property
  obtain ⟨z,e⟩ := (PortableCandidate.collapseMap_bijective R M C).2 ⟨x,hx⟩
  exact ⟨z,congrArg Subtype.val e⟩

theorem literalReducedValue_diag (a : A) :
    literalReducedValue R M hU C (actualDiagonal R M K hU a) =
      (PortableCandidate.diagonalMap R M C a).val :=
  congrArg Subtype.val (PortableCandidate.collapseMap_diagonal R M C a)

theorem literalReducedValue_fixed_below (hK : CodedOrdinal R K) :
    ∀ β, R β K → literalReducedValue R M hU C (actualDiagonal R M K hU β)=β := by
  let P β := literalReducedValue R M hU C (actualDiagonal R M K hU β)=β
  have defP (β : A) :
      realize R (diagonalAt 1 2 0 0) (extend β ![K,U]) ↔ P β := by
    rw [PortableCandidate.diagonalMap_agreement R M C 1 2 0 0 (extend β ![K,U]) rfl rfl]
    exact Iff.of_eq (congrArg (fun x => x=β) (literalReducedValue_diag R M hU C β).symm)
  have bad : Def R (fun β => ¬ P β) :=
    ⟨2,.not (diagonalAt 1 2 0 0),![K,U],fun β => not_congr (defP β)⟩
  apply inductionOn_def R M (membership_setWF R M K) bad
  intro β hβ IH
  apply ext R M
  intro x
  constructor
  · intro hx
    obtain ⟨z,hz⟩ := literalReducedValue_member R M hU C x (actualDiagonal R M K hU β) hx
    have hZ : actualMem R M K hU z (actualDiagonal R M K hU β) :=
      (literalReducedValue_mem R M hU C _ _).1 (hz.symm ▸ hx)
    obtain ⟨γ,hγ,eq⟩ := (actual_member_of_small_constant_iff R M K hU hβ z).1 hZ
    have hγK := hK.1 γ β hγ hβ
    have xe : x=γ := hz.symm.trans
      ((congrArg (literalReducedValue R M hU C) eq).trans (IH γ hγK hγ))
    exact xe.symm ▸ hγ
  · intro hx
    have hMem := (literalReducedValue_mem R M hU C
      (actualDiagonal R M K hU x) (actualDiagonal R M K hU β)).2
        ((actual_diagonal_mem_iff R M K hU x β).2 hx)
    exact IH x (hK.1 x β hx hβ) hx ▸ hMem

include hU in
theorem actual_diagonal_literal_below (hK : CodedOrdinal R K) :
    ∀ β, R β K → (PortableCandidate.diagonalMap R M C β).val=β := fun β hβ =>
  (literalReducedValue_diag R M hU C β).symm.trans (literalReducedValue_fixed_below R M hU C hK β hβ)

theorem actual_seed_literal (hK : CodedInitial R M K) (hω : R (InternalOmega.omega R M) K)
    (hN : PressesDown R M K U) :
    literalReducedValue R M hU C (actualSeed R M K hU)=K := by
  apply ext R M
  intro x
  constructor
  · intro hx
    obtain ⟨z,hz⟩ := literalReducedValue_member R M hU C x (actualSeed R M K hU) hx
    have hMem := (literalReducedValue_mem R M hU C z (actualSeed R M K hU)).1 (hz.symm ▸ hx)
    obtain ⟨β,hβ,e⟩ := (actual_member_of_seed_iff R M K hU hK hω hN z).1 hMem
    have e' := (congrArg (literalReducedValue R M hU C) e).trans
      (literalReducedValue_fixed_below R M hU C hK.1 β hβ)
    exact (hz.symm.trans e').symm ▸ hβ
  · intro hx
    have hMem := (actual_member_of_seed_iff R M K hU hK hω hN (actualDiagonal R M K hU x)).2
      ⟨x,hx,rfl⟩
    exact literalReducedValue_fixed_below R M hU C hK.1 x hx ▸
      (literalReducedValue_mem R M hU C _ _).2 hMem

include hU in
theorem actual_diagonal_moves_index (hK : CodedInitial R M K) (hω : R (InternalOmega.omega R M) K)
    (hN : PressesDown R M K U) : R K (PortableCandidate.diagonalMap R M C K).val := by
  have hMem := (literalReducedValue_mem R M hU C _ _).2 (actual_seed_mem_diagonal_index R M K hU)
  exact (congrArg₂ R (actual_seed_literal R M hU C hK hω hN)
    (literalReducedValue_diag R M hU C K)).mp hMem

#print axioms actual_diagonal_literal_below
#print axioms actual_seed_literal
#print axioms actual_diagonal_moves_index
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
