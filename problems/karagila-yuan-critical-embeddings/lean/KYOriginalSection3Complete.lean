import KYOriginal31SemanticComplete
import KYOriginal33PreparedEvidence
import KYOriginalRankPureWrapper
import KYOriginal33PureNegativeSwapped
import KYOriginal33TarskiPack

/-! Exact first-order relative-consistency endpoints for §3. The
first uses the original finite-row Easton system. The second uses the
substitute uniform-support construction, not the §3.3 paper route. -/
namespace KYGroundModel.Q42Composition
open KaragilaYuan.InternalLos KaragilaYuan.SyntacticForcingModel
open InternalZF InternalSeed PortableGroundUltrapower
open Q42Theory Q42Deduction OriginalSection3 ZFSyntax
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1200000

private theorem native_compare {A : Type} {R : A → A → Prop} {M : WModelOfZF R} {k : A}
    (L : NativeRankLift R M k) : L.LiteralCompare := by
  intro D g _ gc graph
  exact NativeTarski.owned_rank_has_literal_elementaryAt L.S R L.N M L.endMap L.j L.elem
    3 2 1 0 ![g,L.endMap.map (L.j D),D,InternalOmega.omega R M,k]
    L.ordinal L.omegaBelow rfl (L.endMap.omega_map L.S R L.N M)
    L.cut_fixed L.images rfl gc (fun x hx y => (graph x y).trans (and_iff_right hx))

private theorem neg31_reindex {A : Type} (R : A → A → Prop) (M : WModelOfZF R) (k : A)
    (neg : ¬ realize R (someMeasureWithChoiceAt (0 : Fin 1)) (fun _ => k)) :
    ¬ realize R (someMeasureWithChoiceAt (1 : Fin 2)) ![InternalOmega.omega R M,k] := by
  let ω := InternalOmega.omega R M
  change (¬ ∃ U, realize R (GlobalUltrapowerSentence.measureAt (1 : Fin 2) 0)
      (extend U (fun _ : Fin 1 => k)) ∧
      realize R (UltrapowerChoiceSentence.choiceAt (1 : Fin 2) 0) (extend U (fun _ : Fin 1 => k))) at neg
  change ¬ ∃ U, realize R (GlobalUltrapowerSentence.measureAt (2 : Fin 3) 0) (extend U ![ω,k]) ∧
      realize R (UltrapowerChoiceSentence.choiceAt (2 : Fin 3) 0) (extend U ![ω,k])
  rintro ⟨U,hU,hC⟩
  let ρ := extend U (![ω,k] : Fin 2 → A)
  let ρ' := extend U (fun _ : Fin 1 => k)
  exact neg ⟨U,(PortableMeasure.realize_measure R M 1 0 ρ').2
      ((PortableMeasure.realize_measure R M 2 0 ρ).1 hU),
    (realize_choiceAt_any R M 1 0 ρ').2 ((realize_choiceAt_any R M 2 0 ρ).1 hC)⟩

theorem theorem_3_1_relative_consistency (h : SyntacticallyConsistent sourceTheory) :
    SyntacticallyConsistent (originalTheory phi31) := by
  apply relative_consistency_of_original_construction phi31 _ h
  intro A hA R M K U H
  obtain ⟨B,S,W,k,⟨L⟩,neg⟩ := native_rank31_from_actual_prepared R M K U H
  let : Nonempty B := ⟨k⟩
  exact original_satisfiable_of_relation S phi31 W
    (L.pure31 (native_compare L) (neg31_reindex S W k neg))

theorem theorem_3_3_relative_consistency_uniform_support (h : SyntacticallyConsistent sourceTheory) :
    SyntacticallyConsistent (originalTheory phi33) := by
  apply relative_consistency_of_original_construction phi33 _ h
  intro A hA R M K U H
  obtain ⟨B,S,W,k,⟨L⟩,sem⟩ := native_rank33_from_actual_prepared R M K U H
  let : Nonempty B := ⟨k⟩
  exact original_satisfiable_of_relation S phi33 W
    (L.pure33 (native_compare L) (semantic33_excludes_pure_closed_swapped S W sem))

#print axioms theorem_3_1_relative_consistency
#print axioms theorem_3_3_relative_consistency_uniform_support
end KYGroundModel.Q42Composition
