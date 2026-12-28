import KYOriginal33CheckedLift
import KYOriginal33ExactNegative
import KYOriginalSection3Complete
import KYOriginalPreparedProduct

/-! The original literal symmetric Easton construction, for the
external standard-formula interpretation of the rank embedding. -/
namespace KYGroundModel.Q42Composition
open KaragilaYuan.InternalLos
open KaragilaYuan.SyntacticForcingModel
open InternalZF InternalSeed InternalAtomic
open PortableTail PortableGroundUltrapower PortableCandidate PortableEaston.Original
open Q42Theory Q42Deduction FirstOrder ZFSyntax OriginalSection3
open scoped FirstOrder Classical
attribute [local instance] memOrder
set_option Elab.async false
set_option maxHeartbeats 5500000
noncomputable section

private theorem native_compare {A : Type} {R : A → A → Prop} {M : WModelOfZF R} {k : A}
    (L : NativeRankLift R M k) : L.LiteralCompare := by
  intro D g _ gc graph
  exact NativeTarski.owned_rank_has_literal_elementaryAt L.S R L.N M L.endMap L.j L.elem
    3 2 1 0 ![g,L.endMap.map (L.j D),D,InternalOmega.omega R M,k]
    L.ordinal L.omegaBelow rfl (L.endMap.omega_map L.S R L.N M)
    L.cut_fixed L.images rfl gc (fun x hx y => (graph x y).trans (and_iff_right hx))

theorem original_rank33_from_actual_prepared {A : Type} [Countable A]
    (R : A → A → Prop) (M : WModelOfZF R) (K U : A) (H₀ : ActualPrepared R M K U) :
    ∃ (A' : Type) (V : A' → A' → Prop) (W : WModelOfZF V) (k : A'),
      Nonempty (NativeRankLift V W k) ∧ Semantic33At V W k := by
  let C := actual_ground_candidate_certificate R M H₀.choice H₀.complete H₀.omega_mem
  obtain ⟨G⟩ := exists_actual_easton_geometry R M C H₀
  obtain ⟨Y⟩ := exists_prepared_original_system R M C G
  obtain ⟨P₀⟩ := exists_prepared_original_product R M C G Y H₀
  obtain ⟨F,f,W,_,meet⟩ := Y.exists_ZF_source R M
  have below (a : A) (ha : R a G.stages) := ((G.sourceExact.stages a).1 ha).1
  have strictCof := G.strict_source_cofinal R M C H₀
  obtain ⟨lift⟩ := OriginalPair.actual_paired_native_lift_at_checked R M Y C P₀.Head P₀.Tail P₀.headEq
    H₀.initial H₀.omega_mem H₀.complete H₀.normal G.seed
    P₀.i P₀.literal P₀.fixHead F f meet W P₀.H P₀.hH P₀.tailMeet
    (P₀.tailTop R M C G Y) rfl (P₀.tailTop_in R M C G Y)
    P₀.Z.projection P₀.Z.typed (P₀.projectionRead R M C G Y) P₀.slice P₀.sliceRead
    (P₀.pairedEquality R M C G Y F) P₀.diag
  obtain ⟨X,hX,positive⟩ := lift.rank_graph
  have hk := initial_of_owned_critical_cut _ W lift.S lift.N lift.endMap lift.j
    lift.elem lift.ordinal lift.below lift.cut lift.images
  obtain ⟨_,_,hB⟩ := exists_coded_successor_cardinal R M H₀.initial.1
  refine ⟨_,_,W,_,⟨lift⟩,X,hX,positive,?_⟩
  intro T g e he
  exact Y.negative_original_rank33 R M H₀ G.sourceExact below strictCof hB F f meet W hk hX e he

theorem theorem_3_3_relative_consistency_original
    (h : SyntacticallyConsistent sourceTheory) :
    SyntacticallyConsistent (originalTheory phi33) := by
  apply relative_consistency_of_original_construction phi33 _ h
  intro A hA R M K U H
  obtain ⟨B,S,W,k,⟨lift⟩,sem⟩ := original_rank33_from_actual_prepared R M K U H
  let : Nonempty B := ⟨k⟩
  exact original_satisfiable_of_relation S phi33 W
    (lift.pure33 (native_compare lift) (semantic33_excludes_pure_closed_swapped S W sem))

#print axioms theorem_3_3_relative_consistency_original
end
end KYGroundModel.Q42Composition
