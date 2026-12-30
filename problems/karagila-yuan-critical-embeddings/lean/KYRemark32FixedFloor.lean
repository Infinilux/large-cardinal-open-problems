import KYOriginal33TarskiPack
import KYRemark32PreparedGround
import KYRemark32NativeAt
import KYRemark32CriticalProduct
import KYRemark32CriticalEvidence

/-! Construct the symmetric model at a specified regular floor of the
prepared ground, using the actual checked names for λ and κ. -/
namespace KYGroundModel.Q42Composition
open KaragilaYuan.InternalLos KaragilaYuan.SyntacticForcingModel
open InternalZF InternalSeed InternalAtomic PortableTail PortableGroundUltrapower
open PortableCandidate PortableEaston PortableEaston.Original PortableTail.OriginalPair
open ZFSyntax Q42Theory Q42Deduction OriginalSection3
open scoped Classical
open KYForcingNames.Atomic (GenericOver)
attribute [local instance] memOrder
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option quotPrecheck false

private theorem remark_native_compare {A : Type} {R : A → A → Prop} {M : WModelOfZF R} {k : A}
    (L : NativeRankLift R M k) : L.LiteralCompare := by
  intro D g _ gc graph
  exact NativeTarski.owned_rank_has_literal_elementaryAt L.S R L.N M L.endMap L.j L.elem
    3 2 1 0 ![g,L.endMap.map (L.j D),D,InternalOmega.omega R M,k]
    L.ordinal L.omegaBelow rfl (L.endMap.omega_map L.S R L.N M)
    L.cut_fixed L.images rfl gc (fun x hx y => (graph x y).trans (and_iff_right hx))

theorem remark32_at_regular_floor {A : Type} [Countable A]
    (R : A → A → Prop) (M : WModelOfZF R) (K U lam : A) (H₀ : ActualPrepared R M K U)
    (small : R lam K) (regular : LiteralRegular R M lam) (unc : R (InternalOmega.omega R M) lam) :
    let C := actual_ground_candidate_certificate R M H₀.choice H₀.complete H₀.omega_mem
    ∃ (G : ActualEastonGeometry R M C) (Y : PreparedShortGround R M C G lam),
      let d := nativeValues R M Y.X.Q Y.X.G Y.I Y.Inc Y.X.Act
      let laws := native_code_laws R M Y.X.Q Y.X.G Y.I Y.Inc Y.X.Act
      let _ : Preorder (Cond R nativeLanguage d) := codePreorder R nativeLanguage d laws
      let BF := codeFrame R nativeLanguage d laws
      ∃ (F : Set (Cond R nativeLanguage d)) (f : GenericOver (obligations BF) F)
        (W : WModelOfZF (genericMem BF F f)),
        let V := genericMem BF F f
        let c := fun t => KaragilaYuan.SyntacticForcingModel.classOf BF F f
          (PortableCheck.literalCheck R M Y.X.Q Y.X.G Y.I Y.Inc Y.X.Act
            (InternalOmega.zero R M) Y.system.orbit.topCondition (InternalOmega.zero R M)
            Y.system.seed Y.system.orbit.topFixed t)
        realize V remark32At ![c lam,InternalOmega.omega V W,c K] := by
  let C := actual_ground_candidate_certificate R M H₀.choice H₀.complete H₀.omega_mem
  obtain ⟨G⟩ := exists_actual_easton_geometry R M C H₀
  obtain ⟨Y⟩ := exists_prepared_short_ground R M C G H₀ small regular unc
  obtain ⟨P₀⟩ := exists_prepared_original_restricted_product R M C G Y.X Y.I Y.Inc H₀
    Y.floorBelow Y.read Y.system.keys Y.system.short Y.system.incidence
  obtain ⟨F,f,W,_,meet⟩ := Y.system.head_model_exists R M Y.cut Y.cutPos Y.active
  obtain ⟨L⟩ := actual_paired_native_rank_short_evidence R M Y.X Y.I Y.Inc C P₀.Head P₀.Tail P₀.headEq
    H₀.initial H₀.omega_mem Y.system.orbit Y.system.seed Y.system.meet H₀.complete H₀.normal G.seed
    P₀.i P₀.literal P₀.fixHead F f meet W P₀.H P₀.hH P₀.tailMeet
    (P₀.tailTop R M C G Y.X Y.I Y.Inc) rfl P₀.hTop
    P₀.Z.projection P₀.Z.typed (P₀.projectionRead R M C G Y.X Y.I Y.Inc) P₀.slice P₀.sliceRead
    (P₀.pairedEquality R M C G Y.X Y.I Y.Inc F) P₀.diag
  have reg : LiteralRegular R M K :=
    (realize_literalRegular R M 1 (![InternalOmega.omega R M,K] : Fin 2 → A)).1
      G.sourceExact.inaccessible.2.1
  exact ⟨G,Y,F,f,W,Y.system.pure_remark_at_of_actual_lift R M H₀.choice
    Y.regularFloor.1.1 Y.uncountableFloor Y.floorBelow Y.active Y.cut Y.cutPos reg
    Y.below Y.cofinal F f W meet L (remark_native_compare L)⟩

#print axioms remark32_at_regular_floor
end KYGroundModel.Q42Composition
