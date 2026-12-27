import KYPriorRetypedAmenability
import KYPriorGlobalPositive

/-! Exact whole-W positive witness for a supplied literal transport on a
retyped prior membership carrier. Amenability, the critical seed, and the
actual seed measure are all derived, not inputs. -/
set_option quotPrecheck false
namespace KYGroundModel.ForcingTransfer.RelativeSeed
open Set KYGroundModel.GroundDischarge KYGroundModel.BoundedUltrapower
open KYGroundModel.ActualPriorGroundCollapse KYGroundModel.Positive
open KYGroundModel.PriorEastonPresentation (retype)
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYGroundModel.WBaseClosure KYForcingNames
open UniformSupportChoice.ActualNameBridge (WCountablyComplete)
open KaragilaYuan.InternalLos
open KaragilaYuan.GroundUltrapower.Actual.PosetPresentation (OrdinaryGeneric actualWSet)
open KYFinalRank
open scoped FirstOrder Classical
universe u v w
variable {P R Q : Type u} {G : Type v} {L : Type w}
variable [Preorder P] [Preorder R] [Group G] [Group L] [MulAction G P] [MulAction L (P × R)]
variable {A : Presentation P G} {B : Presentation (P × R) L}
variable {C : CodedGround Q} {M : GroundModelZF C} {K Ω m : GroundType C}
variable (AC : GroundWellOrdering C)
variable (hΩ : Ω.val = ωSet) (hΩK : Ω.val ∈ K.val) (hm : NormalOn C K m)
variable (T : Transport A B) (hA : A.carrier = C.ground)
variable (hB : B.carrier = Set.range (collapse (M:=M) AC hΩ hΩK hm))
variable (hMap : ∀ a : A.Object,
  (T.map a).val = (relativeJ (M:=M) AC hΩ hΩK hm (retype hA a)).val)
variable (r₁ : R) (factorCode : ∀ p, (T.map (A.condition p)).val = B.enc (p,r₁))
variable (F : Set P) (J : Set R) (hr : r₁ ∈ J)
variable (gF : OrdinaryGeneric A F) (gFJ : OrdinaryGeneric B (F ×ˢ J))
local notation "W" => actualWSet A F
local notation "Y" => actualWSet B (F ×ˢ J)
local notation "e₀" => pairedLift T r₁ factorCode F J hr gF gFJ

include hB hMap in
set_option maxHeartbeats 1400000 in
theorem prior_global_positive_retyped
    (p : P) (hp : p ∈ F) (hfix : ∀ g : G, g • p = p)
    (hfix' : ∀ g : L, g • (p,r₁) = (p,r₁)) (hK : K.val.IsOrdinal)
    (model : ZFSyntax.WModelOfZF (@Mem W))
    (ι : G →* L)
    (projection : A.Object) (projectionFunc : PriorTailSlice.Functional projection.val)
    (projectionExact : ∀ q p, ZFSet.pair (B.enc q) p ∈ projection.val ↔ q.2 ∈ J ∧ p = A.enc q.1)
    (groupCode : ∀ g : G, T.map (A.context.supports.groupCode g) = B.context.supports.groupCode (ι g))
    (diagonalAction : ∀ g : G, ∀ a : P × R, ι g • a = (g • a.1,a.2))
    (targetIndex : ∀ n, (B.context.supports.indexCode n).val = natSet n)
    (supportIndex : ∀ n, (A.context.supports.indexCode n).val = natSet n)
    (hChain : Antitone A.chain) (hNorm : ∀ n, (A.chain n).Normal) :
    let K₀ := checkValue A F p hp hfix (retype hA.symm K)
    ∃ U : W,
      (∀ a : W, a.val ∈ U.val ↔ a.val ⊆ K₀.val ∧ K₀.val ∈ (e₀ a).val) ∧
      ∃ N : Set ZFSet.{u}, TransitivePart N ∧
        ZFSyntax.WModelOfZF (fun a b : N => a.val ∈ b.val) ∧
        ∃ e : W ↪ₑ[memLanguage] N,
          (∀ x : W, x.val ∈ K₀.val → (e x).val = x.val) ∧
          ((e K₀).val.IsOrdinal ∧ K₀.val ∈ (e K₀).val ∧ (e K₀).val ≠ K₀.val) ∧
          (∀ d : W, ∃ target graph : W, target.val = (e d).val ∧
            ∀ z, z ∈ graph.val ↔ ∃ a : W, a.val ∈ d.val ∧ z = ZFSet.pair a.val (e a).val) ∧
          GlobalUltrapowerLineage (literalEnumerate K₀.val) K₀ U N e ∧
          ActualInternalUltrafilter K₀ U ∧ WCountablyComplete A.codeGround.arena A.chain F natSet U := by
  let KA : A.Object := retype hA.symm K
  let K₀ := checkValue A F p hp hfix KA
  have hBack : retype hA KA = K := Subtype.ext rfl
  have hω : ωSet ∈ K₀.val := hΩ ▸ hΩK
  have fixGround (a : A.Object) (ha : a.val ∈ KA.val) : (T.map a).val = a.val :=
    (hMap a).trans (relativeJ_fixes_below (M:=M) AC hΩ hΩK hm hK (retype hA a) ha)
  have hNat (n : ℕ) : T.map (A.context.supports.indexCode n) = B.context.supports.indexCode n := by
    apply Subtype.ext
    have hn : natSet n ∈ Ω.val := hΩ.symm ▸ (mem_ωSet _).2 ⟨n,rfl⟩
    have ho : (A.context.supports.indexCode n).val ∈ KA.val :=
      (supportIndex n).symm ▸ hK.isTransitive.mem_trans hn hΩK
    exact (fixGround _ ho).trans ((supportIndex n).trans (targetIndex n).symm)
  have hStage (n : ℕ) (g : G) (hg : g ∈ A.chain n) : ι g ∈ B.chain n :=
    (prior_block_transport_of_codes T ι hNat groupCode n g).1 hg
  have am := prior_amenable_from_owned_projection_retyped AC hΩ hΩK hm T hA hMap ι r₁ factorCode F J hr
    gF gFJ projection projectionFunc projectionExact p hp hfix hChain groupCode diagonalAction hStage
  obtain ⟨μ,hμ⟩ := pairedLift_seed_measure T r₁ factorCode F J hr gF gFJ am model K₀
  have hIn : K.val ∈ B.carrier :=
    hB.symm ▸ literal_index_in_target (M:=M) AC hΩ hΩK hm hK
  let seed : Y := checkValue B (F ×ˢ J) (p,r₁) ⟨hp,hr⟩ hfix' (⟨K.val,hIn⟩ : B.Object)
  have hkLift : (T.map KA).val = (relativeJ (M:=M) AC hΩ hΩK hm K).val :=
    (hMap KA).trans (congrArg (fun a => (relativeJ (M:=M) AC hΩ hΩK hm a).val) hBack)
  have hinSeed : KA.val ∈ (T.map KA).val :=
    hkLift.symm ▸ literal_index_in_j_image (M:=M) AC hΩ hΩK hm hK
  have hseed : seed.val ∈ (e₀ K₀).val :=
    pairedLift_seed_membership T r₁ factorCode F J hr gF gFJ p hp hfix hfix' KA hIn hinSeed
  let Core := pairedLiftCore T r₁ factorCode F J hr gF gFJ K₀ seed hseed
  have seedVal : Ambient.toZFSet Core.seed.val = K₀.val :=
    pairedLiftCore_seed T r₁ factorCode F J hr gF gFJ K₀ seed hseed
  have eVal (a : W) : Ambient.toZFSet (Core.j a).val = (e₀ a).val :=
    pairedLiftCore_value T r₁ factorCode F J hr gF gFJ K₀ seed hseed a
  have fix (a : W) (ha : a.val ∈ K₀.val) : Ambient.toZFSet (Core.j a).val = a.val :=
    (eVal a).trans (pairedLift_fixes_below T r₁ factorCode F J hr gF gFJ p hp hfix KA fixGround a ha)
  have derived (a : W) : a.val ∈ μ.val ↔ a.val ⊆ K₀.val ∧
      Ambient.Target.rel (Ambient.targetOfZFSet (w_transitive B (F ×ˢ J))) Core.seed (Core.j a) := by
    have h := Ambient.mem_toZFSet_iff Core.seed.val (Core.j a).val
    rw [seedVal,eVal a] at h
    exact (hμ a).trans (Iff.rfl.and h)
  obtain ⟨N,hTr,hZF,e,hFix,hMove,hRest,hLine,ultra,hCC⟩ :=
    actual_mathlib_coded_global_from_liftCore_literalOrdinalGroundChoice
      A.enc A.injective A.carrier A.transitive A.model A.context supportIndex (wellOrdering_retype AC hA)
      p hp hfix hChain hNorm (literalEnumerate K₀.val) K₀ (literalEnumerate_exact K₀.val)
      Core μ derived hK hω fix seedVal model
  exact ⟨μ,hμ,N,hTr,hZF,e,hFix,hMove,hRest,hLine,ultra,hCC⟩

#print axioms prior_global_positive_retyped
end KYGroundModel.ForcingTransfer.RelativeSeed
