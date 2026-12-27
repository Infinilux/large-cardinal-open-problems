import KYPriorMeasuredNegative
import KYPriorRelativeSeedCore
import KYPriorInternalUltrapowerRestriction
import KYPriorEastonNativeNoChoice
import KYPriorEastonLiteralAction
import KYRankImage
import KYRankBoundedClosure

set_option maxHeartbeats 1250000
set_option Elab.async false
set_option linter.style.haveILetI false
set_option quotPrecheck false

/-! Global nonclosure in the actual prior-ground symmetric model.
No candidate U-choice or restriction-graph assumption is needed. -/
namespace KYGroundModel.PriorEastonPresentation
open Set KYForcingNames GroundDischarge GroundHS GroundOrbit GroundForcing
open KYGroundModel.ForcingTransfer
open KYGroundModel.ForcingTransfer.RelativeSeed
open KYGroundModel.PriorEastonGroup KYGroundModel.PriorEastonGroupAction
open KYGroundModel.PriorEastonForcingCodes KYGroundModel.PriorEastonStages
open KYGroundModel.PriorEastonAssembly (zero)
open KYGroundModel.PriorMeasuredNegative
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYGroundModel.CriticalSentenceParts
open KYGroundModel.BoundedUltrapower KYGroundModel.WBaseClosure KYGroundModel.RankImage
open KaragilaYuan.InternalLos UniformSupportChoice.ActualNameBridge KYFinalRank
open KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
open scoped FirstOrder Classical KYGroundModel.SmallSupportBridge

universe u v
section Candidate
variable {Y : Type u} {G : Type v} [Preorder Y] [Group G] [MulAction G Y]
variable (A : Presentation Y G) (F : Set Y)
local notation "W" => actualWSet A F

/-- Actual W functions, W index and measure, and a genuine transitive
quotient collapse with diagonal e. No U-choice assumption. -/
def PriorIsActualGlobalUltrapower (N : Set ZFSet.{u}) (e : W ↪ₑ[memLanguage] N) : Prop :=
  ∃ (I : Type u) (idx : I → ZFSet.{u}) (K μ : W),
    (∀ z, z ∈ K.val ↔ ∃ i, idx i = z) ∧
    ∃ O : WCodeOperations A.codeGround.arena A.chain F idx,
      ∃ C : BaseClosure (groundData O) WMem, ∃ U' : InternalU (groundData O),
        (∀ a : W, a.val ∈ μ.val ↔ U'.Large (fun i => idx i ∈ a.val) ∧ a.val ⊆ K.val) ∧
        ∃ c : InternalUltrapower C U' → ZFSet.{u},
          Function.Injective c ∧
          (∀ x y, c x ∈ c y ↔ ultraMem C U' x y) ∧
          (∀ y z, z ∈ c y → ∃ x, c x = z) ∧ N = Set.range c ∧
          ∀ a : W, (e a).val = c (classOf C U' (IFun.constant (groundData O) a))

def PriorGlobalCriticalAt (κ : ZFSet.{u}) (N : Set ZFSet.{u}) (e : W ↪ₑ[memLanguage] N) : Prop :=
  (∀ β < κ.rank, ∀ x : W, x.val = β.toZFSet → (e x).val = x.val) ∧
  (∀ x : W, x.val = κ → (e x).val ≠ x.val)

theorem prior_actual_global_restriction
    (hZF : ZFSyntax.WModelOfZF (@Mem W))
    (N : Set ZFSet.{u}) (e : W ↪ₑ[memLanguage] N)
    (candidate : PriorIsActualGlobalUltrapower A F N e) :
    TransitivePart N ∧ ∀ d : W, ∃ g : W, ∀ z, z ∈ g.val ↔ ∃ x : W,
      x.val ∈ d.val ∧ z = ZFSet.pair x.val (e x).val := by
  obtain ⟨I,idx,K,μ,idxs,O,C,U',same,c,ci,cM,cT,rangeEq,diag⟩ := candidate
  have hW : Tr W := w_transitive A F
  let B := zfSets W hW
  let emp : W := ⟨∅,GroundDischarge.empty_ground B hZF⟩
  constructor
  · rw [rangeEq]
    rintro a b ha ⟨q,rfl⟩
    exact cT q a ha
  · intro d
    have hρ : d.val.rank.toZFSet∈W := GroundRank.rankGround_of_groundZF B hZF d.val d.property
    obtain ⟨_,g,_,hg⟩ := prior_internalUltrapower_restriction A F idx K μ idxs O C U' same
      c ci cM cT hZF hW d.val.rank hρ emp d rfl le_rfl
    refine ⟨g,fun z => (hg z).trans ?_⟩
    exact exists_congr (fun a => Iff.rfl.and
      (Iff.of_eq (congrArg (fun v => z = ZFSet.pair a.val v) (diag a).symm)))

theorem prior_criticalRankGraph_from_amenable
    (hZF : ZFSyntax.WModelOfZF (@Mem W)) (K : W) (hK : K.val.IsOrdinal)
    (N : Set ZFSet.{u}) (hN : TransitivePart N) (e : W ↪ₑ[memLanguage] N)
    (amenable : ∀ d : W, ∃ g : W, ∀ z, z ∈ g.val ↔ ∃ x : W,
      x.val ∈ d.val ∧ z = ZFSet.pair x.val (e x).val)
    (crit : PriorGlobalCriticalAt A F K.val N e) :
    ∃ g∈W, RankCriticalGraph W K.val.rank (rankPart N (e K).val.rank) g := by
  let B := zfSets W (w_transitive A F)
  let D := zfSets N (fun _ _ hxy hy => hN hxy hy)
  have elem {n : ℕ} (φ : Formula n) (env : Fin n → W) :
      realize PartMem φ env ↔ realize PartMem φ (e ∘ env) :=
    (mathlib_embedding_fullAgreement e φ env).symm
  have MD : GroundModelZF D := by
    intro φ hφ
    have en : (e ∘ (emptyEnv : Fin 0 → W)) = (emptyEnv : Fin 0 → N) :=
      funext fun i => Fin.elim0 i
    change realize PartMem φ (emptyEnv : Fin 0 → N)
    rw [← en]
    exact (elem φ emptyEnv).mp (hZF φ hφ)
  obtain ⟨d,_,hd⟩ := InternalHierarchy.rank_domain_of_modelOfZF A.codeGround.arena A.chain F hZF
    K.val.rank (hK.toZFSet_rank_eq.symm ▸ K.property)
  have hd' (x : W) : x.val∈d.val ↔ x.val.rank≤K.val.rank :=
    (hd x.val).trans ((and_iff_right x.property).trans Order.lt_succ_iff)
  obtain ⟨g,hg⟩ := amenable d
  have hGraph : GraphFunction g.val d.val (e d).val := by
    refine ⟨?_,?_,?_⟩
    · intro x hx
      let z : W := ⟨x,B.transitive hx d.property⟩
      exact ⟨(e z).val,elementary_actual_mem e z d hx,(hg _).2 ⟨z,hx,rfl⟩⟩
    · intro p hp
      obtain ⟨x,hx,rfl⟩ := (hg p).1 hp
      exact ⟨x.val,hx,(e x).val,elementary_actual_mem e x d hx,rfl⟩
    · intro x y z hy hz
      obtain ⟨a,_,ha⟩ := (hg _).1 hy
      obtain ⟨b,_,hb⟩ := (hg _).1 hz
      obtain ⟨ha',haY⟩ := ZFSet.pair_inj.1 ha
      obtain ⟨hb',hbZ⟩ := ZFSet.pair_inj.1 hb
      have hEq : a = b := Subtype.ext (ha'.symm.trans hb')
      exact haY.trans ((congrArg (fun a => (e a).val) hEq).trans hbZ.symm)
  have hθ : ((e d).val : Set ZFSet.{u}) = rankPart N (e K).val.rank :=
    (image_rank_domain B D hZF MD e elem K d hK hd').2
  obtain ⟨r,hr,her⟩ := image_set_restriction B D e elem d
  have hids (a : (d.val : Set ZFSet.{u})) (b : ((e d).val : Set ZFSet.{u}))
      (hb : ZFSet.pair a.val b.val∈g.val) : b=r a := by
    have hv := (hg (ZFSet.pair a.val (e (admittedMember B d a)).val)).2
      ⟨admittedMember B d a,a.property,rfl⟩
    have hv' : ZFSet.pair a.val (r a).val∈g.val := (hr a).symm ▸ hv
    exact Subtype.ext (hGraph.single _ _ _ hb hv')
  have hE := elementarySetGraph_of_function_and_fullAgreement hGraph
    (fullGraphAgreement_of_map r hids her)
  have hdom : (d.val : Set ZFSet.{u}) = rankPart W K.val.rank := by
    ext x
    constructor
    · intro hx
      exact ⟨B.transitive hx d.property,(hd' ⟨x,B.transitive hx d.property⟩).mp hx⟩
    · exact fun ⟨hx,hr⟩ => (hd' ⟨x,hx⟩).mpr hr
  rw [hdom,hθ] at hE
  refine ⟨g.val,g.property,hE,?_,?_⟩
  · intro β hβ
    have hb : β.toZFSet∈K.val :=
      hK.toZFSet_rank_eq ▸ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ)
    let x : W := ⟨β.toZFSet,B.transitive hb K.property⟩
    have hx : x.val∈d.val := (hd' x).2 ((Ordinal.rank_toZFSet β).symm ▸ hβ.le)
    exact (hg _).2 ⟨x,hx,congrArg (ZFSet.pair x.val) (crit.1 β hβ x rfl).symm⟩
  · have hk : K.val∈d.val := (hd' K).2 le_rfl
    rw [hK.toZFSet_rank_eq]
    exact ⟨(e K).val,crit.2 K rfl,(hg _).2 ⟨K,hk,rfl⟩⟩
end Candidate

section Native
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C}
variable (S : System C M) (X : PosetPool S)
local notation "HEAD" => Typed X.Q.val

theorem known_native_context :
    letI := actualMulAction S X
    ∃ J : Context (codeGround C X.Q) (code (Q:=X.Q.val)) (chain S),
        Function.Injective J.supports.groupCode := by
  letI := actualMulAction S X
  obtain ⟨A,hA,encA,chainA,_,_,_,_,_,_,_,groupCodes⟩ := exists_literal_presentation S X
  cases A with
  | mk enc inj car tr model chain' ctx =>
    change car=C.ground at hA
    change enc=code (Q:=X.Q.val) at encA
    change chain'=chain S at chainA
    subst car
    subst enc
    subst chain'
    refine ⟨ctx,fun s t h => groupCode_injective S ?_⟩
    exact (groupCodes s).symm.trans ((congrArg Subtype.val h).trans (groupCodes t))

theorem native_no_globalClosed_for_rankGraph
    (hK : Inaccessible C S.Ω S.K) (AC : GroundWellOrdering C)
    {U : GroundType C} (hU : NormalOn C S.K U)
    (F : Set HEAD) (gF : ExternalF C X.Q F) :
    letI := actualMulAction S X
    ∀ A : Presentation HEAD (group S),
      A.carrier=C.ground → A.enc=code (Q:=X.Q.val) → A.chain=chain S →
      let W := actualWSet A F
      ∀ (N : Set ZFSet.{u}), TransitivePart N → ∀ θ : Ordinal.{u}, ∀ g∈W,
        RankCriticalGraph W S.K.val.rank (rankPart N θ) g → ¬ RelativeCountablyClosed W N := by
  letI := actualMulAction S X
  intro A hA encA chainA W N trN θ g hg graph closed
  have hGround := same_native_ground S X A hA encA
  have exactW : W = {x | InW (codeGround C X.Q).arena (Generated (chain S)) F x} := by
    ext z
    change InW A.codeGround.arena (Generated A.chain) F z ↔
      InW (codeGround C X.Q).arena (Generated (chain S)) F z
    rw [hGround,chainA]
  rw [exactW] at hg graph closed
  obtain ⟨ctx,groupInj⟩ := known_native_context S X
  exact no_rowClosed_all_native_graphs C M S.exactOmega hK AC hU S.stages X.exactPool
    (exactLiteralAction S X) (chain S) (chain_antitone S) (chain_normal S)
    (chain_iff_fixes S) ctx groupInj F gF (rankPart N θ) (rankPart_trans trN)
    g hg graph (relativeRowClosed_of_rankPart closed)

theorem native_no_globalClosed_internalUltrapower
    (hK : Inaccessible C S.Ω S.K) (AC : GroundWellOrdering C)
    {U : GroundType C} (hU : NormalOn C S.K U)
    (F : Set HEAD) (gF : ExternalF C X.Q F) :
    letI := actualMulAction S X
    ∀ A : Presentation HEAD (group S),
      A.carrier=C.ground → A.enc=code (Q:=X.Q.val) → A.chain=chain S →
      let W := actualWSet A F
      ZFSyntax.WModelOfZF (@Mem W) → ∀ K : W, K.val=S.K.val →
      ∀ (N : Set ZFSet.{u}) (e : W ↪ₑ[memLanguage] N),
        PriorIsActualGlobalUltrapower A F N e → PriorGlobalCriticalAt A F S.K.val N e →
        ¬ RelativeCountablyClosed W N := by
  letI := actualMulAction S X
  intro A hA encA chainA W hZF K hval N e candidate crit
  obtain ⟨trN,amen⟩ := prior_actual_global_restriction A F hZF N e candidate
  have hK' : K.val.IsOrdinal := hval.symm ▸ S.ordinal
  have crit' : PriorGlobalCriticalAt A F K.val N e := hval.symm ▸ crit
  obtain ⟨g,hg,hgraph⟩ := prior_criticalRankGraph_from_amenable A F hZF K hK' N trN e amen crit'
  exact native_no_globalClosed_for_rankGraph S X hK AC hU F gF A hA encA chainA N trN
    (e K).val.rank g hg (hval ▸ hgraph)

end Native
#print axioms prior_actual_global_restriction
#print axioms prior_criticalRankGraph_from_amenable
#print axioms native_no_globalClosed_for_rankGraph
#print axioms native_no_globalClosed_internalUltrapower
end KYGroundModel.PriorEastonPresentation
