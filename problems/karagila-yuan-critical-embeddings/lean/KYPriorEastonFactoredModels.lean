import KYPriorEastonNativeDiagonal
import KYActualPriorProductGeneric
import KYPriorRelativeSeedCore

set_option maxHeartbeats 850000
set_option Elab.async false
set_option linter.style.haveILetI false
set_option quotPrecheck false

/-! Assemble the literal prior head and product into actual elementary
symmetric ZF models. The head filter is supplied; the high filter is supplied
with its genuine prior-owned membership trace. No generic-existence claim
is hidden in this assembly. -/
namespace KYGroundModel.PriorEastonPresentation
open Set KYForcingNames GroundDischarge GroundForcing GroundHS
open KaragilaYuan.InternalLos
open KYGroundModel.PriorEastonGroup
open KYGroundModel.PriorEastonGroupAction
open KYGroundModel.PriorEastonForcingCodes
open KYGroundModel.PriorEastonStages
open KYGroundModel.PriorEastonTransport
open KYGroundModel.PriorGenericTransport
open KYGroundModel.PriorProductGeneric (actual_prior_product_externalF)
open KYGroundModel.ForcingTransfer (Presentation Transport pullbackAction)
open KYGroundModel.ForcingTransfer.RelativeSeed (pairedLift pairedLift_elementary)
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.UltrapowerSentence (NormalOn)
open KaragilaYuan.GroundUltrapower.Actual.PosetPresentation (OrdinaryGeneric actualWSet)
universe u v
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C}

section ReindexOrdinary
variable {Y : Type u} [Preorder Y] {G : Type v} [Group G] [MulAction G Y]

theorem ordinary_of_image_external {Q : GroundType C} (e : Y ≃o Typed Q.val)
    (B : Presentation Y G)
    (carrier : B.carrier=C.ground) (literal : ∀ p, B.enc p=code (e p))
    (F : Set Y) (gf : ExternalF C Q (e '' F)) : OrdinaryGeneric B F where
  nonempty := by
    obtain ⟨_,p,hp,rfl⟩ := gf.nonempty
    exact ⟨p,hp⟩
  up := by
    intro p q hp hpq
    obtain ⟨q',hq',he⟩ := gf.up (show e p∈e '' F from ⟨p,hp,rfl⟩) (e.le_iff_le.2 hpq)
    exact e.injective he ▸ hq'
  directed := by
    intro p q hp hq
    obtain ⟨_,⟨r,hr,rfl⟩,hrp,hrq⟩ := gf.directed
      (show e p∈e '' F from ⟨p,hp,rfl⟩) (show e q∈e '' F from ⟨q,hq,rfl⟩)
    exact ⟨r,hr,e.le_iff_le.1 hrp,e.le_iff_le.1 hrq⟩
  meet := by
    intro E hE hDense
    obtain ⟨d,hd,hcode⟩ := hE
    have hd' : d∈C.ground := carrier ▸ hd
    have hdense (q : Typed Q.val) : ∃ r≤q, code r∈d := by
      obtain ⟨r,hr,he⟩ := hDense (e.symm q)
      have hr' : e r≤q := (e.apply_symm_apply q) ▸ e.le_iff_le.2 hr
      exact ⟨e r,hr',(literal r) ▸ (hcode r).2 he⟩
    obtain ⟨_,⟨p,hp,rfl⟩,hpd⟩ := gf.meet ⟨d,hd'⟩ hdense
    exact ⟨p,hp,(hcode p).1 ((literal p).symm ▸ hpd)⟩

end ReindexOrdinary

variable (S : System C M) (X : PosetPool S)
variable (AC : GroundWellOrdering C) (hΩK : S.Ω.val∈S.K.val) {U : GroundType C}
variable (hU : NormalOn C S.K U) (hK : Regular C S.K)

local notation "V₁" => liftedGround M AC S.exactOmega hΩK hU
local notation "Z₁" => liftedZF M AC S.exactOmega hΩK hU
local notation "Δ" => j M AC S.exactOmega hΩK hU
local notation "S₁" => liftedSystem S X AC hΩK hU hK
local notation "X₁" => liftedPoset S X AC hΩK hU hK
local notation "HIGH" => actualHighPool M AC S.exactOmega hΩK hU hK.1.1 X.Q
local notation "HEAD" => Typed X.Q.val
local notation "TAIL" => Typed (HIGH).val

theorem factored_elementary_models_diagonal (F : Set HEAD) (J : Set TAIL)
    (gF : ExternalF C X.Q F) (gJ : ExternalF (V₁) (HIGH) J)
    (trace : GroundType C) (htrace : ∀ t : TAIL, code t∈trace.val ↔ t∈J) :
    letI := actualMulAction S X
    letI := actualMulAction S₁ X₁
    ∃ e : HEAD × TAIL ≃o Typed (X₁).Q.val,
    letI := pullbackAction (K:=group S₁) e
    ∃ A : Presentation HEAD (group S),
    ∃ B : Presentation (HEAD × TAIL) (group S₁),
    ∃ hA : A.carrier=C.ground,
    ∃ _hB : B.carrier=(V₁).ground,
    ∃ p₀ : HEAD, ∃ r₁ : TAIL,
    ∃ T : Transport A B,
    ∃ factorCode : ∀ p, (T.map (A.condition p)).val=B.enc (p,r₁),
    ∃ ordF : OrdinaryGeneric A F, ∃ ordFJ : OrdinaryGeneric B (F ×ˢ J),
    ∃ hJ : r₁∈J,
      p₀∈F ∧ code p₀=∅ ∧ code r₁=∅ ∧
      (∀ g : group S, g • p₀=p₀) ∧
      (∀ g : group S₁, g • (p₀,r₁)=(p₀,r₁)) ∧
      A.chain=chain S ∧ B.chain=chain S₁ ∧
      A.enc=code (Q:=X.Q.val) ∧
      B.enc=(fun w : HEAD × TAIL => code w.1∪code w.2) ∧
      (∀ p t, code (e (p,t))=code p∪code t) ∧
      (∀ n, (A.context.supports.indexCode n).val=KYFinalRank.natSet n) ∧
      (∀ n, (B.context.supports.indexCode n).val=KYFinalRank.natSet n) ∧
      (∀ g, (Δ (retype hA (A.context.supports.groupCode g))).val =
        (B.context.supports.groupCode (nativeGroupHom S X AC hΩK hU hK g)).val) ∧
      (∀ (g : group S) (p : HEAD) (t : TAIL),
        (nativeGroupHom S X AC hΩK hU hK g) • (p,t)=(g • p,t)) ∧
      (∀ x : A.Object, (T.map x).val=(Δ (retype hA x)).val) ∧
      ZFSyntax.WModelOfZF (WMem (V := A.codeGround.arena) (S := Generated A.chain) (F := F)) ∧
      ZFSyntax.WModelOfZF (WMem (V := B.codeGround.arena) (S := Generated B.chain) (F := F ×ˢ J)) ∧
      (∀ {n : ℕ} (φ : Formula n) (ρ : Fin n → actualWSet A F),
        realize (WMem (V := B.codeGround.arena) (S := Generated B.chain) (F := F ×ˢ J)) φ
          (fun i => pairedLift T r₁ factorCode F J hJ ordF ordFJ (ρ i)) ↔
        realize (WMem (V := A.codeGround.arena) (S := Generated A.chain) (F := F)) φ ρ) := by
  letI := actualMulAction S X
  letI := actualMulAction S₁ X₁
  obtain ⟨e,A,B,hA,hB,r₁,hr₁,encA,encB,chainA,chainB,hu,tagA,tagB,gcodeA,gcodeB,T,hT,hCond⟩ :=
    factored_literal_pair S X AC hΩK hU hK
  letI := pullbackAction (K:=group S₁) e
  have imageF : ExternalF (V₁) (X₁).Q (e '' (F ×ˢ J)) :=
    actual_prior_product_externalF M AC S.exactOmega hΩK hU X.Q (HIGH) (X₁).Q
      (literalIndexInTarget M AC S.exactOmega hΩK hU hK.1.1) e hu
      (fun p => original_condition_code_fixed M AC S.exactOmega hΩK hU hK S.stages _
        (groundCondition_good S X p))
      (actual_source_condition_stage_below M S.stages X.exactPool)
      (actual_high_condition_not_stage_below M AC S.exactOmega hΩK hU hK.1.1 X.Q)
      gF gJ trace htrace
  have ordF : OrdinaryGeneric A F := (externalF_iff_ordinary C X.Q A hA encA F).1 gF
  have hEnc (w : HEAD × TAIL) : B.enc w=code (e w) := (congrFun encB w).trans (hu w.1 w.2).symm
  have ordFJ : OrdinaryGeneric B (F ×ˢ J) := ordinary_of_image_external e B hB hEnc (F ×ˢ J) imageF
  obtain ⟨p₀,hp₀⟩ := code_surjective
    ((X.exactPool (PriorEastonAssembly.zero C M)).2
      (PriorEastonAssembly.empty_condition C (M:=M) S.exactOmega S.stages))
  have empty_le {Q : ZFSet.{u}} {p q : Typed Q} (h : code q=(∅ : ZFSet.{u})) : p≤q := by
    change code q⊆code p
    rw [h]
    intro z hz
    exact (ZFSet.notMem_empty _ hz).elim
  have topF (p : HEAD) : p≤p₀ := empty_le hp₀
  have topJ (t : TAIL) : t≤r₁ := empty_le hr₁
  have topB (w : HEAD × TAIL) : w≤(p₀,r₁) := ⟨topF w.1,topJ w.2⟩
  have hp : p₀∈F := by
    obtain ⟨p,hp⟩ := gF.nonempty
    exact gF.up hp (topF p)
  have hr : r₁∈J := by
    obtain ⟨r,hr⟩ := gJ.nonempty
    exact gJ.up hr (topJ r)
  have ordA (g : group S) (p q : HEAD) : g • p≤g • q ↔ p≤q := nativeAction_order S X g p q
  have ordB (g : group S₁) (p q : HEAD × TAIL) : g • p≤g • q ↔ p≤q := by
    change e.symm (g • e p)≤e.symm (g • e q) ↔ p≤q
    exact (e.symm.le_iff_le).trans ((nativeAction_order S₁ X₁ g (e p) (e q)).trans e.le_iff_le)
  have fixA : ∀ g : group S, g • p₀=p₀ := by
    intro g
    apply le_antisymm (topF _)
    have h := (ordA g (g⁻¹ • p₀) p₀).2 (topF _)
    rwa [smul_smul,mul_inv_cancel,one_smul] at h
  have fixB : ∀ g : group S₁, g • (p₀,r₁)=(p₀,r₁) := by
    intro g
    apply le_antisymm (topB _)
    have h := (ordB g (g⁻¹ • (p₀,r₁)) (p₀,r₁)).2 (topB _)
    rwa [smul_smul,mul_inv_cancel,one_smul] at h
  have hChainA : Antitone A.chain := chainA.symm ▸ chain_antitone S
  have hChainB : Antitone B.chain := chainB.symm ▸ chain_antitone S₁
  have hNormA : ∀ n, (A.chain n).Normal := chainA.symm ▸ chain_normal S
  have hNormB : ∀ n, (B.chain n).Normal := chainB.symm ▸ chain_normal S₁
  have zfA := prior_W_modelOfZF A ordF p₀ topF hChainA hNormA ordA fixA
  have zfB := prior_W_modelOfZF B ordFJ (p₀,r₁) topB hChainB hNormB ordB fixB
  have codeG (g : group S) : (Δ (retype hA (A.context.supports.groupCode g))).val =
      (B.context.supports.groupCode (nativeGroupHom S X AC hΩK hU hK g)).val := by
    have he : retype hA (A.context.supports.groupCode g)=groupCode S g := Subtype.ext (gcodeA g)
    rw [he,gcodeB,nativeGroupHom_code]
  refine ⟨e,A,B,hA,hB,p₀,r₁,T,hCond,ordF,ordFJ,hr,hp,hp₀,hr₁,fixA,fixB,chainA,chainB,
    encA,encB,hu,tagA,tagB,codeG,nativeGroupHom_smul_product S X AC hΩK hU hK e hu,hT,zfA,zfB,?_⟩
  exact fun φ ρ => pairedLift_elementary T r₁ hCond F J hr ordF ordFJ φ ρ

theorem factored_elementary_models (F : Set HEAD) (J : Set TAIL)
    (gF : ExternalF C X.Q F) (gJ : ExternalF (V₁) (HIGH) J)
    (trace : GroundType C) (htrace : ∀ t : TAIL, code t∈trace.val ↔ t∈J) :
    letI := actualMulAction S X
    letI := actualMulAction S₁ X₁
    ∃ e : HEAD × TAIL ≃o Typed (X₁).Q.val,
    letI := pullbackAction (K:=group S₁) e
    ∃ A : Presentation HEAD (group S),
    ∃ B : Presentation (HEAD × TAIL) (group S₁),
    ∃ hA : A.carrier=C.ground,
    ∃ _hB : B.carrier=(V₁).ground,
    ∃ p₀ : HEAD, ∃ r₁ : TAIL,
    ∃ T : Transport A B,
    ∃ factorCode : ∀ p, (T.map (A.condition p)).val=B.enc (p,r₁),
    ∃ ordF : OrdinaryGeneric A F, ∃ ordFJ : OrdinaryGeneric B (F ×ˢ J),
    ∃ hJ : r₁∈J,
      p₀∈F ∧ code p₀=∅ ∧ code r₁=∅ ∧
      (∀ g : group S, g • p₀=p₀) ∧
      (∀ g : group S₁, g • (p₀,r₁)=(p₀,r₁)) ∧
      A.chain=chain S ∧ B.chain=chain S₁ ∧
      A.enc=code (Q:=X.Q.val) ∧
      B.enc=(fun w : HEAD × TAIL => code w.1∪code w.2) ∧
      (∀ p t, code (e (p,t))=code p∪code t) ∧
      (∀ n, (A.context.supports.indexCode n).val=KYFinalRank.natSet n) ∧
      (∀ n, (B.context.supports.indexCode n).val=KYFinalRank.natSet n) ∧
      (∀ x : A.Object, (T.map x).val=(Δ (retype hA x)).val) ∧
      ZFSyntax.WModelOfZF (WMem (V := A.codeGround.arena) (S := Generated A.chain) (F := F)) ∧
      ZFSyntax.WModelOfZF (WMem (V := B.codeGround.arena) (S := Generated B.chain) (F := F ×ˢ J)) ∧
      (∀ {n : ℕ} (φ : Formula n) (ρ : Fin n → actualWSet A F),
        realize (WMem (V := B.codeGround.arena) (S := Generated B.chain) (F := F ×ˢ J)) φ
          (fun i => pairedLift T r₁ factorCode F J hJ ordF ordFJ (ρ i)) ↔
        realize (WMem (V := A.codeGround.arena) (S := Generated A.chain) (F := F)) φ ρ) := by
  letI := actualMulAction S X
  letI := actualMulAction S₁ X₁
  obtain ⟨e,A,B,hA,hB,p₀,r₁,T,hCord,ordF,ordFJ,hr,hp,hp₀,hr₁,fixA,fixB,chainA,chainB,
    encA,encB,hu,tagA,tagB,_,_,hT,zfA,zfB,lift⟩ :=
    factored_elementary_models_diagonal S X AC hΩK hU hK F J gF gJ trace htrace
  exact ⟨e,A,B,hA,hB,p₀,r₁,T,hCord,ordF,ordFJ,hr,hp,hp₀,hr₁,fixA,fixB,chainA,chainB,
    encA,encB,hu,tagA,tagB,hT,zfA,zfB,lift⟩

#print axioms factored_elementary_models_diagonal
#print axioms factored_elementary_models

end KYGroundModel.PriorEastonPresentation
