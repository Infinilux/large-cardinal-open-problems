import KYPriorImageGraphCompose
import KYNameImageActionTransport
import KYGroundActionAdmission

/-! Applying the exact paired action data and source-owned projection,
the actual elementary lift is amenable in this same source W. -/
namespace KYGroundModel.ForcingTransfer.RelativeSeed
open Set GroundDischarge GroundHS GroundForcing GroundNameAction
open KYGroundModel.ActualPriorGroundCollapse
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYForcingNames KYForcingNames.Atomic
open KYGroundModel.PriorTailSlice
open UniformSupportChoice.ActualNameBridge (acceptable)
open KaragilaYuan.InternalLos
open KaragilaYuan.GroundUltrapower.Actual.PosetPresentation (OrdinaryGeneric actualWSet)
open KYFinalRank (ωSet)
open scoped Classical
set_option quotPrecheck false
universe u v w
variable {P R : Type u} {G : Type v} {L : Type w}
variable [Preorder P] [Preorder R] [Group G] [Group L] [MulAction G P] [MulAction L (P × R)]
variable {A : Presentation P G} {B : Presentation (P × R) L}

variable (T : Transport A B) (ι : G →* L)

theorem prior_smul_admitted (g : G) (x : Name P) (hx : A.codeGround.arena.admits x) :
    A.codeGround.arena.admits (g • x) :=
  canonicalGround_smul_admitted A.enc A.injective A.carrier A.transitive A.model g
    (A.context.actions.specialize A.codeGround A.enc A.chain A.context.supports g) x hx

/-- Global equivariance is also correct for unadmitted junk names: both
sides use the empty image exactly when the source is not admitted. -/
theorem prior_nameImage_smul
    (hCode : ∀ g : G, T.map (A.context.supports.groupCode g) = B.context.supports.groupCode (ι g))
    (g : G) (x : Name P) : T.nameImage (g • x) = ι g • T.nameImage x := by
  by_cases hx : A.codeGround.arena.admits x
  · obtain ⟨a,hag,ha⟩ := hx
    obtain ⟨b,hbg,hb⟩ := prior_smul_admitted g x ⟨a,hag,ha⟩
    exact T.nameImage_smul_of_codes g (ι g) (hCode g) ⟨a,hag⟩ ⟨b,hbg⟩ x ha hb
  · have hg : ¬ A.codeGround.arena.admits (g • x) := by
      intro hg
      exact hx (by simpa only [inv_smul_smul] using prior_smul_admitted g⁻¹ (g • x) hg)
    rw [Transport.nameImage,dite_eq_right hg,Transport.nameImage,dite_eq_right hx]
    apply Name.eq_iff_entries.2
    rw [Name.entries_smul,Name.entries_ofEntries,Set.image_empty]

theorem prior_slicedImage_smul (H : Set R)
    (hCode : ∀ g : G, T.map (A.context.supports.groupCode g) = B.context.supports.groupCode (ι g))
    (hAct : ∀ g : G, ∀ a : P × R, ι g • a = (g • a.1,a.2))
    (g : G) (x : Name P) :
    Name.tailSlice H (T.nameImage (g • x)) = g • Name.tailSlice H (T.nameImage x) := by
  rw [prior_nameImage_smul T ι hCode]
  change Name.tailSlice H (Name.relabel (fun q : P × R => ι g • q) (T.nameImage x)) =
    Name.relabel (fun p : P => g • p) (Name.tailSlice H (T.nameImage x))
  have he : (fun q : P × R => ι g • q) = Prod.map (fun p : P => g • p) id :=
    funext (hAct g)
  rw [he,Name.tailSlice_relabel]

theorem prior_slicedImage_hs (H : Set R)
    (hAct : ∀ g : G, ∀ a : P × R, ι g • a = (g • a.1,a.2))
    (hStage : ∀ n (g : G), g ∈ A.chain n → ι g ∈ B.chain n)
    {x : Name P} (hx : x ∈ A.Pool) :
    Name.HS (Generated A.chain) (Name.tailSlice H (T.nameImage x)) := by
  have hPull : ∀ U ∈ Generated B.chain, Subgroup.comap ι U ∈ Generated A.chain := by
    rintro U ⟨n,hn⟩
    exact ⟨n,by
      intro g hg
      exact hn (hStage n g hg)⟩
  have up : ∀ {S U : Subgroup G}, S ∈ Generated A.chain → S ≤ U → U ∈ Generated A.chain := by
    rintro S U ⟨n,hn⟩ hSU
    exact ⟨n,hn.trans hSU⟩
  exact Name.hs_tailSlice H ι (Generated A.chain) (Generated B.chain) hPull up hAct (T.mapsPool hx).2


/-- Exact transportation of incidence follows from the already proved
ground elementarity and the actual index/group code equalities. -/
theorem prior_block_transport_of_codes
    (indexCode : ∀ n, T.map (A.context.supports.indexCode n) = B.context.supports.indexCode n)
    (groupCode : ∀ g : G, T.map (A.context.supports.groupCode g) = B.context.supports.groupCode (ι g))
    (n : ℕ) (g : G) : g ∈ A.chain n ↔ ι g ∈ B.chain n := by
  let env := vec3 A.context.supports.incidence (A.context.supports.indexCode n) (A.context.supports.groupCode g)
  have h := (realize_pairMemAt A.codeGround A.model 0 1 2 env).symm.trans
    ((T.elementary (pairMemAt 0 1 2) env).trans
      (realize_pairMemAt B.codeGround B.model 0 1 2 (T.map ∘ env)))
  change ZFSet.pair (A.context.supports.indexCode n).val (A.context.supports.groupCode g).val ∈
    A.context.supports.incidence.val ↔
    ZFSet.pair (T.map (A.context.supports.indexCode n)).val (T.map (A.context.supports.groupCode g)).val ∈
      (T.map A.context.supports.incidence).val at h
  have ht : T.map A.context.supports.incidence = B.context.supports.incidence := T.parameters 8
  rw [indexCode n,groupCode g,ht] at h
  exact ((A.context.supports.incidence_correct n g).symm.trans h).trans
    (B.context.supports.incidence_correct n (ι g))

section Prior
variable {K Ω m : A.Object}
variable (AC : GroundWellOrdering A.codeGround)
variable (hΩ : Ω.val = ωSet) (hΩK : Ω.val ∈ K.val) (hm : NormalOn A.codeGround K m)
variable (targetCarrier : B.carrier = Set.range (collapse (M:=A.model) AC hΩ hΩK hm))
variable (params : ∀ i, (relativeJ (M:=A.model) AC hΩ hΩK hm (A.parameters i)).val = (B.parameters i).val)
local notation "T₀" => ofPriorCollapse AC hΩ hΩK hm targetCarrier params


/-- Over the prior collapse, both presentations use literal finite ordinal
indices. These are fixed because the literal measured ordinal contains ω. -/
theorem prior_literal_block_transport
    (srcIndex : ∀ n, (A.context.supports.indexCode n).val = KYFinalRank.natSet n)
    (tgtIndex : ∀ n, (B.context.supports.indexCode n).val = KYFinalRank.natSet n)
    (hK : K.val.IsOrdinal)
    (groupCode : ∀ g : G, ((T₀).map (A.context.supports.groupCode g)) = B.context.supports.groupCode (ι g))
    (n : ℕ) (g : G) : g ∈ A.chain n ↔ ι g ∈ B.chain n := by
  apply prior_block_transport_of_codes (T₀) ι _ groupCode n g
  intro k
  apply Subtype.ext
  have hn : KYFinalRank.natSet k ∈ Ω.val :=
    hΩ.symm ▸ (KYFinalRank.mem_ωSet _).2 ⟨k,rfl⟩
  have ho : (A.context.supports.indexCode k).val ∈ K.val :=
    (srcIndex k).symm ▸ hK.isTransitive.mem_trans hn hΩK
  exact (relativeJ_fixes_below (M:=A.model) AC hΩ hΩK hm hK (A.context.supports.indexCode k) ho).trans
    ((srcIndex k).trans (tgtIndex k).symm)

variable (r₁ : R)
variable (factorCode : ∀ p, ((ofPriorCollapse AC hΩ hΩK hm targetCarrier params).map (A.condition p)).val = B.enc (p,r₁))
variable (F : Set P) (J : Set R) (hr : r₁ ∈ J)
variable (gF : OrdinaryGeneric A F) (gFJ : OrdinaryGeneric B (F ×ˢ J))

set_option maxHeartbeats 1050000 in
theorem prior_amenable_from_owned_projection
    (projection : A.Object) (projectionFunc : Functional projection.val)
    (projectionExact : ∀ q p, ZFSet.pair (B.enc q) p ∈ projection.val ↔ q.2 ∈ J ∧ p = A.enc q.1)
    (top : P) (ht : top ∈ F) (hTop : ∀ g : G, g • top = top) (hChain : Antitone A.chain)
    (hCode : ∀ g : G, ((T₀).map (A.context.supports.groupCode g)) = B.context.supports.groupCode (ι g))
    (hAct : ∀ g : G, ∀ a : P × R, ι g • a = (g • a.1,a.2))
    (hStage : ∀ n (g : G), g ∈ A.chain n → ι g ∈ B.chain n) :
    Amenable (T₀) r₁ factorCode F J hr gF gFJ := by
  intro a
  let d := pairedLiftData (T₀) r₁ factorCode F J hr gF gFJ
  obtain ⟨τ,hτ,hval⟩ := (inW_iff_image A.codeGround.arena (Generated A.chain) F a.val).1 a.property
  obtain ⟨code,hcode,hDec⟩ := hτ.1
  let root : A.Object := ⟨code,hcode⟩
  obtain ⟨graph,_,_,hgraph,_,_,_⟩ := prior_imageGraph_and_slicedCodes AC hΩ hΩK hm targetCarrier params
    J projection root top projectionFunc projectionExact hDec
  let slice (x : Name P) := Name.tailSlice J ((T₀).nameImage x)
  have hAdm : A.codeGround.arena.admits (FirstOrder.imageGraphName top slice τ) :=
    ⟨graph.val,graph.property,hgraph⟩
  obtain ⟨g,hg,hG⟩ := FirstOrder.amenableOnDomain d A.codeGround.arena A.chain
    hChain rfl top ht hTop slice (fun _ => rfl)
    (prior_slicedImage_smul (T₀) ι J hCode hAct)
    (fun x hx => prior_slicedImage_hs (T₀) ι J hAct hStage hx)
    τ hτ hAdm
  refine ⟨⟨g,hg⟩,fun z => (hG z).trans ?_⟩
  change (∃ x : FirstOrder.values A.Pool F, x.val ∈ Name.val F τ ∧
      z = ZFSet.pair x.val (d.elementaryLift x).val) ↔
    ∃ x : actualWSet A F, x.val ∈ a.val ∧ z = ZFSet.pair x.val
      (pairedLift (T₀) r₁ factorCode F J hr gF gFJ x).val
  rw [hval]
  constructor
  · rintro ⟨x,hx,he⟩
    let y : actualWSet A F := ⟨x.val,
      (inW_iff_image A.codeGround.arena (Generated A.chain) F x.val).2 x.property⟩
    exact ⟨y,hx,he⟩
  · rintro ⟨x,hx,he⟩
    let y : FirstOrder.values A.Pool F := ⟨x.val,
      (inW_iff_image A.codeGround.arena (Generated A.chain) F x.val).1 x.property⟩
    exact ⟨y,hx,he⟩

end Prior

#print axioms prior_nameImage_smul
#print axioms prior_literal_block_transport
#print axioms prior_amenable_from_owned_projection
end KYGroundModel.ForcingTransfer.RelativeSeed
