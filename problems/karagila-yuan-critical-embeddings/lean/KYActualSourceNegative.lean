
import KYActualSymmetricModels
import KYLiteralNegativeEndpoint
import KYCanonicalNameConstruction

/-! One same-source negative statement for all sets coding embeddings.
The source presentation, row codes and support chain are the actual
ones used by the positive lift; neither an outside embedding nor an
alternate model/context is a parameter. -/
namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
open Cardinal Filter Set
open KaragilaYuan KaragilaYuan.GroundUltrapower
open GroundConditions GroundRows ActionPresentation
open KYForcingNames KYGroundModel KYGroundModel.GroundForcing
open KYGroundModel.ForcingTransfer
open KYFinalRank
open scoped FirstOrder Classical

universe u

/-- The exact literal graph supplies totality, functioning and
elementarity. The last field speaks only about finite parameter lists
linked by the graph, not about a separately given map. -/
structure ElementarySetGraph (X Y : Set ZFSet.{u}) (g : ZFSet.{u}) : Prop where
  entries : ∀ z∈g, ∃ (x : X) (y : Y), z=ZFSet.pair x.val y.val
  total : ∀ x : X, ∃ y : Y, ZFSet.pair x.val y.val∈g
  single : ∀ (x : X) (y v : Y), ZFSet.pair x.val y.val∈g → ZFSet.pair x.val v.val∈g → y=v
  elementary : ∀ {n : ℕ} (φ : InternalLos.Formula n) (xs : Fin n → X) (ys : Fin n → Y),
    (∀ i, ZFSet.pair (xs i).val (ys i).val∈g) →
    (InternalLos.realize PartMem φ ys ↔ InternalLos.realize PartMem φ xs)

theorem ElementarySetGraph.exists_representedEmbedding
     {X Y : Set ZFSet.{u}} {g : ZFSet.{u}} (hg : ElementarySetGraph X Y g) :
    ∃ e : X ↪ₑ[memLanguage] Y, RepresentsElementaryGraph e g := by
  let f (x : X) : Y := (hg.total x).choose
  have hf (x : X) : ZFSet.pair x.val (f x).val∈g := (hg.total x).choose_spec
  let e := MembershipLanguage.elementaryEmbedding f
    (fun φ xs => hg.elementary φ xs (f ∘ xs) (fun i => hf (xs i)))
  refine ⟨e,?_⟩
  intro x v
  constructor
  · intro hv
    obtain ⟨x',v',he⟩ := hg.entries _ hv
    obtain ⟨hx,hy⟩ := ZFSet.pair_injective he
    have hx' : x=x' := Subtype.ext hx
    have hF : v'=f x := hg.single x v' (f x) (by rw [←hy]; exact hv) (hf x)
    exact hy.trans (congrArg Subtype.val hF)
  · intro h
    rw [h]
    exact hf x

/-- Exact critical-point behavior as facts about graph entries. -/
def RankCriticalGraph (W : Set ZFSet.{u}) (κ : Ordinal.{u})
    (N : Set ZFSet.{u}) (g : ZFSet.{u}) : Prop :=
  ElementarySetGraph (rankPart W κ) N g ∧
  (∀ β<κ, ZFSet.pair β.toZFSet β.toZFSet∈g) ∧
  ∃ v, v≠κ.toZFSet ∧ ZFSet.pair κ.toZFSet v∈g

variable {κ : Cardinal.{u}}
local notation "Head" => GroundCondition κ
local notation "src" => (actualSource (κ := κ))

/-- For the actual source, all W-coded graphs are ruled out at once;
the target need not itself be in W for this stronger version. The only
forcing input is the ordinary external head generic over actualSource. -/
theorem actualSource_no_closed_transitive_target_for_W_graph
    (U : Ultrafilter κ.ord.ToType) (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (normal : PressingDown U)
    (F : Set Head) (gF : OrdinaryGeneric src F) :
    let W := actualWSet src F
    ∀ (N : Set ZFSet.{u}), TransitivePart N →
      ∀ g∈W, RankCriticalGraph W κ.ord N g → ¬ RelativeCountablyClosed W N := by
  intro W N hN g hg hcrit
  let A := src
  obtain ⟨helem,hfix,hmov⟩ := hcrit
  obtain ⟨e,he⟩ := helem.exists_representedEmbedding
  have fix (b : rankPart W κ.ord) (β : Ordinal.{u}) (hβ : β<κ.ord)
      (hb : b.val=β.toZFSet) : (e b).val=b.val := by
    have h := hfix β hβ
    rw [←hb] at h
    exact ((he b b.val).mp h).symm
  have ht : (sourceTop (κ := κ))∈F := by
    obtain ⟨p,hp⟩ := gF.nonempty
    exact gF.up hp (sourceTop_greatest p)
  have htop (s : FullRows κ) : s • (sourceTop (κ := κ))=sourceTop :=
    KYCohenNames.smul_top sourceWidth sourceCutoffPositive s
  have checkκ : A.codeGround.arena.admits (Name.check sourceTop κ.ord.toZFSet) :=
    CanonicalDecoder.Construction.admitted_in_full_ground
      conditionCode conditionCode_injective sourceTransitive _
  let K : rankPart W κ.ord :=
    ⟨κ.ord.toZFSet,ordinal_rankPart A.codeGround.arena (Allowed κ) ht htop le_rfl checkκ⟩
  obtain ⟨v,hv,hpair⟩ := hmov
  have hm : (e K).val≠K.val :=
    fun bad => hv (((he K v).mp hpair).trans bad)
  have groupInj : Function.Injective (A.context.supports.groupCode) :=
    fun g h heq => rowCode_injective (congrArg Subtype.val heq)
  exact literal_negative_of_W_coded_normal_measure U hκ hc nonnull normal
    A.carrier A.transitive A.model A.context groupInj
    F gF.nonempty gF.up gF.directed gF.meet N hN e fix ⟨K,rfl,hm⟩ g hg he

/-- All the witnesses are actual sets of this one symmetric source
model. There is no separately fixed metatheoretic embedding. -/
theorem actualSource_no_W_coded_rankCritical_closed_embedding
    (U : Ultrafilter κ.ord.ToType) (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (normal : PressingDown U)
    (F : Set Head) (gF : OrdinaryGeneric src F) :
    let W := actualWSet src F
    ¬ ∃ T∈W, ∃ g∈W, T.IsTransitive ∧ RankCriticalGraph W κ.ord (T : Set ZFSet.{u}) g ∧
      RelativeCountablyClosed W (T : Set ZFSet.{u}) := by
  intro W he
  obtain ⟨T,_,g,hg,hT,hcrit,hclosed⟩ := he
  exact actualSource_no_closed_transitive_target_for_W_graph U hκ hc nonnull normal F gF
    (T : Set ZFSet.{u}) (fun _ _ ha hb => hT.mem_trans ha hb) g hg hcrit hclosed

#print axioms ElementarySetGraph.exists_representedEmbedding
#print axioms actualSource_no_closed_transitive_target_for_W_graph
#print axioms actualSource_no_W_coded_rankCritical_closed_embedding

end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation

