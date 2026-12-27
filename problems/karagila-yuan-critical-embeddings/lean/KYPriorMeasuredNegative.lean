import KYPriorActualRowObstruction
import KYPriorMeasuredCofinality
import KYActualSourceNegative

set_option maxHeartbeats 1200000
set_option Elab.async false

/-! The proper-prior version of the exact universally quantified W
negative endpoint. The native (not resized) group defines the W in
the statement; resizing only reuses the existing orbit proof. -/
namespace KYGroundModel.PriorMeasuredNegative

open KYForcingNames GroundDischarge GroundHS
open PriorEastonConditions PriorEastonStages PriorEastonForcingCodes
open PriorEastonAssembly (StageData bits)
open PriorEastonSupport (FixesBelow natTag)
open PriorEastonRowAction PriorEastonTruthContext PriorMeasuredCofinality
open PriorActualRowObstruction SmallSupportBridge
open PriorGroundUltrapower GroundForcing
open UltrapowerSentence (NormalOn)
open KaragilaYuan.GroundUltrapower.Actual.PosetPresentation (RankCriticalGraph)
open KYFinalRank
open FirstOrder
open scoped FirstOrder Classical KYGroundModel.SmallSupportBridge
noncomputable section
universe u v
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C
variable {Q : GroundType C}
local notation "ℙ" => Typed Q.val
variable {A Ω K L R U : GroundType C}
variable {G : Type v} [Group G] [MulAction G (Typed Q.val)] [Small.{u} G]

/-- Every actual W-coded rank-critical embedding into a transitive
target fails the required row closure. No separately chosen elementary
map, high ordinal, or countable choice sequence appears in the statement. -/
theorem no_rowClosed_all_native_graphs
    (hΩ : Ω.val=ωSet) (hK : Inaccessible C Ω K) (AC : GroundWellOrdering C)
    (hU : NormalOn C K U) (stages : StageData C Ω K A L R)
    (pool : ∀ p : T, p.val∈Q.val ↔ Condition C p A Ω L (bits C M) R)
    (S : LiteralAction C M G (Q:=Q) A Ω L R)
    (H : ℕ → Subgroup G) (hH : Antitone H) (hNorm : ∀ n, (H n).Normal)
    (prefixExact : ∀ m (g : G), g∈H m ↔ FixesBelow C (S.codeOf g) (natTag C hΩ m))
    (Ctx : Context (codeGround C Q) (code (Q:=Q.val)) H)
    (groupInj : Function.Injective Ctx.supports.groupCode)
    (F : Set ℙ) (extF : ExternalF C Q F) :
    let W : Set ZFSet.{u} := {x | InW (codeGround C Q).arena (Generated H) F x}
    ∀ (N : Set ZFSet.{u}), TransitivePart N →
      ∀ g∈W, RankCriticalGraph W K.val.rank N g → ¬ RelativeRowClosed W N := by
  intro W N hN g hg hCrit
  let V := (codeGround C Q).arena
  let Ws := EvalW V (smallH H) F
  have eq : Ws=W := by
    ext x
    exact inW_iff_small V H F x
  have hg' : g∈Ws := eq.symm ▸ hg
  have hCrit' : RankCriticalGraph Ws K.val.rank N g := eq.symm ▸ hCrit
  obtain ⟨helem,hfix,hmove⟩ := hCrit'
  obtain ⟨e,hgraph⟩ := helem.exists_representedEmbedding
  have fix (x : rankPart Ws K.val.rank) (β : Ordinal.{u}) (hβ : β<K.val.rank)
      (hx : x.val=β.toZFSet) : (e x).val=x.val := by
    have h := hfix β hβ
    rw [←hx] at h
    exact ((hgraph x x.val).mp h).symm
  have move (x : rankPart Ws K.val.rank) (hx : x.val=K.val) : (e x).val≠x.val := by
    obtain ⟨y,hy,hy'⟩ := hmove
    have eq' : x.val=K.val.rank.toZFSet := hx.trans hK.2.1.1.1.toZFSet_rank_eq.symm
    rw [←eq'] at hy'
    exact fun h => hy (((hgraph x y).mp hy').trans (h.trans eq'))
  obtain ⟨E,⟨r,hr,hroot⟩,hHS,hVal⟩ := hg'
  let root : T := ⟨r,hr⟩
  have hgRep : RepresentsElementaryGraph e (Name.val F E) := hVal.symm ▸ hgraph
  obtain ⟨top,_,hTop,fixedTop⟩ := exists_native_top C M hΩ stages pool S
  have hCof := active_cofinal_of_relative_measure C M AC hΩ hK.1 hU hK stages
  have hNo := prior_no_rowClosed_of_critical_graph C M hΩ hK stages hCof pool S H hH hNorm
    prefixExact Ctx groupInj top hTop fixedTop F extF N hN e fix move root E hroot
      ((hs_iff_small H E).mp hHS) hgRep
  exact eq ▸ hNo

#print axioms no_rowClosed_all_native_graphs

end
end KYGroundModel.PriorMeasuredNegative
