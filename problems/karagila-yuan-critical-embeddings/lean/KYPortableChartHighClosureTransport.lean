import KYPortableActualHighClosure
import KYPortableTailShortRanges
import KYSyntacticCodedGraphTransport

/-! Transport the actual target high-tail prefix closure to the source
where its long dense-enumeration recursion is performed. The previous
short-history theorem is used on the actual *source-coded* history,
so this does not assume source histories are offered by the target. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS
open InternalSeed (Edge FunctionCode)
open PortableCandidate (Certificate diagonalMap range_transitive)
open KYGroundModel.PortableMeasure (NamedChoice Graph)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1400000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}
local notation "Tgt" => ChartTarget (K:=K) (U:=U) R
local notation "S" => (FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R)
local notation "Range" => (FiniteRowTransfer.Range R K U)
variable (C : Certificate R M K U)
local notation "N" => (chartTarget_ZF R M C)
local notation "j" => (diagonalMap R M C)

theorem chart_source_prefixClosure {I Θ B : A} {Θt T : Tgt}
    (AC : NamedChoice R M) (seed : ChartIdentitySeed R M (K:=K) (U:=U) I)
    (hFix : ∀ x, R x K → (j x).val=x)
    (hΘ : CodedSuccessorCard R M B K Θ) (hΘt : Θt.val=Θ)
    (targetClosed : CodedPrefixClosure S N Θt T) :
    CodedPrefixClosure R M Θ T.val := by
  let inc := chartTarget_inclusion R M (K:=K) (U:=U)
  intro a F ha hF hDesc
  have hOps (i y : A) (he : Edge R M F i y) : R i a ∧ R y T.val := by
    obtain ⟨i',y',hi,hy,e⟩ := hF.entries _ he
    obtain ⟨rfl,rfl⟩ := pair_inj R M e
    exact ⟨hi,hy⟩
  have haOwned := chart_contains_every_ordinal_below_source_κsucc R M C AC seed hFix hΘ a ha
  have hFOwned := chart_contains_old_short_history R M C AC seed hFix hΘ ha hF
    (fun i y _ he => range_transitive R M K U (hOps i y he).2 T.property)
  let at' : Tgt := ⟨a,haOwned⟩
  let ft' : Tgt := ⟨F,hFOwned⟩
  have hFt : FunctionCode S N ft' at' T := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      obtain ⟨y,hy,e⟩ := hF.total i.val hi
      let y' : Tgt := ⟨y,range_transitive R M K U hy T.property⟩
      have hy' : S y' T := hy
      exact ⟨y',hy',(inc.edge_iff S R N M ft' i y').1 e⟩
    · intro p hp
      obtain ⟨i,y,hi,hy,e⟩ := hF.entries p.val hp
      let i' : Tgt := ⟨i,range_transitive R M K U hi at'.property⟩
      let y' : Tgt := ⟨y,range_transitive R M K U hy T.property⟩
      have e' : p=pair S N i' y' := inc.map.injective (e.trans (inc.pair_map S R N M i' y').symm)
      exact ⟨i',y',hi,hy,e'⟩
    · intro i y z ey ez
      exact Subtype.ext (hF.single _ _ _ ((inc.edge_iff S R N M ft' i y).2 ey)
        ((inc.edge_iff S R N M ft' i z).2 ez))
  have hDesct : CodedDescending S N T at' ft' := by
    intro i j' p q hi hj hij hp hq ep eq
    exact (inc.sub_iff S R p q).1 (hDesc i.val j'.val p.val q.val hi hj hij hp hq
      ((inc.edge_iff S R N M ft' i p).2 ep) ((inc.edge_iff S R N M ft' j' q).2 eq))
  have hat : S at' Θt := by
    change R a Θt.val
    rw [hΘt]
    exact ha
  obtain ⟨q,hq,hBelow⟩ := targetClosed at' ft' hat hFt hDesct
  refine ⟨q.val,hq,?_⟩
  intro p hp hP
  obtain ⟨i,he⟩ := hP
  let p' : Tgt := ⟨p,range_transitive R M K U hp T.property⟩
  let i' : Tgt := ⟨i,range_transitive R M K U (hOps i p he).1 at'.property⟩
  have hE := (inc.edge_iff S R N M ft' i' p').1 he
  exact (inc.sub_iff S R p' q).2 (hBelow p' hp ⟨i',hE⟩)

#print axioms chart_source_prefixClosure
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
