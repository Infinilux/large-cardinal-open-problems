import KYPortableSourceEastonSize
import KYPortableTailShortRanges

/-! The exact old head condition pool belongs to the normal candidate
range. A condition uses a single old bounded five-coordinate box;
every one of its tuples is a target member; and then true old
κ-small closure applies twice (to conditions, and to the whole pool). -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS
open InternalAtomic.PortableEaston
open PortableCandidate (Certificate diagonalMap range_transitive)
open KYGroundModel.PortableMeasure (NamedChoice CompleteMeasure)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1300000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}
local notation "Tgt" => ChartTarget (K:=K) (U:=U) R
local notation "S" => (FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R)
local notation "Range" => (FiniteRowTransfer.Range R K U)
variable (C : Certificate R M K U)
local notation "N" => (chartTarget_ZF R M C)
local notation "j" => (diagonalMap R M C)

include M C in
theorem chart_member_pair {x y : A} (hx : Range x) (hy : Range y) :
    Range (pair R M x y) := by
  let x' : Tgt := ⟨x,hx⟩
  let y' : Tgt := ⟨y,hy⟩
  let inc := chartTarget_inclusion R M (K:=K) (U:=U)
  exact (inc.pair_map S R N M x' y') ▸ (pair S N x' y').property

theorem actual_source_chart_contains_old_condition_pool {D CT Cuts I : A}
    (src : ActualSource R M D CT Cuts K) (AC : NamedChoice R M)
    (hU : CompleteMeasure R M K U) (hStrong : CodedStrongLimit R M K)
    (seed : ChartIdentitySeed R M (K:=K) (U:=U) I)
    (hFix : ∀ x, R x K → (j x).val=x) : Range src.Q := by
  obtain ⟨J,hJ⟩ := ActualSource.condition_pool_injects_into_measured_cut R M src AC hU hStrong
  apply chart_contains_old_small_set R M C AC seed hFix hJ
  intro p hp
  obtain ⟨β,hβ,hBound⟩ := ActualSource.condition_tupleBound R M src hp
  have hβO := CodedOrdinal.member R M src.geometry.kappaInitial.1 hβ
  have hOrd (x : A) (hx : R x β) : Range x :=
    range_transitive R M K U (src.geometry.kappaInitial.1.1 x β hx hβ)
      (literalK R M seed).property
  have hSub : sub R p (finitePower R M 8 β) := by
    intro t ht
    obtain ⟨a,n,i,d,b,ha,hn,hi,hd,hb,rfl⟩ := hBound t ht
    exact tuple_mem_finitePower R M hβO.1 ha hn hi hd hb
  obtain ⟨f,hf⟩ := coded_inclusion R M hSub
  obtain ⟨γ,g,hγκ,hg⟩ := finitePower_injects_below_strongLimit R M 8 hStrong hβ
  have hg' := hg.sub_codomain R M (fun i hi => src.geometry.kappaInitial.1.1 i γ hi hγκ)
  obtain ⟨f',hf'⟩ := coded_compose R M hf hg'
  apply chart_contains_old_small_set R M C AC seed hFix hf'
  intro t ht
  obtain ⟨a,n,i,d,b,ha,hn,hi,hd,hb,rfl⟩ := hBound t ht
  exact chart_member_pair R M C (hOrd a ha)
    (chart_member_pair R M C (hOrd n hn)
      (chart_member_pair R M C (hOrd i hi)
        (chart_member_pair R M C (hOrd d hd) (hOrd b hb))))

#print axioms actual_source_chart_contains_old_condition_pool
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
