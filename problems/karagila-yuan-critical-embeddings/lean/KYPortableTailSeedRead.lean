import KYPortableCandidateLos
import KYSyntacticSeedMeasure
import KYSyntacticEndExtension

/-! Interpretation of actual old representative codes by evaluating
their elementary images at the normal ultrapower's literal identity
seed. The normality-to-literal-seed bridge is separate. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS
open InternalSeed (Edge FunctionCode)
open PortableCandidate (Certificate Value repCode repCode_edge repCollapse repCollapse_value value_unique
  value_owned value_in_range owned_is_repCode diagonalMap collapseMap collapseMap_bijective
  collapseMap_mem collapseMap_diagonal diagonal_elementary_native)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1400000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}

abbrev ChartTarget := Subtype (FiniteRowTransfer.Range R K U)
local notation "Tgt" => ChartTarget (K:=K) (U:=U) R
local notation "S" => (FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R)

theorem chartTarget_ZF (C : Certificate R M K U) : WModelOfZF S := by
  intro φ hφ
  have h := (diagonal_elementary_native R M C φ Axioms.emptyEnv).2 (M φ hφ)
  have e : diagonalMap R M C ∘ Axioms.emptyEnv = Axioms.emptyEnv :=
    funext (fun i => i.elim0)
  rw [e] at h
  exact h

def chartTarget_inclusion : EndExtension S R where
  map := ⟨Subtype.val,Subtype.val_injective⟩
  mem_iff _ _ := Iff.rfl
  lift_member y z h := ⟨⟨z,PortableCandidate.range_transitive R M K U h y.property⟩,h,rfl⟩

structure ChartIdentitySeed (F : A) : Prop where
  graph : FunctionCode R M F K K
  row : ∀ i, R i K → Edge R M F i i
  value : Value R M K U F K

/-- The target has literal K and every element of K, even when the
old model has externally ill-founded membership. -/
def literalK {F : A} (seed : ChartIdentitySeed R M (K:=K) (U:=U) F) : Tgt :=
  ⟨K,value_in_range R M seed.value⟩

/-- In the target, evaluating j(f) at the literal normal seed reads
the actual chart value of f. Exact Kuratowski membership is obtained by
the finite-formula Łoś theorem and the actual chart collapse. -/
theorem chart_edge_at_identity_seed (C : Certificate R M K U)
    {F f y : A} (seed : ChartIdentitySeed R M (K:=K) (U:=U) F)
    (hy : Value R M K U f y) :
    Edge S (chartTarget_ZF R M C) (diagonalMap R M C f) (literalK R M seed)
      (⟨y,value_in_range R M hy⟩ : Tgt) := by
  obtain ⟨idx,hidx⟩ := owned_is_repCode R M (value_owned R M seed.value)
  obtain ⟨val,hval⟩ := owned_is_repCode R M (value_owned R M hy)
  let base := sourceClosure R M K (actual_internal_rank_bounds R M)
  let μ := PortableCandidate.measure R M C.proper
  let cf := IFun.constant (data R M K) f
  let ρ : Fin 3 → Representative R M K := ![cf,idx,val]
  let φ : Formula 3 := pairMemAt 0 1 2
  have hTrace (i : Index R K) : evSet R φ ρ i := by
    have hi : i.val = idx.val i := (repCode_edge R M idx i i.val).1
      (hidx.symm ▸ seed.row i.val i.property)
    have hv := (repCode_edge R M val i (val.val i)).2 rfl
    have h : Edge R M f i.val (val.val i) := hval ▸ hv
    apply (realize_pairMemAt_any R M 0 1 2 (atIndex ρ i)).2
    change Edge R M f (idx.val i) (val.val i)
    exact hi ▸ h
  have hLarge : μ.Large (evSet R φ ρ) :=
    μ.upwards (data R M K).wholeOK (base.separation φ ρ) (fun i _ => hTrace i) μ.whole
  have hUltra := (los base μ (PortableCandidate.literal_uChoice R M C)
    (InternalOmega.zero R M) φ ρ).2 hLarge
  have h := (realize_of_bijective_mem_map (collapseMap R M C) (collapseMap_bijective R M C)
    (collapseMap_mem R M C) φ (InternalLos.classOf base μ ∘ ρ)).2 hUltra
  have ei : repCollapse R M C idx = literalK R M seed :=
    Subtype.ext (value_unique R M C (repCollapse_value R M C idx) (hidx.symm ▸ seed.value))
  have ev : repCollapse R M C val = (⟨y,value_in_range R M hy⟩ : Tgt) :=
    Subtype.ext (value_unique R M C (repCollapse_value R M C val) (hval.symm ▸ hy))
  have ec : collapseMap R M C (InternalLos.classOf base μ cf) = diagonalMap R M C f :=
    collapseMap_diagonal R M C f
  have hEdge := (realize_pairMemAt_any S (chartTarget_ZF R M C) 0 1 2 _).1 h
  change Edge S (chartTarget_ZF R M C) (collapseMap R M C (InternalLos.classOf base μ cf))
    (repCollapse R M C idx) (repCollapse R M C val) at hEdge
  rw [ec,ei,ev] at hEdge
  exact hEdge

#print axioms chartTarget_ZF
#print axioms chart_edge_at_identity_seed
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
