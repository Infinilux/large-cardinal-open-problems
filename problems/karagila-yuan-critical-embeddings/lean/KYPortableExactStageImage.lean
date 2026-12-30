import KYPortableLiteralStageTableSyntax
import KYPortableStageTail
import KYSyntacticSeedMeasure
import KYSyntacticLiteralEastonSystem

/-! Transfer the exact stage set, successor table and cutoff set, including
their converses, along an elementary map of actual arbitrary models. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
open InternalLos InternalZF InternalSeed
open KYGroundModel GroundDischarge GroundHS ZFSyntax FiniteRowTransfer
open PriorEastonStages (activeAt inaccessibleAt)
open GroundOrbit (relabel realize_relabel)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1300000
universe u v
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S)

/-- The exact specifications, in the native membership language. -/
structure ExactStageTables (ω K D CT Cuts : A) : Prop where
  inaccessible : IsInaccessible R ω K
  stages : ∀ a, R a D ↔ R a K ∧ realize R (activeAt 1 0) (![a,ω] : Fin 2 → A)
  cofinal : Cofinal R D K
  successors : ∀ a L, Edge R CT a L ↔ R a D ∧ CodedSuccessorCard R M K a L
  cutoffs : ExactRegularCutoffs R M ω K Cuts

def exactActiveSetAt {n} (ω K D : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 D.succ) ((Formula.mem 0 K.succ).and (activeAt ω.succ 0)))

theorem realize_exactActiveSetAt {n} (ω K D : Fin n) (η : Fin n → A) :
    realize R (exactActiveSetAt ω K D) η ↔
    ∀ a, R a (η D) ↔ R a (η K) ∧ realize R (activeAt 1 0) (![a,η ω] : Fin 2 → A) := by
  simp only [exactActiveSetAt,Axioms.realize_all,Axioms.realize_equiv,realize]
  apply forall_congr'
  intro a
  let f : Fin 2 → Fin (n + 1) := ![0,ω.succ]
  have hCode : relabel f (activeAt 1 0) = activeAt ω.succ 0 := rfl
  have he : (extend a η) ∘ f = (![a,η ω] : Fin 2 → A) := by
    funext i
    fin_cases i <;> rfl
  rw [← hCode,realize_relabel,he]
  rfl

theorem exact_stage_tables_image {ω K D CT Cuts : A} (j : A → B) (he : Elementary R S j)
    (hGraph : GraphOn R D CT) (old : ExactStageTables R M ω K D CT Cuts) :
    ExactStageTables S N (j ω) (j K) (j D) (j CT) (j Cuts) := by
  constructor
  · have h := (he (inaccessibleAt (0 : Fin 2) 1) ![ω,K]).2 old.inaccessible
    have hEnv : j ∘ (![ω,K] : Fin 2 → A) = (![j ω,j K] : Fin 2 → B) := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv] at h
    exact h
  · have h := (he (exactActiveSetAt (0 : Fin 3) 1 2) ![ω,K,D]).2
      ((realize_exactActiveSetAt R 0 1 2 _).2 old.stages)
    exact (realize_exactActiveSetAt S 0 1 2 (j ∘ (![ω,K,D] : Fin 3 → A))).1 h
  · have h := (he (cofinalAt (0 : Fin 2) 1) ![D,K]).2 ((realize_cofinal R 0 1 _).2 old.cofinal)
    exact (realize_cofinal S 0 1 (j ∘ (![D,K] : Fin 2 → A))).1 h
  · have h := (he (exactSuccessorTableAt (0 : Fin 3) 1 2) ![D,K,CT]).2
      (actual_successor_table_realizes_exact R M 0 1 2 ![D,K,CT] hGraph old.successors)
    have h' := (realize_exactSuccessorTableAt S N 0 1 2 (j ∘ (![D,K,CT] : Fin 3 → A))).1 h
    intro a b
    refine (literal_edge_iff_ordEdge S N _ _ _).trans ?_
    refine (h' (pair S N a b)).trans ?_
    constructor
    · rintro ⟨x,y,hx,e,hy⟩
      obtain ⟨rfl,rfl⟩ := pair_inj S N e
      exact ⟨hx,hy⟩
    · rintro ⟨ha,hb⟩
      exact ⟨a,b,ha,rfl,hb⟩
  · have h := (he (exactRegularCutoffsAt (0 : Fin 3) 1 2) ![ω,K,Cuts]).2
      ((realize_exactRegularCutoffsAt R M 0 1 2 _).2 old.cutoffs)
    exact (realize_exactRegularCutoffsAt S N 0 1 2 (j ∘ (![ω,K,Cuts] : Fin 3 → A))).1 h

/-- The literal critical ordinal is an actual target cutoff but not an active
stage, provided that the ordinary Mahlo calculation has been verified there. -/
theorem ExactStageTables.critical_cut_not_active {ω K D CT Cuts k : A}
    (data : ExactStageTables R M ω K D CT Cuts) (under : R k K)
    (hInacc : IsInaccessible R ω k)
    (hNotActive : ¬ realize R (activeAt 1 0) (![k,ω] : Fin 2 → A)) :
    R k Cuts ∧ ¬ R k D := by
  have hReg := (realize_literalRegular R M 1 (![ω,k] : Fin 2 → A)).1 hInacc.2.1
  exact ⟨(data.cutoffs k).2 ⟨.inl under,.inr hInacc.1,hReg⟩,
    fun h => hNotActive ((data.stages k).1 h).2⟩

#print axioms exact_stage_tables_image
#print axioms ExactStageTables.critical_cut_not_active
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

