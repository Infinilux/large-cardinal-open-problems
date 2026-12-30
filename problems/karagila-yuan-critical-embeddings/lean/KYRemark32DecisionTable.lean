import KYSyntacticCollapseDecisionRecursion
import KYPortableBucketSequence

/-! Short decision tables in an arbitrary ground model. The earlier
closed-condition recursion applies to the existential assertion that a
condition decides some value, not just a binary truth value. The actual
decided values are then collected by internal Replacement. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open GroundOrbit (relabel realize_relabel)
open InternalSeed (FunctionCode Edge)
open PortableCohen (existsUnique_graph_root)
set_option Elab.async false
set_option maxHeartbeats 1200000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def ValueDecision {n} (χ : Formula (n+3)) (ρ : Fin n → A) (i p b : A) : Prop :=
  realize R χ (extend b (extend p (extend i ρ)))

theorem someDecision_iff {n} (χ : Formula (n+3)) (ρ : Fin n → A) (i p : A) :
    BinaryDecision R (.ex χ) ρ i p ↔ ∃ b, ValueDecision R χ ρ i p b := Iff.rfl

def decisionRowAt {n} (χ : Formula (n+3)) : Formula (n+3) :=
  .ex ((relabel (extend (0 : Fin (n+4)) (extend 3 (extend 2
    (fun j : Fin n => j.succ.succ.succ.succ)))) χ).and (pairAt 1 2 0))

theorem realize_decisionRowAt {n} (χ : Formula (n+3)) (ρ : Fin n → A) (i p w : A) :
    realize R (decisionRowAt χ) (extend w (extend i (extend p ρ))) ↔
      ∃ b, ValueDecision R χ ρ i p b ∧ w=pair R M i b := by
  simp only [decisionRowAt,ValueDecision,realize,realize_relabel,realize_pairAt_any R M]
  apply exists_congr
  intro b
  have e : (extend b (extend w (extend i (extend p ρ)))) ∘
        (extend (0 : Fin (n+4)) (extend 3 (extend 2 (fun j : Fin n => j.succ.succ.succ.succ)))) =
      extend b (extend p (extend i ρ)) := by
    funext j
    refine Fin.cases rfl (fun k => ?_) j
    refine Fin.cases rfl (fun l => ?_) k
    exact Fin.cases rfl (fun _ => rfl) l
  rw [e]
  rfl

theorem exists_owned_decisionTable {n} (χ : Formula (n+3)) (ρ : Fin n → A) {μ p : A}
    (total : ∀ i, R i μ → ∃! b, ValueDecision R χ ρ i p b) :
    ∃ L, ∀ w, R w L ↔ ∃ i b, R i μ ∧ ValueDecision R χ ρ i p b ∧ w=pair R M i b := by
  have unique (i : A) (hi : R i μ) :
      ∃! w, realize R (decisionRowAt χ) (extend w (extend i (extend p ρ))) := by
    obtain ⟨b,hb,hu⟩ := total i hi
    refine ⟨_,(realize_decisionRowAt R M χ ρ i p _).2 ⟨b,hb,rfl⟩,?_⟩
    intro w hw
    obtain ⟨b',hb',e⟩ := (realize_decisionRowAt R M χ ρ i p w).1 hw
    exact e.trans (congrArg (pair R M i) (hu b' hb'))
  obtain ⟨L,hL,_⟩ := existsUnique_graph_root R M (decisionRowAt χ) (extend p ρ) μ unique
  refine ⟨L,fun w => (hL w).trans ⟨?_,?_⟩⟩
  · rintro ⟨i,hi,h⟩
    obtain ⟨b,hb,e⟩ := (realize_decisionRowAt R M χ ρ i p w).1 h
    exact ⟨i,b,hi,hb,e⟩
  · rintro ⟨i,b,hi,hb,e⟩
    exact ⟨i,hi,(realize_decisionRowAt R M χ ρ i p w).2 ⟨b,hb,e⟩⟩

theorem owned_short_decisionTable_dense {n} (χ : Formula (n+3)) (ρ : Fin n → A)
    {μ Q T p : A} (hμ : CodedOrdinal R μ) (hp : R p Q)
    (hW : SetWF R Q (ordEdge R M T)) (hT : OrderLinear R M Q T)
    (closed : CodedClosedThrough R M μ Q)
    (decide : ∀ i r, R i μ → R r Q → ∃ q b, R q Q ∧ sub R r q ∧ ValueDecision R χ ρ i q b)
    (mono : ∀ i r q b, R i μ → R r Q → R q Q → sub R r q →
      ValueDecision R χ ρ i r b → ValueDecision R χ ρ i q b)
    (unique : ∀ i q b c, R i μ → R q Q → ValueDecision R χ ρ i q b → ValueDecision R χ ρ i q c → b=c) :
    ∃ q L, R q Q ∧ sub R p q ∧
      FunctionCode R M L μ (sUnion R M (sUnion R M L)) ∧
      ∀ i b, Edge R M L i b ↔ R i μ ∧ ValueDecision R χ ρ i q b := by
  obtain ⟨q,hq,hpq,hAll⟩ := internal_closed_decide_all R M (.ex χ) ρ hμ hp hW hT closed
    (fun i r hi hr => by
      obtain ⟨q,b,hq,hqr,hb⟩ := decide i r hi hr
      exact ⟨q,hq,hqr,(someDecision_iff R χ ρ i q).2 ⟨b,hb⟩⟩)
    (fun i r q hi hr hq hrq hd => by
      obtain ⟨b,hb⟩ := (someDecision_iff R χ ρ i r).1 hd
      exact (someDecision_iff R χ ρ i q).2 ⟨b,mono i r q b hi hr hq hrq hb⟩)
  have total (i : A) (hi : R i μ) : ∃! b, ValueDecision R χ ρ i q b := by
    obtain ⟨b,hb⟩ := (someDecision_iff R χ ρ i q).1 (hAll i hi)
    exact ⟨b,hb,fun c hc => unique i q c b hi hq hc hb⟩
  obtain ⟨L,hL⟩ := exists_owned_decisionTable R M χ ρ total
  have edge (i b : A) : Edge R M L i b ↔ R i μ ∧ ValueDecision R χ ρ i q b := by
    change R (pair R M i b) L ↔ _
    rw [hL]
    constructor
    · rintro ⟨i',b',hi,hb,h⟩
      obtain ⟨rfl,rfl⟩ := pair_inj R M h
      exact ⟨hi,hb⟩
    · exact fun ⟨hi,hb⟩ => ⟨i,b,hi,hb,rfl⟩
  have bound (i b : A) (he : Edge R M L i b) : R b (sUnion R M (sUnion R M L)) := by
    exact (mem_sUnion R M _ _).2 ⟨upair R M i b,
      (mem_sUnion R M _ _).2 ⟨pair R M i b,he,(mem_upair R M _ _ _).2 (Or.inr rfl)⟩,
      (mem_upair R M _ _ _).2 (Or.inr rfl)⟩
  refine ⟨q,L,hq,hpq,⟨?_,?_,?_⟩,edge⟩
  · intro i hi
    obtain ⟨b,hb,_⟩ := total i hi
    have he := (edge i b).2 ⟨hi,hb⟩
    exact ⟨b,bound i b he,he⟩
  · intro w hw
    obtain ⟨i,b,hi,hb,e⟩ := (hL w).1 hw
    exact ⟨i,b,hi,bound i b ((edge i b).2 ⟨hi,hb⟩),e⟩
  · intro i b c hb hc
    exact unique i q b c ((edge i b).1 hb).1 hq ((edge i b).1 hb).2 ((edge i c).1 hc).2

#print axioms exists_owned_decisionTable
#print axioms owned_short_decisionTable_dense
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
