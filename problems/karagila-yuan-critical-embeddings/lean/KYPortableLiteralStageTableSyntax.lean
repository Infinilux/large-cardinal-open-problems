import KYPortableLiteralRegularCutoffs

/-! First-order definitions of the literal stage table and cut set,
with arbitrary placements of the variables. The resulting statements
can be transported by the actual elementary ground embedding. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF
open KYGroundModel GroundDischarge GroundHS ZFSyntax FiniteRowTransfer
open PriorEastonStages (succCardAt cutoffAt regularAt)
open UltrapowerSentence (boundedEx)
open PortableCheck (nativePair_iff_pair)

set_option Elab.async false
set_option maxHeartbeats 380000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def exactSuccessorTableAt {n} (D K C : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 C.succ) (boundedEx D.succ (.ex
    ((pairAt 2 1 0).and (succCardAt K.succ.succ.succ 1 0)))))

theorem realize_exactSuccessorTableAt {n} (D K C : Fin n) (ρ : Fin n → A) :
    realize R (exactSuccessorTableAt D K C) ρ ↔
      ∀ z, R z (ρ C) ↔ ∃ a b, R a (ρ D) ∧ z=pair R M a b ∧ CodedSuccessorCard R M (ρ K) a b := by
  simp only [exactSuccessorTableAt,Axioms.realize_all,Axioms.realize_equiv,
    realize_model_boundedEx R,realize,realize_pairAt_any R M,realize_succCardAt_internal R M]
  refine forall_congr' (fun z => iff_congr Iff.rfl ?_)
  exact ⟨fun ⟨a,ha,b,e,hb⟩ => ⟨a,b,ha,e,hb⟩,fun ⟨a,b,ha,e,hb⟩ => ⟨a,ha,b,e,hb⟩⟩

theorem actual_successor_table_realizes_exact {n} (D K C : Fin n) (ρ : Fin n → A)
    (h : GraphOn R (ρ D) (ρ C))
    (exactRows : ∀ a b, Edge R (ρ C) a b ↔ R a (ρ D) ∧ CodedSuccessorCard R M (ρ K) a b) :
    realize R (exactSuccessorTableAt D K C) ρ := by
  apply (realize_exactSuccessorTableAt R M D K C ρ).2
  intro z
  constructor
  · intro hz
    obtain ⟨a,b,ha,he⟩ := h.entries z hz
    exact ⟨a,b,ha,(nativePair_iff_pair R M z a b).1 he,((exactRows a b).1 ⟨z,hz,he⟩).2⟩
  · rintro ⟨a,b,ha,rfl,hb⟩
    exact (literal_edge_iff_ordEdge R M (ρ C) a b).1 ((exactRows a b).2 ⟨ha,hb⟩)

def exactRegularCutoffsAt {n} (Ω K Cuts : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 Cuts.succ)
    ((Axioms.disj (.mem 0 K.succ) (.eq 0 K.succ)).and (cutoffAt Ω.succ 0)))

theorem realize_exactRegularCutoffsAt {n} (Ω K Cuts : Fin n) (ρ : Fin n → A) :
    realize R (exactRegularCutoffsAt Ω K Cuts) ρ ↔
      ExactRegularCutoffs R M (ρ Ω) (ρ K) (ρ Cuts) := by
  simp only [exactRegularCutoffsAt,ExactRegularCutoffs,Axioms.realize_all,Axioms.realize_equiv,
    Axioms.realize_disj,realize,realize_literalCutoff R M]
  rfl

#print axioms actual_successor_table_realizes_exact
#print axioms realize_exactRegularCutoffsAt
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

