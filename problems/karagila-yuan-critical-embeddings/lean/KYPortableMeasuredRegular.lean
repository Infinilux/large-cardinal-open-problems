import KYSyntacticLiteralEastonStagePacks
import KYPortableCohenFreshPool
import KYPortableMeasureSyntax
import KYSyntacticMeasuredPreservation

/-! The real complete free measure yields tails and regularity in
the ground model itself.  Only the ground's own functions are used. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
open InternalLos InternalZF
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open PortableMeasure
open UltrapowerSentence (traceAt)
open CriticalSentenceParts (arrowAt)
open PriorEastonStages (regularAt cofinalGraphAt cardAt)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 2200000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def tailAt {n} (K b s : Fin n) : Formula n := traceAt K s (.mem b.succ 0)

theorem realize_tail {n} (K b s : Fin n) (ρ : Fin n → A) :
    realize R (tailAt K b s) ρ ↔ IsTrace R (ρ K) (ρ s) (fun i => R (ρ b) i) := by
  simp only [tailAt,realize_trace R,realize]
  rfl

theorem measured_large_tail {K U b : A} (m : CompleteMeasure R M K U)
    (hK : CodedInitial R M K) (hω : R (InternalOmega.omega R M) K) (hb : R b K) :
    Large R K U (fun i => R b i) := by
  let β := InternalOmega.succ R M b
  let test := fun j s => IsTrace R K s (fun i => i ≠ j)
  let code : Def R (fun p => ∃ j s, p=pair R M j s ∧ test j s) := by
    refine ⟨1,.ex (.ex ((pairAt 2 1 0).and (traceAt 3 0 (.not (.eq 0 2))))),fun _ => K,?_⟩
    intro p
    simp only [test,realize,realize_pairAt_any R M,realize_trace R]
    rfl
  obtain ⟨F,hF,hEnt⟩ := owned_graph_trace R M β U test code
  have hβ := PortableCohen.internal_initial_succ_closed R M hK hω hb
  have graph : Graph R M F β U := by
    refine ⟨?_,hEnt,?_⟩
    · intro j hj
      obtain ⟨s,hs,hs'⟩ := m.nonprincipal j (hK.1.1 j β hj hβ)
      exact ⟨s,hs,(hF j s).2 ⟨hj,hs,hs'⟩⟩
    · intro j s t hs ht
      exact ext R M s t (fun i => (((hF j s).1 hs).2.2 i).trans ((((hF j t).1 ht).2.2 i).symm))
  obtain ⟨c,hc,htrace⟩ := m.complete β hβ F graph
  let T := sep R M K (f := R b) ⟨1,.mem 1 0,fun _ => b,fun _ => Iff.rfl⟩
  have hT : IsTrace R K T (R b) := mem_sep R M _ _ 
  refine ⟨T,m.upward c hc T ⟨fun i hi => ((hT i).1 hi).1,?_⟩,hT⟩
  intro i hi
  obtain ⟨hiK,hiAll⟩ := (htrace i).1 hi
  refine (hT i).2 ⟨hiK,?_⟩
  rcases hK.1.2 b i hb hiK with e|h|h
  · have hI : R i β := (InternalOmega.mem_succ R M _ _).2 (.inl e.symm)
    obtain ⟨s,_,hS⟩ := graph.total i hI
    exact ((((hF i s).1 hS).2.2 i).1 (hiAll i hI s hS)).2 rfl |>.elim
  · exact h
  · have hI : R i β := (InternalOmega.mem_succ R M _ _).2 (.inr h)
    obtain ⟨s,_,hS⟩ := graph.total i hI
    exact ((((hF i s).1 hS).2.2 i).1 (hiAll i hI s hS)).2 rfl |>.elim

def tailsOfAt {n} (K f j s : Fin n) : Formula n :=
  .ex ((pairMemAt f.succ j.succ 0).and (tailAt K.succ 0 s.succ))

theorem realize_tailsOf {n} (K f j s : Fin n) (ρ : Fin n → A) :
    realize R (tailsOfAt K f j s) ρ ↔ ∃ b, edge R M (ρ f) (ρ j) b ∧ IsTrace R (ρ K) (ρ s) (R b) := by
  simp only [tailsOfAt,realize,realize_pairMemAt_any R M,realize_tail R,edge]
  rfl

theorem no_short_cofinal_owned_graph {K U α f : A}
    (m : CompleteMeasure R M K U) (hK : CodedInitial R M K)
    (hω : R (InternalOmega.omega R M) K) (hα : R α K) (g : Graph R M f α K)
    (co : ∀ i, R i K → ∃ j b, R j α ∧ R b K ∧ edge R M f j b ∧ (R i b ∨ i=b)) : False := by
  let pred := fun j s => ∃ b, edge R M f j b ∧ IsTrace R K s (R b)
  let d : Def R (fun p => ∃ j s, p=pair R M j s ∧ pred j s) := by
    refine ⟨2,.ex (.ex ((pairAt 2 1 0).and (tailsOfAt 3 4 1 0))),![K,f],?_⟩
    intro p
    simp only [pred,realize,realize_pairAt_any R M,realize_tailsOf R M]
    rfl
  obtain ⟨F,hF,hEnt⟩ := owned_graph_trace R M α U pred d
  have graph : Graph R M F α U := by
    refine ⟨?_,hEnt,?_⟩
    · intro j hj
      obtain ⟨b,hbK,hb⟩ := g.total j hj
      obtain ⟨s,hsU,hs⟩ := measured_large_tail R M m hK hω hbK
      exact ⟨s,hsU,(hF j s).2 ⟨hj,hsU,b,hb,hs⟩⟩
    · intro j s t hs ht
      obtain ⟨b,hb,hs'⟩ := ((hF j s).1 hs).2.2
      obtain ⟨c,hc,ht'⟩ := ((hF j t).1 ht).2.2
      have e := g.single j b c hb hc
      subst c
      exact ext R M s t (fun i => (hs' i).trans (ht' i).symm)
  obtain ⟨S,hS,hTrace⟩ := m.complete α hα F graph
  obtain ⟨i,hi⟩ := (m.proper.2 S hS).2
  obtain ⟨hiK,hi'⟩ := (hTrace i).1 hi
  obtain ⟨j,b,hj,hb,hfj,hOrder⟩ := co i hiK
  obtain ⟨s,_,hs⟩ := graph.total j hj
  obtain ⟨c,hfc,hs'⟩ := ((hF j s).1 hs).2.2
  have e := g.single j c b hfc hfj
  have hbi : R b i := e ▸ ((hs' i).1 (hi' j hj s hs)).2
  rcases hOrder with h|rfl
  · exact InternalOmega.not_self R M i ((CodedOrdinal.member R M hK.1 hiK).1 i b h hbi)
  · exact InternalOmega.not_self R M i hbi

theorem realize_cofinal_graph {n} (f α K : Fin n) (ρ : Fin n → A) :
    realize R (cofinalGraphAt f α K) ρ ↔ ∀ i, R i (ρ K) → ∃ j b,
      R j (ρ α) ∧ R b (ρ K) ∧ edge R M (ρ f) j b ∧ (R i b ∨ i=b) := by
  simp only [cofinalGraphAt,realize_model_boundedAll R,realize_model_boundedEx R,
    realize,realize_pairMemAt_any R M,Axioms.realize_disj,edge]
  constructor
  · rintro h i hi
    obtain ⟨j,hj,b,hb,hE,hO⟩ := h i hi
    exact ⟨j,b,hj,hb,hE,hO⟩
  · rintro h i hi
    obtain ⟨j,b,hj,hb,hE,hO⟩ := h i hi
    exact ⟨j,hj,b,hb,hE,hO⟩

theorem realizes_regular_of_measure {K U : A} (m : CompleteMeasure R M K U)
    (hK : CodedInitial R M K) (hω : R (InternalOmega.omega R M) K) :
    realize R (regularAt 0) (fun _ : Fin 1 => K) := by
  simp only [regularAt,realize,realize_cardAt_internal R M,realize_model_boundedAll R,
    realize_arrow R M,realize_cofinal_graph R M]
  exact ⟨hK,fun α hα ⟨f,hf,hco⟩ => no_short_cofinal_owned_graph R M m hK hω hα hf hco⟩

#print axioms measured_large_tail
#print axioms realizes_regular_of_measure
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
