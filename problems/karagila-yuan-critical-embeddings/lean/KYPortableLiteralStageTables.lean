import KYSyntacticHartogs
import KYSyntacticRankedCollection
import KYSyntacticCollapseCardinalArithmetic
import KYSyntacticLiteralEastonStagePacks
import KYPortableCheckHS

/-! Actual same-model successor lookup and regular cutoff objects for
the original Easton construction. No external ordinal well-order. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF
open KYGroundModel GroundDischarge GroundHS ZFSyntax FiniteRowTransfer
open PriorEastonStages (strongLimitAt cardAt bijAt regularAt cutoffAt successorOutput activeAt inaccessibleAt)
open KYGroundModel.PortableMeasure (replace_range)
open PortableCheck (nativePair_iff_pair)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 170000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem coded_successor_unique {K B a x y : A}
    (hx : CodedSuccessorCard R M K a x) (hy : CodedSuccessorCard R M B a y) :
    x=y := by
  rcases CodedOrdinal.compare R M hx.2.1.1 hy.2.1.1 with e|e|e
  · exact e
  · exact (hy.2.2.2 x e ⟨hx.2.1,hx.2.2.1⟩).elim
  · exact (hx.2.2.2 y e ⟨hy.2.1,hy.2.2.1⟩).elim

#print axioms coded_successor_unique

/-- Hartogs at a lies below any ordinal receiving the internally
owned powerset of a, by the internal Cantor argument. -/
theorem successor_below_coded_strongLimit {K a : A}
    (hk : CodedOrdinal R K) (hStrong : CodedStrongLimit R M K) (ha : R a K) :
    ∃! b, CodedSuccessorCard R M K a b := by
  have haO := CodedOrdinal.member R M hk ha
  obtain ⟨γ,F,hγ,hF⟩ := hStrong a ha
  obtain ⟨θ,hθ,hNo,read⟩ := exists_coded_hartogs R M a
  have hγO := CodedOrdinal.member R M hk hγ
  have hθK : R θ K := by
    rcases CodedOrdinal.compare R M hθ hγO with e|e|e
    · exact e.symm ▸ hγ
    · exact hk.1 θ γ e hγ
    · obtain ⟨I,hI⟩ := ((read γ).1 e).2
      exact (no_injection_power_into_base R M a (coded_compose R M hF hI)).elim
  have hCard : CodedInitial R M θ := by
    refine ⟨hθ,fun b hb => ?_⟩
    rintro ⟨G,hG⟩
    obtain ⟨I,hI⟩ := ((read b).1 hb).2
    obtain ⟨J,hJ⟩ := coded_inverse_bijection R M hG
    exact hNo (coded_compose R M hJ.toCodedInjection hI)
  have haθ : R a θ := (read a).2 ⟨haO,coded_inclusion R M (fun _ h => h)⟩
  have hcc : CodedSuccessorCard R M K a θ := ⟨hθK,hCard,haθ,fun b hb ⟨hI,hab⟩ =>
    CodedInitial.no_injection_to_member R M hI hab ((read b).1 hb).2⟩
  exact ⟨θ,hcc,fun x hx => coded_successor_unique R M hx hcc⟩

#print axioms successor_below_coded_strongLimit

theorem realize_literal_successorOutput (p a K : A) :
    realize R successorOutput (extend p (extend a (fun _ => K))) ↔
      ∃ b, p=pair R M a b ∧ CodedSuccessorCard R M K a b := by
  simp only [successorOutput,realize,realize_pairAt_any R M,realize_succCardAt_internal R M]
  rfl

#print axioms realize_literal_successorOutput

theorem literal_edge_iff_ordEdge (G a b : A) : Edge R G a b ↔ ordEdge R M G a b := by
  constructor
  · rintro ⟨p,hp,hn⟩
    obtain rfl := (nativePair_iff_pair R M p a b).1 hn
    exact hp
  · intro h
    exact ⟨_,h,(nativePair_iff_pair R M _ _ _).2 rfl⟩

theorem exists_literal_successor_table (D K : A)
    (successor : ∀ a, R a D → ∃! b, CodedSuccessorCard R M K a b) :
    ∃ C, GraphOn R D C ∧
      ∀ a b, Edge R C a b ↔ R a D ∧ CodedSuccessorCard R M K a b := by
  obtain ⟨C,hC⟩ := replace_range R M D successorOutput (fun _ => K) (by
    intro a ha
    obtain ⟨b,hb,hu⟩ := successor a ha
    refine ⟨pair R M a b,(realize_literal_successorOutput R M _ _ _).2 ⟨b,rfl,hb⟩,?_⟩
    intro p hp
    obtain ⟨x,e,hx⟩ := (realize_literal_successorOutput R M p a K).1 hp
    exact e.trans (congrArg (pair R M a) (hu x hx)))
  have read (p : A) : R p C ↔ ∃ a b, R a D ∧ p=pair R M a b ∧ CodedSuccessorCard R M K a b :=
    (hC p).trans ⟨by
      rintro ⟨a,ha,h⟩
      obtain ⟨b,e,hb⟩ := (realize_literal_successorOutput R M p a K).1 h
      exact ⟨a,b,ha,e,hb⟩,
      fun ⟨a,b,ha,e,hb⟩ => ⟨a,ha,(realize_literal_successorOutput R M p a K).2 ⟨b,e,hb⟩⟩⟩
  have row (a b : A) : Edge R C a b ↔ R a D ∧ CodedSuccessorCard R M K a b := by
    rw [literal_edge_iff_ordEdge R M]
    refine (read _).trans ⟨?_,fun ⟨ha,hb⟩ => ⟨a,b,ha,rfl,hb⟩⟩
    rintro ⟨a',b',ha,e,hb⟩
    obtain ⟨rfl,rfl⟩ := pair_inj R M e
    exact ⟨ha,hb⟩
  refine ⟨C,⟨?_,?_,?_⟩,row⟩
  · intro p hp
    obtain ⟨a,b,ha,e,_⟩ := (read p).1 hp
    exact ⟨a,b,ha,(nativePair_iff_pair R M p a b).2 e⟩
  · intro a ha
    obtain ⟨b,hb,_⟩ := successor a ha
    exact ⟨b,(row _ _).2 ⟨ha,hb⟩⟩
  · intro a b b' hb hb'
    exact coded_successor_unique R M ((row _ _).1 hb).2 ((row _ _).1 hb').2

#print axioms exists_literal_successor_table
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

