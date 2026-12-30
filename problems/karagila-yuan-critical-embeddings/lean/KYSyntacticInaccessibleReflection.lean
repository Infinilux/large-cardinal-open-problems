import KYSyntacticCodedGraphTransport
import KYPortableMeasuredRegular

/-! Inaccessibility below an inner ultrapower cut. If the smaller
model contains every small set of its own points, the genuine
powersets and bijections below the cut descend to it. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open UltrapowerSentence (boundedAll boundedEx)
open PriorEastonStages (regularAt strongLimitAt inaccessibleAt cardAt bijAt)
open KYGroundModel.PortableMeasure (Graph realize_arrow)
open InternalAtomic.PortableEaston (realize_cofinal_graph realize_internal_power)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 900000

universe u v
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (e : EndExtension R S) (N : WModelOfZF S)

def CodedRegular (a : A) : Prop :=
  CodedInitial R M a ∧ ∀ d, R d a → ¬ ∃ F, Graph R M F d a ∧
    ∀ z, R z a → ∃ i r, R i d ∧ R r a ∧ ordEdge R M F i r ∧ (R z r ∨ z=r)

theorem realize_codedRegularAt {n} (a : Fin n) (env : Fin n → A) :
    realize R (regularAt a) env ↔ CodedRegular R M (env a) := by
  simp only [regularAt,CodedRegular,realize_model_boundedAll R,
    realize,realize_cardAt_internal R M,realize_arrow R M,realize_cofinal_graph R M]
  rfl

def CodedExactStrongLimit (k : A) : Prop :=
  ∀ a, R a k → ∃ b F, R b k ∧ CodedInitial R M b ∧
    CodedBijection R M (power R M a) b F

theorem realize_codedExactStrongLimit {n} (k : Fin n) (env : Fin n → A) :
    realize R (strongLimitAt k) env ↔ CodedExactStrongLimit R M (env k) := by
  simp only [strongLimitAt,CodedExactStrongLimit,realize_model_boundedAll R,
    realize_model_boundedEx R,realize,realize_internal_power R M,realize_cardAt_internal R M,
    realize_bijAt_internal R M]
  constructor
  · intro h a ha
    obtain ⟨p,b,hb,F,e,hbC,hF⟩ := h a ha
    exact ⟨b,F,hb,hbC,e ▸ hF⟩
  · intro h a ha
    obtain ⟨b,F,hb,hbC,hF⟩ := h a ha
    exact ⟨power R M a,b,hb,F,rfl,hbC,hF⟩

theorem EndExtension.codedRegular_reflect {k : A}
    (hOld : CodedRegular S N (e.map k)) : CodedRegular R M k := by
  refine ⟨e.codedInitial_reflect R M S N hOld.1,fun d hd => ?_⟩
  rintro ⟨F,hF,hC⟩
  apply hOld.2 (e.map d) ((e.mem_iff _ _).2 hd)
  refine ⟨e.map F,e.graph_map R M S N hF,fun z hz => ?_⟩
  obtain ⟨z₀,hz₀,rfl⟩ := e.lift_member k z hz
  obtain ⟨i,r,hi,hr,he,hz'⟩ := hC z₀ hz₀
  exact ⟨e.map i,e.map r,(e.mem_iff _ _).2 hi,(e.mem_iff _ _).2 hr,
    (e.edge_iff R S M N F i r).2 he,
    hz'.elim (fun h => Or.inl ((e.mem_iff _ _).2 h)) (fun h => Or.inr (congrArg e.map h))⟩

/-- Internal powersets are literal when the source power is small
and its elements are old small sets of points of the inner model. -/
theorem EndExtension.power_literal_below_small_cut {k a : A}
    (hK : CodedOrdinal S (e.map k)) (ha : R a k)
    (ownsSmall : ∀ X : B, (∀ p, S p X → ∃ z : A, e.map z=p) →
      (∃ F, CodedInjection S N X (e.map k) F) → ∃ z : A, e.map z=X)
    (hPower : ∃ F, CodedInjection S N (power S N (e.map a)) (e.map k) F) :
    e.map (power R M a) = power S N (e.map a) := by
  have hAK : S (e.map a) (e.map k) := (e.mem_iff _ _).2 ha
  have hPts (p : B) (hp : S p (power S N (e.map a))) : ∃ z : A, e.map z=p := by
    have hSub := (mem_power S N _ _).1 hp
    apply ownsSmall p
    · intro z hz
      obtain ⟨z₀,_,e₀⟩ := e.lift_member a z (hSub z hz)
      exact ⟨z₀,e₀⟩
    · exact coded_inclusion S N (fun z hz => hK.1 z (e.map a) (hSub z hz) hAK)
  obtain ⟨P,hP⟩ := ownsSmall _ hPts hPower
  have eP : P=power R M a := by
    apply ext R M
    intro x
    exact ((e.mem_iff _ _).symm).trans ((Iff.of_eq (congrArg (S (e.map x)) hP)).trans
      ((mem_power S N _ _).trans ((e.sub_iff R S x a).trans (mem_power R M _ _).symm)))
  exact (congrArg e.map eP).symm.trans hP

theorem EndExtension.codedExactStrongLimit_reflect {k : A}
    (hK : CodedOrdinal S (e.map k)) (hOld : CodedExactStrongLimit S N (e.map k))
    (ownsSmall : ∀ X : B, (∀ p, S p X → ∃ z : A, e.map z=p) →
      (∃ F, CodedInjection S N X (e.map k) F) → ∃ z : A, e.map z=X) :
    CodedExactStrongLimit R M k := by
  intro a ha
  obtain ⟨b,F,hb,hbC,hF⟩ := hOld (e.map a) ((e.mem_iff _ _).2 ha)
  obtain ⟨b₀,hb₀,rfl⟩ := e.lift_member k b hb
  have hbK := (e.mem_iff _ _).2 hb₀
  have hSmall : ∃ I, CodedInjection S N (power S N (e.map a)) (e.map k) I :=
    ⟨F,hF.toCodedInjection.sub_codomain S N (fun z hz => hK.1 z (e.map b₀) hz hbK)⟩
  have hpEq := e.power_literal_below_small_cut R M S N hK ha ownsSmall hSmall
  have hF' : CodedBijection S N (e.map (power R M a)) (e.map b₀) F := hpEq.symm ▸ hF
  have hSmall' : ∃ I, CodedInjection S N (e.map (power R M a)) (e.map k) I := hpEq.symm ▸ hSmall
  obtain ⟨G,hG,_⟩ := e.coded_injection_of_small_sets R M S N ownsSmall hF'.toCodedInjection hSmall'
  refine ⟨b₀,G,hb₀,e.codedInitial_reflect R M S N hbC,?_⟩
  exact e.codedBijection_reflect R M S N (hG.symm ▸ hF')

include M in
theorem EndExtension.inaccessibleAt_reflect_of_small_sets {ω k : A}
    (hOld : realize S (inaccessibleAt 0 1) ![e.map ω,e.map k])
    (ownsSmall : ∀ X : B, (∀ p, S p X → ∃ z : A, e.map z=p) →
      (∃ F, CodedInjection S N X (e.map k) F) → ∃ z : A, e.map z=X) :
    realize R (inaccessibleAt 0 1) ![ω,k] := by
  have hreg := (realize_codedRegularAt S N 1 ![e.map ω,e.map k]).1 hOld.2.1
  have hlim := (realize_codedExactStrongLimit S N 1 ![e.map ω,e.map k]).1 hOld.2.2
  exact ⟨(e.mem_iff _ _).1 hOld.1,
    (realize_codedRegularAt R M 1 ![ω,k]).2 (e.codedRegular_reflect R M S N hreg),
    (realize_codedExactStrongLimit R M 1 ![ω,k]).2
      (e.codedExactStrongLimit_reflect R M S N hreg.1.1 hlim ownsSmall)⟩

#print axioms EndExtension.power_literal_below_small_cut
#print axioms EndExtension.inaccessibleAt_reflect_of_small_sets
end KaragilaYuan.SyntacticForcingModel.InternalZF
