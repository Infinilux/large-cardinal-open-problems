import KYSimplifiedLiftFactorDecisions

/-! A target-generic high filter supplies the four decisions at all
pairs of names in an owned old child-closed pool. The only use of the
product presentation is its exact target-owned graph. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax
open scoped Classical
attribute [local instance] memOrder
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
universe u v
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem graphTailDecision_iff (P Q T C : A) (Z : Tags (A:=A))
    (fac : LiteralPresentation R Q (LiteralCond R P × LiteralCond R T))
    (hC : ∀ (p : LiteralCond R P) (t : LiteralCond R T) r,
      factorEdge R M C p.val t.val r ↔ r=fac.code (p,t))
    (K : TestKind) (a b : A) (p : LiteralCond R P) (t : LiteralCond R T) :
    GraphTailDec R M K P Q T C Z p.val t.val a b ↔
      t∈TailDecision (typedTest R M P Q T Z fac K a b) p := by
  let D := typedTest R M P Q T Z fac K a b
  have offer (s : LiteralCond R T) :
      GraphTailOffer R M K P Q C Z p.val s.val a b ↔ ∃ q≤p, D q s := by
    constructor
    · rintro ⟨q,r,hq,hqp,_,hR,hA⟩
      let q' : LiteralCond R P := ⟨q,hq⟩
      have eq := (hC q' s r).1 hR
      exact ⟨q',hqp,(typedTest_exact R M P Q T Z fac K a b q' s).1 (eq ▸ hA)⟩
    · rintro ⟨q,hqp,hD⟩
      exact ⟨q.val,fac.code (q,s),q.property,hqp,fac.typed R _,
        (hC q s _).2 rfl,(typedTest_exact R M P Q T Z fac K a b q s).2 hD⟩
  refine (offer t).or ?_
  constructor
  · intro h s hs q hq hD
    exact h s.val s.property hs ((offer s).2 ⟨q,hq,hD⟩)
  · intro h s hs hst hs'
    obtain ⟨q,hq,hD⟩ := (offer ⟨s,hs⟩).1 hs'
    exact h ⟨s,hs⟩ hst q hq hD

variable {B : Type v} (S : B → B → Prop) (N : WModelOfZF S) (j : EndExtension R S)
local notation "e" => j.map

include M in
theorem target_graph_tailAtomDecisions (P Q T C d : A) (H : B) (Z : Tags (A:=A))
    (fac : LiteralPresentation S (e Q) (LiteralCond S (e P) × LiteralCond S (e T)))
    (factorRead : ∀ (p : LiteralCond S (e P)) (t : LiteralCond S (e T)) r,
      factorEdge S N (e C) p.val t.val r ↔ r=fac.code (p,t))
    (generic : ∀ D : A, (∀ t, R t T → ∃ s, R s T ∧ le R s t ∧ R s D) →
      ∃ h, R h T ∧ S (e h) H ∧ R h D) :
    TailAtomDecisions (literalKernel S N (e Q) fac (endTags R S j Z))
      (highTrace S (e T) H) (fun a => S a (e d)) := by
  have all (K : TestKind) (a b : B) (ha : S a (e d)) (hb : S b (e d)) :
      MeetsDecisions (highTrace S (e T) H) (typedTest S N (e P) (e Q) (e T) (endTags R S j Z) fac K a b) := by
    intro p
    obtain ⟨a,_,rfl⟩ := j.lift_member _ _ ha
    obtain ⟨b,_,rfl⟩ := j.lift_member _ _ hb
    obtain ⟨q,_,eq⟩ := j.lift_member _ _ p.property
    obtain ⟨t,ht,hh,hdec⟩ :=
      target_ordinary_meets_graphTailDec R M S N j P Q T C H generic K Z q a b
    let t' : LiteralCond S (e T) := ⟨e t,(j.mem_iff _ _).2 ht⟩
    refine ⟨t',hh,(graphTailDecision_iff S N (e P) (e Q) (e T) (e C) (endTags R S j Z) fac factorRead K
      (e a) (e b) p t').1 ?_⟩
    change GraphTailDec S N K (e P) (e Q) (e T) (e C) (endTags R S j Z) p.val (e t) (e a) (e b)
    rw [← eq]
    exact hdec
  exact ⟨all .good,all .notGood,all .bad,all .membership⟩

#print axioms graphTailDecision_iff
#print axioms target_graph_tailAtomDecisions
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
