import KYPortableTailDecisionEnd

/-! Close the tail-decision assumption of the actual paired quotient
comparison from ordinary genericity over the genuine target. This uses
the four fixed old Separation queries, transported by end absoluteness. -/

set_option Elab.async false
set_option maxHeartbeats 2100000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax
open scoped Classical
attribute [local instance] memOrder

universe u v
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

section Native
variable (P Q T : A) (Z : Tags (A:=A))
variable (fac : LiteralPresentation R Q (LiteralCond R P × LiteralCond R T))
local notation "U" => literalKernel R M Q fac Z

def typedTest (K : TestKind) (a b : A) (p : LiteralCond R P) (t : LiteralCond R T) : Prop :=
  match K with
  | .good => ProductMemWitness U a b p t
  | .notGood => Neg₂ (ProductMemWitness U a b) p t
  | .bad => ProductEqWitness U a b p t
  | .membership => (U).mem (p,t) a b

private theorem rawNeg_product (D : A → Prop) (p : LiteralCond R P) (t : LiteralCond R T) :
    RawNeg R Q D (fac.code (p,t)) ↔
      Neg₂ (fun q h => D (fac.code (q,h))) p t := by
  constructor
  · intro h q hq s hs
    exact h (fac.code (q,s)) (fac.typed R _) ((fac.order (q,s) (p,t)).mp ⟨hq,hs⟩)
  · intro h q hq hqp
    obtain ⟨⟨q,s⟩,rfl⟩ := (fac.exactCode q).mp hq
    have hh := (fac.order (q,s) (p,t)).mpr hqp
    exact h q hh.1 s hh.2

private theorem native_good (a b : A) (p : LiteralCond R P) (t : LiteralCond R T) :
    GoodEdge R M Q Z a b (fac.code (p,t)) ↔ ProductMemWitness U a b p t := by
  change _ ↔ Witness (U).edge b (fun s y => (U).eq s a y) (p,t)
  constructor
  · rintro ⟨q,y,hq,hy,hpq,hE⟩
    obtain ⟨r,rfl⟩ := (fac.exactCode q).mp hq
    exact ⟨r,y,hy,(fac.order (p,t) r).mpr hpq,hE⟩
  · rintro ⟨r,y,hy,hpq,hE⟩
    exact ⟨fac.code r,y,fac.typed R r,hy,(fac.order (p,t) r).mp hpq,hE⟩

private theorem native_bad (a b : A) (p : LiteralCond R P) (t : LiteralCond R T) :
    BadEdge R M Q Z a b (fac.code (p,t)) ↔
      Witness (U).edge a (fun q y => Neg₁ (fun r => (U).mem r y b) q) (p,t) := by
  have no (y : A) :
      RawNeg R Q (fun s => Atom R M Q Z s y b Z.mem) (fac.code (p,t)) ↔
        Neg₁ (fun r => (U).mem r y b) (p,t) := by
    refine (rawNeg_product R P Q T fac _ p t).trans ⟨?_,?_⟩
    · rintro h ⟨r,s⟩ hs
      exact h r hs.1 s hs.2
    · intro h r hr s hs
      exact h (r,s) ⟨hr,hs⟩
  constructor
  · rintro ⟨q,y,hq,hy,hpq,hN⟩
    obtain ⟨r,rfl⟩ := (fac.exactCode q).mp hq
    exact ⟨r,y,hy,(fac.order (p,t) r).mpr hpq,(no y).mp hN⟩
  · rintro ⟨r,y,hy,hpq,hN⟩
    exact ⟨fac.code r,y,fac.typed R r,hy,(fac.order (p,t) r).mp hpq,(no y).mpr hN⟩

theorem typedTest_exact (K : TestKind) (a b : A) (p : LiteralCond R P) (t : LiteralCond R T) :
    Test R M K Q Z a b (fac.code (p,t)) ↔ typedTest R M P Q T Z fac K a b p t := by
  cases K
  · exact native_good R M P Q T Z fac a b p t
  · exact (rawNeg_product R P Q T fac (GoodEdge R M Q Z a b) p t).trans
      (forall_congr' fun q => imp_congr_right fun _ => forall_congr' fun s =>
        imp_congr_right fun _ => not_congr (native_good R M P Q T Z fac a b q s))
  · exact (native_bad R M P Q T Z fac a b p t).or (native_bad R M P Q T Z fac b a p t)
  · exact Iff.rfl

theorem nativeTailDecision_iff (K : TestKind) (a b : A) (p : LiteralCond R P) (t : LiteralCond R T)
    (literal : ∀ (q : LiteralCond R P) (s : LiteralCond R T), fac.code (q,s)=union R M q.val s.val) :
    TailDec R M K P Q T Z p.val t.val a b ↔ t∈TailDecision (typedTest R M P Q T Z fac K a b) p := by
  let D := typedTest R M P Q T Z fac K a b
  have offer (s : LiteralCond R T) :
      TailOffer R M K P Q Z p.val s.val a b ↔ ∃ q≤p, D q s := by
    constructor
    · rintro ⟨q,hq,hqp,hA⟩
      refine ⟨⟨q,hq⟩,hqp,(typedTest_exact R M P Q T Z fac K a b ⟨q,hq⟩ s).mp ?_⟩
      rw [literal]
      exact hA
    · rintro ⟨q,hqp,hD⟩
      refine ⟨q.val,q.property,hqp,?_⟩
      rw [← literal q s]
      exact (typedTest_exact R M P Q T Z fac K a b q s).mpr hD
  refine (offer t).or ?_
  constructor
  · intro h s hs q hq hD
    exact h s.val s.property hs ((offer s).mpr ⟨q,hq,hD⟩)
  · intro h s hs hst hs'
    obtain ⟨q,hq,hD⟩ := (offer ⟨s,hs⟩).mp hs'
    exact h ⟨s,hs⟩ hst q hq hD
end Native

universe w
variable {B : Type w} (S : B → B → Prop) (N : WModelOfZF S) (j : EndExtension R S)
local notation "e" => j.map

include M in
theorem actual_target_tailAtomDecisions (P Q T d : A) (H : B) (Z : Tags (A:=A))
    (fac : LiteralPresentation S (e Q) (LiteralCond S (e P) × LiteralCond S (e T)))
    (literal : ∀ (q : LiteralCond S (e P)) (s : LiteralCond S (e T)),
      fac.code (q,s)=union S N q.val s.val)
    (generic : ∀ D : A, (∀ t, R t T → ∃ s, R s T ∧ le R s t ∧ R s D) →
      ∃ h, R h T ∧ S (e h) H ∧ R h D) :
    TailAtomDecisions (literalKernel S N (e Q) fac (endTags R S j Z)) (highTrace S (e T) H)
      (fun a => S a (e d)) := by
  have typed (q s : A) (hq : R q P) (hs : R s T) : R (union R M q s) Q := by
    let q' : LiteralCond S (e P) := ⟨e q,(j.mem_iff _ _).mpr hq⟩
    let s' : LiteralCond S (e T) := ⟨e s,(j.mem_iff _ _).mpr hs⟩
    have ht := fac.typed S (q',s')
    rw [literal q' s'] at ht
    apply (j.mem_iff _ _).mp
    rw [end_union_map R S M N j]
    exact ht
  have all (K : TestKind) (a b : B) (ha : S a (e d)) (hb : S b (e d)) :
      MeetsDecisions (highTrace S (e T) H) (typedTest S N (e P) (e Q) (e T) (endTags R S j Z) fac K a b) := by
    intro p
    obtain ⟨a,_,rfl⟩ := j.lift_member _ _ ha
    obtain ⟨b,_,rfl⟩ := j.lift_member _ _ hb
    obtain ⟨q,hq,eq⟩ := j.lift_member _ _ p.property
    obtain ⟨t,ht,hh,hdec⟩ := target_ordinary_meets_tailDec R S M N j P Q T H typed generic K Z q a b
    let t' : LiteralCond S (e T) := ⟨e t,(j.mem_iff _ _).mpr ht⟩
    refine ⟨t',hh,(nativeTailDecision_iff S N (e P) (e Q) (e T) (endTags R S j Z) fac K
      (e a) (e b) p t' literal).mp ?_⟩
    change TailDec S N K (e P) (e Q) (e T) (endTags R S j Z) p.val (e t) (e a) (e b)
    rw [← eq]; exact hdec
  exact ⟨all .good,all .notGood,all .bad,all .membership⟩

#print axioms actual_target_tailAtomDecisions
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

