import KYPortableTailDecisionEnd
import KYPortableTailDecisionNative

/-! Tail decisions for an arbitrary owned product isomorphism, not
necessarily the union map of Easton forcing. The decision query is over
the target model and has no parameter for the new tail generic. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundHS GroundDischarge
open scoped Classical
attribute [local instance] memOrder
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
universe u v
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def factorEdge (C p t q : A) : Prop :=
  R (pair R M (pair R M p t) q) C

def factorEdgeAt {n : Nat} (C p t q : Fin n) : Formula n :=
  .ex ((pairAt 0 p.succ t.succ).and (pairMemAt C.succ 0 q.succ))

theorem realize_factorEdgeAt {n : Nat} (C p t q : Fin n) (ρ : Fin n → A) :
    realize R (factorEdgeAt C p t q) ρ ↔ factorEdge R M (ρ C) (ρ p) (ρ t) (ρ q) := by
  simp only [factorEdgeAt,realize,realize_pairAt_any R M,realize_pairMemAt_any R M,factorEdge]
  change (∃ y, y=pair R M (ρ p) (ρ t) ∧ R (pair R M y (ρ q)) (ρ C)) ↔ _
  exact ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩

def GraphTailOffer (K : TestKind) (P Q C : A) (Z : Tags (A:=A)) (p t a b : A) : Prop :=
  ∃ q r, R q P ∧ le R q p ∧ R r Q ∧ factorEdge R M C q t r ∧ Test R M K Q Z a b r

def graphOfferAt {n : Nat} (K : TestKind) (P Q C p t a b e m r : Fin n) : Formula n :=
  let i (x : Fin n) := x.succ.succ
  .ex (.ex ((Formula.mem 1 (i P)).and ((subAt (i p) 1).and
    ((Formula.mem 0 (i Q)).and ((factorEdgeAt (i C) 1 (i t) 0).and
      (testAt K (i Q) 0 (i a) (i b) (i e) (i m) (i r)))))))

theorem realize_graphOfferAt {n : Nat} (K : TestKind) (P Q C p t a b e m r : Fin n) (ρ : Fin n → A)
    (Z : Tags (A:=A)) (he : ρ e=Z.eq) (hm : ρ m=Z.mem) (hr : ρ r=Z.rev) :
    realize R (graphOfferAt K P Q C p t a b e m r) ρ ↔
      GraphTailOffer R M K (ρ P) (ρ Q) (ρ C) Z (ρ p) (ρ t) (ρ a) (ρ b) := by
  simp only [graphOfferAt,GraphTailOffer,realize,realize_subAt R,realize_factorEdgeAt R M]
  refine exists_congr fun q => exists_congr fun s => ?_
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  let i (x : Fin n) := x.succ.succ
  exact realize_testAt R M K (i Q) 0 (i a) (i b) (i e) (i m) (i r) (extend s (extend q ρ)) Z he hm hr

def GraphTailDec (K : TestKind) (P Q T C : A) (Z : Tags (A:=A)) (p t a b : A) : Prop :=
  GraphTailOffer R M K P Q C Z p t a b ∨
    RawNeg R T (fun z => GraphTailOffer R M K P Q C Z p z a b) t

def graphTailDecAt {n : Nat} (K : TestKind) (P Q T C p t a b e m r : Fin n) : Formula n :=
  Axioms.disj (graphOfferAt K P Q C p t a b e m r)
    (rawNegAt T t (fun s => graphOfferAt K P.succ Q.succ C.succ p.succ s a.succ b.succ e.succ m.succ r.succ))

theorem realize_graphTailDecAt {n : Nat} (K : TestKind) (P Q T C p t a b e m r : Fin n)
    (ρ : Fin n → A) (Z : Tags (A:=A)) (he : ρ e=Z.eq) (hm : ρ m=Z.mem) (hr : ρ r=Z.rev) :
    realize R (graphTailDecAt K P Q T C p t a b e m r) ρ ↔
      GraphTailDec R M K (ρ P) (ρ Q) (ρ T) (ρ C) Z (ρ p) (ρ t) (ρ a) (ρ b) :=
  (Axioms.realize_disj R _ _ ρ).trans
    ((realize_graphOfferAt R M K P Q C p t a b e m r ρ Z he hm hr).or
      (realize_rawNegAt R T t _ ρ _ (fun s => realize_graphOfferAt R M K P.succ Q.succ C.succ
        p.succ 0 a.succ b.succ e.succ m.succ r.succ (extend s ρ) Z he hm hr)))

theorem owns_graph_tail_decision (K : TestKind) (P Q T C p a b : A) (Z : Tags (A:=A)) :
    ∃ D, ∀ h, R h D ↔ R h T ∧ GraphTailDec R M K P Q T C Z p h a b := by
  let d : InternalZF.Def R (fun h => GraphTailDec R M K P Q T C Z p h a b) :=
    ⟨10,graphTailDecAt K 1 2 3 4 5 0 6 7 8 9 10,![P,Q,T,C,p,a,b,Z.eq,Z.mem,Z.rev],fun h =>
      realize_graphTailDecAt R M K 1 2 3 4 5 0 6 7 8 9 10 _ Z rfl rfl rfl⟩
  exact sepExists R M T d

theorem graph_tail_decision_dense (K : TestKind) (P Q T C p a b : A) (Z : Tags (A:=A)) :
    ∀ t, R t T → ∃ s, R s T ∧ le R s t ∧ GraphTailDec R M K P Q T C Z p s a b := by
  intro t ht
  by_cases h : ∃ s, R s T ∧ le R s t ∧ GraphTailOffer R M K P Q C Z p s a b
  · obtain ⟨s,hs,hst,ho⟩ := h
    exact ⟨s,hs,hst,.inl ho⟩
  · exact ⟨t,ht,(fun _ h => h),.inr (fun s hs hst ho => h ⟨s,hs,hst,ho⟩)⟩

variable {B : Type v} (S : B → B → Prop) (N : WModelOfZF S) (j : EndExtension R S)
local notation "e" => j.map

theorem end_factorEdge_iff (C p t q : A) :
    factorEdge S N (e C) (e p) (e t) (e q) ↔ factorEdge R M C p t q := by
  unfold factorEdge
  rw [← j.pair_map R S M N p t,← j.pair_map R S M N (pair R M p t) q,j.mem_iff]

theorem end_graphOffer_iff (K : TestKind) (P Q C p t a b : A) (Z : Tags (A:=A)) :
    GraphTailOffer S N K (e P) (e Q) (e C) (endTags R S j Z) (e p) (e t) (e a) (e b) ↔
      GraphTailOffer R M K P Q C Z p t a b := by
  constructor
  · rintro ⟨q,r,hq,hqp,hr,hf,hit⟩
    obtain ⟨q,hq₀,rfl⟩ := j.lift_member _ _ hq
    obtain ⟨r,hr₀,rfl⟩ := j.lift_member _ _ hr
    exact ⟨q,r,hq₀,(j.sub_iff R S _ _).1 hqp,hr₀,
      (end_factorEdge_iff R M S N j C q t r).1 hf,
      (end_test_iff R S M N j K Q a b r Z hr₀).1 hit⟩
  · rintro ⟨q,r,hq,hqp,hr,hf,hit⟩
    exact ⟨e q,e r,(j.mem_iff _ _).2 hq,(j.sub_iff R S _ _).2 hqp,(j.mem_iff _ _).2 hr,
      (end_factorEdge_iff R M S N j C q t r).2 hf,
      (end_test_iff R S M N j K Q a b r Z hr).2 hit⟩

theorem end_graphTailDec_iff (K : TestKind) (P Q T C p t a b : A) (Z : Tags (A:=A)) :
    GraphTailDec S N K (e P) (e Q) (e T) (e C) (endTags R S j Z) (e p) (e t) (e a) (e b) ↔
      GraphTailDec R M K P Q T C Z p t a b :=
  (end_graphOffer_iff R M S N j K P Q C p t a b Z).or
    (end_rawNeg_iff R S j T t _ _ (fun s _ => end_graphOffer_iff R M S N j K P Q C p s a b Z))

include M in
theorem target_ordinary_meets_graphTailDec (P Q T C : A) (H : B)
    (generic : ∀ D : A, (∀ t, R t T → ∃ s, R s T ∧ le R s t ∧ R s D) →
      ∃ h, R h T ∧ S (e h) H ∧ R h D)
    (K : TestKind) (Z : Tags (A:=A)) (p a b : A) :
    ∃ t, R t T ∧ S (e t) H ∧
      GraphTailDec S N K (e P) (e Q) (e T) (e C) (endTags R S j Z) (e p) (e t) (e a) (e b) := by
  obtain ⟨D,hD⟩ := owns_graph_tail_decision R M K P Q T C p a b Z
  have dense (t : A) (ht : R t T) : ∃ s, R s T ∧ le R s t ∧ R s D := by
    obtain ⟨s,hs,hst,hdec⟩ := graph_tail_decision_dense R M K P Q T C p a b Z t ht
    exact ⟨s,hs,hst,(hD s).2 ⟨hs,hdec⟩⟩
  obtain ⟨h,hh,hhH,hhD⟩ := generic D dense
  exact ⟨h,hh,hhH,(end_graphTailDec_iff R M S N j K P Q T C p h a b Z).2 ((hD h).1 hhD).2⟩

#print axioms owns_graph_tail_decision
#print axioms target_ordinary_meets_graphTailDec
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
