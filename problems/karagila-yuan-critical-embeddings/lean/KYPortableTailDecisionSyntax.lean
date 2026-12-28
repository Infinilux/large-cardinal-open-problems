import KYPortableTailEndAtoms

/-! Pure queries for the four high-tail decisions in the comparison.
Each is defined before adding the high generic and can therefore be
collected by Separation in the actual target. -/

set_option Elab.async false
set_option maxHeartbeats 1950000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundHS GroundDischarge
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def RawNeg (Q : A) (D : A → Prop) (p : A) := ∀ q, R q Q → le R q p → ¬ D q

def rawNegAt {n : ℕ} (Q p : Fin n) (D : Fin (n+1) → Formula (n+1)) : Formula n :=
  Axioms.all (Axioms.imp (.mem 0 Q.succ) (Axioms.imp (subAt p.succ 0) (.not (D 0))))

theorem realize_rawNegAt {n : ℕ} (Q p : Fin n) (D : Fin (n+1) → Formula (n+1)) (ρ : Fin n → A)
    (W : A → Prop) (read : ∀ x, realize R (D 0) (extend x ρ) ↔ W x) :
    realize R (rawNegAt Q p D) ρ ↔ RawNeg R (ρ Q) W (ρ p) := by
  simp only [rawNegAt,RawNeg,Axioms.realize_all,Axioms.realize_imp,realize,realize_subAt R,read]
  rfl

def GoodEdge (Q : A) (Z : Tags (A:=A)) (a b p : A) : Prop :=
  ∃ r y, R r Q ∧ R (pair R M r y) b ∧ le R p r ∧ Atom R M Q Z p a y Z.eq

def goodEdgeAt {n : ℕ} (Q p a b e m r : Fin n) : Formula n :=
  let i (x : Fin n) := x.succ.succ
  .ex (.ex ((Formula.mem 1 (i Q)).and ((pairMemAt (i b) 1 0).and
    ((subAt 1 (i p)).and (queryAt (i p) (i a) 0 (i Q) (i e) (i m) (i r) (i e))))))

theorem realize_goodEdgeAt {n : ℕ} (Q p a b e m r : Fin n) (ρ : Fin n → A)
    (Z : Tags (A:=A)) (he : ρ e=Z.eq) (hm : ρ m=Z.mem) (hr : ρ r=Z.rev) :
    realize R (goodEdgeAt Q p a b e m r) ρ ↔ GoodEdge R M (ρ Q) Z (ρ a) (ρ b) (ρ p) := by
  simp only [goodEdgeAt,GoodEdge,realize,realize_pairMemAt_any R M,realize_subAt R]
  let i (x : Fin n) := x.succ.succ
  have read (q y : A) := realize_queryAt R M (i p) (i a) 0 (i Q) (i e) (i m) (i r) (i e)
    (extend y (extend q ρ)) Z he hm hr
  constructor
  · rintro ⟨q,y,hq,hy,hp,hE⟩
    have E := (read q y).mp hE
    change Atom R M (ρ Q) Z (ρ p) (ρ a) y (ρ e) at E
    exact ⟨q,y,hq,hy,hp,he ▸ E⟩
  · rintro ⟨q,y,hq,hy,hp,hE⟩
    refine ⟨q,y,hq,hy,hp,(read q y).mpr ?_⟩
    change Atom R M (ρ Q) Z (ρ p) (ρ a) y (ρ e)
    exact he.symm ▸ hE

def BadEdge (Q : A) (Z : Tags (A:=A)) (a b p : A) : Prop :=
  ∃ r y, R r Q ∧ R (pair R M r y) a ∧ le R p r ∧ RawNeg R Q (fun s => Atom R M Q Z s y b Z.mem) p

def badEdgeAt {n : ℕ} (Q p a b e m r : Fin n) : Formula n :=
  let i (x : Fin n) := x.succ.succ
  .ex (.ex ((Formula.mem 1 (i Q)).and ((pairMemAt (i a) 1 0).and ((subAt 1 (i p)).and
    (rawNegAt (i Q) (i p) (fun s => queryAt s 1 (i b).succ (i Q).succ (i e).succ (i m).succ (i r).succ (i m).succ))))))

theorem realize_badEdgeAt {n : ℕ} (Q p a b e m r : Fin n) (ρ : Fin n → A)
    (Z : Tags (A:=A)) (he : ρ e=Z.eq) (hm : ρ m=Z.mem) (hr : ρ r=Z.rev) :
    realize R (badEdgeAt Q p a b e m r) ρ ↔ BadEdge R M (ρ Q) Z (ρ a) (ρ b) (ρ p) := by
  simp only [badEdgeAt,BadEdge,realize,realize_pairMemAt_any R M,realize_subAt R]
  let i (x : Fin n) := x.succ.succ
  have read (q y : A) := realize_rawNegAt R (i Q) (i p)
    (fun s => queryAt s 1 (i b).succ (i Q).succ (i e).succ (i m).succ (i r).succ (i m).succ)
    (extend y (extend q ρ)) (fun s => Atom R M (ρ Q) Z s y (ρ b) Z.mem) (fun s => by
      have h := realize_queryAt R M 0 1 (i b).succ (i Q).succ (i e).succ (i m).succ (i r).succ (i m).succ
        (extend s (extend y (extend q ρ))) Z he hm hr
      change _ ↔ Atom R M (ρ Q) Z s y (ρ b) (ρ m) at h
      rw [hm] at h
      exact h)
  constructor
  · rintro ⟨q,y,hq,hy,hp,hE⟩
    exact ⟨q,y,hq,hy,hp,(read q y).mp hE⟩
  · rintro ⟨q,y,hq,hy,hp,hE⟩
    exact ⟨q,y,hq,hy,hp,(read q y).mpr hE⟩

inductive TestKind where
  | good | notGood | bad | membership

def Test (K : TestKind) (Q : A) (Z : Tags (A:=A)) (a b p : A) : Prop :=
  match K with
  | .good => GoodEdge R M Q Z a b p
  | .notGood => RawNeg R Q (GoodEdge R M Q Z a b) p
  | .bad => BadEdge R M Q Z a b p ∨ BadEdge R M Q Z b a p
  | .membership => Atom R M Q Z p a b Z.mem

def testAt {n : ℕ} (K : TestKind) (Q p a b e m r : Fin n) : Formula n :=
  match K with
  | .good => goodEdgeAt Q p a b e m r
  | .notGood => rawNegAt Q p (fun s => goodEdgeAt Q.succ s a.succ b.succ e.succ m.succ r.succ)
  | .bad => Axioms.disj (badEdgeAt Q p a b e m r) (badEdgeAt Q p b a e m r)
  | .membership => queryAt p a b Q e m r m

theorem realize_testAt {n : ℕ} (K : TestKind) (Q p a b e m r : Fin n) (ρ : Fin n → A)
    (Z : Tags (A:=A)) (he : ρ e=Z.eq) (hm : ρ m=Z.mem) (hr : ρ r=Z.rev) :
    realize R (testAt K Q p a b e m r) ρ ↔ Test R M K (ρ Q) Z (ρ a) (ρ b) (ρ p) := by
  cases K
  · exact realize_goodEdgeAt R M Q p a b e m r ρ Z he hm hr
  · exact realize_rawNegAt R Q p (fun s => goodEdgeAt Q.succ s a.succ b.succ e.succ m.succ r.succ)
      ρ (GoodEdge R M (ρ Q) Z (ρ a) (ρ b)) (fun s =>
      realize_goodEdgeAt R M Q.succ 0 a.succ b.succ e.succ m.succ r.succ (extend s ρ) Z he hm hr)
  · exact (Axioms.realize_disj R _ _ ρ).trans
      ((realize_badEdgeAt R M Q p a b e m r ρ Z he hm hr).or
        (realize_badEdgeAt R M Q p b a e m r ρ Z he hm hr))
  · exact (realize_queryAt R M p a b Q e m r m ρ Z he hm hr).trans
      (show Atom R M (ρ Q) Z (ρ p) (ρ a) (ρ b) (ρ m) ↔ _ by rw [hm]; rfl)

def TailOffer (K : TestKind) (P Q : A) (Z : Tags (A:=A)) (p t a b : A) : Prop :=
  ∃ q, R q P ∧ le R q p ∧ Test R M K Q Z a b (union R M q t)

def offerAt {n : ℕ} (K : TestKind) (P Q p t a b e m r : Fin n) : Formula n :=
  let i (x : Fin n) := x.succ.succ
  .ex (.ex ((Formula.mem 1 (i P)).and ((subAt (i p) 1).and
    ((factorUnionAt 0 1 (i t)).and (testAt K (i Q) 0 (i a) (i b) (i e) (i m) (i r))))))

theorem realize_offerAt {n : ℕ} (K : TestKind) (P Q p t a b e m r : Fin n) (ρ : Fin n → A)
    (Z : Tags (A:=A)) (he : ρ e=Z.eq) (hm : ρ m=Z.mem) (hr : ρ r=Z.rev) :
    realize R (offerAt K P Q p t a b e m r) ρ ↔ TailOffer R M K (ρ P) (ρ Q) Z (ρ p) (ρ t) (ρ a) (ρ b) := by
  simp only [offerAt,TailOffer,realize,realize_subAt R,realize_factorUnionAt R M]
  let i (x : Fin n) := x.succ.succ
  have read (q s : A) := realize_testAt R M K (i Q) 0 (i a) (i b) (i e) (i m) (i r)
    (extend s (extend q ρ)) Z he hm hr
  constructor
  · rintro ⟨q,s,hq,hqp,hs,ht⟩
    change s=union R M q (ρ t) at hs
    exact ⟨q,hq,hqp,hs ▸ (read q s).mp ht⟩
  · rintro ⟨q,hq,hqp,hh⟩
    exact ⟨q,union R M q (ρ t),hq,hqp,rfl,(read q _).mpr hh⟩

def TailDec (K : TestKind) (P Q T : A) (Z : Tags (A:=A)) (p t a b : A) : Prop :=
  TailOffer R M K P Q Z p t a b ∨ RawNeg R T (fun z => TailOffer R M K P Q Z p z a b) t

def tailDecAt {n : ℕ} (K : TestKind) (P Q T p t a b e m r : Fin n) : Formula n :=
  Axioms.disj (offerAt K P Q p t a b e m r)
    (rawNegAt T t (fun s => offerAt K P.succ Q.succ p.succ s a.succ b.succ e.succ m.succ r.succ))

theorem realize_tailDecAt {n : ℕ} (K : TestKind) (P Q T p t a b e m r : Fin n) (ρ : Fin n → A)
    (Z : Tags (A:=A)) (he : ρ e=Z.eq) (hm : ρ m=Z.mem) (hr : ρ r=Z.rev) :
    realize R (tailDecAt K P Q T p t a b e m r) ρ ↔ TailDec R M K (ρ P) (ρ Q) (ρ T) Z (ρ p) (ρ t) (ρ a) (ρ b) :=
  (Axioms.realize_disj R _ _ ρ).trans
    ((realize_offerAt R M K P Q p t a b e m r ρ Z he hm hr).or
      (realize_rawNegAt R T t _ ρ _ (fun s => realize_offerAt R M K P.succ Q.succ p.succ
        0 a.succ b.succ e.succ m.succ r.succ (extend s ρ) Z he hm hr)))

/-- The code of a dense tail-decision set actually belongs to this
model, regardless of which particular high generic will be chosen. -/
theorem owns_tail_decision (K : TestKind) (P Q T p a b : A) (Z : Tags (A:=A)) :
    ∃ D, ∀ h, R h D ↔ R h T ∧ TailDec R M K P Q T Z p h a b := by
  let d : InternalZF.Def R (fun h => TailDec R M K P Q T Z p h a b) :=
    ⟨9,tailDecAt K 1 2 3 4 0 5 6 7 8 9,![P,Q,T,p,a,b,Z.eq,Z.mem,Z.rev],fun h =>
      realize_tailDecAt R M K 1 2 3 4 0 5 6 7 8 9 _ Z rfl rfl rfl⟩
  exact sepExists R M T d

theorem native_tail_decision_dense (K : TestKind) (P Q T p a b : A) (Z : Tags (A:=A)) :
    ∀ t, R t T → ∃ s, R s T ∧ le R s t ∧ TailDec R M K P Q T Z p s a b := by
  intro t ht
  by_cases h : ∃ s, R s T ∧ le R s t ∧ TailOffer R M K P Q Z p s a b
  · obtain ⟨s,hs,hst,ho⟩ := h
    exact ⟨s,hs,hst,.inl ho⟩
  · exact ⟨t,ht,(fun _ h => h),.inr (fun s hs hst ho => h ⟨s,hs,hst,ho⟩)⟩

#print axioms owns_tail_decision
#print axioms native_tail_decision_dense

end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

