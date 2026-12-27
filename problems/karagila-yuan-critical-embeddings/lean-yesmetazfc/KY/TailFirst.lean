import KY.Generic
/-! Tail first, head second. Even when the head section of a dense
test has not been shown to be a set of the ground, it can be scheduled
externally along with the actual ground tests. -/
namespace KY
open YesMetaZFC.Logic.FirstOrder
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
universe u v w

variable {M : Structure.{u}} {N : Structure.{v}} {P : Order M} {Q : Order N}
  {T : Type w} {R : PO_pre T}

/-- The exact order factorization on nonzero conditions. -/
structure Split (P : Order M) (Q : Order N) (R : PO_pre T) where
  join : P.Pos → T → Q.Pos
  onto : ∀ q, ∃ p t, join p t = q
  order : ∀ p t p' t', Q.pre.le (join p t) (join p' t') ↔
    P.pre.le p p' ∧ R.le t t'

namespace Split
variable (s : Split P Q R)

def sectionAt (D : N.Domain) (p : P.Pos) (t : T) : Prop :=
  ∃ r, P.pre.le r p ∧ Q.test D (s.join r t)

theorem denseTail (D : N.Domain) (p : P.Pos) : R.Dense_l (s.sectionAt D p) := by
  intro t
  obtain ⟨q,le,hit⟩ := Q.dense D (s.join p t)
  obtain ⟨r,u,rfl⟩ := s.onto q
  obtain ⟨rp,ut⟩ := (s.order r u p t).mp le
  exact ⟨u,ut,r,rp,hit⟩

def MeetsSections (J : PO_filter R) : Prop := ∀ D p, J.Meets_l (s.sectionAt D p)

def heads (J : PO_filter R) (D : N.Domain) (p : P.Pos) : Prop :=
  ∃ t, J.mem t ∧ Q.test D (s.join p t)

theorem denseHead {J : PO_filter R} (ok : s.MeetsSections J) (D : N.Domain) :
    P.pre.Dense_l (s.heads J D) := by
  intro p
  obtain ⟨t,ht,r,rp,hit⟩ := ok D p
  exact ⟨r,rp,t,ht,hit⟩

def product (F : PO_filter P.pre) (J : PO_filter R) : PO_filter Q.pre where
  mem q := ∃ p t, F.mem p ∧ J.mem t ∧ s.join p t = q
  inhabited := by
    obtain ⟨p,hp⟩ := F.inhabited
    obtain ⟨t,ht⟩ := J.inhabited
    exact ⟨_,p,t,hp,ht,rfl⟩
  upward := by
    rintro _ q ⟨p,t,hp,ht,rfl⟩ le
    obtain ⟨r,u,rfl⟩ := s.onto q
    obtain ⟨pr,tu⟩ := (s.order _ _ _ _).mp le
    exact ⟨r,u,F.upward hp pr,J.upward ht tu,rfl⟩
  directed := by
    rintro _ _ ⟨p,t,hp,ht,rfl⟩ ⟨q,u,hq,hu,rfl⟩
    obtain ⟨r,hr,rp,rq⟩ := F.directed hp hq
    obtain ⟨v,hv,vt,vu⟩ := J.directed ht hu
    exact ⟨s.join r v,⟨r,v,hr,hv,rfl⟩,(s.order ..).mpr ⟨rp,vt⟩,(s.order ..).mpr ⟨rq,vu⟩⟩

/-- Keep exactly the chosen high filter, through any prescribed start.
No requirement that the high filter itself be a member of either ground. -/
theorem afterTail (J : PO_filter R) (ok : s.MeetsSections J)
    (e : Nat → M.Domain) (he : Function.Surjective e)
    (d : Nat → N.Domain) (hd : Function.Surjective d) (p : P.Pos) :
    ∃ F : PO_filter P.pre, F.mem p ∧ Generic_d M P.B P.R P.z (P.raw F) ∧
      Generic_d N Q.B Q.R Q.z (Q.raw (s.product F J)) := by
  let tests (i : Nat) := if i % 2 = 0 then P.test (e (i/2)) else s.heads J (d (i/2))
  have dense i : P.pre.Dense_l (tests i) := by
    unfold tests
    split
    · exact P.dense _
    · exact s.denseHead ok _
  obtain ⟨F,hp,h⟩ := generic_countable_l P.pre tests dense p
  refine ⟨F,hp,P.generic F ?_,Q.generic (s.product F J) ?_⟩
  · intro D
    obtain ⟨i,rfl⟩ := he D
    simpa only [tests,show 2*i%2 = 0 by omega,ite_true,show 2*i/2 = i by omega] using h (2*i)
  · intro D
    obtain ⟨i,rfl⟩ := hd D
    have hit : F.Meets_l (s.heads J (d i)) := by
      simpa only [tests,show (2*i+1)%2 ≠ 0 by omega,ite_false,show (2*i+1)/2 = i by omega]
        using h (2*i+1)
    obtain ⟨q,hq,t,ht,ok'⟩ := hit
    exact ⟨_,⟨q,t,hq,ht,rfl⟩,ok'⟩

/-- External construction of the tail. Membership of its code in the
ground, needed for certain amenability arguments, is a separate issue. -/
theorem chooseTail (e : Nat → M.Domain) (he : Function.Surjective e)
    (d : Nat → N.Domain) (hd : Function.Surjective d) (t : T) :
    ∃ J : PO_filter R, J.mem t ∧ s.MeetsSections J := by
  classical
  let tests (i : Nat) (u : T) := ∀ p : P.Pos, p.val = e (NatPairing.second i) →
    s.sectionAt (d (NatPairing.first i)) p u
  have dense (i) : R.Dense_l (tests i) := by
    intro v
    by_cases h : ∃ p : P.Pos, p.val = e (NatPairing.second i)
    · obtain ⟨p,hp⟩ := h
      obtain ⟨u,uv,hit⟩ := s.denseTail (d (NatPairing.first i)) p v
      exact ⟨u,uv,fun q hq => (show p = q from Subtype.ext (hp.trans hq.symm)) ▸ hit⟩
    · exact ⟨v,R.le_refl _,fun p hp => (h ⟨p,hp⟩).elim⟩
  obtain ⟨J,jt,all⟩ := generic_countable_l R tests dense t
  refine ⟨J,jt,fun D p => ?_⟩
  obtain ⟨i,rfl⟩ := hd D
  obtain ⟨k,hk⟩ := he p.val
  obtain ⟨u,ju,hit⟩ := all (NatPairing.pair i k)
  unfold tests at hit
  rw [NatPairing.first_pair,NatPairing.second_pair] at hit
  exact ⟨u,ju,hit p hk.symm⟩

theorem accepts {j : M.Domain → N.Domain} {top : T} (greatest : ∀ t, R.le t top)
    (embed : ∀ p, (s.join p top).val = j p.val) (F : PO_filter P.pre) (J : PO_filter R) :
    ∀ p, P.raw F p → Q.raw (s.product F J) (j p) := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨t,ht⟩ := J.inhabited
  exact ⟨s.join p top,⟨p,top,hp,J.upward ht (greatest t),rfl⟩,embed p⟩
end Split
end KY
