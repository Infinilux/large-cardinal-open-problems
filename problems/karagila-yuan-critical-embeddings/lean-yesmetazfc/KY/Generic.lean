import KY.Ground
import YesMetaZFC.Model.Forcing.Extension.Choice
import YesMetaZFC.Model.Forcing.Extension.Generic

/-! Relative head and product generics. Every dense set quantified over
by Generic_d is coded in its own model. No transitivity or standard
natural numbers are required in either ground. -/
namespace KY
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
universe u v w

structure Order (M : Structure.{u}) where
  B : M.Domain
  R : M.Domain
  z : M.Domain
  laws : Cond_order_d M B R z

namespace Order
variable {M : Structure.{u}} {N : Structure.{v}} (P : Order M)
abbrev Pos := {p : M.Domain // M.mem p P.B ∧ p ≠ P.z}
noncomputable def pre : PO_pre P.Pos where
  le p q := Entry_d M p.val q.val P.R
  le_refl p := P.laws.refl p.val p.property.1
  le_trans {p q r} := P.laws.trans _ _ _ p.property.1 q.property.1 r.property.1

def test (D : M.Domain) (p : P.Pos) : Prop :=
  M.mem p.val D ∨ ∀ q : P.Pos, P.pre.le q p → ¬ M.mem q.val D

theorem dense (D : M.Domain) : P.pre.Dense_l (P.test D) := by
  intro p
  by_cases h : ∃ q : P.Pos, P.pre.le q p ∧ M.mem q.val D
  · obtain ⟨q,le,h⟩ := h
    exact ⟨q,le,.inl h⟩
  · exact ⟨p,P.pre.le_refl _,.inr (fun q le hq => h ⟨q,le,hq⟩)⟩

def raw (G : PO_filter P.pre) (x : M.Domain) : Prop := ∃ p, G.mem p ∧ p.val = x

theorem generic (G : PO_filter P.pre) (all : ∀ D, G.Meets_l (P.test D)) :
    Generic_d M P.B P.R P.z (P.raw G) := by
  refine ⟨fun _ ⟨p,_,e⟩ => e ▸ p.property, ?_, ?_, ?_, ?_⟩
  · obtain ⟨p,hp⟩ := G.inhabited
    exact ⟨_,p,hp,rfl⟩
  · rintro _ y ⟨p,hp,rfl⟩ hy le
    have nz : y ≠ P.z := fun h => p.property.2 (P.laws.zero _ p.property.1 (h ▸ le))
    exact ⟨⟨y,hy,nz⟩,G.upward hp le,rfl⟩
  · rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    obtain ⟨r,hr,rp,rq⟩ := G.directed hp hq
    exact ⟨_,⟨r,hr,rfl⟩,rp,rq⟩
  · rintro _ ⟨p,hp,rfl⟩ D d
    obtain ⟨q,hq,hit|avoid⟩ := all D
    · exact ⟨_,⟨q,hq,rfl⟩,hit⟩
    · obtain ⟨r,_,rp,rq⟩ := G.directed hp hq
      obtain ⟨s,hs,sd⟩ := d r.val ⟨r.property.1,r.property.2,rp⟩
      exact (avoid ⟨s,hs.1,hs.2.1⟩ (P.pre.le_trans hs.2.2 rq) sd).elim

theorem through (e : Nat → M.Domain) (onto : Function.Surjective e) (p : P.Pos) :
    ∃ G, Generic_d M P.B P.R P.z G ∧ G p.val :=
  internal_generic_l P.laws e onto p.property.1 p.property.2

/-- A projection between the *positive parts*. The lifting law is
a one-condition strengthening property, with no filter in its type. -/
structure Projection (Q : Order N) (j : M.Domain → N.Domain) where
  head : Q.Pos → P.Pos
  mono : ∀ {q r}, Q.pre.le q r → P.pre.le (head q) (head r)
  refineHead : ∀ q p, P.pre.le p (head q) →
    ∃ r, Q.pre.le r q ∧ P.pre.le (head r) p
  sectionLe : ∀ (q : Q.Pos) (p : P.Pos), P.pre.le (head q) p →
    ∃ r : Q.Pos, r.val = j p.val ∧ Q.pre.le q r

variable {P} {Q : Order N} {j : M.Domain → N.Domain}

theorem simultaneous (f : P.Projection Q j)
    (e : Nat → M.Domain) (onto : Function.Surjective e)
    (d : Nat → N.Domain) (surj : Function.Surjective d) (start : Q.Pos) :
    ∃ G H, Generic_d M P.B P.R P.z G ∧ Generic_d N Q.B Q.R Q.z H ∧
      G (f.head start).val ∧ H start.val ∧ ∀ p, G p → H (j p) := by
  let D (i : Nat) (q : Q.Pos) := ∃ p, P.pre.le (f.head q) p ∧ P.test (e i) p
  have hd i : Q.pre.Dense_l (D i) := by
    intro q
    obtain ⟨p,le,t⟩ := P.dense (e i) (f.head q)
    obtain ⟨r,hr,hp⟩ := f.refineHead q p le
    exact ⟨r,hr,p,hp,t⟩
  let tests (i : Nat) := if i % 2 = 0 then D (i / 2) else Q.test (d (i / 2))
  have htests i : Q.pre.Dense_l (tests i) := by
    unfold tests
    split
    · exact hd _
    · exact Q.dense _
  obtain ⟨H,h0,all⟩ := generic_countable_l Q.pre tests htests start
  let G : PO_filter P.pre := {
    mem p := ∃ q, H.mem q ∧ P.pre.le (f.head q) p
    inhabited := ⟨_,start,h0,P.pre.le_refl _⟩
    upward := fun ⟨q,hq,qp⟩ le => ⟨q,hq,P.pre.le_trans qp le⟩
    directed := by
      rintro p r ⟨q,hq,qp⟩ ⟨s,hs,sr⟩
      obtain ⟨v,hv,vq,vs⟩ := H.directed hq hs
      exact ⟨f.head v,⟨v,hv,P.pre.le_refl _⟩,
        P.pre.le_trans (f.mono vq) qp,P.pre.le_trans (f.mono vs) sr⟩ }
  refine ⟨P.raw G,Q.raw H,P.generic G ?_,Q.generic H ?_,
    ⟨f.head start,⟨start,h0,P.pre.le_refl _⟩,rfl⟩,⟨start,h0,rfl⟩,?_⟩
  · intro x
    obtain ⟨i,rfl⟩ := onto x
    have h : H.Meets_l (D i) := by
      simpa only [tests,show 2*i%2 = 0 by omega, ite_true,show 2*i/2 = i by omega] using all (2*i)
    obtain ⟨q,hq,p,le,t⟩ := h
    exact ⟨p,⟨q,hq,le⟩,t⟩
  · intro x
    obtain ⟨i,rfl⟩ := surj x
    simpa only [tests,show (2*i+1)%2 ≠ 0 by omega, ite_false,show (2*i+1)/2 = i by omega]
      using all (2*i+1)
  · rintro _ ⟨p,⟨q,hq,h⟩,rfl⟩
    obtain ⟨r,e',le⟩ := f.sectionLe q p h
    exact ⟨r,H.upward hq le,e'⟩
end Order

/-- One countable measurable ground works for every internal forcing
and every positive initial condition. The output here is the full
extension, prior to restricting to symmetric names. -/
theorem genericFromCon (con : Consistent Source) :
    ∃ M : Structure.{0}, M.Models Source ∧
      ∀ (P : Order M) (p : P.Pos), ∃ (z : M.Models ZF) (G : M.Domain → Prop),
        Generic_d M P.B P.R P.z G ∧ G p.val ∧
        (extension_l M z P.B P.R P.z G).Models ZFC ∧
        ∃ d : Nat → (extension_l M z P.B P.R P.z G).Domain, Function.Surjective d := by
  obtain ⟨M,C,κ,m,e,he⟩ := countableSource con
  refine ⟨M,sourceIff.mpr ⟨C,κ,m⟩,fun P p => ?_⟩
  obtain ⟨G,g,hit⟩ := P.through e he p
  exact ⟨ZFC.models_zf_l C,G,g,hit,preserves_zfc_l P.laws C g,
    extension_countable_l (ZFC.models_zf_l C) e he⟩
end KY
