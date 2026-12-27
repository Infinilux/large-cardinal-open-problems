import KY.External
import KY.Pullback

/-! Statement-level counterpart of PriorEastonForcingCodes.ExternalF.
The carrier is the positive part of a coded order. A trace is
membership in one ground set, with no collection of external subsets. -/
namespace KY.Order
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (P : Order M)

structure ExternalF (F : P.Pos → Prop) : Prop where
  nonempty : ∃ p, F p
  up : ∀ {p q}, F p → P.pre.le p q → F q
  directed : ∀ {p q}, F p → F q → ∃ r, F r ∧ P.pre.le r p ∧ P.pre.le r q
  meet : ∀ D : M.Domain, (∀ q : P.Pos, ∃ r, P.pre.le r q ∧ M.mem r.val D) →
    ∃ q, F q ∧ M.mem q.val D

theorem traceOfGeneric {G : M.Domain → Prop} (g : Generic_d M P.B P.R P.z G) :
    P.ExternalF (fun p => G p.val) := by
  obtain ⟨x,hx⟩ := g.inhabited
  refine ⟨⟨⟨x,g.proper x hx⟩,hx⟩,fun {_ q} h le => g.upward _ _ h q.property.1 le,?_,?_⟩
  · intro p q hp hq
    obtain ⟨r,hr,rp,rq⟩ := g.directed _ _ hp hq
    exact ⟨⟨r,g.proper _ hr⟩,hr,rp,rq⟩
  · intro D d
    have localDense : Dense_d M P.B P.R P.z (fun q => M.mem q D) x := by
      intro q hq
      obtain ⟨r,rq,hit⟩ := d ⟨q,hq.1,hq.2.1⟩
      exact ⟨r.val,⟨r.property.1,r.property.2,rq⟩,hit⟩
    obtain ⟨q,hq,hit⟩ := g.meets _ hx D localDense
    exact ⟨⟨q,g.proper q hq⟩,hq,hit⟩

/-- A dense trace below a condition can be completed in the ground
by adjoining the conditions incompatible with that condition. -/
theorem genericOfTrace (Z : M.Models ZF) {G : M.Domain → Prop}
    (proper : ∀ p, G p → M.mem p P.B ∧ p ≠ P.z)
    (f : P.ExternalF (fun p => G p.val)) : Generic_d M P.B P.R P.z G := by
  obtain ⟨x,hx⟩ := f.nonempty
  refine ⟨proper,⟨x.val,hx⟩,?_,?_,?_⟩
  · intro p q hp hq pq
    have nq : q ≠ P.z := fun h => (proper p hp).2 (P.laws.zero p (proper p hp).1 (h ▸ pq))
    exact f.up (p := ⟨p,proper p hp⟩) (q := ⟨q,hq,nq⟩) hp pq
  · intro p q hp hq
    obtain ⟨r,hr,rp,rq⟩ := f.directed (p := ⟨p,proper p hp⟩) (q := ⟨q,proper q hq⟩) hp hq
    exact ⟨r.val,hr,rp,rq⟩
  intro p hp D dense
  let B := P.B
  let R := P.R
  let z := P.z
  obtainₛ E,he := ⟪q ∈ B | q ∈ D ∨ ¬ Cmp_d(B,R,z,q,p)⟫
  have total (q : P.Pos) : ∃ r, P.pre.le r q ∧ M.mem r.val E := by
    by_cases c : Cmp_d M B R z q.val p
    · obtain ⟨s,sq,sp⟩ := c
      obtain ⟨r,rs,hit⟩ := dense s ⟨sq.1,sq.2.1,sp⟩
      exact ⟨⟨r,rs.1,rs.2.1⟩,(below_trans_l P.laws q.property.1 rs sq).2.2,
        (he r).mpr ⟨rs.1,.inl hit⟩⟩
    · exact ⟨q,P.pre.le_refl q,(he _).mpr ⟨q.property.1,.inr c⟩⟩
  obtain ⟨q,hq,hit⟩ := f.meet E total
  obtain ⟨r,_,rq,rp⟩ := f.directed (p := q) (q := ⟨p,proper p hp⟩) hq hp
  exact ⟨q.val,hq,((he _).mp hit).2.resolve_right fun n =>
    n ⟨r.val,⟨r.property.1,r.property.2,rq⟩,rp⟩⟩

theorem traceIff (Z : M.Models ZF) {G : M.Domain → Prop} :
    Generic_d M P.B P.R P.z G ↔
      (∀ p, G p → M.mem p P.B ∧ p ≠ P.z) ∧ P.ExternalF (fun p => G p.val) :=
  ⟨fun g => ⟨g.proper,P.traceOfGeneric g⟩,fun h => P.genericOfTrace Z h.1 h.2⟩

theorem externalThrough (e : Nat → M.Domain) (he : Function.Surjective e) (p : P.Pos) :
    ∃ F, P.ExternalF F ∧ F p := by
  obtain ⟨G,g,h⟩ := P.through e he p
  exact ⟨_,P.traceOfGeneric g,h⟩
end KY.Order
