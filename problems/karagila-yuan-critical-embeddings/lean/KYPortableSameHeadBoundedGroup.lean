import KYPortableSameHeadActualDiagonal

/-! The genuine portable Easton condition and group pools supply an
actual strict active-coordinate bound for every source group code.
The ground image need not fix the whole group code. -/

set_option Elab.async false
set_option maxHeartbeats 1700000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax
open PortableEaston
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem actual_group_active_bound {Q G D Ω C Bit Cuts z κ g : A}
    (P : Pool R M Q D Ω C Bit Cuts) (B : GroupPool R M G Q D Ω C z)
    (hκ : CodedInitial R M κ) (hω : R (InternalOmega.omega R M) κ)
    (hCut : R κ Cuts) (stages : sub R D κ) (hg : R g G) :
    ∃ β, R β κ ∧ ActiveBelow R M g β := by
  have hp := (P g).mp ((B g).mp hg).1
  obtain ⟨α,hα,hBound⟩ := hp.support κ hCut
  let β := InternalOmega.succ R M α
  have hβ : R β κ := PortableCohen.internal_initial_succ_closed R M hκ hω hα
  refine ⟨β,hβ,?_⟩
  rintro a ⟨t,ht⟩
  obtain ⟨a',n,i,d,b,hTuple,hKey⟩ := hp.valid (pair R M a t) ht
  have e : a=a' := (pair_inj R M (show pair R M a t=pair R M a' (pair R M n (pair R M i (pair R M d b))) from hTuple)).1
  subst a'
  have ha : R a D := hKey.1
  apply (InternalOmega.mem_succ R M α a).mpr
  exact (hBound a ha (stages a ha) ⟨t,ht⟩).elim Or.inr Or.inl

#print axioms actual_group_active_bound
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

