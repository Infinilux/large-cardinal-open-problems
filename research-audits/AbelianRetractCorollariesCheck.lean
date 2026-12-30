import AbelianTaggedEpimorphismCheck

/-!
# Two remaining structural steps in Abelian Nielsen–Schreier §§5–6

A free ideal in the ambient ring cannot have two distinct basis elements:
the coefficient vector having the two generators crosswise as coefficients
would be nonzero but map to zero. A nonzero free ideal is thus principal.
Here “basis” is the stated injective and onto finite-coordinate map.

The map h in §6 is additive on the actual two-summand finite-support space.
Its scalar law and surjectivity were checked in AbelianTaggedEpimorphismCheck.
-/

namespace AbelianRetractCorollaries
open AbelianRingRetract AbelianTaggedEpimorphism Lean.Grind
set_option autoImplicit false
universe u v
variable {R : Type u} [CommRing R] [DecidableEq R]

/-- The scalar-valued linear map giving the finite linear combination of
the stated hypothetical basis. Its image is the ideal in question. -/
structure FreeIdealPresentation (R : Type u) [CommRing R] [DecidableEq R]
    (B : Type v) (Q : R → Prop) where
  app : Vec R B → R
  zero : app Vec.zero = 0
  add : ∀ f g, app (f.add g) = app f + app g
  scale : ∀ r f, app (f.scale r) = r * app f
  inj : ∀ f g, app f = app g → f = g
  range : ∀ r, Q r ↔ ∃ f, app f = r

variable {B : Type v} [DecidableEq B] {Q : R → Prop}
variable (P : FreeIdealPresentation R B Q)

omit [DecidableEq B] in
private theorem presentation_sub (f g : Vec R B) :
    P.app (f.sub g) = P.app f - P.app g := by
  have he : P.app f = P.app (f.sub g) + P.app g := by
    rw [← P.add,Vec.sub_add_cancel]
  exact (AddCommGroup.sub_eq_iff.mpr he).symm

theorem generators_nonzero (nontrivial : (1 : R) ≠ 0) (b : B) :
    P.app (Vec.unit b) ≠ 0 := by
  intro h
  have he : (Vec.unit b : Vec R B) = Vec.zero := P.inj _ _ (h.trans P.zero.symm)
  have hb := congrArg (fun f : Vec R B => f.coeff b) he
  exact nontrivial (by simpa [Vec.unit,Vec.zero] using hb)

include P

theorem basis_subsingleton (nontrivial : (1 : R) ≠ 0) (b c : B) : b = c := by
  by_cases h : b = c
  · exact h
  · let rb := P.app (Vec.unit b)
    let rc := P.app (Vec.unit c)
    let vector := ((Vec.unit b).scale rc).sub ((Vec.unit c).scale rb)
    have hv : P.app vector = 0 := by
      unfold vector
      rw [presentation_sub,P.scale,P.scale]
      change rc * rb - rb * rc = 0
      rw [CommSemiring.mul_comm rc rb,AddCommGroup.sub_self]
    have he : vector = Vec.zero := P.inj _ _ (hv.trans P.zero.symm)
    have hc := congrArg (fun f : Vec R B => f.coeff b) he
    change rc * (if b = b then 1 else 0) - rb * (if b = c then 1 else 0) = 0 at hc
    simp [h,Semiring.mul_one,Semiring.mul_zero] at hc
    have hz : rc = 0 := by simpa only [Ring.sub_eq_add_neg,AddCommGroup.neg_zero,Semiring.add_zero] using hc
    exact False.elim (generators_nonzero P nontrivial c hz)

omit [DecidableEq B] in
private theorem generator_exists (h : ∃ r, Q r ∧ r ≠ 0) : Nonempty B := by
  obtain ⟨r,hr,h0⟩ := h
  obtain ⟨f,hf⟩ := (P.range r).mp hr
  obtain ⟨l,hl⟩ := f.finite
  cases l with
  | nil =>
    have he : f = Vec.zero := by
      ext j
      change f.coeff j = 0
      by_cases h' : f.coeff j = 0
      · exact h'
      · exact False.elim (List.not_mem_nil (hl j h'))
    exact False.elim (h0 (hf.symm.trans (by rw [he,P.zero])))
  | cons b _ => exact ⟨b⟩

/-- The domain/PID corollary uses this with Q a nonzero ideal. The lemma
does not need no-zero-divisors: the displayed cross relation works in any
nontrivial commutative ring whenever such a free presentation exists. -/
theorem nonzero_free_ideal_principal (nontrivial : (1 : R) ≠ 0)
    (h : ∃ r, Q r ∧ r ≠ 0) :
    ∃ r, Q r ∧ r ≠ 0 ∧ ∀ s, Q s ↔ Multiple r s := by
  obtain ⟨b⟩ := generator_exists P h
  let r := P.app (Vec.unit b)
  refine ⟨r,(P.range _).mpr ⟨Vec.unit b,rfl⟩,generators_nonzero P nontrivial b,fun s => ?_⟩
  constructor
  · intro hs
    obtain ⟨f,hf⟩ := (P.range s).mp hs
    have he : f = (Vec.unit b).scale (f.coeff b) := by
      ext c
      have hcb : c = b := basis_subsingleton P nontrivial c b
      subst c
      change f.coeff b = f.coeff b * (if b = b then 1 else 0)
      simp [Semiring.mul_one]
    refine ⟨f.coeff b,?_⟩
    calc
      s = P.app f := hf.symm
      _ = P.app ((Vec.unit b).scale (f.coeff b)) := congrArg P.app he
      _ = r * f.coeff b := by rw [P.scale,CommSemiring.mul_comm]
  · rintro ⟨a,rfl⟩
    apply (P.range _).mpr
    exact ⟨(Vec.unit b).scale a,(P.scale _ _).trans (CommSemiring.mul_comm a r)⟩

omit P

section Additivity
universe w
variable {I : Type v} {X : I → Type w} [DecidableEq I] [DecidableEq (Sigma X)]

def pairAdd (p r : Vec R (Sigma X) × Vec R I) : Vec R (Sigma X) × Vec R I :=
  (p.1.add r.1,p.2.add r.2)

private theorem rearrange_add {A : Type v} (u v x y : Vec R A) :
    (u.add v).add (x.add y) = (u.add x).add (v.add y) := by
  ext j
  change (u.coeff j + v.coeff j) + (x.coeff j + y.coeff j) =
    (u.coeff j + x.coeff j) + (v.coeff j + y.coeff j)
  rw [Semiring.add_assoc, ← Semiring.add_assoc (v.coeff j), Semiring.add_comm (v.coeff j),
    Semiring.add_assoc (x.coeff j), ← Semiring.add_assoc (u.coeff j)]

/-- The one graph of h respects addition as well as scalar multiplication. -/
theorem diffGraph_add {m : I → R} {p r : Vec R (Sigma X) × Vec R I} {u v : Vec R I}
    (hp : DiffGraph m p u) (hr : DiffGraph m r v) :
    DiffGraph m (pairAdd p r) (u.add v) := by
  change TaggedGraph (p.1.add r.1) ((u.add v).add (diagonal m (p.2.add r.2)))
  rw [diagonal_add,rearrange_add]
  exact taggedGraph_add hp hr

end Additivity
end AbelianRetractCorollaries

#print axioms AbelianRetractCorollaries.nonzero_free_ideal_principal
#print axioms AbelianRetractCorollaries.diffGraph_add
