import AbelianVariableRetractCheck

/-!
# §7, the canonical torsion transversal from an actual specified basis

The subgroup is the range of the injective map from finitely supported
integer basis coordinates into the ambient torsion-free abelian group.
Here the quotient is the actual quotient by that range, and the subgroup
residue is the image of pointwise integer remainder. The residue and
divisibility laws are derived, not given as hypotheses.
-/

namespace AbelianTorsionBasis
open Lean.Grind AbelianRingRetract AbelianVariableRetract
set_option autoImplicit false
universe u v
variable {F : Type u} [IntModule F] {B : Type v}

/-- Finite-coordinate linear presentation of one specified basis. -/
structure BasisMap (F : Type u) [IntModule F] (B : Type v) where
  app : Vec Int B → F
  sub : ∀ f g, app (f.sub g) = app f - app g
  scale : ∀ (a : Int) f, app (f.scale a) = a • app f
  inj : ∀ f g, app f = app g → f = g

variable (A : BasisMap F B)

def Mem (x : F) : Prop := ∃ b, A.app b = x

theorem app_zero : A.app Vec.zero = 0 := by
  have h := A.sub Vec.zero Vec.zero
  rw [Vec.sub_self,AddCommGroup.sub_self] at h
  exact h

theorem zero_mem : Mem A 0 := ⟨Vec.zero,app_zero A⟩

theorem sub_mem {x y : F} (hx : Mem A x) (hy : Mem A y) : Mem A (x - y) := by
  obtain ⟨f,rfl⟩ := hx
  obtain ⟨g,rfl⟩ := hy
  exact ⟨f.sub g,A.sub f g⟩

theorem scale_mem (a : Int) {x : F} (hx : Mem A x) : Mem A (a • x) := by
  obtain ⟨f,rfl⟩ := hx
  exact ⟨f.scale a,A.scale a f⟩

private theorem zero_sub (x : F) : 0 - x = -x := by
  rw [AddCommGroup.sub_eq_add_neg,AddCommMonoid.zero_add]

private theorem sub_zero (x : F) : x - 0 = x := by
  rw [AddCommGroup.sub_eq_add_neg,AddCommGroup.neg_zero,AddCommMonoid.add_zero]

private theorem add_swap (x y z : F) : x + (y + z) = y + (x + z) := by
  rw [← AddCommMonoid.add_assoc, AddCommMonoid.add_comm x y, AddCommMonoid.add_assoc]

private theorem sub_sub_shared (x y z : F) : (x - y) - (z - y) = x - z := by
  simp only [AddCommGroup.sub_eq_add_neg,AddCommGroup.neg_add,AddCommGroup.neg_neg,
    AddCommMonoid.add_assoc]
  rw [add_swap (-y) (-z),AddCommGroup.neg_add_cancel,AddCommMonoid.add_zero]

private theorem diff_symm {x y : F} (h : Mem A (x - y)) : Mem A (y - x) := by
  have hh := sub_mem A (zero_mem A) h
  rwa [zero_sub,AddCommGroup.neg_sub] at hh

def cosetSetoid : Setoid F where
  r x y := Mem A (x - y)
  iseqv := {
    refl := fun x => by rw [AddCommGroup.sub_self]; exact zero_mem A
    symm := fun h => diff_symm A h
    trans := fun {x y z} h₁ h₂ => by
      have h := sub_mem A h₁ (diff_symm A h₂)
      rwa [sub_sub_shared] at h
  }

abbrev Q := Quotient (cosetSetoid A)

def project (x : F) : Q A := Quotient.mk (cosetSetoid A) x

theorem project_eq_iff {x y : F} : project A x = project A y ↔ Mem A (x - y) := by
  constructor
  · intro h
    exact @Quotient.exact F (cosetSetoid A) x y h
  · intro h
    exact @Quotient.sound F (cosetSetoid A) x y h

theorem project_sub_mem (x : F) {g : F} (hg : Mem A g) :
    project A (x - g) = project A x := by
  apply (project_eq_iff A).mpr
  have h : (x - g) - x = -g := by
    rw [AddCommGroup.sub_eq_add_neg x g,AddCommGroup.sub_eq_add_neg (x + -g) x,
      AddCommMonoid.add_assoc,AddCommMonoid.add_comm (-g) (-x),
      ← AddCommMonoid.add_assoc,AddCommGroup.add_neg_cancel,AddCommMonoid.zero_add]
  rw [h,← zero_sub]
  exact sub_mem A (zero_mem A) hg

def quotientScale (n : Int) (q : Q A) : Q A :=
  Quotient.lift (fun x => project A (n • x)) (fun x y h => by
    apply (project_eq_iff A).mpr
    rw [← IntModule.zsmul_sub]
    exact scale_mem A n h) q

theorem annihilated_iff {q : Q A} {x : F} (hx : project A x = q) (n : Int) :
    quotientScale A n q = project A 0 ↔ Mem A (n • x) := by
  subst q
  change project A (n • x) = project A 0 ↔ Mem A (n • x)
  rw [project_eq_iff A,sub_zero]

/-- Actual basis residues, expressed relationally so merely having a
coordinate preimage is enough. The coefficients use integer remainder. -/
def Res (n : Int) (x r : F) : Prop :=
  ∃ f : Vec Int B, A.app f = x ∧ r = A.app (remVec n f)

theorem res_total_unique (n : Int) (x : F) (hx : Mem A x) :
    ∃ r, Res A n x r ∧ ∀ s, Res A n x s → s = r := by
  obtain ⟨f,rfl⟩ := hx
  refine ⟨_,⟨f,rfl,rfl⟩,?_⟩
  rintro s ⟨g,hg,rfl⟩
  rw [A.inj g f hg]

/-- Congruence modulo nG entails equality of the actual residue by the
coordinate-wise congruence law on finitely supported integer vectors. -/
theorem res_congruent {n : Int} {x y r s : F}
    (hr : Res A n x r) (hs : Res A n y s)
    (h : ∃ g, Mem A g ∧ x - y = n • g) : r = s := by
  obtain ⟨f,rfl,rfl⟩ := hr
  obtain ⟨e,rfl,rfl⟩ := hs
  obtain ⟨g,⟨w,rfl⟩,hg⟩ := h
  have he : f.sub e = w.scale n := A.inj _ _ (by rw [A.sub,A.scale]; exact hg)
  exact congrArg A.app (rem_eq_of_sub_multiple n he)

theorem res_actual_division {n : Int} {x r : F} (hr : Res A n x r) :
    ∃ g, Mem A g ∧ x - n • g = r := by
  obtain ⟨f,rfl,rfl⟩ := hr
  refine ⟨A.app (divVec n f),⟨divVec n f,rfl⟩,?_⟩
  have h := congrArg A.app (rem_sub n f)
  rw [A.sub,A.scale] at h
  exact AddCommGroup.sub_eq_iff.mpr
    ((AddCommGroup.sub_eq_iff.mp h).trans (AddCommMonoid.add_comm _ _))

def CanonicalAt (q : Q A) (n : Nat) (z : F) : Prop :=
  project A z = q ∧ ∀ x, project A x = q → Res A (n : Int) ((n : Int) • x) ((n : Int) • z)

/-- This is the quotient section for a single positive annihilator n,
computed from the one specified basis of the subgroup. -/
theorem canonical_at_ex (tf : ∀ n : Int, n ≠ 0 → ∀ x y : F, n • x = n • y → x = y)
    (q : Q A) (n : Nat) (np : 0 < n)
    (h : quotientScale A (n : Int) q = project A 0) :
    ∃ z, CanonicalAt A q n z ∧ ∀ y, CanonicalAt A q n y → y = z := by
  have hlift : ∃ x, project A x = q :=
    Quotient.ind (motive := fun q => ∃ x, project A x = q) (fun x => ⟨x,rfl⟩) q
  obtain ⟨x,hx⟩ := hlift
  obtain ⟨r,hr,hrIdent⟩ := res_total_unique A (n : Int) ((n : Int) • x)
    ((annihilated_iff A hx (n : Int)).mp h)
  obtain ⟨g,hg,he⟩ := res_actual_division A hr
  let z := x - g
  have hz : (n : Int) • z = r := (IntModule.zsmul_sub _ _ _).trans he
  refine ⟨z,⟨(project_sub_mem A x hg).trans hx,?_⟩,?_⟩
  · intro y hy
    obtain ⟨s,hs,_⟩ := res_total_unique A (n : Int) ((n : Int) • y)
      ((annihilated_iff A hy (n : Int)).mp h)
    have h₁ := (project_eq_iff A).mp (hx.trans hy.symm)
    have eq := res_congruent A hr hs ⟨x - y,h₁,(IntModule.zsmul_sub _ _ _).symm⟩
    exact (hz.trans eq).symm ▸ hs
  · intro y hy
    exact tf (n : Int) (by omega) y z ((hrIdent _ (hy.2 x hx)).trans hz.symm)

def Torsion (q : Q A) : Prop :=
  ∃ n : Nat, 0 < n ∧ quotientScale A (n : Int) q = project A 0

def ExactOrder (q : Q A) (n : Nat) : Prop :=
  (0 < n ∧ quotientScale A (n : Int) q = project A 0) ∧
    ∀ k : Nat, k < n → ¬ (0 < k ∧ quotientScale A (k : Int) q = project A 0)

theorem exact_order_unique {q : Q A} {n k : Nat} (hn : ExactOrder A q n)
    (hk : ExactOrder A q k) : n = k := by
  rcases Nat.lt_trichotomy n k with h | h | h
  · exact False.elim (hk.2 n h hn.1)
  · exact h
  · exact False.elim (hn.2 k h hk.1)

private theorem least_decidable (P : Nat → Prop) [DecidablePred P] (n : Nat) (h : P n) :
    ∃ k, P k ∧ ∀ j, j < k → ¬ P j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    letI : Decidable (∃ j, j < n ∧ P j) := Nat.decidableExistsLT n
    by_cases h' : ∃ j, j < n ∧ P j
    · obtain ⟨j,hj,hp⟩ := h'
      exact ih j hj hp
    · exact ⟨n,h,fun j hj hp => h' ⟨j,hj,hp⟩⟩

theorem exact_order_ex [DecidableEq (Q A)] {q : Q A} (hq : Torsion A q) :
    ∃ n, ExactOrder A q n := by
  obtain ⟨n,hn,ha⟩ := hq
  exact least_decidable (fun k => 0 < k ∧ quotientScale A (k : Int) q = project A 0) n ⟨hn,ha⟩

/-- The single-valued canonical graph on the torsion quotient. Decidability
of equality is an explicit classical-logic input, not Lean's choice axiom.
The graph is constructed without choosing any indexed lift, basis listing,
or subgroup divisibility witness. -/
theorem canonical_torsion_section [DecidableEq (Q A)]
    (tf : ∀ n : Int, n ≠ 0 → ∀ x y : F, n • x = n • y → x = y) :
    ∃ G : Q A → F → Prop,
      (∀ q, Torsion A q → ∃ z, G q z ∧ ∀ y, G q y → y = z) ∧
      (∀ q z, G q z → project A z = q ∧ Torsion A q) := by
  let G := fun q z => ∃ n, ExactOrder A q n ∧ CanonicalAt A q n z
  refine ⟨G,?_ ,?_⟩
  · intro q h
    obtain ⟨n,hn⟩ := exact_order_ex A h
    obtain ⟨z,hz,hu⟩ := canonical_at_ex A tf q n hn.1.1 hn.1.2
    refine ⟨z,⟨n,hn,hz⟩,?_⟩
    rintro y ⟨k,hk,hy⟩
    exact hu y (exact_order_unique A hk hn ▸ hy)
  · rintro q z ⟨n,hn,hz⟩
    exact ⟨hz.1,n,hn.1⟩

end AbelianTorsionBasis

#print axioms AbelianTorsionBasis.res_congruent
#print axioms AbelianTorsionBasis.res_actual_division
#print axioms AbelianTorsionBasis.canonical_torsion_section
