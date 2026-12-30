import Std
/-! Abelian Nielsen–Schreier paper §7. The basis residue/divisibility
interface is the coefficient calculation from §1. This file derives
existence and uniqueness of the section, not a choice of initial lifts. -/
namespace AbelianTorsionSection
universe u v
structure Data (F : Type u) (Q : Type v) where
  project : F → Q
  mul : Nat → F → F
  sub : F → F → F
  inSubgroup : F → Prop
  residue : Nat → F → F
  injectiveMul : ∀ n, 0 < n → ∀ x y, mul n x = mul n y → x = y
  subMul : ∀ n x y, mul n (sub x y) = sub (mul n x) (mul n y)
  sameCoset : ∀ x y, project x = project y ↔ inSubgroup (sub x y)
  subtractSubgroup : ∀ x g, inSubgroup g → project (sub x g) = project x
  residueCongruent : ∀ n x y, 0 < n → inSubgroup x → inSubgroup y →
    (∃ g, inSubgroup g ∧ sub x y = mul n g) → residue n x = residue n y
  residueDivide : ∀ n x, 0 < n → inSubgroup x →
    ∃ g, inSubgroup g ∧ sub x (mul n g) = residue n x

variable {F : Type u} {Q : Type v} (d : Data F Q)

def IsCanonical (q : Q) (n : Nat) (z : F) : Prop :=
  d.project z = q ∧ ∀ x, d.project x = q → d.mul n z = d.residue n (d.mul n x)

theorem residue_independent (q : Q) (n : Nat) (hn : 0 < n)
    (torsion : ∀ x, d.project x = q → d.inSubgroup (d.mul n x))
    (x y : F) (hx : d.project x = q) (hy : d.project y = q) :
    d.residue n (d.mul n x) = d.residue n (d.mul n y) := by
  refine d.residueCongruent n _ _ hn (torsion x hx) (torsion y hy) ?_
  exact ⟨d.sub x y, (d.sameCoset x y).mp (hx.trans hy.symm), (d.subMul n x y).symm⟩

theorem canonical_existsUnique (q : Q) (n : Nat) (hn : 0 < n)
    (lift : ∃ x, d.project x = q)
    (torsion : ∀ x, d.project x = q → d.inSubgroup (d.mul n x)) :
    ∃ z, IsCanonical d q n z ∧ ∀ w, IsCanonical d q n w → w = z := by
  obtain ⟨x,hx⟩ := lift
  obtain ⟨g,hg,he⟩ := d.residueDivide n _ hn (torsion x hx)
  let z := d.sub x g
  have hz : d.mul n z = d.residue n (d.mul n x) :=
    (d.subMul n x g).trans he
  refine ⟨z,⟨(d.subtractSubgroup x g hg).trans hx, ?_⟩, ?_⟩
  · intro y hy
    exact hz.trans (residue_independent d q n hn torsion x y hx hy)
  · intro w hw
    exact d.injectiveMul n hn w z ((hw.2 x hx).trans hz.symm)

/-- No choice across the quotient classes or any family of lifts is
performed: the relation is total and functional by per-class elimination. -/
theorem canonical_graph (order : Q → Nat)
    (positive : ∀ q, 0 < order q)
    (lifts : ∀ q, ∃ x, d.project x = q)
    (torsion : ∀ q x, d.project x = q → d.inSubgroup (d.mul (order q) x)) :
    ∃ R : Q → F → Prop, (∀ q, ∃ z, R q z ∧ ∀ w, R q w → w = z) ∧
      (∀ q z, R q z → d.project z = q) := by
  refine ⟨fun q z => IsCanonical d q (order q) z, ?_, fun _ _ h => h.1⟩
  intro q
  exact canonical_existsUnique d q (order q) (positive q) (lifts q) (torsion q)

/-- §7 converse. A finitely supported coset representative whose block
sum is 1 modulo m has a nonempty block support. The supplied listing
is a support witness, not data used to define the resulting subset. -/
theorem block_support_nonempty {I : Type u}
    (coef : I → Int) (support : List I)
    (covers : ∀ i, coef i ≠ 0 → i ∈ support)
    (m : Int)
    (sumMod : (support.map coef).sum % m = 1) :
    (∃ i, coef i ≠ 0) ∧ ∀ i, coef i ≠ 0 → i ∈ support := by
  refine ⟨?_, covers⟩
  have nz : (support.map coef).sum ≠ 0 := by
    intro h
    rw [h, Int.zero_emod] at sumMod
    omega
  have witness : ∀ xs : List I, (xs.map coef).sum ≠ 0 → ∃ i, coef i ≠ 0 := by
    intro xs
    induction xs with
    | nil => exact fun h => False.elim (h rfl)
    | cons x xs ih =>
      intro hn
      by_cases h : coef x = 0
      · apply ih
        simpa [List.map_cons, List.sum_cons, h] using hn
      · exact ⟨x,h⟩
  exact witness support nz

end AbelianTorsionSection
#print axioms AbelianTorsionSection.residue_independent
#print axioms AbelianTorsionSection.canonical_existsUnique
#print axioms AbelianTorsionSection.canonical_graph
#print axioms AbelianTorsionSection.block_support_nonempty
