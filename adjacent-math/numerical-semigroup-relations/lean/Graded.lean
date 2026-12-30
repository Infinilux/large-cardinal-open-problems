import Series

namespace TangentCone
open Lean.Grind Std
variable {R : Type} [Ring R]

namespace Generators
variable {e : Nat} (S : Generators e)

theorem grade_eq_mod_next {d : Nat} {a b : Series R}
    (ha : S.Filtered d a) (hb : S.Filtered d b) :
    S.grade d a=S.grade d b ↔ S.Filtered (d+1) (fun n => a n-b n) := by
  classical
  constructor
  · intro h n hn
    have hne : a n≠b n := fun he => hn (by dsimp; rw [he]; grind)
    have hr : S.Representable n ∧ d≤S.ord n := by
      by_cases hza : a n=0
      · exact hb n (fun hzb => hne (hza.trans hzb.symm))
      · exact ha n hza
    refine ⟨hr.1,?_⟩
    by_cases he : S.ord n=d
    · have hh := congrFun h n
      simp [grade,hr.1,he] at hh
      exact False.elim (hne hh)
    · omega
  · intro h
    funext n
    by_cases hn : S.Representable n ∧ S.ord n=d
    · simp only [grade,hn]
      by_cases he : a n=b n
      · exact he
      · have hh : a n-b n≠0 := by
          intro hz; apply he; grind
        have hh' := h n hh
        omega
    · simp [grade,hn]

/-- The quotient relation really is the quotient modulo the next ideal
power, not merely an arbitrary coefficient equivalence. -/
theorem graded_quotient_iff {d : Nat} (a b : S.FilteredSeries (R:=R) d) :
    Quotient.mk (S.filtrationSetoid d) a=Quotient.mk (S.filtrationSetoid d) b ↔
      S.IdealPower (d+1) (fun n => a.val n-b.val n) := by
  rw [← S.filtered_idealPower]
  constructor
  · intro h
    exact (S.grade_eq_mod_next a.property b.property).mp (Quotient.exact h)
  · intro h
    exact Quotient.sound ((S.grade_eq_mod_next a.property b.property).mpr h)

/-- Every homogeneous initial form has a finite monomial expansion, with
a unique coefficient at each semigroup exponent of the given order. -/
theorem finite_monomial_expansion {d : Nat} {a : Series R} (ha : S.ExactDegree d a) :
    ∀ n,a n=coeffSum (S.maxGen*d+1) (fun j => monomial j (a j) n) := by
  intro n
  by_cases hn : a n=0
  · rw [hn,coeffSum_congr _ (g:=fun _ => 0) ?_,coeffSum_zero]
    intro j _
    by_cases h : n=j
    · subst j; simp [monomial,hn]
    · simp [monomial,h]
  · have h := S.degree_bound ha hn
    rw [coeffSum_congr _ (g:=fun j => if j=n then a n else 0) ?_,coeffSum_single (by omega)]
    intro j _
    by_cases he : j=n
    · subst j; simp [monomial]
    · have he' : n≠j := fun h => he h.symm
      simp [monomial,he,he']

/-- Multiplying by a minimal generator in the homogeneous coordinate
model is precisely the monomial action used in the explicit Koszul
boundary matrix. -/
theorem generator_product (hm : S.Minimal) (i : Fin (e+1)) {s : Nat}
    (hs : S.Representable s) :
    S.grade (S.ord s+1) (convolution (monomial s (1:R)) (monomial (S.g i) 1)) =
      match S.variableAction i s with
      | none => fun _ => 0
      | some n => monomial n 1 := by
  have h := S.graded_monomial_product hs (S.rep_gen i) (1:R) 1
  rw [S.ord_generator hm i,← S.variable_eq_monMul hm i] at h
  rw [Semiring.one_mul] at h
  exact h

#print axioms graded_quotient_iff
#print axioms finite_monomial_expansion
#print axioms generator_product
end Generators
end TangentCone
