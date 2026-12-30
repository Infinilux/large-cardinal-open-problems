import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic

namespace Banerjee
open Polynomial

/-- An Artin--Schreier quadratic has a root in an algebraically closed field. -/
theorem exists_square_add (K : Type*) [Field K] [IsAlgClosed K] (z : K) : ∃ t : K, t^2+t=z := by
  let p : K[X] := X^2+(X-C z)
  have hp : p.degree=2 := by
    unfold p
    have hd : (X-C z : K[X]).degree < (X^2 : K[X]).degree := by
      apply lt_of_le_of_lt (degree_sub_le _ _)
      rw [degree_X_pow,degree_X]
      exact max_lt (by decide) ((degree_C_le).trans_lt (by decide))
    rw [degree_add_eq_left_of_degree_lt hd,degree_X_pow]
    rfl
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root p (by rw [hp]; decide)
  have ht' : t^2+(t-z)=0 := by simpa [IsRoot,p] using ht
  exact ⟨t,by linear_combination ht'⟩

/-- Elementary field-theoretic lemma used for Form 233 in the finite
partition model. Both characteristics are covered, without appealing
to the Artin--Schreier theorem about involutions of algebraically closed fields. -/
theorem algClosed_involution_fixed_i {K : Type*} [Field K] [IsAlgClosed K]
    (σ : K≃+*K) (hσ : Function.Involutive σ) (i : K) (hi : i^2= -1) (hfix : σ i=i) :
    ∀ x : K, σ x=x := by
  intro b
  by_contra hb
  by_cases h2 : (2:K)=0
  · have hdbl (x : K) : x+x=0 := by rw [←two_mul,h2,zero_mul]
    let d := b+σ b
    have hd : d≠0 := by
      intro hz
      apply hb
      change b+σ b=0 at hz
      linear_combination hz-hdbl b
    have hdσ : σ d=d := by simp [d,hσ b,add_comm]
    let a := b/d
    have hσb : σ b=b+d := by
      change σ b=b+(b+σ b)
      linear_combination -hdbl b
    have haσ : σ a=a+1 := by
      unfold a
      rw [map_div₀,hdσ,hσb,add_div,div_self hd]
    let c := a^2+a
    have hcσ : σ c=c := by
      unfold c
      rw [map_add,map_pow,haσ]
      linear_combination (a+1)*h2
    obtain ⟨t,ht⟩ := exists_square_add K (c*a)
    let w := t+σ t
    have hwfix : σ w=w := by simp [w,hσ t,add_comm]
    have hσt := congrArg σ ht
    rw [map_add,map_pow,map_mul,hcσ,haσ] at hσt
    have hw : w^2+w=c := by
      change (t+σ t)^2+(t+σ t)=c
      linear_combination ht+hσt+(t*σ t+c*a)*h2
    have hw' : w^2+w=a^2+a := hw
    have hfac : (w+a)*(w+a+1)=0 := by
      linear_combination hw'+(a^2+a+w*a)*h2
    rcases mul_eq_zero.mp hfac with h|h
    · have he : w=a := by linear_combination h-hdbl a
      rw [he,haσ] at hwfix
      exact one_ne_zero (by linear_combination hwfix : (1:K)=0)
    · have he : w=a+1 := by linear_combination h-hdbl (a+1)
      rw [he,map_add,map_one,haσ] at hwfix
      exact one_ne_zero (by linear_combination hwfix : (1:K)=0)
  · let a := b-σ b
    have ha : a≠0 := fun hz => hb (sub_eq_zero.mp hz).symm
    have haσ : σ a= -a := by
      simp only [a,map_sub,hσ b]
      ring
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq a (n:=2) (by decide)
    have ht0 : t≠0 := by intro hz; apply ha; simpa [hz] using ht.symm
    have hsq : (σ t)^2=(i*t)^2 := by
      rw [← map_pow,ht,haσ,mul_pow,hi,ht]
      ring
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h|h
    · have hs := congrArg σ h
      rw [hσ t,map_mul,hfix,h] at hs
      have htn : t= -t := by
        calc t=i*(i*t) := hs
             _ = i^2*t := by ring
             _ = -t := by rw [hi]; ring
      exact ht0 ((mul_eq_zero.mp (show (2:K)*t=0 by linear_combination htn)).resolve_left h2)
    · have hs := congrArg σ h
      rw [hσ t,map_neg,map_mul,hfix,h] at hs
      have htn : t= -t := by
        calc t= -(i*(-(i*t))) := hs
             _ = i^2*t := by ring
             _ = -t := by rw [hi]; ring
      exact ht0 ((mul_eq_zero.mp (show (2:K)*t=0 by linear_combination htn)).resolve_left h2)

end Banerjee

#print axioms Banerjee.algClosed_involution_fixed_i
