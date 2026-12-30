import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Amsel et al., arXiv:2602.05394v3, Problem 6.4.
The same maximum-error equioscillation need not hold for a least-squares
matrix-sign polynomial, with two actual multiplication gates. The
six-point symmetric equal-weight sample is the discrete ℓ² interpretation.
-/
namespace LeastSquaresEquioscillation
noncomputable section

/-- A straight-line program with two multiplications. Linear combinations
of the identity, input and already-computed products cost no multiplications. -/
structure Program where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  h : ℝ
  i : ℝ
  j : ℝ
  k : ℝ
  l : ℝ
  m : ℝ
  n : ℝ

def gate1 (P : Program) (x : ℝ) : ℝ := (P.a+P.b*x)*(P.c+P.d*x)
def gate2 (P : Program) (x : ℝ) : ℝ :=
  (P.e+P.f*x+P.g*gate1 P x)*(P.h+P.i*x+P.j*gate1 P x)
def eval (P : Program) (x : ℝ) : ℝ :=
  P.k+P.l*x+P.m*gate1 P x+P.n*gate2 P x

def quartic (a b c d e x : ℝ) := a+b*x+c*x^2+d*x^3+e*x^4

theorem program_degree_bound (P : Program) :
    ∃ a b c d e : ℝ, ∀ x, eval P x = quartic a b c d e x := by
  let u := P.a*P.c
  let v := P.a*P.d+P.b*P.c
  let w := P.b*P.d
  let a := P.e+P.g*u
  let b := P.f+P.g*v
  let c := P.g*w
  let d := P.h+P.j*u
  let e := P.i+P.j*v
  let f := P.j*w
  refine ⟨P.k+P.m*u+P.n*a*d,
    P.l+P.m*v+P.n*(a*e+b*d),
    P.m*w+P.n*(a*f+b*e+c*d),
    P.n*(b*f+c*e),P.n*c*f,?_⟩
  intro x
  dsimp [eval,gate2,gate1,quartic,a,b,c,d,e,f,u,v,w]
  ring

def candidate (x : ℝ) := (1006*x-544*x^3)/477

def candidateProgram : Program :=
  ⟨0,1,0,1,0,1,0,0,0,1,0,1006/477,0,-544/477⟩

theorem candidate_feasible (x : ℝ) : eval candidateProgram x = candidate x := by
  norm_num [eval,gate1,gate2,candidateProgram,candidate]
  ring

/-- Squared ℓ² objective on the six symmetric sample points. It is
equivalent to minimizing the Euclidean norm because square root is monotone. -/
def loss (p : ℝ → ℝ) : ℝ :=
  (p (1/2)-1)^2+(p (3/4)-1)^2+(p 1-1)^2+
  (p (-1/2)+1)^2+(p (-3/4)+1)^2+(p (-1)+1)^2

theorem loss_difference (a b c d e : ℝ) :
    loss (quartic a b c d e) = loss candidate +
      2*((a+c*(1/2)^2+e*(1/2)^4)^2+
         (a+c*(3/4)^2+e*(3/4)^4)^2+
         (a+c+e)^2+
         ((b-1006/477)*(1/2)+(d+544/477)*(1/2)^3)^2+
         ((b-1006/477)*(3/4)+(d+544/477)*(3/4)^3)^2+
         ((b-1006/477)+(d+544/477))^2) := by
  unfold loss quartic candidate
  ring

theorem global_optimality (P : Program) : loss candidate ≤ loss (eval P) := by
  obtain ⟨a,b,c,d,e,h⟩ := program_degree_bound P
  have he : eval P = quartic a b c d e := funext h
  rw [he,loss_difference]
  linarith [sq_nonneg (a+c*(1/2)^2+e*(1/2)^4),
    sq_nonneg (a+c*(3/4)^2+e*(3/4)^4),sq_nonneg (a+c+e),
    sq_nonneg ((b-1006/477)*(1/2)+(d+544/477)*(1/2)^3),
    sq_nonneg ((b-1006/477)*(3/4)+(d+544/477)*(3/4)^3),
    sq_nonneg ((b-1006/477)+(d+544/477))]

theorem candidate_odd (x : ℝ) : candidate (-x) = -candidate x := by
  unfold candidate
  ring

theorem sample_residuals :
    candidate (1/2)-1 = -14/159 ∧ candidate (3/4)-1 = 16/159 ∧ candidate 1-1 = -5/159 := by
  norm_num [candidate]

/-- The unique positive-side critical point, used only via an exact
polynomial factorization, no numerical approximation. -/
noncomputable def peak : ℝ := Real.sqrt (503/816)

theorem peak_sq : peak^2 = 503/816 := by
  rw [peak,Real.sq_sqrt]; norm_num

theorem peak_bounds : 1/2 < peak ∧ peak < 1 := by
  have hp : 0 ≤ peak := Real.sqrt_nonneg _
  have hs := peak_sq
  constructor <;> nlinarith

theorem peak_factor (x : ℝ) :
    candidate peak - candidate x =
    544/477 * (x-peak)^2 * (x+2*peak) := by
  unfold candidate
  have hs := peak_sq
  calc
    _ - _ = 544/477*(x-peak)^2*(x+2*peak) +
      (1006/477 - 3*(544/477)*peak^2)*(peak-x) := by ring
    _ = _ := by rw [hs]; ring

theorem candidate_max (x : ℝ) (hx : 1/2 ≤ x) (hne : x ≠ peak) :
    candidate x < candidate peak := by
  have hp := peak_bounds.1
  have hsq : 0 < (x-peak)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hplus : 0 < x+2*peak := by linarith
  have hh : 0 < 544/477*(x-peak)^2*(x+2*peak) :=
    mul_pos (mul_pos (by norm_num) hsq) hplus
  rw [← peak_factor] at hh
  linarith

theorem candidate_min_bound (x : ℝ) (hx : 1/2 ≤ x) (hx' : x ≤ 1) :
    -14/159 ≤ candidate x-1 := by
  by_cases he : x ≤ 3/4
  · have hxq : x^2 ≤ (3/4:ℝ)^2 := by nlinarith
    have hf : 0 ≤ (x-1/2)*(1006-544*(x^2+x/2+1/4)) := by
      apply mul_nonneg (by linarith)
      nlinarith
    have h : candidate x-candidate (1/2) =
        (x-1/2)*(1006-544*(x^2+x/2+1/4))/477 := by unfold candidate; ring
    have h0 : candidate (1/2) = 1-14/159 := by linarith [sample_residuals.1]
    rw [h0] at h
    linarith
  · have hf : 0 ≤ (1-x)*(544*(x^2+x+1)-1006) := by
      apply mul_nonneg (by linarith)
      have hxq : (3/4:ℝ)^2 ≤ x^2 := by nlinarith
      nlinarith
    have h : candidate x-candidate 1 =
        (1-x)*(544*(x^2+x+1)-1006)/477 := by unfold candidate; ring
    have h0 : candidate 1=1-5/159 := by linarith [sample_residuals.2.2]
    rw [h0] at h
    linarith

theorem peak_residual_positive : 16/159 ≤ candidate peak-1 := by
  have h := sample_residuals.2.1
  by_cases e : (3/4:ℝ)=peak
  · rw [e] at h
    linarith
  · have hh := candidate_max (3/4) (by norm_num) e
    linarith

theorem abs_error_positive_side (x : ℝ) (hx : 1/2 ≤ x) (hx' : x ≤ 1) :
    |candidate x-1| ≤ candidate peak-1 ∧
    (|candidate x-1| = candidate peak-1 ↔ x=peak) := by
  have hm := candidate_min_bound x hx hx'
  have hp := peak_residual_positive
  by_cases he : x=peak
  · subst x
    have hnon : 0 ≤ candidate peak-1 := by linarith
    simp [abs_of_nonneg hnon]
  · have hmax := candidate_max x hx he
    have hlt : |candidate x-1| < candidate peak-1 := by
      rw [abs_lt]
      constructor <;> linarith
    exact ⟨hlt.le,by simp [he,ne_of_lt hlt]⟩

def Domain (x : ℝ) : Prop := (-(1:ℝ) ≤ x ∧ x ≤ -1/2) ∨ (1/2 ≤ x ∧ x ≤ 1)
def sign (x : ℝ) : ℝ := if 0≤x then 1 else -1

theorem error_maximizers (x : ℝ) (hx : Domain x) :
    |candidate x-sign x| ≤ candidate peak-1 ∧
    (|candidate x-sign x| = candidate peak-1 ↔ x=peak ∨ x= -peak) := by
  rcases hx with h|h
  · have hn : ¬ 0≤x := by linarith [h.2]
    have hh := abs_error_positive_side (-x) (by linarith [h.2]) (by linarith [h.1])
    have he : |candidate x-sign x| = |candidate (-x)-1| := by
      rw [sign,ite_eq_right hn,candidate_odd]
      rw [← abs_neg]
      congr 1
      ring
    rw [he,hh.2]
    refine ⟨hh.1,?_⟩
    have hp := peak_bounds.1
    constructor
    · intro he
      exact Or.inr (by linarith)
    · rintro (he|he)
      · linarith [h.2]
      · linarith
  · have hn : 0≤x := by linarith [h.1]
    have hh := abs_error_positive_side x h.1 h.2
    rw [sign,ite_eq_left hn]
    refine ⟨hh.1,?_⟩
    rw [hh.2]
    constructor
    · exact Or.inl
    · rintro (he|he)
      · exact he
      · linarith [h.1,peak_bounds.1]

/-- There cannot be even three distinct maximal-error points, let alone
the six required by the posed equioscillation property for this cubic. -/
theorem no_three_extrema :
    ¬ ∃ x y z : ℝ, x<y ∧ y<z ∧ Domain x ∧ Domain y ∧ Domain z ∧
      |candidate x-sign x| = candidate peak-1 ∧
      |candidate y-sign y| = candidate peak-1 ∧
      |candidate z-sign z| = candidate peak-1 := by
  rintro ⟨x,y,z,hxy,hyz,hx,hy,hz,ex,ey,ez⟩
  rcases (error_maximizers x hx).2.mp ex with hx' | hx' <;>
    rcases (error_maximizers y hy).2.mp ey with hy' | hy' <;>
    rcases (error_maximizers z hz).2.mp ez with hz' | hz' <;> linarith

theorem problem_6_4_discrete :
    (∀ P : Program, loss (eval candidateProgram) ≤ loss (eval P)) ∧
    (∀ x, Domain x → |candidate x-sign x| ≤ candidate peak-1) ∧
    ¬ ∃ x y z : ℝ, x<y ∧ y<z ∧ Domain x ∧ Domain y ∧ Domain z ∧
      |candidate x-sign x| = candidate peak-1 ∧
      |candidate y-sign y| = candidate peak-1 ∧
      |candidate z-sign z| = candidate peak-1 := by
  have he : eval candidateProgram = candidate := funext candidate_feasible
  exact ⟨fun P => he.symm ▸ global_optimality P,fun x hx => (error_maximizers x hx).1,no_three_extrema⟩

-- The continuous L² interpretation uses the actual Lebesgue integral.
open MeasureTheory
open scoped Interval

def cCandidate (x : ℝ) := (8325*x-4620*x^3)/4088

def cProgram : Program :=
  ⟨0,1,0,1,0,1,0,0,0,1,0,8325/4088,0,-4620/4088⟩

theorem c_feasible (x : ℝ) : eval cProgram x = cCandidate x := by
  norm_num [eval,gate1,gate2,cProgram,cCandidate]
  ring

def cIntegrand (p : ℝ → ℝ) (x : ℝ) :=
  (p x-1)^2+(p (-x)+1)^2

def cLoss (p : ℝ → ℝ) : ℝ := ∫ x in (1/2:ℝ)..1, cIntegrand p x

theorem cLoss_symmetric (p : ℝ → ℝ) (hp : Continuous p) :
    cLoss p = (∫ x in (1/2:ℝ)..1, (p x-1)^2) +
      (∫ x in (-1:ℝ)..(-1/2), (p x+1)^2) := by
  unfold cLoss cIntegrand
  rw [intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_comp_neg (fun x => (p x+1)^2)]
    norm_num
  · exact (hp.sub continuous_const).pow 2 |>.intervalIntegrable _ _
  · exact ((hp.comp continuous_neg).add continuous_const).pow 2 |>.intervalIntegrable _ _

def evenPart (a c e x : ℝ) := a+c*x^2+e*x^4
def oddDelta (b d x : ℝ) := (b-8325/4088)*x+(d+4620/4088)*x^3

theorem orthogonal1 :
    (∫ x in (1/2:ℝ)..1, (cCandidate x-1)*x) = 0 := by
  have he : (fun x : ℝ => (cCandidate x-1)*x) =
      (fun x : ℝ => (8325/4088)*x^2+(-4620/4088)*x^4-x) := by
    funext x
    unfold cCandidate
    ring
  rw [he,intervalIntegral.integral_sub,intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      integral_pow,integral_pow]
    rw [show (fun x : ℝ => x) = fun x => x^1 by funext x; simp,integral_pow]
    norm_num
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem orthogonal3 :
    (∫ x in (1/2:ℝ)..1, (cCandidate x-1)*x^3) = 0 := by
  have he : (fun x : ℝ => (cCandidate x-1)*x^3) =
      (fun x : ℝ => (8325/4088)*x^4+(-4620/4088)*x^6-x^3) := by
    funext x
    unfold cCandidate
    ring
  rw [he,intervalIntegral.integral_sub,intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      integral_pow,integral_pow,integral_pow]
    norm_num
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem cross_zero (b d : ℝ) :
    (∫ x in (1/2:ℝ)..1, (cCandidate x-1)*oddDelta b d x) = 0 := by
  have hf : (fun x : ℝ => (cCandidate x-1)*oddDelta b d x) =
      (fun x => (b-8325/4088)*((cCandidate x-1)*x)+
        (d+4620/4088)*((cCandidate x-1)*x^3)) := by
    funext x
    unfold oddDelta
    ring
  rw [hf,intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      orthogonal1,orthogonal3]
    ring
  all_goals exact Continuous.intervalIntegrable (by unfold cCandidate; fun_prop) _ _

theorem continuous_loss_difference (a b c d e : ℝ) :
    cLoss (quartic a b c d e) = cLoss cCandidate +
      2*(∫ x in (1/2:ℝ)..1, (evenPart a c e x)^2+(oddDelta b d x)^2) := by
  unfold cLoss
  have he : cIntegrand (quartic a b c d e) = fun x =>
      cIntegrand cCandidate x +
      2*((evenPart a c e x)^2+(oddDelta b d x)^2) +
      4*((cCandidate x-1)*oddDelta b d x) := by
    funext x
    unfold cIntegrand quartic cCandidate evenPart oddDelta
    ring
  rw [he,intervalIntegral.integral_add,intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,cross_zero]
    ring
  all_goals apply Continuous.intervalIntegrable
  all_goals try unfold cIntegrand
  all_goals try unfold cCandidate
  all_goals try unfold evenPart
  all_goals try unfold oddDelta
  all_goals fun_prop

theorem continuous_global_optimality (P : Program) : cLoss cCandidate ≤ cLoss (eval P) := by
  obtain ⟨a,b,c,d,e,he⟩ := program_degree_bound P
  rw [funext he,continuous_loss_difference]
  have h : 0 ≤ ∫ x in (1/2:ℝ)..1, (evenPart a c e x)^2+(oddDelta b d x)^2 :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ => by positivity)
  linarith

theorem c_odd (x : ℝ) : cCandidate (-x) = -cCandidate x := by unfold cCandidate; ring

theorem c_endpoint : cCandidate (1/2)-1 = -503/4088 := by norm_num [cCandidate]

theorem c_lower (x : ℝ) (hx : 1/2 < x) (hx' : x ≤ 1) :
    -503/4088 < cCandidate x - 1 := by
  have hq : x^2 ≤ 1 := by nlinarith
  have hp : 0 < 8325-4620*(x^2+x/2+1/4) := by linarith
  have h := mul_pos (show 0 < x-1/2 by linarith) hp
  have he : cCandidate x-cCandidate (1/2) =
      (x-1/2)*(8325-4620*(x^2+x/2+1/4))/4088 := by unfold cCandidate; ring
  linarith [c_endpoint]

def cPeak : ℝ := Real.sqrt (8325/13860)
theorem cPeak_sq : cPeak^2 = 8325/13860 := by rw [cPeak,Real.sq_sqrt]; norm_num

theorem cPeak_bounds : 1/2 < cPeak ∧ cPeak < 4/5 := by
  have hp : 0 ≤ cPeak := Real.sqrt_nonneg _
  have hs := cPeak_sq
  constructor <;> nlinarith

theorem c_upper (x : ℝ) (hx : 1/2 ≤ x) : cCandidate x - 1 < 503/4088 := by
  have hp := cPeak_bounds
  have hs := cPeak_sq
  have hfactor : cCandidate cPeak - cCandidate x =
      4620/4088*(x-cPeak)^2*(x+2*cPeak) := by
    unfold cCandidate
    calc
      _ - _ = 4620/4088*(x-cPeak)^2*(x+2*cPeak)+
        (8325/4088-3*(4620/4088)*cPeak^2)*(cPeak-x) := by ring
      _ = _ := by rw [hs]; ring
  have hnon : 0 ≤ 4620/4088*(x-cPeak)^2*(x+2*cPeak) :=
    mul_nonneg (by positivity) (by linarith [hp.1])
  have hpeak : cCandidate cPeak = (2/3)*(8325/4088)*cPeak := by
    unfold cCandidate
    calc
      _ = (8325/4088-4620/4088*cPeak^2)*cPeak := by ring
      _ = _ := by rw [hs]; ring
  linarith [hp.2]

theorem c_error_positive (x : ℝ) (hx : 1/2 ≤ x) (hx' : x ≤ 1) :
    |cCandidate x-1| ≤ 503/4088 ∧ (|cCandidate x-1| = 503/4088 ↔ x=1/2) := by
  by_cases he : x=1/2
  · subst x
    norm_num [c_endpoint]
  · have hlo := c_lower x (lt_of_le_of_ne hx (Ne.symm he)) hx'
    have hhi := c_upper x hx
    have hl : |cCandidate x-1| < 503/4088 := abs_lt.mpr ⟨by linarith,hhi⟩
    exact ⟨hl.le,⟨fun h => False.elim ((ne_of_lt hl) h),fun h => False.elim (he h)⟩⟩

theorem c_error_maximizers (x : ℝ) (hx : Domain x) :
    |cCandidate x-sign x| ≤ 503/4088 ∧
    (|cCandidate x-sign x| = 503/4088 ↔ x=1/2 ∨ x= -1/2) := by
  rcases hx with h|h
  · have hn : ¬ 0≤x := by linarith [h.2]
    have hh := c_error_positive (-x) (by linarith [h.2]) (by linarith [h.1])
    have he : |cCandidate x-sign x| = |cCandidate (-x)-1| := by
      rw [sign,ite_eq_right hn,c_odd,← abs_neg]
      congr 1
      ring
    rw [he,hh.2]
    refine ⟨hh.1,?_⟩
    constructor
    · intro he
      exact Or.inr (by linarith)
    · rintro (he|he) <;> linarith [h.2]
  · have hn : 0≤x := by linarith [h.1]
    have hh := c_error_positive x h.1 h.2
    rw [sign,ite_eq_left hn]
    refine ⟨hh.1,?_⟩
    rw [hh.2]
    constructor
    · exact Or.inl
    · rintro (he|he) <;> linarith [h.1]

theorem problem_6_4_continuous :
    (∀ P : Program, cLoss (eval cProgram) ≤ cLoss (eval P)) ∧
    (∀ x, Domain x → |cCandidate x-sign x| ≤ 503/4088) ∧
    ¬ ∃ x y z : ℝ, x<y ∧ y<z ∧ Domain x ∧ Domain y ∧ Domain z ∧
      |cCandidate x-sign x| = 503/4088 ∧
      |cCandidate y-sign y| = 503/4088 ∧
      |cCandidate z-sign z| = 503/4088 := by
  have he : eval cProgram = cCandidate := funext c_feasible
  refine ⟨fun P => he.symm ▸ continuous_global_optimality P,fun x hx => (c_error_maximizers x hx).1,?_⟩
  rintro ⟨x,y,z,hxy,hyz,hx,hy,hz,ex,ey,ez⟩
  rcases (c_error_maximizers x hx).2.mp ex with hx' | hx' <;>
    rcases (c_error_maximizers y hy).2.mp ey with hy' | hy' <;>
    rcases (c_error_maximizers z hz).2.mp ez with hz' | hz' <;> linarith

#print axioms problem_6_4_continuous
#print axioms cLoss_symmetric
#print axioms problem_6_4_discrete

end
end LeastSquaresEquioscillation
