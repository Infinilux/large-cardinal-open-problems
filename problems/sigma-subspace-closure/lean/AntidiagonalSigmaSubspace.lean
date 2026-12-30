import Mathlib.Analysis.CStarAlgebra.lpSpace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-! Fritz et al., arXiv:2504.13708v2, question after Definition 3.1.11.
An actual complex C*-subspace closed under increasing sequential suprema
need not be norm closed. The ambient algebra is bounded complex
functions on two copies of ℕ, with its usual supremum norm. -/
namespace AntidiagonalSigmaSubspace
open Set
open scoped ENNReal CStarAlgebra
noncomputable section
abbrev B := lp (fun _ : Bool × ℕ => ℂ) ∞

def V : Submodule ℂ B where
  carrier := {x | (∀ n, x (false,n)+x (true,n)=0) ∧
    ∃ N : ℕ, ∀ n ≥ N, x (false,n)=0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,⟨N,hN⟩⟩ ⟨hy,⟨M,hM⟩⟩
    refine ⟨?_,max N M,?_⟩
    · intro n
      change (x (false,n)+y (false,n))+(x (true,n)+y (true,n))=0
      calc
        _ = (x (false,n)+x (true,n))+(y (false,n)+y (true,n)) := by abel
        _ = 0 := by rw [hx,hy,add_zero]
    · intro n hn
      change x (false,n)+y (false,n)=0
      rw [hN _ (le_trans (le_max_left _ _) hn),hM _ (le_trans (le_max_right _ _) hn),add_zero]
  smul_mem' := by
    rintro c x ⟨hx,⟨N,hN⟩⟩
    refine ⟨?_,N,?_⟩
    · intro n
      change c • x (false,n)+c • x (true,n)=0
      rw [← smul_add,hx,smul_zero]
    · intro n hn
      change c • x (false,n)=0
      rw [hN _ hn,smul_zero]

theorem star_closed {x : B} (hx : x ∈ V) : star x ∈ V := by
  obtain ⟨h,⟨N,hN⟩⟩ := hx
  refine ⟨?_,N,?_⟩
  · intro n
    change star (x (false,n)) + star (x (true,n)) = 0
    rw [← star_add,h,star_zero]
  · intro n hn
    change star (x (false,n))=0
    rw [hN _ hn,star_zero]

/-- The intrinsic C*-algebra positive cone given by adjoint squares. -/
def Pos (x : B) : Prop := x ∈ AddSubmonoid.closure (Set.range fun z : B => star z * z)
def ALE (x y : B) : Prop := Pos (y-x)

-- Verify the actual Mathlib C*-algebra instance and the equality between
-- our displayed positive cone and Mathlib's spectral partial order.
example : CommCStarAlgebra B := inferInstance

theorem cstar_positivity (x : B) :
    Pos x ↔ @LE.le B (CStarAlgebra.spectralOrder B).toLE 0 x := by
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  let _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  exact StarOrderedRing.nonneg_iff.symm

theorem cstar_order (x y : B) :
    ALE x y ↔ @LE.le B (CStarAlgebra.spectralOrder B).toLE x y := by
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  let _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  exact (cstar_positivity (y-x)).trans sub_nonneg

theorem pos_coordinate {x : B} (h : Pos x) (i : Bool × ℕ) :
    x i = (‖x i‖ : ℂ) := by
  induction h using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨z,rfl⟩ := hx
    change star (z i) * z i = (‖star (z i)*z i‖ : ℂ)
    rw [Complex.star_def,Complex.conj_mul']
    simp
  | zero => simp
  | add x y _ _ hx hy =>
    change x i + y i = (‖x i + y i‖ : ℂ)
    conv_lhs => rw [hx,hy]
    conv_rhs => rw [hx,hy]
    rw [← Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

theorem pos_neg_eq_zero {x : B} (hx : Pos x) (hn : Pos (-x)) : x=0 := by
  apply lp.ext
  funext i

  have h1 := pos_coordinate hx i
  have h2 := pos_coordinate hn i
  change -(x i) = (‖-(x i)‖ : ℂ) at h2
  rw [norm_neg] at h2
  have h3 := congrArg Complex.re h1
  have h4 := congrArg Complex.re h2
  simp only [Complex.ofReal_re,Complex.neg_re] at h3 h4
  have hz : ‖x i‖ = 0 := by linarith
  exact norm_eq_zero.mp hz

theorem ale_refl (x : B) : ALE x x := by
  unfold ALE Pos
  rw [sub_self]
  exact AddSubmonoid.zero_mem _

theorem ale_antisymm {x y : B} (h : ALE x y) (h' : ALE y x) : x=y := by
  have hn : Pos (-(y-x)) := by simpa [ALE] using h'
  have hh := pos_neg_eq_zero h hn
  exact (sub_eq_zero.mp hh).symm

theorem v_pos_zero {x : B} (hx : x ∈ V) (hp : Pos x) : x = 0 := by
  apply lp.ext
  funext i
  rcases i with ⟨b,n⟩
  have h1 := pos_coordinate hp (false,n)
  have h2 := pos_coordinate hp (true,n)
  have h3 := congrArg Complex.re (hx.1 n)
  have h4 := congrArg Complex.re h1
  have h5 := congrArg Complex.re h2
  simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at h3 h4 h5
  have hz1 : ‖x (false,n)‖ = 0 := by linarith [norm_nonneg (x (false,n)),norm_nonneg (x (true,n))]
  have hz2 : ‖x (true,n)‖ = 0 := by linarith [norm_nonneg (x (false,n)),norm_nonneg (x (true,n))]
  cases b
  · exact norm_eq_zero.mp hz1
  · exact norm_eq_zero.mp hz2

def Increasing (a : ℕ → B) := ∀ n, ALE (a n) (a (n+1))
def Supremum (a : ℕ → B) (x : B) :=
  (∀ n, ALE (a n) x) ∧ ∀ y : B, (∀ n, ALE (a n) y) → ALE x y

def SigmaClosed (W : Submodule ℂ B) :=
  ∀ a : ℕ → B, (∀ n, a n ∈ W) → Increasing a →
    ∀ x, Supremum a x → x ∈ W

theorem sigma_closed : SigmaClosed V := by
  intro a ha hinc x hx
  have hc : ∀ n, a n = a 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hp := v_pos_zero (V.sub_mem (ha (n+1)) (ha n)) (hinc n)
      exact (sub_eq_zero.mp hp).trans ih
  have hupper : ∀ n, ALE (a n) (a 0) := by
    intro n
    rw [hc n]
    exact ale_refl _
  have he := ale_antisymm (hx.2 _ hupper) (hx.1 0)
  simpa only [he] using ha 0

def value (n : ℕ) : ℂ := ((1 / ((n:ℝ)+1) : ℝ) : ℂ)

theorem value_nonzero (n : ℕ) : value n ≠ 0 := by
  unfold value
  have h : ((n:ℝ)+1) ≠ 0 := by positivity
  exact Complex.ofReal_ne_zero.mpr (one_div_ne_zero h)

theorem value_norm (n : ℕ) : ‖value n‖ = 1 / ((n:ℝ)+1) := by
  unfold value
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]

theorem value_bound (n : ℕ) : ‖value n‖ ≤ 1 := by
  rw [value_norm]
  apply (div_le_iff₀ (by positivity)).2
  linarith [show 0 ≤ (n:ℝ) by positivity]

def fud (N : ℕ) (i : Bool × ℕ) : ℂ :=
  if i.2 < N then (if i.1 then -value i.2 else value i.2) else 0

def fudInf (i : Bool × ℕ) : ℂ :=
  if i.1 then -value i.2 else value i.2

theorem trunc_bdd (N : ℕ) : Memℓp (fud N) ∞ := by
  apply memℓp_infty
  refine ⟨1,?_⟩
  rintro _ ⟨i,rfl⟩
  by_cases h : i.2<N <;> cases h' : i.1 <;>
    simp [fud,h,h',value_bound]

theorem inf_bdd : Memℓp fudInf ∞ := by
  apply memℓp_infty
  refine ⟨1,?_⟩
  rintro _ ⟨i,rfl⟩
  cases h : i.1 <;> simp [fudInf,h,value_bound]

def trunc (N : ℕ) : B := ⟨fud N,trunc_bdd N⟩
def point : B := ⟨fudInf,inf_bdd⟩

theorem trunc_mem (N : ℕ) : trunc N ∈ V := by
  refine ⟨?_,N,?_⟩
  · intro n
    change fud N (false,n)+fud N (true,n)=0
    by_cases h : n<N <;> simp [fud,h]
  · intro n hn
    change fud N (false,n)=0
    simp [fud,not_lt_of_ge hn]

theorem point_not_mem : point ∉ V := by
  intro h
  obtain ⟨N,hN⟩ := h.2
  exact value_nonzero N (hN N le_rfl)

theorem trunc_distance (N : ℕ) : dist point (trunc N) ≤ 1 / ((N:ℝ)+1) := by
  rw [dist_eq_norm]
  apply lp.norm_le_of_forall_le (by positivity)
  rintro ⟨b,n⟩
  change ‖fudInf (b,n)-fud N (b,n)‖ ≤ _
  by_cases h : n<N
  · cases b <;> simp [fudInf,fud,h] <;> positivity
  · have hN : (N:ℝ) ≤ n := by exact_mod_cast Nat.le_of_not_gt h
    have hb : ‖value n‖ ≤ 1/((N:ℝ)+1) := by
      rw [value_norm]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    cases b <;> simpa [fudInf,fud,h] using hb

theorem not_norm_closed : ¬ IsClosed (V : Set B) := by
  intro h
  have hp : point ∈ closure (V : Set B) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
    refine ⟨trunc N,trunc_mem N,?_⟩
    apply lt_of_le_of_lt (trunc_distance N)
    apply (div_lt_iff₀ (by positivity)).2
    have hh := (div_lt_iff₀ hε).mp hN
    nlinarith
  rw [h.closure_eq] at hp
  exact point_not_mem hp

theorem sigma_subspace_not_closed :
    ∃ W : Submodule ℂ B, (∀ x ∈ W, star x ∈ W) ∧
      SigmaClosed W ∧ ¬ IsClosed (W : Set B) :=
  ⟨V,fun _ hx => star_closed hx,sigma_closed,not_norm_closed⟩

/-- Literal source condition using Mathlib's C*-spectral order and least
upper bound of the range of an increasing sequence. -/
theorem question_after_definition_3_1_11 :
    let _ : PartialOrder B := CStarAlgebra.spectralOrder B
    ∃ W : Submodule ℂ B, (∀ x ∈ W, star x ∈ W) ∧
      (∀ a : ℕ → B, (∀ n, a n ∈ W) → Monotone a →
        ∀ x, IsLUB (Set.range a) x → x ∈ W) ∧ ¬ IsClosed (W : Set B) := by
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  refine ⟨V,fun _ hx => star_closed hx,?_,not_norm_closed⟩
  intro a ha hm x hx
  apply sigma_closed a ha (fun n => (cstar_order _ _).mpr (hm (Nat.le_succ n))) x
  constructor
  · intro n
    exact (cstar_order _ _).mpr (hx.1 (Set.mem_range_self n))
  · intro y hy
    apply (cstar_order _ _).mpr
    apply hx.2
    rintro _ ⟨n,rfl⟩
    exact (cstar_order _ _).mp (hy n)

#print axioms question_after_definition_3_1_11
#print axioms cstar_order
#print axioms sigma_subspace_not_closed

end
end AntidiagonalSigmaSubspace
