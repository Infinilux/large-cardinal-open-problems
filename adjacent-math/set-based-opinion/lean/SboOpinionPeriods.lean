/-
整题覆盖（第一篇）：固定有界对称置信集（开/闭各一）+ 两顽固 agent 0,1，实现每个最小周期 m≥2；主定理 fixed_open_all_periods、fixed_closed_all_periods。仓库已有，本次迁移核对。
-/

import MathlibEnv.SboTMCycle
import MathlibEnv.SboBinaryReal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.MetricSpace.Bounded

namespace FixedConfidence

structure Phase where
  m : Nat
  hm : 2 ≤ m
  s : Fin m

noncomputable def opinion (p : Phase) : ℝ := val (cy p.m p.s false) 0

def chosen (p : Phase) : Bool := cy p.m p.s false (p.m-1)

def distanceStream (p : Phase) (tag : Bool) : Nat → Bool :=
  cy p.m p.s (chosen p ^^ tag)

noncomputable def distanceCode (p : Phase) (tag : Bool) : ℝ :=
  val (distanceStream p tag) 0

noncomputable def distances (tag : Bool) : Set ℝ := Set.range (fun p => distanceCode p tag)

theorem cy_both (m s : Nat) (hm : 2≤m) (f : Bool) :
    BothDigits (cy m s f) := fun i b => cy_has_both m s i hm f b

theorem tagged_last (p : Phase) (tag : Bool) :
    distanceStream p tag (p.m-1) = tag := cy_last_flip _ _ _

theorem dist_range (p : Phase) (tag : Bool) :
    1/16 ≤ distanceCode p tag ∧ distanceCode p tag≤15/16 :=
  val_range _ (cy_both _ _ p.hm _) 0

theorem opinion_range (p : Phase) : 1/16 ≤ opinion p ∧ opinion p≤15/16 :=
  val_range _ (cy_both _ _ p.hm _) 0

theorem dist_opp_distinct (p q : Phase) (tag : Bool) :
    distanceCode p tag ≠ distanceCode q (!tag) := by
  intro h
  have he : distanceStream p tag = distanceStream q (!tag) :=
    bits_eq_of_val_eq (cy_both _ _ p.hm _) (cy_both _ _ q.hm _) h
  have ht : distanceStream p tag (p.m-1) = distanceStream q (!tag) (q.m-1) :=
    cy_same_last (by have := p.hm; omega) (by have := q.hm; omega) _ _ he
  rw [tagged_last, tagged_last] at ht
  cases tag <;> cases ht

/-- A real with the other tag, encoded with period at least 6p, cannot
approach a specified p-periodic tagged real too closely. -/
theorem long_dist_not_near (p q : Phase) (tag other : Bool) (hq : 6*p.m ≤ q.m) :
    ¬ |distanceCode q other-distanceCode p tag| < (1/16:ℝ)*(1/2)^(6*p.m) := by
  intro hc
  have h := bits_close (cy_both _ _ q.hm _) (cy_both _ _ p.hm _) 0 (6*p.m) hc
  exact cy_long_prefix_not_periodic q.m q.s p.m (by have := p.hm; omega) hq _ _
    (fun i => cy_period _ _ _ _) (by
      intro i hi
      simpa only [Nat.zero_add] using h i hi)

noncomputable def shortPhase (base : Phase) (i j : Nat) : Phase :=
  if hi : 2 ≤ i then
    if hj : j < i then ⟨i,hi,⟨j,hj⟩⟩ else base
  else base

theorem dist_not_closure_other (p : Phase) (tag : Bool) :
    distanceCode p tag ∉ closure (distances (!tag)) := by
  classical
  let M := 6*p.m
  let δ : ℝ := (1/16)*(1/2)^M
  let x := distanceCode p tag
  let T : Set ℝ := Set.range (fun ij : Fin M × Fin M =>
    distanceCode (shortPhase p ij.1 ij.2) (!tag))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hT : IsClosed T := (Set.finite_range _).isClosed
  have hxT : x∉T := by
    intro h
    obtain ⟨ij,hj⟩ := h
    exact dist_opp_distinct p (shortPhase p ij.1 ij.2) tag hj.symm
  have hup : distances (!tag) ⊆ (Metric.ball x δ \ T)ᶜ := by
    rintro y ⟨q,rfl⟩ ⟨hqB,hqT⟩
    by_cases hq : M≤q.m
    · exact long_dist_not_near p q tag (!tag) hq (by
        simpa [Metric.mem_ball, Real.dist_eq, x, δ] using hqB)
    · have hqM : q.m<M := by omega
      have hqs : q.s.val<M := Nat.lt_trans q.s.isLt hqM
      apply hqT
      refine ⟨(⟨q.m,hqM⟩,⟨q.s.val,hqs⟩),?_⟩
      have hq' : shortPhase p q.m q.s.val = q := by
        unfold shortPhase
        simp only [dite_eq_left q.hm, dite_eq_left q.s.isLt]
      change distanceCode (shortPhase p q.m q.s.val) (!tag) = distanceCode q (!tag)
      rw [hq']
  have hclosed : IsClosed (Metric.ball x δ \ T)ᶜ :=
    (Metric.isOpen_ball.sdiff hT).isClosed_compl
  intro hcl
  apply closure_minimal hup hclosed hcl
  exact ⟨Metric.mem_ball_self hδ,hxT⟩

theorem distances_closure_range (tag : Bool) :
    closure (distances tag) ⊆ Set.Icc (1/16:ℝ) (15/16) := by
  apply closure_minimal _ isClosed_Icc
  rintro x ⟨p,rfl⟩
  exact dist_range p tag

def openConfidence : Set ℝ :=
  {x | |x| < 1 ∧ |x| ∉ closure (distances true)}

def closedConfidence : Set ℝ :=
  {x | |x| ≤ 1/32 ∨ |x| ∈ closure (distances false)}

theorem openConfidence_isOpen : IsOpen openConfidence :=
  (isOpen_Iio.inter isClosed_closure.isOpen_compl).preimage continuous_abs

theorem closedConfidence_isClosed : IsClosed closedConfidence :=
  (isClosed_Iic.union isClosed_closure).preimage continuous_abs

/-- Explicit boundedness, symmetry, and a common open ball around zero. -/
def ConfidenceSpec (O : Set ℝ) : Prop :=
  (∀ x∈O, |x|≤1) ∧
  (∀ x : ℝ, -x ∈ O ↔ x ∈ O) ∧
  (∀ x : ℝ, |x|<1/32 → x∈O)

theorem openConfidence_spec : ConfidenceSpec openConfidence := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    exact hx.1.le
  · intro x
    simp [openConfidence]
  · intro x hx
    refine ⟨by linarith,?_⟩
    intro h
    have hh := distances_closure_range true h
    exact (by linarith [hh.1] : False)

theorem closedConfidence_spec : ConfidenceSpec closedConfidence := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rcases hx with hh|hh
    · linarith
    · have hh' := distances_closure_range false hh
      linarith [hh'.2]
  · intro x
    simp [closedConfidence]
  · intro x hx
    exact Or.inl hx.le

theorem openConfidence_choices (p : Phase) :
    distanceCode p false ∈ openConfidence ∧ distanceCode p true ∉ openConfidence := by
  have hp := dist_range p false
  have hd := dist_range p true
  constructor
  · change |distanceCode p false| < 1 ∧ |distanceCode p false| ∉ closure (distances true)
    rw [abs_of_pos (by linarith [hp.1])]
    exact ⟨by linarith [hp.2], dist_not_closure_other p false⟩
  · intro h
    exact h.2 (by
      rw [abs_of_pos (by linarith [hd.1])]
      exact subset_closure ⟨p,rfl⟩)

theorem closedConfidence_choices (p : Phase) :
    distanceCode p false ∈ closedConfidence ∧ distanceCode p true ∉ closedConfidence := by
  have hp := dist_range p false
  have hd := dist_range p true
  constructor
  · exact Or.inr (by
      rw [abs_of_pos (by linarith [hp.1])]
      exact subset_closure ⟨p,rfl⟩)
  · intro h
    rcases h with h|h
    · rw [abs_of_pos (by linarith [hd.1])] at h
      linarith [hd.1]
    · rw [abs_of_pos (by linarith [hd.1])] at h
      exact dist_not_closure_other p true h

theorem signed_code_val (p : Phase) (flip : Bool) :
    val (cy p.m p.s flip) 0 = (if flip then 1-opinion p else opinion p) := by
  cases flip
  · rfl
  · have he : cy p.m p.s true = fun i => !cy p.m p.s false i := by funext i; rfl
    rw [he,val_compl]
    rfl

theorem selected_distance_eq (p : Phase) :
    distanceCode p false = |opinion p-bitReal (chosen p)| := by
  have hp := opinion_range p
  unfold distanceCode distanceStream
  rw [signed_code_val]
  cases chosen p <;> simp [Bool.xor,bitReal,abs_of_nonneg (by linarith [hp.1] : 0≤opinion p),
    abs_of_nonpos (by linarith [hp.2] : opinion p-1≤0)]

theorem other_distance_eq (p : Phase) :
    distanceCode p true = |opinion p-bitReal (!chosen p)| := by
  have hp := opinion_range p
  unfold distanceCode distanceStream
  rw [signed_code_val]
  cases chosen p <;> simp [Bool.xor,bitReal,abs_of_nonneg (by linarith [hp.1] : 0≤opinion p),
    abs_of_nonpos (by linarith [hp.2] : opinion p-1≤0)]

/-- Agent 0 moves; agents 1 and 2 have stubborn positions 0 and 1. -/
def agentOpinions (x : ℝ) (i : Fin 3) : ℝ :=
  if i=0 then x else if i=1 then 0 else 1

noncomputable def meanUpdate (O : Set ℝ) (x : ℝ) : ℝ := by
  classical
  exact (∑ i : Fin 3, if agentOpinions x i - x∈O then agentOpinions x i else 0) /
    (∑ i : Fin 3, if agentOpinions x i - x∈O then 1 else 0)

noncomputable def stubbornStep (O : Set ℝ) (x : ℝ) (i : Fin 3) : ℝ :=
  if i=0 then meanUpdate O x else agentOpinions x i

theorem meanUpdate_selected (O : Set ℝ) (spec : ConfidenceSpec O) (p : Phase)
    (hyes : distanceCode p false∈O) (hno : distanceCode p true∉O) :
    meanUpdate O (opinion p) = (opinion p+bitReal (chosen p))/2 := by
  classical
  have habs (y : ℝ) : |y|∈O ↔ y∈O := by
    by_cases hy : 0≤y
    · rw [abs_of_nonneg hy]
    · rw [abs_of_neg (lt_of_not_ge hy), spec.2.1]
  have hsym (y x : ℝ) : y-x∈O ↔ |x-y|∈O := by
    rw [habs,← spec.2.1 (x-y),neg_sub]
  have hself : 0∈O := spec.2.2 0 (by norm_num)
  have h1 : bitReal (chosen p)-opinion p∈O := (hsym _ _).mpr (selected_distance_eq p ▸ hyes)
  have h2 : bitReal (!chosen p)-opinion p∉O := fun h =>
    hno ((other_distance_eq p).symm ▸ (hsym _ _).mp h)
  cases hc : chosen p
  · rw [hc] at h1 h2
    simp only [Bool.not_false,bitReal_true,bitReal_false,zero_sub] at h1 h2
    norm_num [meanUpdate,Fin.sum_univ_three,agentOpinions,h1,h2,hself,bitReal_false]
  · rw [hc] at h1 h2
    simp only [Bool.not_true,bitReal_true,bitReal_false,zero_sub] at h1 h2
    norm_num [meanUpdate,Fin.sum_univ_three,agentOpinions,h1,h2,hself,bitReal_true]

def atTime (m : Nat) (hm : 2≤m) (t : Nat) : Phase :=
  ⟨m,hm,⟨phase m t,phase_lt m t (by omega)⟩⟩

theorem opinion_atTime_succ (m : Nat) (hm : 2≤m) (t : Nat) :
    opinion (atTime m hm (t+1)) =
      (opinion (atTime m hm t)+bitReal (chosen (atTime m hm t)))/2 := by
  change val (cy m (phase m (t+1)) false) 0 =
    (val (cy m (phase m t) false) 0+bitReal (cy m (phase m t) false (m-1)))/2
  rw [val_step,phase_head m t (by omega)]
  have ht : val (cy m (phase m (t+1)) false) 1 = val (cy m (phase m t) false) 0 := by
    unfold val
    apply tsum_congr
    intro i
    rw [Nat.add_comm 1 i,Nat.zero_add,phase_reverse_shift m t i (by omega)]
  rw [ht,add_comm]

/-- Existence of a trajectory with least positive period m, for the
actual three-agent dynamics and the stated initial value. -/
def Realizes (O : Set ℝ) (m : Nat) : Prop :=
  ∃ x : Nat → ℝ,
    (∀ t i, agentOpinions (x (t+1)) i = stubbornStep O (x t) i) ∧
    (∀ t, x (t+m) = x t) ∧ (∀ k, 0<k → k<m → x k ≠ x 0)

theorem realizes_of_choices (O : Set ℝ) (spec : ConfidenceSpec O)
    (hchoice : ∀ p, distanceCode p false∈O ∧ distanceCode p true∉O)
    (m : Nat) (hm : 2≤m) : Realizes O m := by
  let x t := opinion (atTime m hm t)
  refine ⟨x,?_,?_,?_⟩
  · intro t i
    by_cases hi : i=0
    · subst i
      simp only [agentOpinions, ↓reduceIte, stubbornStep]
      rw [meanUpdate_selected O spec (atTime m hm t) (hchoice _).1 (hchoice _).2]
      exact opinion_atTime_succ m hm t
    · simp [stubbornStep,agentOpinions,hi]
  · intro t
    change val (cy m (phase m (t+m)) false) 0 = val (cy m (phase m t) false) 0
    rw [phase_period]
  · intro k hk hkm h
    apply phase_distinct_initial hm hk hkm
    exact bits_eq_of_val_eq (cy_both _ _ hm _) (cy_both _ _ hm _) h

theorem fixed_open_all_periods :
    ∃ O : Set ℝ, IsOpen O ∧ ConfidenceSpec O ∧
      ∀ m, 2≤m → Realizes O m :=
  ⟨openConfidence,openConfidence_isOpen,openConfidence_spec,
    realizes_of_choices _ openConfidence_spec openConfidence_choices⟩

theorem fixed_closed_all_periods :
    ∃ O : Set ℝ, IsClosed O ∧ ConfidenceSpec O ∧
      ∀ m, 2≤m → Realizes O m :=
  ⟨closedConfidence,closedConfidence_isClosed,closedConfidence_spec,
    realizes_of_choices _ closedConfidence_spec closedConfidence_choices⟩


end FixedConfidence

