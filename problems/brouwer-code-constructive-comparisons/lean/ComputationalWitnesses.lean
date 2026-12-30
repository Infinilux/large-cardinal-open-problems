import StandardDiscreteness

namespace BrouwerComparison

/-- The source's untruncated, Type-valued initial-segment witness, as in §5.1.
The earlier Sim.has-initial-segment property is its propositionally erased form. -/
structure WitnessSim (A B : COrd) where
  sim : Sim A B
  lift : ∀ (x : A) (z : B), B.lt z (sim x) →
    {y : A // A.lt y x ∧ sim y = z}

/-- Witness-producing LPO, a dependent function, not merely an excluded-middle statement
or a propositional truncation. -/
def WitnessLPO : Type :=
  (α : ℕ → Bool) → ({n : ℕ // α n = true} ⊕ PLift (∀ n, α n = false))

theorem witnessLPO_implies_LPO (w : WitnessLPO) : LPO := by
  intro α
  cases w α with
  | inl w => exact Or.inl ⟨w.1,w.2⟩
  | inr w => exact Or.inr w.down

theorem exists_true_of_prefix_finite (α : ℕ → Bool) (h : IsFinite (prefixConat α)) :
    ∃ n, α n = true := by
  obtain ⟨⟨n,hn⟩⟩ := h
  have hx : prefixFalse α n = false := by
    change (prefixConat α).bits n = false
    rw [← hn]
    exact (underline_false n n).mpr (Nat.le_refl _)
  obtain ⟨i,_,hi⟩ := prefixFalse_false α n hx
  exact ⟨i,hi⟩

def witness_lpo_of_finite_decisions (d : ∀ u : Conat, Decidable (IsFinite u)) : WitnessLPO :=
  fun α => match d (prefixConat α) with
    | .isTrue hf =>
      let hx := exists_true_of_prefix_finite α hf
      .inl ⟨Nat.find hx,Nat.find_spec hx⟩
    | .isFalse hn =>
      .inr ⟨fun n => (prefixFalse_true α n).mp (bits_true_of_not_finite hn n) n (Nat.le_refl _)⟩

/-- Read the actual natural rank of a point of the standard limit; this is a quotient
recursor and requires neither choice nor an eliminator from arbitrary existentials. -/
def omegaRead : stdSup omegaCode → ℕ :=
  Quotient.lift stdRawRank.rank (fun x y h => (stdRawRank.correct x y).mp h)

theorem omegaRead_inverse (x : stdSup omegaCode) :
    standardOmega.1 (omegaRead x) = x := by
  induction x using Quotient.inductionOn with
  | h x => exact Quotient.sound ((stdRawRank.correct _ _).mpr (stdSelect_rank _))

def omegaSuccSim : Sim (succOrd natOrd) (stdSup (.S omegaCode)) :=
  succSim standardOmega.1 standardOmega.2

/-- A source-format simulation gives an actual natural coordinate in the compact limit.
Only its provided initial-segment witness and the explicit quotient rank reader are used. -/
def firstCompare_read
    (f : WitnessSim (stdSup (.S omegaCode)) (compactSup (.S omegaCode)))
    (z : compactSup omegaCode) :
    {m : ℕ // (f.sim.comp omegaSuccSim) (Sum.inl m) = Sum.inl z} := by
  let i := f.sim.comp omegaSuccSim
  have htop : f.sim (succTop (stdSup omegaCode)) = succTop (compactSup omegaCode) :=
    top_fixed i
  have hz : (compactSup (.S omegaCode)).lt (Sum.inl z)
      (f.sim (succTop (stdSup omegaCode))) := by
    rw [htop]; exact True.intro
  let q := f.lift (succTop (stdSup omegaCode)) (Sum.inl z) hz
  obtain ⟨w, hw, he⟩ := q
  cases w with
  | inl x =>
    refine ⟨omegaRead x,?_⟩
    change f.sim (Sum.inl (standardOmega.1 (omegaRead x))) = Sum.inl z
    rw [omegaRead_inverse]
    exact he
  | inr x => exact False.elim hw

/-- Constructively decide predecessor-existence from the genuine natural coordinate. -/
def predDecision
    (i : Sim (succOrd natOrd) (succOrd (compactSup omegaCode)))
    (z : compactSup omegaCode) (m : ℕ) (hm : i (Sum.inl m) = Sum.inl z) :
    Decidable (∃ y, (compactSup omegaCode).lt y z) := by
  cases m with
  | zero =>
    apply Decidable.isFalse
    rintro ⟨y,hy⟩
    have hh : (succOrd (compactSup omegaCode)).lt (.inl y) (i (.inl (0 : ℕ))) := by rwa [hm]
    obtain ⟨w,hw,_⟩ := i.initial (.inl (0 : ℕ)) (.inl y) hh
    cases w with
    | inl w => exact Nat.not_lt_zero _ hw
    | inr w => exact False.elim hw
  | succ m =>
    apply Decidable.isTrue
    have hh := i.mono (x := .inl m) (y := .inl (Nat.succ m)) (Nat.lt_succ_self m)
    rw [hm] at hh
    cases hw : i (.inl m) with
    | inl y => rw [hw] at hh; exact ⟨y,hh⟩
    | inr y => rw [hw] at hh; exact False.elim hh

def firstCompare_decision
    (f : WitnessSim (stdSup (.S omegaCode)) (compactSup (.S omegaCode)))
    (u : Conat) : Decidable (IsFinite u) :=
  let z := supIn compactFamily u (compactOne u)
  let ⟨m,hm⟩ := firstCompare_read f z
  match predDecision (f.sim.comp omegaSuccSim) z m hm with
  | .isTrue h => .isTrue ((compactOne_pred u).mp h)
  | .isFalse h => .isFalse (fun hf => h ((compactOne_pred u).mpr hf))

/-- Q6.18, first comparison, literally witness-producing from source simulations. -/
def question6_18_sup_witness
    (h : ∀ b : BCode, WitnessSim (stdSup b) (compactSup b)) : WitnessLPO :=
  witness_lpo_of_finite_decisions (firstCompare_decision (h (.S omegaCode)))

def secondCompare_decision (u : Conat) (f : Sim (stdB u) (compB u)) : Decidable (IsFinite u) :=
  match h : (f (yPoint u)).1.bits 0 with
  | false => .isTrue (finite_when_first u f ((zero_index_iff _).mp h))
  | true => .isFalse (not_finite_when_not_first u f (fun hz =>
      Bool.noConfusion (h.symm.trans ((zero_index_iff _).mpr hz))))

/-- Q6.18, second comparison. Even the erased initial witnesses suffice here. -/
def question6_18_sum_witness
    (h : ∀ b : BCode, WitnessSim (stdSum b) (compactSum b)) : WitnessLPO :=
  witness_lpo_of_finite_decisions (fun u => secondCompare_decision u (h (bCode u)).sim)

def discreteCompare_decision
    (h : ∀ b : BCode, DecidableEq (stdSup b).Carrier) (u : Conat) : Decidable (IsFinite u) :=
  match h (cCode u) (cTopA u) (cTopOne u) with
  | .isTrue he => .isTrue ((cTop_eq_iff u).mp he)
  | .isFalse hn => .isFalse (fun hf => hn ((cTop_eq_iff u).mpr hf))

/-- Remark 6.5, the original constructive implication as an explicit function. -/
def remark6_5_witness
    (h : ∀ b : BCode, DecidableEq (stdSup b).Carrier) : WitnessLPO :=
  witness_lpo_of_finite_decisions (discreteCompare_decision h)

#print axioms question6_18_sup_witness
#print axioms question6_18_sum_witness
#print axioms remark6_5_witness

end BrouwerComparison
