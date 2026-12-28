import Lean
set_option autoImplicit false

/-!
Berry–Héam–Jecker, CONCUR 2026, §7: is there a finite language
whose strict intersection decompositions need infinite factors?
The original question is existential; the singleton {ab} suffices.
We formalize this exact witness and its minimal-state comparison,
not the general classification of all singleton words.
-/
namespace InfiniteFactors

inductive Letter where
  | a | b
  deriving DecidableEq, Repr
open Letter
abbrev Word := List Letter

structure DFA (n : Nat) where
  start : Fin n
  step : Fin n → Letter → Fin n
  final : Fin n → Bool

def runFrom {n : Nat} (D : DFA n) : Fin n → Word → Fin n
  | q, [] => q
  | q, x :: xs => runFrom D (D.step q x) xs

def DFA.accepts {n : Nat} (D : DFA n) (w : Word) : Prop :=
  D.final (runFrom D D.start w) = true

theorem run_append {n : Nat} (D : DFA n) (q : Fin n) (u v : Word) :
    runFrom D q (u ++ v) = runFrom D (runFrom D q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons x u ih =>
    simpa [runFrom] using ih (D.step q x)

def repeated (w : Word) : Nat → Word
  | 0 => []
  | k+1 => w ++ repeated w k

theorem repeated_length (w : Word) (k : Nat) :
    (repeated w k).length = k * w.length := by
  induction k with
  | zero => simp [repeated]
  | succ k ih => simp [repeated, ih, Nat.succ_mul, Nat.add_comm]

theorem repeated_loop {n : Nat} (D : DFA n) (q : Fin n) (w : Word)
    (h : runFrom D q w = q) (k : Nat) :
    runFrom D q (repeated w k) = q := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [repeated, run_append, h] using ih

/-- Accepted words of unbounded length are an infinite language. -/
def DFA.UnboundedLanguage {n : Nat} (D : DFA n) : Prop :=
  ∀ N : Nat, ∃ w : Word, D.accepts w ∧ N < w.length

/-- Pumping an actual nonempty loop in an accepting path. -/
theorem pump {n : Nat} (D : DFA n) (u v w : Word)
    (nonempty : 0 < v.length)
    (loop : runFrom D (runFrom D D.start u) v = runFrom D D.start u)
    (acc : D.accepts (u ++ w)) : D.UnboundedLanguage := by
  intro N
  refine ⟨u ++ repeated v (N+1) ++ w, ?_, ?_⟩
  · unfold DFA.accepts at *
    rw [run_append, run_append, repeated_loop D (runFrom D D.start u) v loop]
    simpa [run_append] using acc
  · simp [repeated_length]
    have hh : N + 1 ≤ (N + 1) * v.length := by
      simpa using Nat.mul_le_mul_left (N+1) nonempty
    omega

/-- Any complete DFA with fewer than four states accepting ab has
infinitely many accepted words. This applies to every strict factor. -/
theorem smaller_acceptor_infinite {n : Nat} (D : DFA n) (hs : n < 4)
    (ha : D.accepts [a,b]) : D.UnboundedLanguage := by
  let q0 := D.start
  let q1 := D.step q0 a
  let q2 := D.step q1 b
  let q3 := D.step q2 a
  have hq2 : D.final q2 = true := ha
  by_cases h01 : q0 = q1
  · apply pump D [] [a] [a,b] (by decide)
    · exact h01.symm
    · exact ha
  by_cases h02 : q0 = q2
  · apply pump D [] [a,b] [a,b] (by decide)
    · exact h02.symm
    · exact ha
  by_cases h12 : q1 = q2
  · apply pump D [a] [b] [b] (by decide)
    · exact h12.symm
    · exact ha
  by_cases h03 : q0 = q3
  · apply pump D [] [a,b,a] [a,b] (by decide)
    · exact h03.symm
    · exact ha
  by_cases h13 : q1 = q3
  · apply pump D [a] [b,a] [b] (by decide)
    · exact h13.symm
    · exact ha
  by_cases h23 : q2 = q3
  · apply pump D [a,b] [a] [] (by decide)
    · exact h23.symm
    · exact ha
  have h01' : q0.val ≠ q1.val := fun h => h01 (Fin.ext h)
  have h02' : q0.val ≠ q2.val := fun h => h02 (Fin.ext h)
  have h03' : q0.val ≠ q3.val := fun h => h03 (Fin.ext h)
  have h12' : q1.val ≠ q2.val := fun h => h12 (Fin.ext h)
  have h13' : q1.val ≠ q3.val := fun h => h13 (Fin.ext h)
  have h23' : q2.val ≠ q3.val := fun h => h23 (Fin.ext h)
  have b0 := q0.isLt
  have b1 := q1.isLt
  have b2 := q2.isLt
  have b3 := q3.isLt
  omega

-- Factor 1: exactly one a. State 0=none, 1=one, 2=overflow.
def oneA : DFA 3 where
  start := 0
  step q x := if x = b then q else if q = 0 then 1 else 2
  final q := decide (q = 1)

-- Factor 2: a*b. State 0=prefix, 1=final b, 2=dead.
def aStarB : DFA 3 where
  start := 0
  step q x := if q = 0 then (if x = a then 0 else 1) else 2
  final q := decide (q = 1)

-- Target singleton automaton: 0 initial, 1 seen a, 2 seen ab, 3 dead.
def singletonAB : DFA 4 where
  start := 0
  step q x := if q = 0 ∧ x = a then 1 else if q = 1 ∧ x = b then 2 else 3
  final q := decide (q = 2)

theorem aStarB_dead (w : Word) : runFrom aStarB 2 w = 2 := by
  induction w with
  | nil => rfl
  | cons x xs ih => simpa [runFrom, aStarB] using ih

theorem aStarB_one (w : Word) :
    runFrom aStarB 1 w = 1 ↔ w = [] := by
  cases w with
  | nil => simp [runFrom]
  | cons x xs =>
    have h : runFrom aStarB 1 (x :: xs) = 2 := by
      simpa [runFrom, aStarB] using aStarB_dead xs
    rw [h]
    simp

theorem aStarB_characterize (w : Word) :
    runFrom aStarB 0 w = 1 ↔ ∃ k : Nat, w = List.replicate k a ++ [b] := by
  induction w with
  | nil =>
    constructor
    · intro h
      change (0 : Fin 3) = 1 at h
      contradiction
    · rintro ⟨k,h⟩
      have hh := congrArg List.length h
      simp at hh
  | cons x xs ih =>
    cases x with
    | a =>
      have hstep : runFrom aStarB 0 (a :: xs) = runFrom aStarB 0 xs := rfl
      rw [hstep, ih]
      constructor
      · rintro ⟨k,h⟩
        refine ⟨k+1, ?_⟩
        simp [List.replicate_succ, h]
      · rintro ⟨k,h⟩
        cases k with
        | zero => simp at h
        | succ k =>
          refine ⟨k, ?_⟩
          simpa [List.replicate_succ] using h
    | b =>
      have hstep : runFrom aStarB 0 (b :: xs) = runFrom aStarB 1 xs := rfl
      rw [hstep, aStarB_one]
      constructor
      · intro h
        exact ⟨0, by simp [h]⟩
      · rintro ⟨k,h⟩
        cases k with
        | zero => simpa using h
        | succ k => simp [List.replicate_succ] at h

theorem oneA_dead (w : Word) : runFrom oneA 2 w = 2 := by
  induction w with
  | nil => rfl
  | cons x xs ih => cases x <;> simpa [runFrom, oneA] using ih

theorem oneA_replicate (k : Nat) :
    runFrom oneA 0 (List.replicate k a ++ [b]) = 1 ↔ k = 1 := by
  cases k with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ k =>
      have h : runFrom oneA 0 (List.replicate (k+1+1) a ++ [b]) = 2 := by
        simp only [List.replicate_succ, List.cons_append, runFrom]
        change runFrom oneA 2 (List.replicate k a ++ [b]) = 2
        exact oneA_dead _
      rw [h]
      simp

theorem factor_intersection (w : Word) :
    oneA.accepts w ∧ aStarB.accepts w ↔ w = [a,b] := by
  constructor
  · intro h
    have hb : runFrom aStarB 0 w = 1 := by
      simpa [DFA.accepts, aStarB] using h.2
    obtain ⟨k,hk⟩ := (aStarB_characterize w).1 hb
    have ha : runFrom oneA 0 w = 1 := by
      simpa [DFA.accepts, oneA] using h.1
    rw [hk] at ha
    have hk' := (oneA_replicate k).1 ha
    simp [hk, hk']
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem singleton_dead (w : Word) : runFrom singletonAB 3 w = 3 := by
  induction w with
  | nil => rfl
  | cons x xs ih => cases x <;> simpa [runFrom, singletonAB] using ih

theorem singleton_two (w : Word) :
    runFrom singletonAB 2 w = 2 ↔ w = [] := by
  cases w with
  | nil => simp [runFrom]
  | cons x xs =>
    have h : runFrom singletonAB 2 (x :: xs) = 3 := by
      cases x <;> simpa [runFrom, singletonAB] using singleton_dead xs
    rw [h]
    simp

theorem singleton_characterize (w : Word) : singletonAB.accepts w ↔ w = [a,b] := by
  simp only [DFA.accepts, singletonAB, decide_eq_true_eq]
  change runFrom singletonAB 0 w = 2 ↔ w = [a,b]
  cases w with
  | nil => decide
  | cons x xs =>
    cases x with
    | b =>
      have h : runFrom singletonAB 0 (b :: xs) = 3 := by
        simpa [runFrom, singletonAB] using singleton_dead xs
      rw [h]
      simp
    | a =>
      cases xs with
      | nil => decide
      | cons y ys =>
        cases y with
        | a =>
          have h : runFrom singletonAB 0 (a :: a :: ys) = 3 := by
            simpa [runFrom, singletonAB] using singleton_dead ys
          rw [h]
          simp
        | b =>
          have h : runFrom singletonAB 0 (a :: b :: ys) = runFrom singletonAB 2 ys := rfl
          rw [h, singleton_two]
          simp

theorem singleton_minimal {n : Nat} (D : DFA n)
    (h : ∀ w, D.accepts w ↔ w = [a,b]) : 4 ≤ n := by
  by_cases h4 : 4 ≤ n
  · exact h4
  · have hs' : n < 4 := by omega
    have ha := (h [a,b]).2 rfl
    obtain ⟨w,hw,hle⟩ := smaller_acceptor_infinite D hs' ha 2
    rw [(h w).1 hw] at hle
    simp at hle

/-- Exact open-question witness: a finite target has a strict
intersection decomposition, but every strictly smaller factor
that contains the target has unbounded accepted-word lengths. -/
theorem finite_language_needs_infinite_factors :
    (∀ w : Word, singletonAB.accepts w ↔ w = [a,b]) ∧
    (∀ w : Word, singletonAB.accepts w ↔ oneA.accepts w ∧ aStarB.accepts w) ∧
    (∀ n : Nat, ∀ D : DFA n, (∀ w, D.accepts w ↔ singletonAB.accepts w) → 4 ≤ n) ∧
    (∀ n : Nat, ∀ D : DFA n, n < 4 →
      (∀ w, singletonAB.accepts w → D.accepts w) → D.UnboundedLanguage) := by
  refine ⟨singleton_characterize, ?_, ?_, ?_⟩
  · intro w; exact (singleton_characterize w).trans (factor_intersection w).symm
  · intro n D h
    exact singleton_minimal D (fun w => (h w).trans (singleton_characterize w))
  · intro n D hn h
    apply smaller_acceptor_infinite D hn
    exact h [a,b] ((singleton_characterize [a,b]).2 rfl)

/-- Finiteness in the literal finite-list sense. -/
def DFA.FiniteLanguage {n : Nat} (D : DFA n) : Prop :=
  ∃ ws : List Word, ∀ w, D.accepts w ↔ w ∈ ws

theorem finite_word_length_bound (ws : List Word) :
    ∃ N : Nat, ∀ w : Word, w ∈ ws → w.length ≤ N := by
  induction ws with
  | nil => exact ⟨0, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons x xs ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max x.length N, ?_⟩
    intro w hw
    rcases List.mem_cons.1 hw with h | h
    · rw [h]
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (hN w h) (Nat.le_max_right _ _)

theorem not_finite_of_unbounded {n : Nat} {D : DFA n}
    (h : D.UnboundedLanguage) : ¬ D.FiniteLanguage := by
  rintro ⟨ws, hf⟩
  obtain ⟨N, hN⟩ := finite_word_length_bound ws
  obtain ⟨w, hw, hlen⟩ := h N
  have hwle := hN w ((hf w).1 hw)
  omega

/-- The finite target, a strict decomposition, and non-finiteness of every
possible smaller factor: the literal §7 existence question. -/
theorem strict_decomposition_requires_infinite_factors :
    singletonAB.FiniteLanguage ∧
    (∀ w, singletonAB.accepts w ↔ oneA.accepts w ∧ aStarB.accepts w) ∧
    (∀ n : Nat, ∀ D : DFA n,
      (∀ w, D.accepts w ↔ singletonAB.accepts w) → 4 ≤ n) ∧
    (∀ n : Nat, ∀ D : DFA n, n < 4 →
      (∀ w, singletonAB.accepts w → D.accepts w) → ¬ D.FiniteLanguage) := by
  refine ⟨⟨[[a,b]], ?_⟩, finite_language_needs_infinite_factors.2.1,
    finite_language_needs_infinite_factors.2.2.1, ?_⟩
  · intro w
    simpa using singleton_characterize w
  · intro n D hn h
    exact not_finite_of_unbounded (finite_language_needs_infinite_factors.2.2.2 n D hn h)

#print axioms finite_language_needs_infinite_factors
#print axioms strict_decomposition_requires_infinite_factors
end InfiniteFactors
