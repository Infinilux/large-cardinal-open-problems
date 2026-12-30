import Mathlib.Computability.DFA
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-! Bathie–Fijalkow–Mascle, The Trichotomy of Regular Property Testing,
arXiv:2504.19152v2, §§1.2, 7. The paper asks whether the same three
classes with the same characterization hold under edit distance.
We refute the same-class assertion with the language from §1.2 itself.
This does not refute a different edit-distance trichotomy. -/

namespace EditDistanceCounterexample
open Set
open scoped Classical

abbrev Word := List Bool

/-- Odd length words, and all-zero words of even length. -/
def L : Language Bool :=
  {w | w.length % 2 = 1 ∨ ∀ a ∈ w, a = false}

/-- Explicit finite automaton: track parity and absence of true symbols. -/
def automaton : DFA Bool (Bool × Bool) where
  step s a := (!s.1,s.2 && !a)
  start := (false,true)
  accept := {s | s.1 = true ∨ s.2 = true}

theorem parity_eval (w : Word) : (automaton.eval w).1 = true ↔ w.length % 2 = 1 := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton]
    change (! (automaton.eval w).1) = true ↔ (w ++ [a]).length % 2 = 1
    simp only [List.length_append,List.length_singleton]
    cases h : (automaton.eval w).1 <;> simp [h] at ih ⊢ <;> omega


theorem all_zero_eval (w : Word) : (automaton.eval w).2 = true ↔ ∀ a ∈ w, a = false := by
  induction w using List.reverseRecOn with
  | nil => simp [automaton]
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton]
    change ((automaton.eval w).2 && !a) = true ↔ ∀ b ∈ w ++ [a], b = false
    simp [ih]

theorem regular_L : L.IsRegular := by
  refine ⟨Bool × Bool,inferInstance,automaton,?_⟩
  ext w
  change ((automaton.eval w).1 = true ∨ (automaton.eval w).2 = true) ↔
    w.length % 2 = 1 ∨ ∀ a ∈ w, a = false
  rw [parity_eval,all_zero_eval]

/-- The Hamming distance on equal-length words, recursively counting mismatches. -/
def hamming : Word → Word → ℕ
  | a::u,b::v => (if a=b then 0 else 1) + hamming u v
  | _,_ => 0

theorem hamming_opposite (n : ℕ) :
    hamming (List.replicate n true) (List.replicate n false) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,hamming,ih,Nat.add_comm]

/-- The elementary insert/delete/substitute edits, at arbitrary positions. -/
inductive Step : Word → Word → Prop
  | insert (p s : Word) (a : Bool) : Step (p++s) (p++a::s)
  | delete (p s : Word) (a : Bool) : Step (p++a::s) (p++s)
  | replace (p s : Word) (a b : Bool) : Step (p++a::s) (p++b::s)

/-- An edit path of the given number of steps. Taking the minimum gives the
ordinary unweighted edit distance. The far definition below avoids a
choice of a minimum by quantifying over all paths. -/
inductive Edits : ℕ → Word → Word → Prop
  | refl (w : Word) : Edits 0 w w
  | next {k : ℕ} {u v w : Word} : Step u v → Edits k v w → Edits (k+1) u w

def HFar (ε : ℝ) (w : Word) : Prop :=
  0 < w.length ∧ ∀ v ∈ L, v.length = w.length → ε * w.length ≤ (hamming w v : ℝ)

def EFar (ε : ℝ) (w : Word) : Prop :=
  0 < w.length ∧ ∀ v ∈ L, ∀ k : ℕ, Edits k w v → ε * w.length ≤ (k : ℝ)

/-- Acceptance probabilities describe randomized testing behavior. Perfect
completeness and rejection probability at least 2/3 for far inputs are
the source's conditions. Zero queries at large lengths mean the probability
depends only on length there. For finite small lengths exact membership
can always be tested by reading the entire word. -/
def Trivial (Far : ℝ → Word → Prop) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ N : ℕ, ∃ p : Word → ℝ,
      (∀ w, 0 ≤ p w ∧ p w ≤ 1) ∧
      (∀ w ∈ L, p w = 1) ∧
      (∀ w, Far ε w → p w ≤ 1/3) ∧
      ∀ u v : Word, N ≤ u.length → u.length = v.length → p u = p v

theorem all_in_L (n : ℕ) : List.replicate n false ∈ L := by
  right
  simp

theorem all_true_far (n : ℕ) (hn : n % 2 = 0) (hpos : 0 < n) (ε : ℝ) (he : ε ≤ 1) :
    HFar ε (List.replicate n true) := by
  refine ⟨by simpa using hpos,?_⟩
  intro v hv hlen
  have hl : v.length = n := by simpa using hlen
  have hv' : ∀ a ∈ v, a = false := by
    rcases hv with h | h
    · rw [hl,hn] at h
      omega
    · exact h
  have heq := List.eq_replicate_of_mem hv'
  rw [hl] at heq
  rw [heq,hamming_opposite]
  simp only [List.length_replicate]
  nlinarith [show 0 ≤ (n:ℝ) by positivity]

theorem hamming_not_trivial : ¬ Trivial HFar := by
  rintro ⟨ε₀,hε₀,h⟩
  let ε := min (ε₀/2) (1/2)
  have hpos : 0 < ε := lt_min (by positivity) (by norm_num)
  have hlt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨N,p,_,hacc,hfar,hzero⟩ := h ε hpos hlt
  let n := 2*(N+1)
  have h1 := hacc (List.replicate n false) (all_in_L n)
  have h2 := hfar (List.replicate n true) (all_true_far n (by unfold n; omega) (by unfold n; omega) ε
    (le_trans (min_le_right _ _) (by norm_num)))
  have h3 := hzero (List.replicate n false) (List.replicate n true) (by simp [n]; omega) (by simp)
  linarith

theorem edit_close (w : Word) : ∃ v ∈ L, ∃ k ≤ 1, Edits k w v := by
  by_cases h : w ∈ L
  · exact ⟨w,h,0,by omega,Edits.refl w⟩
  · have he : w.length % 2 = 0 := by
      by_contra! hn
      apply h
      left
      omega
    refine ⟨false::w,Or.inl ?_,1,le_rfl,?_⟩
    · simp only [List.length_cons]
      omega
    · exact Edits.next (Step.insert [] w false) (Edits.refl _)

/-- Pointwise acceptance probabilities of an algorithm that reads short
inputs in full, and accepts long inputs without queries. -/
noncomputable def editTester (N : ℕ) (w : Word) : ℝ :=
  if N ≤ w.length then 1 else if w ∈ L then 1 else 0

/-- Executable finite automaton for the short-input branch. It is never
needed when the length is at least N. -/
def testerOutput (N : ℕ) (w : Word) : Bool :=
  if N ≤ w.length then true else (automaton.eval w).1 || (automaton.eval w).2

theorem testerOutput_probability (N : ℕ) (w : Word) :
    editTester N w = if testerOutput N w then 1 else 0 := by
  by_cases h : N ≤ w.length
  · simp [testerOutput,editTester,h]
  · have hL : w ∈ L ↔ ((automaton.eval w).1 || (automaton.eval w).2) = true := by
      change (w.length % 2 = 1 ∨ ∀ a ∈ w, a = false) ↔ _
      simp [parity_eval,all_zero_eval]
    simp [testerOutput,editTester,h,hL]

theorem edit_trivial : Trivial EFar := by
  refine ⟨1,by norm_num,?_⟩
  intro ε hε _
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  refine ⟨N,editTester N,?_,?_,?_,?_⟩
  · intro w
    by_cases h : N ≤ w.length <;> by_cases hw : w ∈ L <;> simp [editTester,h,hw]
  · intro w hw
    simp [editTester,hw]
  · intro w hw
    have hnot : ¬ N ≤ w.length := by
      intro hn
      obtain ⟨v,hv,k,hk,he⟩ := edit_close w
      have hfar := hw.2 v hv k he
      have hn' : (N:ℝ) ≤ w.length := by exact_mod_cast hn
      have hgt : 1 < ε*w.length := by
        have := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hN hn')
        linarith
      have hk' : (k:ℝ) ≤ 1 := by exact_mod_cast hk
      linarith
    have hmem : w ∉ L := by
      intro h
      have h' := hw.2 w h 0 (Edits.refl w)
      have hn : (0:ℝ) < w.length := by exact_mod_cast hw.1
      have hp := mul_pos hε hn
      simp only [Nat.cast_zero] at h'
      exact (not_lt_of_ge h') hp
    simp [editTester,hnot,hmem]
  · intro u v hu huv
    simp [editTester,hu,← huv]

theorem classification_counterexample : L.IsRegular ∧ Trivial EFar ∧ ¬ Trivial HFar :=
  ⟨regular_L,edit_trivial,hamming_not_trivial⟩

#print axioms testerOutput_probability
#print axioms classification_counterexample

end EditDistanceCounterexample
