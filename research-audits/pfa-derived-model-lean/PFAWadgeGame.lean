import Lean

/-!
A game-level proof of Wadge semilinearity on Baire space. Determinacy is
an explicit hypothesis about the pass game; no Wadge lemma is assumed.
-/

namespace PFADerivedModel.Wadge

abbrev Real := Nat → Nat
abbrev Move := Option Nat

def takePrefix {X : Type} (x : Nat → X) : Nat → List X
  | 0 => []
  | n + 1 => takePrefix x n ++ [x n]

def emitted (t : Nat → Move) : Nat → List Nat
  | 0 => []
  | n + 1 => emitted t n ++ (t n).toList

def Reads (t : Nat → Move) (y : Real) : Prop :=
  ∀ n, ∃ k, (emitted t k)[n]? = some (y n)

def Continuous (f : Real → Real) : Prop :=
  ∀ x n, ∃ k, ∀ y, (∀ i < k, x i = y i) → f x n = f y n

def Reduces (A B : Real → Prop) : Prop :=
  ∃ f : Real → Real, Continuous f ∧ ∀ x, A x ↔ B (f x)

def firstResponse (s : List Move → Nat) (t : Nat → Move) : Real :=
  fun n => s (takePrefix t n)

def secondResponse (s : List Nat → Move) (x : Real) : Nat → Move :=
  fun n => s (takePrefix x (n + 1))

def SecondWins (A B : Real → Prop) (x : Real) (t : Nat → Move) : Prop :=
  ∃ y, Reads t y ∧ (A x ↔ B y)

def Determined (A B : Real → Prop) : Prop :=
  (∃ s : List Move → Nat, ∀ t, ¬ SecondWins A B (firstResponse s t) t) ∨
  (∃ s : List Nat → Move, ∀ x, SecondWins A B x (secondResponse s x))

/-- AD for integer games in the normal form of separate player streams.
The strategies read exactly the opponent's moves available at their turn. -/
def IntegerDeterminacy : Prop :=
  ∀ payoff : Real → Real → Prop,
    (∃ s : List Nat → Nat, ∀ y, ¬ payoff (fun n => s (takePrefix y n)) y) ∨
    (∃ s : List Nat → Nat, ∀ x, payoff x (fun n => s (takePrefix x (n + 1))))

def encode : Move → Nat
  | none => 0
  | some n => n + 1

def decode : Nat → Move
  | 0 => none
  | n + 1 => some n

@[simp] theorem decode_encode (m : Move) : decode (encode m) = m := by
  cases m <;> rfl

theorem takePrefix_map {X Y : Type} (f : X → Y) (x : Nat → X) (n : Nat) :
    takePrefix (fun i => f (x i)) n = (takePrefix x n).map f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [takePrefix, ih]

theorem integerDeterminacy_pass (ad : IntegerDeterminacy) (A B : Real → Prop) :
    Determined A B := by
  rcases ad (fun x y => SecondWins A B x (fun n => decode (y n))) with
    ⟨s, hs⟩ | ⟨s, hs⟩
  · left
    refine ⟨fun t => s (t.map encode), fun t => ?_⟩
    have h := hs (fun n => encode (t n))
    have e : (fun n => s (takePrefix (fun i => encode (t i)) n)) =
        firstResponse (fun m => s (m.map encode)) t := by
      funext n
      rw [takePrefix_map]
      rfl
    simpa only [e, decode_encode] using h
  · right
    exact ⟨fun l => decode (s l), hs⟩

theorem prefix_congr {X : Type} {x y : Nat → X} {k : Nat}
    (h : ∀ i < k, x i = y i) : takePrefix x k = takePrefix y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [takePrefix, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem emitted_mono (t : Nat → Move) {k l : Nat} (h : k ≤ l) :
    ∃ tail, emitted t l = emitted t k ++ tail := by
  induction l with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact ⟨[], by simp⟩
  | succ l ih =>
    by_cases he : k = l + 1
    · subst k
      exact ⟨[], by simp⟩
    · obtain ⟨tail, ht⟩ := ih (by omega)
      exact ⟨tail ++ (t l).toList, by rw [emitted, ht, List.append_assoc]⟩

theorem emitted_eq_some_unique (t : Nat → Move) {n k l a b : Nat}
    (ha : (emitted t k)[n]? = some a)
    (hb : (emitted t l)[n]? = some b) : a = b := by
  have extend : ∀ {k l}, k ≤ l → ∀ {v : Nat},
      (emitted t k)[n]? = some v → (emitted t l)[n]? = some v := by
    intro k l h v hv
    obtain ⟨tail, ht⟩ := emitted_mono t h
    have hn : n < (emitted t k).length := by
      by_cases hc : n < (emitted t k).length
      · exact hc
      ·
        rw [List.getElem?_eq_none (by omega)] at hv
        contradiction
    rw [ht, List.getElem?_append_left hn, hv]
  rcases Nat.le_total k l with h | h
  · exact Option.some.inj ((extend h ha).symm.trans hb)
  · exact Option.some.inj (ha.symm.trans (extend h hb))

theorem reads_unique {t : Nat → Move} {x y : Real}
    (hx : Reads t x) (hy : Reads t y) : x = y := by
  funext n
  obtain ⟨k, hk⟩ := hx n
  obtain ⟨l, hl⟩ := hy n
  exact emitted_eq_some_unique t hk hl

theorem emitted_second_congr (s : List Nat → Move) {x y : Real} {k : Nat}
    (h : ∀ i < k, x i = y i) :
    emitted (secondResponse s x) k = emitted (secondResponse s y) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [emitted, ih (fun i hi => h i (by omega)), secondResponse,
      prefix_congr h]

theorem reads_some (y : Real) : Reads (fun n => some (y n)) y := by
  have H : ∀ k, emitted (fun i => some (y i)) k = takePrefix y k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [emitted, takePrefix, ih, Option.toList]
  have length : ∀ k, (takePrefix y k).length = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [takePrefix, ih]
  intro n
  refine ⟨n + 1, ?_⟩
  rw [H, takePrefix, List.getElem?_append]
  simp [length]

/-- Determinacy of the Wadge pass game gives one of the two continuous
reductions. Continuity is proved from actual finite prefixes in both cases. -/
theorem semilinear {A B : Real → Prop} (hdet : Determined A B) :
    Reduces A B ∨ Reduces (fun y => ¬ B y) A := by
  classical
  rcases hdet with ⟨s, hs⟩ | ⟨s, hs⟩
  · right
    let f : Real → Real := fun y => firstResponse s (fun n => some (y n))
    refine ⟨f, ?_, ?_⟩
    · intro x n
      refine ⟨n, ?_⟩
      intro y h
      have hh : ∀ i < n, some (x i) = some (y i) := fun i hi => congrArg some (h i hi)
      unfold f firstResponse
      rw [prefix_congr hh]
    · intro y
      have hne : ¬ (A (f y) ↔ B y) :=
        fun he => hs (fun n => some (y n)) ⟨y, reads_some y, he⟩
      by_cases ha : A (f y) <;> by_cases hb : B y <;> simp_all
  · left
    let f : Real → Real := fun x => Classical.choose (hs x)
    have hf : ∀ x, Reads (secondResponse s x) (f x) ∧ (A x ↔ B (f x)) :=
      fun x => Classical.choose_spec (hs x)
    refine ⟨f, ?_, fun x => (hf x).2⟩
    intro x n
    obtain ⟨k, hk⟩ := (hf x).1 n
    refine ⟨k, ?_⟩
    intro y h
    obtain ⟨l, hl⟩ := (hf y).1 n
    rw [emitted_second_congr s h] at hk
    exact emitted_eq_some_unique (secondResponse s y) hk hl

theorem Reduces.complement {A B : Real → Prop} (h : Reduces A B) :
    Reduces (fun x => ¬ A x) (fun y => ¬ B y) := by
  obtain ⟨f, hcont, hf⟩ := h
  exact ⟨f, hcont, fun x => not_congr (hf x)⟩

/-- The form used in the orbit argument: the source and target have the
same rank, so there is a reduction in the required direction, with at
most a complement on the target. -/
theorem sameRank_reduces_or_complement {Rank : Type}
    (rank : (Real → Prop) → Rank) (lt : Rank → Rank → Prop)
    (irrefl : ∀ r, ¬ lt r r)
    (rank_complement : ∀ A, rank (fun x => ¬ A x) = rank A)
    (strict_rank : ∀ A B, Reduces A B → ¬ Reduces B A → lt (rank A) (rank B))
    {A B : Real → Prop} (hdet : Determined A B) (hr : rank A = rank B) :
    Reduces A B ∨ Reduces A (fun y => ¬ B y) := by
  rcases semilinear hdet with hab | hba
  · exact Or.inl hab
  · right
    by_cases hab : Reduces A (fun y => ¬ B y)
    · exact hab
    · have hlt := strict_rank _ _ hba hab
      rw [rank_complement, hr] at hlt
      exact False.elim (irrefl _ hlt)

#print axioms integerDeterminacy_pass
#print axioms semilinear
#print axioms sameRank_reduces_or_complement

end PFADerivedModel.Wadge
