import Mitchell.Products

/-! # Exact factorization through arbitrary selected subfamilies -/

namespace Mitchell
universe u
open Classical
variable {X : Type u} [Rank X] {j : X → X}

def rest (S T : Mask) : Mask := fun i => S i ∧ ¬T i
def one (a : Nat) : Mask := fun i => i = a

/-- In the residual block the manuscript's modified reverse exponent
is mᵢ − count T i. Subtracting the earlier residual slots gives exactly
the original forward exponent (8), including the case i = 0. -/
theorem residual_index {S T : Mask} (h : ∀ i, T i → S i) (i : Nat) :
    (mark i - count T i) - count (rest S T) i = index S i := by
  have splitCount : count S i = count T i + count (rest S T) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [count, count, count]
      by_cases ht : T i
      · simp only [h i ht, ht, rest, not_true_eq_false, and_false, ite_true, ite_false]
        omega
      · simp only [rest, ht, not_false_eq_true, and_true, ite_false]
        split <;> omega
  rw [index, splitCount, Nat.sub_sub]

/-- Removing a single marked factor from the left block. -/
noncomputable def anchor (j : X → X) (S : Mask) (a : Nat) :=
  prod j S ⋆ pow j (index S a)

namespace Start
variable (hj : Start j)
include hj

theorem partEq {S T : Mask} {n} (h : ∀ i, i < n → (S i ↔ T i)) :
    part j S n = part j T n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := ih (fun i hi => h i (by omega))
    by_cases hs : S n
    · rw [hj.insert S n hs, hj.insert T n ((h n (by omega)).mp hs), e]
    · have ht : ¬T n := fun ht => hs ((h n (by omega)).mpr ht)
      change part j S n ∘ factors j S S n = part j T n ∘ factors j T T n
      rw [e, factors, factors, ite_eq_right hs, ite_eq_right ht]

theorem splitPart {S T : Mask} (h : ∀ i, T i → S i) (n : Nat) :
    part j S n = part j T n ∘ run (factors j S (rest S T)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases ht : T n
    · have hr : ¬ rest S T n := fun h' => h'.2 ht
      rw [hj.insert S n (h _ ht), hj.insert T n ht, run,
          show factors j S (rest S T) n = id by simp only [factors, hr, ite_false], ih]
      rfl
    · have e : factors j S (rest S T) n = factors j S S n := by
        simp only [factors, rest, ht, not_false_eq_true, and_true]
      change part j S n ∘ factors j S S n = (part j T n ∘ factors j T T n) ∘
        (run (factors j S (rest S T)) n ∘ factors j S (rest S T) n)
      rw [e, ih, show factors j T T n = id by simp only [factors, ht, ite_false]]
      rfl

/-- R uses the forward exponents of S on its unselected slots. The
two stabilization bounds must include x and the already stabilized R x. -/
theorem splitProd {S T : Mask} (h : ∀ i, T i → S i) :
    prod j S = prod j T ∘ lim (factors j S (rest S T)) := by
  funext x
  obtain ⟨n, hx, hy⟩ := bound2 x (lim (factors j S (rest S T)) x)
  unfold prod
  rw [Function.comp_apply, (hj.schedule T T).value hy, (hj.schedule S S).value hx,
    (hj.schedule S (rest S T)).value hx]
  exact congrFun (hj.splitPart h n) x

theorem extract {S T : Mask} (h : ∀ i, T i → S i) :
    ∃ R, Good R ∧ prod j S = prod j T ∘ R :=
  ⟨_, (hj.schedule S (rest S T)).approx.good, hj.splitProd h⟩

theorem lone (S : Mask) {A : Mask} {a : Nat} (h : ∀ i, A i ↔ i = a) :
    lim (factors j S A) = pow j (index S a) := by
  have beforeA (n : Nat) (hn : n ≤ a) : run (factors j S A) n = id := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have he : ¬ A n := by rw [h]; omega
      rw [run, ih (by omega), factors, ite_eq_right he]
      rfl
  funext x
  rw [hj.stop S A (a+1) x (by intro i hi hai; have := (h i).mp hai; omega),
    run, beforeA a (Nat.le_refl _), factors, ite_eq_left ((h a).mpr rfl)]
  rfl

omit hj in
theorem countEq {S T : Mask} {n} (h : ∀ i, i < n → (S i ↔ T i)) :
    count S n = count T n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [count, ih (fun i hi => h _ (by omega)), h n (by omega)]

theorem singleton (a : Nat) : prod j (one a) = pow j (mark a) := by
  have he (n : Nat) (hn : n ≤ a) : count (one a) n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [count, ite_eq_right (show ¬one a n by unfold one; omega), ih (by omega)]
  unfold prod
  rw [hj.lone (one a) (A := one a) (a := a) (fun _ => Iff.rfl), index, he a (Nat.le_refl _), Nat.sub_zero]

theorem singleFactor {S : Mask} {i} (hi : S i) :
    ∃ R, Good R ∧ prod j S = pow j (mark i) ∘ R := by
  obtain ⟨R, hR, e⟩ := hj.extract (S := S) (T := one i) (by
    intro k hk
    change k = i at hk
    rwa [hk])
  rw [hj.singleton] at e
  exact ⟨R, hR, e⟩

theorem anchorGood (S : Mask) (a : Nat) : Good (anchor j S a) :=
  (hj.prodGood S).application (hj.power _)

/-- The anchor can occur anywhere in B, including after many other slots. -/
theorem anchorEq {B S : Mask} {a : Nat} (ha : B a) (hs : ∀ i, S i ↔ B i ∧ i ≠ a) :
    prod j B = anchor j S a ∘ prod j S := by
  have h : ∀ i, S i → B i := fun i hi => ((hs i).mp hi).1
  have er : ∀ i, rest B S i ↔ i = a := by
    intro i
    unfold rest
    rw [hs]
    constructor
    · rintro ⟨hi, hn⟩
      exact Classical.byContradiction (fun he => hn ⟨hi, he⟩)
    · rintro rfl
      exact ⟨ha, fun e => e.2 rfl⟩
  have ec : index B a = index S a := by
    unfold index
    rw [countEq (S := B) (T := S) (n := a) (fun i hi => by
      rw [hs i]; exact ⟨fun hb => ⟨hb, Nat.ne_of_lt hi⟩, And.left⟩)]
  rw [hj.splitProd h, hj.lone B er, ec]
  exact funext fun x => (braid (hj.prodGood S).toMap (hj.power _).toElementary x).symm

/-- Explicit marker action on every later test slot. -/
theorem jump {a i : Nat} (S : Mask) (h : a < i) :
    anchor j S a L[mark i - 1] = L[if S i then mark i + 1 else mark i] := by
  have hi := index_gap S h
  have ht : index S a ≤ index S i - 1 := by omega
  unfold anchor
  rw [← hj.before S i (by omega), braid (hj.prodGood S).toMap (hj.power _).toElementary,
    hj.powerShift ht, show index S i - 1 + 1 = index S i by omega, hj.after]

theorem moves {a : Nat} {S : Mask} (ha : ¬ S a) :
    anchor j S a L[mark a] = prod j S L[index S a + 1] := by
  have e := hj.after S a
  rw [ite_eq_right ha] at e
  unfold anchor
  rw [← e, braid (hj.prodGood S).toMap (hj.power _).toElementary,
    hj.powerShift (Nat.le_refl _)]

theorem critical {a : Nat} {S : Mask} (ha : ¬ S a) :
    Fixed (anchor j S a) (mark a) ∧ L[mark a] ∈ᵣ anchor j S a L[mark a] := by
  have e := hj.after S a
  rw [ite_eq_right ha] at e
  constructor
  · have t := image_fixed (hj.prodGood S).toMap (hj.power (index S a)).toElementary
      L[index S a] (hj.powerFix _)
    rw [e] at t
    exact t
  · rw [hj.moves ha, ← e]
    exact (hj.prodGood S).mem.mpr (step _)

end Start
end Mitchell
