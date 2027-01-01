import Mathlib.Tactic
import Mathlib.Data.List.Infix
import Mathlib.Data.Finset.Card

/-!
# ppLTL stabilization and the linear DAG lower bound

Formalization of §3 (matching lower bound) of
`adjacent-math/sigma-chain-pastification/paper/LinearDAG.md`:
for a pure-past LTL formula `ψ`, let `d(ψ)` be the largest number of
`Y`/`Z` operators on a syntactic path from the root to an atom or
constant.  Fixing a single letter `a`, the last-position value of `ψ`
on `a^m` (`m ≥ 1`) is constant once `m ≥ d(ψ) + 1`.  Hence any formula
defining `L_h = Σ^h Σ*` on nonempty words, with `h ≥ 2`, satisfies
`d(ψ) ≥ h - 1` and its DAG size (number of distinct subformulas) is
at least `h`.

Scope: this file formalizes the §3 formula lower-bound argument.
The §1 shared translation with semantics, the §2 subformula count
(linear upper bound |φ|_d ≤ 32|C|), and the §3 chain `C_h`
recognizing `L_h` are in `ScMain.lean` / `ScCount.lean`; together
they formalize the whole paper.

Syntax follows the paper: constants, literals (negation only on
literals), Boolean `∧`/`∨`, strong yesterday `Y`, weak yesterday `Z`,
since `S` and its dual `T`.  A letter is a valuation `P → Bool` of the
propositions `P`.  Semantics is evaluation at the last position of a
nonempty word; the values on the empty word are irrelevant conventions.
-/

/-- Pure-past LTL formulas over propositions `P`. -/
inductive Formula (P : Type) where
  | const (b : Bool)
  | lit (p : P) (pos : Bool)
  | and (φ ψ : Formula P)
  | or (φ ψ : Formula P)
  | Y (φ : Formula P)
  | Z (φ : Formula P)
  | S (a b : Formula P)
  | T (a b : Formula P)
deriving DecidableEq

namespace Formula

/-- Last-position semantics on a finite word.  `S a b` means `b` held at
some prefix position and `a` at every later position through the current
one; `T` is the dual.  Both are computed by folding the recurrences
`s = b ∨ (a ∧ s_prev)` resp. `t = b ∧ (a ∨ t_prev)` over the nonempty
prefixes, starting from `false` resp. `true` before the first position. -/
def eval {P : Type} : Formula P → List (P → Bool) → Bool
  | .const b, _ => b
  | .lit p pos, w => match w.getLast? with
      | some l => l p == pos
      | none => false
  | .and φ ψ, w => eval φ w && eval ψ w
  | .or φ ψ, w => eval φ w || eval ψ w
  | .Y φ, w => if 2 ≤ w.length then eval φ w.dropLast else false
  | .Z φ, w => if 2 ≤ w.length then eval φ w.dropLast else true
  | .S a b, w => w.inits.tail.foldl (fun s pre => eval b pre || (eval a pre && s)) false
  | .T a b, w => w.inits.tail.foldl (fun t pre => eval b pre && (eval a pre || t)) true

@[simp] theorem eval_const {P : Type} (b : Bool) (w : List (P → Bool)) :
    eval (.const b : Formula P) w = b := rfl

@[simp] theorem eval_and {P : Type} (φ ψ : Formula P) (w : List (P → Bool)) :
    eval (.and φ ψ) w = (eval φ w && eval ψ w) := rfl

@[simp] theorem eval_or {P : Type} (φ ψ : Formula P) (w : List (P → Bool)) :
    eval (.or φ ψ) w = (eval φ w || eval ψ w) := rfl

@[simp] theorem eval_Y {P : Type} (φ : Formula P) (w : List (P → Bool)) :
    eval (.Y φ) w = (if 2 ≤ w.length then eval φ w.dropLast else false) := rfl

@[simp] theorem eval_Z {P : Type} (φ : Formula P) (w : List (P → Bool)) :
    eval (.Z φ) w = (if 2 ≤ w.length then eval φ w.dropLast else true) := rfl

theorem eval_S {P : Type} (a b : Formula P) (w : List (P → Bool)) :
    eval (.S a b) w
      = w.inits.tail.foldl (fun s pre => eval b pre || (eval a pre && s)) false := rfl

theorem eval_T {P : Type} (a b : Formula P) (w : List (P → Bool)) :
    eval (.T a b) w
      = w.inits.tail.foldl (fun t pre => eval b pre && (eval a pre || t)) true := rfl

/-- Yesterday depth `d(ψ)`: the largest number of `Y`/`Z` operators on a
syntactic path from the root to an atom or constant.  Neither `S` nor `T`
increases it beyond that of their operands. -/
def depth {P : Type} : Formula P → ℕ
  | .const _ => 0
  | .lit _ _ => 0
  | .and φ ψ => max (depth φ) (depth ψ)
  | .or φ ψ => max (depth φ) (depth ψ)
  | .Y φ => depth φ + 1
  | .Z φ => depth φ + 1
  | .S a b => max (depth a) (depth b)
  | .T a b => max (depth a) (depth b)

/-- Syntactic size, used only to see that a proper subformula is smaller. -/
def formulaSize {P : Type} : Formula P → ℕ
  | .const _ => 1
  | .lit _ _ => 1
  | .and φ ψ => 1 + formulaSize φ + formulaSize ψ
  | .or φ ψ => 1 + formulaSize φ + formulaSize ψ
  | .Y φ => 1 + formulaSize φ
  | .Z φ => 1 + formulaSize φ
  | .S a b => 1 + formulaSize a + formulaSize b
  | .T a b => 1 + formulaSize a + formulaSize b

/-- The set of distinct subformulas; its cardinality is the DAG size. -/
def subformulas {P : Type} [DecidableEq P] : Formula P → Finset (Formula P)
  | .const b => {.const b}
  | .lit p pos => {.lit p pos}
  | .and φ ψ => insert (.and φ ψ) (subformulas φ ∪ subformulas ψ)
  | .or φ ψ => insert (.or φ ψ) (subformulas φ ∪ subformulas ψ)
  | .Y φ => insert (.Y φ) (subformulas φ)
  | .Z φ => insert (.Z φ) (subformulas φ)
  | .S a b => insert (.S a b) (subformulas a ∪ subformulas b)
  | .T a b => insert (.T a b) (subformulas a ∪ subformulas b)

/-- DAG size `|ψ|_d`: number of syntactically distinct subformulas. -/
def dagSize {P : Type} [DecidableEq P] (ψ : Formula P) : ℕ :=
  (subformulas ψ).card

private theorem getLast?_replicate_of_pos {P : Type} (a : P → Bool) {m : ℕ}
    (hm : 1 ≤ m) : (List.replicate m a).getLast? = some a := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [List.replicate_succ']
  simp

private theorem dropLast_replicate_succ {P : Type} (a : P → Bool) (m : ℕ) :
    (List.replicate (m + 1) a).dropLast = List.replicate m a := by
  rw [List.replicate_succ']
  simp

private theorem inits_tail_append_singleton {α : Type} (s : List α) (x : α) :
    (s ++ [x]).inits.tail = s.inits.tail ++ [s ++ [x]] := by
  rw [List.inits_append]
  have hne : s.inits ≠ [] := by
    intro h
    have := List.length_inits s
    rw [h] at this
    simp at this
  rw [List.tail_append_of_ne_nil hne]
  simp [List.inits]

/-- One step of the `S` recurrence on the constant word `a^m`. -/
theorem eval_S_replicate_succ {P : Type} (a b : Formula P) (x : P → Bool) (m : ℕ) :
    eval (.S a b) (List.replicate (m + 1) x)
      = (eval b (List.replicate (m + 1) x)
          || (eval a (List.replicate (m + 1) x)
              && eval (.S a b) (List.replicate m x))) := by
  show (List.replicate (m + 1) x).inits.tail.foldl _ false = _
  rw [List.replicate_succ', inits_tail_append_singleton, List.foldl_append, eval_S]
  simp only [List.foldl_cons, List.foldl_nil]

/-- One step of the dual `T` recurrence on the constant word `a^m`. -/
theorem eval_T_replicate_succ {P : Type} (a b : Formula P) (x : P → Bool) (m : ℕ) :
    eval (.T a b) (List.replicate (m + 1) x)
      = (eval b (List.replicate (m + 1) x)
          && (eval a (List.replicate (m + 1) x)
              || eval (.T a b) (List.replicate m x))) := by
  show (List.replicate (m + 1) x).inits.tail.foldl _ true = _
  rw [List.replicate_succ', inits_tail_append_singleton, List.foldl_append, eval_T]
  simp only [List.foldl_cons, List.foldl_nil]

/-- Stabilization, one step: on the constant word `a^m` the value of `ψ`
does not change from length `m` to length `m + 1` once `m ≥ d(ψ) + 1`.
Structural induction as in the paper: literals are constant, Boolean
operations take the maximum threshold, yesterday shifts the length by
one, and for `S`/`T` the recurrence with constant operands is either a
constant map or copies the preceding value. -/
theorem eval_replicate_succ_of_depth_le {P : Type} (ψ : Formula P) (x : P → Bool)
    {m : ℕ} (hm : depth ψ + 1 ≤ m) :
    eval ψ (List.replicate (m + 1) x) = eval ψ (List.replicate m x) := by
  induction ψ generalizing m with
  | const b => rfl
  | lit p pos =>
      show (match (List.replicate (m + 1) x).getLast? with
            | some l => l p == pos | none => false)
          = (match (List.replicate m x).getLast? with
            | some l => l p == pos | none => false)
      rw [getLast?_replicate_of_pos x (by omega), getLast?_replicate_of_pos x (by omega)]
  | and φ ψ ihφ ihψ =>
      simp only [depth] at hm
      rw [eval_and, eval_and, ihφ (by omega), ihψ (by omega)]
  | or φ ψ ihφ ihψ =>
      simp only [depth] at hm
      rw [eval_or, eval_or, ihφ (by omega), ihψ (by omega)]
  | Y φ ih =>
      simp only [depth] at hm
      rw [eval_Y, eval_Y]
      rw [if_pos (by simp; omega), if_pos (by simp; omega),
        dropLast_replicate_succ]
      have h := ih (m := m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega] at h
      have hdrop : (List.replicate m x).dropLast = List.replicate (m - 1) x := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        exact dropLast_replicate_succ x (m - 1)
      rw [hdrop]
      exact h
  | Z φ ih =>
      simp only [depth] at hm
      rw [eval_Z, eval_Z]
      rw [if_pos (by simp; omega), if_pos (by simp; omega),
        dropLast_replicate_succ]
      have h := ih (m := m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega] at h
      have hdrop : (List.replicate m x).dropLast = List.replicate (m - 1) x := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        exact dropLast_replicate_succ x (m - 1)
      rw [hdrop]
      exact h
  | S a b iha ihb =>
      simp only [depth] at hm
      have hs : eval (.S a b) (List.replicate m x)
          = (eval b (List.replicate m x)
              || (eval a (List.replicate m x)
                  && eval (.S a b) (List.replicate (m - 1) x))) := by
        have h := eval_S_replicate_succ a b x (m - 1)
        rwa [show m - 1 + 1 = m by omega] at h
      rw [eval_S_replicate_succ, iha (by omega), ihb (by omega), hs]
      rcases Bool.eq_false_or_eq_true (eval b (List.replicate m x)) with hB | hB <;>
        rcases Bool.eq_false_or_eq_true (eval a (List.replicate m x)) with hA | hA <;>
        simp [hB, hA]
  | T a b iha ihb =>
      simp only [depth] at hm
      have ht : eval (.T a b) (List.replicate m x)
          = (eval b (List.replicate m x)
              && (eval a (List.replicate m x)
                  || eval (.T a b) (List.replicate (m - 1) x))) := by
        have h := eval_T_replicate_succ a b x (m - 1)
        rwa [show m - 1 + 1 = m by omega] at h
      rw [eval_T_replicate_succ, iha (by omega), ihb (by omega), ht]
      rcases Bool.eq_false_or_eq_true (eval b (List.replicate m x)) with hB | hB <;>
        rcases Bool.eq_false_or_eq_true (eval a (List.replicate m x)) with hA | hA <;>
        simp [hB, hA]

/-- Stabilization: the last-position value of `ψ` on `a^m` is constant
for all `m ≥ d(ψ) + 1`. -/
theorem eval_replicate_eq_of_depth_le {P : Type} (ψ : Formula P) (x : P → Bool)
    {m n : ℕ} (hm : depth ψ + 1 ≤ m) (hmn : m ≤ n) :
    eval ψ (List.replicate m x) = eval ψ (List.replicate n x) := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
      rw [eval_replicate_succ_of_depth_le ψ x (le_trans hm hmn)]
      exact ih

private theorem formulaSize_le_of_mem_subformulas {P : Type} [DecidableEq P]
    {ψ φ : Formula P} (h : ψ ∈ subformulas φ) :
    formulaSize ψ ≤ formulaSize φ := by
  induction φ with
  | const b =>
      simp only [subformulas, Finset.mem_singleton] at h
      rw [h]
  | lit p pos =>
      simp only [subformulas, Finset.mem_singleton] at h
      rw [h]
  | and φ₁ φ₂ ih₁ ih₂ =>
      simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h | h
      · exact le_rfl
      · have := ih₁ h; simp only [formulaSize]; omega
      · have := ih₂ h; simp only [formulaSize]; omega
  | or φ₁ φ₂ ih₁ ih₂ =>
      simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h | h
      · exact le_rfl
      · have := ih₁ h; simp only [formulaSize]; omega
      · have := ih₂ h; simp only [formulaSize]; omega
  | Y φ ih =>
      simp only [subformulas, Finset.mem_insert] at h
      rcases h with rfl | h
      · exact le_rfl
      · have := ih h; simp only [formulaSize]; omega
  | Z φ ih =>
      simp only [subformulas, Finset.mem_insert] at h
      rcases h with rfl | h
      · exact le_rfl
      · have := ih h; simp only [formulaSize]; omega
  | S a b iha ihb =>
      simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h | h
      · exact le_rfl
      · have := iha h; simp only [formulaSize]; omega
      · have := ihb h; simp only [formulaSize]; omega
  | T a b iha ihb =>
      simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h | h
      · exact le_rfl
      · have := iha h; simp only [formulaSize]; omega
      · have := ihb h; simp only [formulaSize]; omega

/-- A syntactic path with `d(ψ)` nested yesterday operators contains at
least `d(ψ) + 1` distinct subformulas, so `d(ψ) + 1 ≤ |ψ|_d`. -/
theorem depth_add_one_le_dagSize {P : Type} [DecidableEq P] (ψ : Formula P) :
    depth ψ + 1 ≤ dagSize ψ := by
  induction ψ with
  | const b => simp [depth, dagSize, subformulas]
  | lit p pos => simp [depth, dagSize, subformulas]
  | and φ₁ φ₂ ih₁ ih₂ =>
      have hnot : Formula.and φ₁ φ₂ ∉ subformulas φ₁ ∪ subformulas φ₂ := by
        intro hmem
        rw [Finset.mem_union] at hmem
        rcases hmem with h | h <;>
          · have := formulaSize_le_of_mem_subformulas h
            simp only [formulaSize] at this
            omega
      have hcard : (subformulas (Formula.and φ₁ φ₂)).card
          = (subformulas φ₁ ∪ subformulas φ₂).card + 1 := by
        simp only [subformulas]
        rw [Finset.card_insert_of_notMem hnot]
      have h₁ := Finset.card_le_card (s := subformulas φ₁)
        (t := subformulas φ₁ ∪ subformulas φ₂) Finset.subset_union_left
      have h₂ := Finset.card_le_card (s := subformulas φ₂)
        (t := subformulas φ₁ ∪ subformulas φ₂) Finset.subset_union_right
      simp only [depth, dagSize] at *
      omega
  | or φ₁ φ₂ ih₁ ih₂ =>
      have hnot : Formula.or φ₁ φ₂ ∉ subformulas φ₁ ∪ subformulas φ₂ := by
        intro hmem
        rw [Finset.mem_union] at hmem
        rcases hmem with h | h <;>
          · have := formulaSize_le_of_mem_subformulas h
            simp only [formulaSize] at this
            omega
      have hcard : (subformulas (Formula.or φ₁ φ₂)).card
          = (subformulas φ₁ ∪ subformulas φ₂).card + 1 := by
        simp only [subformulas]
        rw [Finset.card_insert_of_notMem hnot]
      have h₁ := Finset.card_le_card (s := subformulas φ₁)
        (t := subformulas φ₁ ∪ subformulas φ₂) Finset.subset_union_left
      have h₂ := Finset.card_le_card (s := subformulas φ₂)
        (t := subformulas φ₁ ∪ subformulas φ₂) Finset.subset_union_right
      simp only [depth, dagSize] at *
      omega
  | Y φ ih =>
      have hnot : Formula.Y φ ∉ subformulas φ := by
        intro h
        have := formulaSize_le_of_mem_subformulas h
        simp only [formulaSize] at this
        omega
      have hcard : (subformulas (Formula.Y φ)).card = (subformulas φ).card + 1 := by
        simp only [subformulas]
        rw [Finset.card_insert_of_notMem hnot]
      simp only [depth, dagSize] at *
      omega
  | Z φ ih =>
      have hnot : Formula.Z φ ∉ subformulas φ := by
        intro h
        have := formulaSize_le_of_mem_subformulas h
        simp only [formulaSize] at this
        omega
      have hcard : (subformulas (Formula.Z φ)).card = (subformulas φ).card + 1 := by
        simp only [subformulas]
        rw [Finset.card_insert_of_notMem hnot]
      simp only [depth, dagSize] at *
      omega
  | S a b iha ihb =>
      have hnot : Formula.S a b ∉ subformulas a ∪ subformulas b := by
        intro hmem
        rw [Finset.mem_union] at hmem
        rcases hmem with h | h <;>
          · have := formulaSize_le_of_mem_subformulas h
            simp only [formulaSize] at this
            omega
      have hcard : (subformulas (Formula.S a b)).card
          = (subformulas a ∪ subformulas b).card + 1 := by
        simp only [subformulas]
        rw [Finset.card_insert_of_notMem hnot]
      have h₁ := Finset.card_le_card (s := subformulas a)
        (t := subformulas a ∪ subformulas b) Finset.subset_union_left
      have h₂ := Finset.card_le_card (s := subformulas b)
        (t := subformulas a ∪ subformulas b) Finset.subset_union_right
      simp only [depth, dagSize] at *
      omega
  | T a b iha ihb =>
      have hnot : Formula.T a b ∉ subformulas a ∪ subformulas b := by
        intro hmem
        rw [Finset.mem_union] at hmem
        rcases hmem with h | h <;>
          · have := formulaSize_le_of_mem_subformulas h
            simp only [formulaSize] at this
            omega
      have hcard : (subformulas (Formula.T a b)).card
          = (subformulas a ∪ subformulas b).card + 1 := by
        simp only [subformulas]
        rw [Finset.card_insert_of_notMem hnot]
      have h₁ := Finset.card_le_card (s := subformulas a)
        (t := subformulas a ∪ subformulas b) Finset.subset_union_left
      have h₂ := Finset.card_le_card (s := subformulas b)
        (t := subformulas a ∪ subformulas b) Finset.subset_union_right
      simp only [depth, dagSize] at *
      omega

/-- `ψ` defines `L_h = Σ^h Σ*` on nonempty words. -/
def DefinesLengthAtLeast {P : Type} (ψ : Formula P) (h : ℕ) : Prop :=
  ∀ w : List (P → Bool), w ≠ [] → eval ψ w = decide (h ≤ w.length)

/-- Lower bound: any ppLTL formula defining `L_h` on nonempty words,
with `h ≥ 2`, has yesterday depth at least `h - 1` and DAG size at
least `h`.  It changes from false to true between `a^(h-1)` and `a^h`
for any fixed letter `a`, contradicting stabilization if `d(ψ) ≤ h - 2`. -/
theorem lower_bound_of_defines {P : Type} [DecidableEq P] {ψ : Formula P} {h : ℕ}
    (hh : 2 ≤ h) (hdef : DefinesLengthAtLeast ψ h) (x : P → Bool) :
    h - 1 ≤ depth ψ ∧ h ≤ dagSize ψ := by
  have hdepth : h - 1 ≤ depth ψ := by
    by_contra hlt
    push_neg at hlt
    have hstab := eval_replicate_succ_of_depth_le ψ x (m := h - 1) (by omega)
    rw [show h - 1 + 1 = h by omega] at hstab
    have e1 := hdef (List.replicate h x) (by
      simp [List.replicate_eq_nil_iff]; omega)
    have e2 := hdef (List.replicate (h - 1) x) (by
      simp [List.replicate_eq_nil_iff]; omega)
    simp only [List.length_replicate] at e1 e2
    rw [decide_eq_true_eq.mpr (le_refl h)] at e1
    rw [decide_eq_false_iff_not.mpr (by omega)] at e2
    rw [e1, e2] at hstab
    exact Bool.noConfusion hstab
  refine ⟨hdepth, ?_⟩
  have := depth_add_one_le_dagSize ψ
  omega

end Formula
