import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.List.Pairwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Finset.Basic

/-!
# Teoh's question: Ramsey proper subalgebras do not imply Ramsey algebra.

We represent orderly terms for a single binary operation by the inductive
grammar consisting of the unary identity and binary composition on successive
nonempty lists.  Thus the input list records the variables once each, in their
original order.  A reduction is an infinite list of evaluations on successive
disjoint nonempty finite subsequences of the original sequence.  A finite
reduction is an evaluation on a nonempty finite subsequence.  This is the
binary-operation instance of Definitions 2.1–2.2 of the source.
-/

set_option autoImplicit false

namespace ProperSubalgebras

universe u

/-- Evaluation of an orderly term: identity, or binary composition on
two successive groups of inputs.  No constructor can evaluate an empty list. -/
inductive OrderlyValue {A : Type u} (f : A → A → A) : List A → A → Prop
  | single (x : A) : OrderlyValue f [x] x
  | app {xs ys : List A} {x y : A} :
      OrderlyValue f xs x → OrderlyValue f ys y →
      OrderlyValue f (xs ++ ys) (f x y)

theorem OrderlyValue.nonempty {A : Type u} {f : A → A → A}
    {l : List A} {x : A} (h : OrderlyValue f l x) : l ≠ [] := by
  induction h with
  | single => simp
  | app _ _ ih _ => simp [ih]

/-- Finite binary orderly-term shapes; identity is the one-leaf term. -/
inductive Term
  | identity : Term
  | app : Term → Term → Term

/-- The ordinary tree evaluation relation with the successive input lists. -/
inductive Eval {A : Type u} (f : A → A → A) : Term → List A → A → Prop
  | identity (x : A) : Eval f .identity [x] x
  | app {s t : Term} {xs ys : List A} {x y : A} :
      Eval f s xs x → Eval f t ys y → Eval f (.app s t) (xs ++ ys) (f x y)

/-- The compact evaluation grammar is exactly evaluation of a binary orderly term. -/
theorem orderly_iff_term {A : Type u} {f : A → A → A}
    {l : List A} {x : A} : OrderlyValue f l x ↔ ∃ t : Term, Eval f t l x := by
  constructor
  · intro h
    induction h with
    | single x => exact ⟨.identity, .identity x⟩
    | app _ _ ih1 ih2 =>
      obtain ⟨s, hs⟩ := ih1
      obtain ⟨t, ht⟩ := ih2
      exact ⟨.app s t, .app hs ht⟩
  · rintro ⟨t, ht⟩
    induction ht with
    | identity x => exact .single x
    | app _ _ ih1 ih2 => exact .app ih1 ih2

/-- Closure under arbitrary orderly composition, not only a binary outer
operation.  Each outer input is replaced by its successive input chunk.
This verifies the closure clause of the source's orderly-term definition. -/
theorem orderly_substitution {A : Type u} {f : A → A → A}
    {xs : List A} {y : A} (h : OrderlyValue f xs y)
    (chunks : List (List A × A)) (hout : chunks.map Prod.snd = xs)
    (hchunk : ∀ p ∈ chunks, OrderlyValue f p.1 p.2) :
    OrderlyValue f (chunks.flatMap Prod.fst) y := by
  induction h generalizing chunks with
  | single x =>
    cases chunks with
    | nil => simp at hout
    | cons p ps =>
      cases ps with
      | nil =>
        have hpx : p.2 = x := by simpa using hout
        simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hpx] using
          hchunk p (by simp)
      | cons q qs => simp at hout
  | @app xs ys x y hx hy ihx ihy =>
    let cs := chunks.take xs.length
    let ds := chunks.drop xs.length
    have hcs : cs.map Prod.snd = xs := by
      rw [List.map_take, hout, List.take_append_of_le_length (Nat.le_refl _)]
      simp
    have hds : ds.map Prod.snd = ys := by
      rw [List.map_drop, hout, List.drop_append_of_le_length (Nat.le_refl _)]
      simp
    have hsplit : cs ++ ds = chunks := List.take_append_drop _ _
    have cval := ihx cs hcs (fun p hp => hchunk p (by
      rw [← hsplit]
      exact List.mem_append_left _ hp))
    have dval := ihy ds hds (fun p hp => hchunk p (by
      rw [← hsplit]
      exact List.mem_append_right _ hp))
    rw [← hsplit, List.flatMap_append]
    exact .app cval dval

/-- A finite reduction uses a strictly increasing list of indices. -/
def FiniteReduction {A : Type u} (f : A → A → A) (a : ℕ → A) (x : A) : Prop :=
  ∃ inds : List ℕ, inds.Pairwise (· < ·) ∧ OrderlyValue f (inds.map a) x

/-- All blocks of a reduction are finite subsequences, and successive blocks
are disjoint and strictly ordered.  Nonemptiness follows from OrderlyValue. -/
def Reduction {A : Type u} (f : A → A → A) (a b : ℕ → A) : Prop :=
  ∃ blocks : ℕ → List ℕ,
    (∀ i, (blocks i).Pairwise (· < ·)) ∧
    (∀ i j, i < j → ∀ k ∈ blocks i, ∀ l ∈ blocks j, k < l) ∧
    ∀ i, OrderlyValue f ((blocks i).map a) (b i)

def SeqIn {A : Type u} (B : Set A) (a : ℕ → A) : Prop := ∀ i, a i ∈ B

def Subalgebra {A : Type u} (f : A → A → A) (B : Set A) : Prop :=
  B.Nonempty ∧ ∀ x ∈ B, ∀ y ∈ B, f x y ∈ B

/-- The Ramsey property for an operation on a closed subset, in the
source's two-color (distinguished subset) formulation. -/
def Ramsey {A : Type u} (f : A → A → A) (B : Set A) : Prop :=
  ∀ a : ℕ → A, SeqIn B a → ∀ color : Set A,
    ∃ b : ℕ → A, SeqIn B b ∧ Reduction f a b ∧
      ((∀ x, FiniteReduction f b x → x ∈ color) ∨
       (∀ x, FiniteReduction f b x → x ∉ color))

/-- Identity terms show that every constant subsequence is a reduction. -/
theorem constant_subsequence {A : Type u} (f : A → A → A)
    (a : ℕ → A) (c : A) (idx : ℕ → ℕ)
    (hi : StrictMono idx) (hc : ∀ n, a (idx n) = c) :
    Reduction f a (fun _ => c) := by
  refine ⟨fun n => [idx n], ?_, ?_, ?_⟩
  · intro n; simp
  · intro i j hij k hk l hl
    simp only [List.mem_singleton] at hk hl
    rw [hk, hl]
    exact hi hij
  · intro i
    simpa only [List.map_singleton, hc] using (OrderlyValue.single (f := f) c)

/-- Idempotence makes all orderly evaluations on constant inputs constant. -/
theorem constant_orderly {A : Type u} {f : A → A → A}
    (idem : ∀ x, f x x = x) (c : A)
    {xs : List A} {y : A} (h : OrderlyValue f xs y)
    (hc : ∀ x ∈ xs, x = c) : y = c := by
  induction h with
  | single x => exact hc x (by simp)
  | app hx hy ihx ihy =>
    rw [ihx (fun x hm => hc x (List.mem_append_left _ hm))]
    rw [ihy (fun x hm => hc x (List.mem_append_right _ hm))]
    exact idem c

theorem constant_finite_reductions {A : Type u} {f : A → A → A}
    (idem : ∀ x, f x x = x) (c : A) {x : A}
    (h : FiniteReduction f (fun _ => c) x) : x = c := by
  obtain ⟨l, _, h⟩ := h
  apply constant_orderly idem c h
  intro z hz
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp hz
  rfl

/-- Infinite pigeonhole supplies a constant infinite subsequence in a finite
carrier; orderly evaluations stay constant by idempotence. -/
theorem finite_idempotent_ramsey {A : Type u} (f : A → A → A)
    (idem : ∀ x, f x x = x) {B : Set A} (hB : B.Finite) :
    Ramsey f B := by
  classical
  intro a ha color
  let a' : ℕ → B := fun i => ⟨a i, ha i⟩
  let _ : Finite B := hB.to_subtype
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber a'
  let F : Set ℕ := a' ⁻¹' {c}
  have hinf : F.Infinite := Set.infinite_coe_iff.mp hc
  let next : ℕ → ℕ := fun i => Classical.choose (hinf.exists_gt i)
  have next_mem : ∀ i, next i ∈ F := fun i =>
    (Classical.choose_spec (hinf.exists_gt i)).1
  have next_lt : ∀ i, i < next i := fun i =>
    (Classical.choose_spec (hinf.exists_gt i)).2
  let idx : ℕ → ℕ := Nat.rec (next 0) (fun _ v => next v)
  have idx_mem : ∀ i, idx i ∈ F := by
    intro i
    cases i with
    | zero => exact next_mem 0
    | succ i => exact next_mem (idx i)
  have idx_mono : StrictMono idx := strictMono_nat_of_lt_succ (fun i => next_lt (idx i))
  have ac : ∀ i, a (idx i) = c.val := by
    intro i
    have hh : a' (idx i) = c := idx_mem i
    exact congrArg Subtype.val hh
  refine ⟨fun _ => c.val, fun _ => c.property,
    constant_subsequence f a c.val idx idx_mono ac, ?_⟩
  by_cases hcolor : c.val ∈ color
  · apply Or.inl
    intro x hx
    simpa only [constant_finite_reductions idem _ hx] using hcolor
  · apply Or.inr
    intro x hx
    simpa only [constant_finite_reductions idem _ hx] using hcolor

/-- The actual operation from the paper proof, on all natural numbers. -/
def op (a b : ℕ) : ℕ :=
  if a = b then a else if a < b then b - 1 else 0

theorem op_idem (n : ℕ) : op n n = n := by simp [op]

theorem op_lt {a b : ℕ} (h : a < b) : op a b = b - 1 := by
  simp [op, ne_of_lt h, h]

theorem op_gt {a b : ℕ} (h : b < a) : op a b = 0 := by
  simp [op, ne_of_gt h, not_lt_of_ge (Nat.le_of_lt h)]

theorem op_le_max (a b : ℕ) : op a b ≤ max a b := by
  unfold op
  split
  · exact le_max_left _ _
  · split
    · exact (Nat.sub_le _ _).trans (le_max_right _ _)
    · exact Nat.zero_le _

/-- With zero present, closedness under op gives every smaller natural. -/
theorem downward_closed {B : Set ℕ} (hB : Subalgebra op B) (hz : 0 ∈ B) :
    ∀ n ∈ B, ∀ k ≤ n, k ∈ B := by
  intro n
  induction n with
  | zero =>
    intro _ k hk
    have : k = 0 := by omega
    simpa only [this] using hz
  | succ n ih =>
    intro hn k hk
    have hn' : n ∈ B := by
      have h := hB.2 0 hz (n + 1) hn
      simpa [op_lt (Nat.zero_lt_succ n)] using h
    by_cases h : k = n + 1
    · simpa only [h] using hn
    · exact ih hn' k (by omega)

/-- Every proper nonempty subalgebra is finite. -/
theorem proper_subalgebra_finite {B : Set ℕ}
    (hB : Subalgebra op B) (hproper : B ≠ Set.univ) : B.Finite := by
  classical
  obtain ⟨n, hn⟩ := (Set.ne_univ_iff_exists_notMem B).mp hproper
  by_cases hzero : 0 ∈ B
  · apply (Set.finite_Iio n).subset
    intro k hk
    by_contra h
    have hle : n ≤ k := le_of_not_gt h
    exact hn (downward_closed hB hzero k hk n hle)
  · obtain ⟨c, hc⟩ := hB.1
    apply (Set.finite_singleton c).subset
    intro x hx
    by_contra h
    have hne : x ≠ c := h
    rcases lt_or_gt_of_ne hne with hl | hg
    · have hz := hB.2 c hc x hx
      rw [op_gt hl] at hz
      exact hzero hz
    · have hz := hB.2 x hx c hc
      rw [op_gt hg] at hz
      exact hzero hz

theorem proper_subalgebra_ramsey {B : Set ℕ}
    (hB : Subalgebra op B) (hproper : B ≠ Set.univ) : Ramsey op B :=
  finite_idempotent_ramsey op op_idem (proper_subalgebra_finite hB hproper)

theorem initial_segment_subalgebra (n : ℕ) : Subalgebra op (Set.Iic n) := by
  refine ⟨⟨0, Nat.zero_le _⟩, ?_⟩
  intro a ha b hb
  exact (op_le_max a b).trans (max_le ha hb)

theorem initial_segment_proper (n : ℕ) : Set.Iic n ≠ (Set.univ : Set ℕ) := by
  apply (Set.ne_univ_iff_exists_notMem (Set.Iic n)).mpr
  exact ⟨n + 1, by simp⟩

theorem every_finite_in_proper (F : Set ℕ) (hF : F.Finite) :
    ∃ B : Set ℕ, Subalgebra op B ∧ B ≠ Set.univ ∧ F ⊆ B := by
  obtain ⟨n, hn⟩ := hF.bddAbove
  exact ⟨Set.Iic n, initial_segment_subalgebra n, initial_segment_proper n, hn⟩

/-- The interval property for every orderly term on a strictly increasing
input list: the output is between some two entries of that list. -/
theorem increasing_orderly_between {xs : List ℕ} {y : ℕ}
    (h : OrderlyValue op xs y) (hs : xs.Pairwise (· < ·)) :
    (∃ l ∈ xs, l ≤ y) ∧ (∃ r ∈ xs, y ≤ r) := by
  induction h with
  | single x => exact ⟨⟨x, by simp, le_rfl⟩, ⟨x, by simp, le_rfl⟩⟩
  | app hx hy ihx ihy =>
    obtain ⟨hLeft, hRight, hcross⟩ := List.pairwise_append.mp hs
    obtain ⟨⟨l, hl, hle⟩, ⟨r, hr, hre⟩⟩ := ihx hLeft
    obtain ⟨⟨l', hl', hle'⟩, ⟨r', hr', hre'⟩⟩ := ihy hRight
    have hxy : _ < _ := lt_of_le_of_lt hre (lt_of_lt_of_le (hcross r hr l' hl') hle')
    rw [op_lt hxy]
    exact ⟨⟨l, List.mem_append_left _ hl, by omega⟩,
      ⟨r', List.mem_append_right _ hr', by omega⟩⟩

/-- Consequently each reduction of the identity sequence is strictly increasing. -/
theorem identity_reduction_increasing {b : ℕ → ℕ} (h : Reduction op (fun n => n) b) :
    StrictMono b := by
  obtain ⟨blocks, hb, hord, he⟩ := h
  intro i j hij
  have hi : OrderlyValue op (blocks i) (b i) := by
    simpa using he i
  have hj : OrderlyValue op (blocks j) (b j) := by
    simpa using he j
  obtain ⟨_, ⟨ri, hri, hri'⟩⟩ := increasing_orderly_between hi (hb i)
  obtain ⟨⟨lj, hlj, hlj'⟩, _⟩ := increasing_orderly_between hj (hb j)
  exact lt_of_le_of_lt hri' (lt_of_lt_of_le (hord i j hij ri hri lj hlj) hlj')

theorem entry_is_finite_reduction {A : Type u} (f : A → A → A)
    (b : ℕ → A) (i : ℕ) : FiniteReduction f b (b i) := by
  exact ⟨[i], by simp, by simpa using (OrderlyValue.single (f := f) (b i))⟩

theorem first_two_finite_reduction (b : ℕ → ℕ) :
    FiniteReduction op b (op (b 0) (b 1)) := by
  refine ⟨[0,1], by simp, ?_⟩
  simpa using (OrderlyValue.app (f := op) (OrderlyValue.single (b 0))
    (OrderlyValue.single (b 1)))

/-- The parity coloring defeats every reduction of the increasing sequence. -/
theorem not_ramsey : ¬ Ramsey op (Set.univ : Set ℕ) := by
  intro h
  let evens : Set ℕ := {n | n % 2 = 0}
  obtain ⟨b, _, hb, homo⟩ := h (fun n => n) (fun _ => Set.mem_univ _) evens
  have inc := identity_reduction_increasing hb
  have h01 : b 0 < b 1 := inc (by decide)
  have fr1 := entry_is_finite_reduction op b 1
  have fr01 := first_two_finite_reduction b
  have hp : op (b 0) (b 1) = b 1 - 1 := op_lt h01
  rcases homo with he | ho
  · have h1 : b 1 % 2 = 0 := he _ fr1
    have h2 : (b 1 - 1) % 2 = 0 := by
      simpa only [evens, Set.mem_ofPred_eq, hp] using he _ fr01
    omega
  · have h1 : b 1 % 2 ≠ 0 := ho _ fr1
    have h2 : (b 1 - 1) % 2 ≠ 0 := by
      simpa only [evens, Set.mem_ofPred_eq, hp] using ho _ fr01
    omega

/-- Exact first construction from the paper proof:
all proper subalgebras are Ramsey, every finite set is included in a proper
subalgebra, and the whole algebra is not Ramsey. -/
theorem teoh_counterexample :
    (∀ B : Set ℕ, Subalgebra op B → B ≠ Set.univ → Ramsey op B) ∧
    (∀ F : Set ℕ, F.Finite → ∃ B : Set ℕ, Subalgebra op B ∧ B ≠ Set.univ ∧ F ⊆ B) ∧
    ¬ Ramsey op (Set.univ : Set ℕ) := by
  exact ⟨fun _ => proper_subalgebra_ramsey, every_finite_in_proper, not_ramsey⟩

#print axioms orderly_iff_term
#print axioms orderly_substitution
#print axioms teoh_counterexample

end ProperSubalgebras
