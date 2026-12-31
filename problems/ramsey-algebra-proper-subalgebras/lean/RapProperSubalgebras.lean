import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.List.Pairwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Logic.Equiv.Nat
import Mathlib.Data.Finset.Max

/-!
# 整题覆盖范围（problems/ramsey-algebra-proper-subalgebras）

原文全部结论均已形式化：
- 第一构造（ω 上的 f）：每真子代数 Ramsey（`proper_subalgebra_ramsey`）、
  真子代数精确分类为单点集或有限非单点初始段（`rap_proper_classification`）、
  每有限集属于某真子代数、整体不 Ramsey（`teoh_counterexample`）。
- 加强变体（D ⊔ C 上的 ⋆，`rap_variant_main` 打包）：整体不 Ramsey、
  每真子代数 Ramsey、无限真子代数恰有连续统多个、
  C ∪ {d₀,…,d_N} 构成严格递增的无限真子代数穷竭链、每有限集属于其中一项。
有序项/约化/Ramsey 按原文 Definitions 2.1–2.2 的二元运算实例编码
（恒等项与逐次不交非空块上的复合）。仓库原有文件只有第一构造，
变体与精确分类为本次补齐。无 sorry，核心结论不作假设。
-/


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


/-! ## 加强变体：连续统多个无限真子代数

坏部 `D = Sum.inl '' univ`（即原文 `dₙ`），好部 `C = Sum.inr '' univ`
（`Sum.inr i` 代表原文 `u_{i+1}`）。运算 `rap_star` 即原文的 `⋆`。 -/

/-- 原文加强变体的运算 ⋆。 -/
def rap_star : ℕ ⊕ ℕ → ℕ ⊕ ℕ → ℕ ⊕ ℕ
  | .inl n, .inl m => if n = m then .inl n else if n < m then .inl (m - 1) else .inr (n - 1)
  | .inr i, .inr _ => .inr i
  | .inr _, .inl _ => .inl 0
  | .inl m, .inr _ => .inl m

theorem rap_star_idem (x : ℕ ⊕ ℕ) : rap_star x x = x := by
  cases x <;> simp [rap_star]

theorem rap_star_inl_lt {n m : ℕ} (h : n < m) :
    rap_star (.inl n) (.inl m) = .inl (m - 1) := by
  simp [rap_star, ne_of_lt h, h]

theorem rap_star_inl_gt {n m : ℕ} (h : m < n) :
    rap_star (.inl n) (.inl m) = .inr (n - 1) := by
  simp [rap_star, ne_of_gt h, not_lt_of_ge (Nat.le_of_lt h)]

theorem rap_star_inr_inr (i j : ℕ) : rap_star (.inr i) (.inr j) = .inr i := rfl

theorem rap_star_inr_inl (i m : ℕ) : rap_star (.inr i) (.inl m) = .inl 0 := rfl

theorem rap_star_inl_inr (m i : ℕ) : rap_star (.inl m) (.inr i) = .inl m := rfl

/-- 真子代数只有有限多个坏元素：坏指标无界则子代数是全集。 -/
theorem rap_proper_bad_finite {B : Set (ℕ ⊕ ℕ)}
    (hB : Subalgebra rap_star B) (hp : B ≠ Set.univ) :
    {n | Sum.inl n ∈ B}.Finite := by
  by_contra hinf
  rw [Set.not_finite] at hinf
  obtain ⟨m, hm⟩ := hinf.nonempty
  obtain ⟨n, hn, hmn⟩ := hinf.exists_gt m
  -- 下降的坏-坏乘积给出好元素，再与坏元素混合得 d₀
  have hu : Sum.inr (n - 1) ∈ B := by
    have h := hB.2 _ hn _ hm
    rwa [rap_star_inl_gt hmn] at h
  have h0 : Sum.inl 0 ∈ B := by
    have h := hB.2 _ hu _ hm
    rwa [rap_star_inr_inl] at h
  -- d₀ ⋆ dₖ₊₁ = dₖ，故坏部向下封闭
  have hdown : ∀ k, Sum.inl k ∈ B → ∀ j ≤ k, Sum.inl j ∈ B := by
    intro k
    induction k with
    | zero =>
      intro _ j hj
      have hj0 : j = 0 := by omega
      rw [hj0]; exact h0
    | succ k ih =>
      intro hk j hj
      have hk' : Sum.inl k ∈ B := by
        have h := hB.2 _ h0 _ hk
        rwa [rap_star_inl_lt (Nat.zero_lt_succ k)] at h
      by_cases h : j = k + 1
      · simpa [h] using hk
      · exact ih hk' j (by omega)
  apply hp
  apply Set.eq_univ_of_forall
  intro x
  cases x with
  | inl k =>
    obtain ⟨n, hn, hkn⟩ := hinf.exists_gt k
    exact hdown n hn k (Nat.le_of_lt hkn)
  | inr i =>
    -- d_{i+1} ⋆ d₀ = u_{i+1}
    have hdi : Sum.inl (i + 1) ∈ B := by
      obtain ⟨n, hn, hkn⟩ := hinf.exists_gt (i + 1)
      exact hdown n hn _ (Nat.le_of_lt hkn)
    have h := hB.2 _ hdi _ h0
    rwa [rap_star_inl_gt (Nat.zero_lt_succ i)] at h

/-- 无限指标集有严格递增的枚举。 -/
theorem rap_infinite_strictMono {S : Set ℕ} (hS : S.Infinite) :
    ∃ idx : ℕ → ℕ, StrictMono idx ∧ ∀ n, idx n ∈ S := by
  let next : ℕ → ℕ := fun i => Classical.choose (hS.exists_gt i)
  have hmem : ∀ i, next i ∈ S := fun i => (Classical.choose_spec (hS.exists_gt i)).1
  have hlt : ∀ i, i < next i := fun i => (Classical.choose_spec (hS.exists_gt i)).2
  let idx : ℕ → ℕ := Nat.rec (next 0) (fun _ v => next v)
  refine ⟨idx, strictMono_nat_of_lt_succ (fun i => hlt (idx i)), fun i => ?_⟩
  cases i with
  | zero => exact hmem 0
  | succ i => exact hmem (idx i)

/-- 二染色在无限集上有无限单色子集。 -/
theorem rap_bool_pigeonhole {S : Set ℕ} (hS : S.Infinite) (c : ℕ → Bool) :
    ∃ v, {i ∈ S | c i = v}.Infinite := by
  by_contra h
  push_neg at h
  apply hS
  apply Set.Finite.subset ((h true).union (h false))
  intro i hi
  cases hc : c i with
  | true => exact Or.inl ⟨hi, hc⟩
  | false => exact Or.inr ⟨hi, hc⟩

/-- 子列是约化（恒等项逐块作用）。 -/
theorem rap_subseq_reduction {A : Type u} (f : A → A → A) (a : ℕ → A)
    {idx : ℕ → ℕ} (hi : StrictMono idx) : Reduction f a (a ∘ idx) := by
  refine ⟨fun n => [idx n], fun n => by simp, ?_, fun i => by
    simpa using (OrderlyValue.single (f := f) (a (idx i)))⟩
  intro i j hij k hk l hl
  simp only [List.mem_singleton] at hk hl
  rw [hk, hl]; exact hi hij

/-- 好元素上的有序项值仍是输入中的好元素（左投影）。 -/
theorem rap_orderly_inr {xs : List (ℕ ⊕ ℕ)} {y : ℕ ⊕ ℕ}
    (h : OrderlyValue rap_star xs y) (hc : ∀ x ∈ xs, ∃ i, x = Sum.inr i) :
    (∃ i, y = Sum.inr i) ∧ y ∈ xs := by
  induction h with
  | single x => exact ⟨hc x (by simp), by simp⟩
  | app hx hy ihx ihy =>
    obtain ⟨⟨i, rfl⟩, hmem⟩ := ihx (fun x hm => hc x (List.mem_append_left _ hm))
    obtain ⟨⟨j, rfl⟩, _⟩ := ihy (fun x hm => hc x (List.mem_append_right _ hm))
    rw [rap_star_inr_inr]
    exact ⟨⟨i, rfl⟩, List.mem_append_left _ hmem⟩

/-- 约化在指标平移下保持：尾列的约化也是原列的约化。 -/
theorem rap_reduction_shift {A : Type u} {f : A → A → A} {a b : ℕ → A} {N : ℕ}
    (h : Reduction f (fun n => a (n + N)) b) : Reduction f a b := by
  obtain ⟨blocks, hb, hord, he⟩ := h
  refine ⟨fun i => (blocks i).map (· + N), ?_, ?_, ?_⟩
  · intro i
    exact List.pairwise_map.mpr ((hb i).imp (fun hxy => by
      show _ + N < _ + N; omega))
  · intro i j hij k hk l hl
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hk
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    have := hord i j hij k' hk' l' hl'
    omega
  · intro i
    rw [List.map_map]
    exact he i

/-- 变体的每个真子代数都是 Ramsey 的。 -/
theorem rap_variant_proper_ramsey {B : Set (ℕ ⊕ ℕ)}
    (hB : Subalgebra rap_star B) (hp : B ≠ Set.univ) : Ramsey rap_star B := by
  classical
  intro a ha color
  by_cases hC : {i | ∃ j, a i = Sum.inr j}.Infinite
  · -- 无限多项在好部：取单色好子列，有限约化都是其某一项
    obtain ⟨v, hv⟩ := rap_bool_pigeonhole hC (fun i => decide (a i ∈ color))
    obtain ⟨idx, hidx, hmem⟩ := rap_infinite_strictMono hv
    refine ⟨a ∘ idx, fun n => ha _, rap_subseq_reduction rap_star a hidx, ?_⟩
    have hval : ∀ x, FiniteReduction rap_star (a ∘ idx) x → ∃ n, x = a (idx n) := by
      rintro x ⟨inds, _, hval⟩
      have hc : ∀ z ∈ inds.map (a ∘ idx), ∃ j, z = Sum.inr j := by
        intro z hz
        obtain ⟨n, _, rfl⟩ := List.mem_map.mp hz
        exact (hmem n).1
      obtain ⟨_, hxmem⟩ := rap_orderly_inr hval hc
      obtain ⟨n, _, hn⟩ := List.mem_map.mp hxmem
      exact ⟨n, hn.symm⟩
    have hcol : ∀ n, decide (a (idx n) ∈ color) = v := fun n => (hmem n).2
    cases v with
    | true =>
      refine Or.inl fun x hx => ?_
      obtain ⟨n, rfl⟩ := hval x hx
      have := hcol n
      simpa using this
    | false =>
      refine Or.inr fun x hx => ?_
      obtain ⟨n, rfl⟩ := hval x hx
      have := hcol n
      simp at this
      exact this
  · -- 好项只有有限多：尾列落在有限的坏部里，用有限幂等情形
    rw [Set.not_infinite] at hC
    obtain ⟨N, hN⟩ := hC.bddAbove
    let F : Set (ℕ ⊕ ℕ) := {x ∈ B | ∃ k, x = Sum.inl k}
    have hF : F.Finite := by
      apply Set.Finite.subset
        ((rap_proper_bad_finite hB hp).image Sum.inl)
      rintro x ⟨hxB, k, rfl⟩
      exact ⟨k, hxB, rfl⟩
    have htail : SeqIn F (fun n => a (n + (N + 1))) := by
      intro n
      refine ⟨ha _, ?_⟩
      by_contra hbad
      push_neg at hbad
      cases hax : a (n + (N + 1)) with
      | inl k => exact hbad k hax
      | inr j =>
        have hle := hN (show n + (N + 1) ∈ {i | ∃ j, a i = Sum.inr j} from ⟨j, hax⟩)
        omega
    obtain ⟨b, hbF, hbred, hbhom⟩ :=
      finite_idempotent_ramsey rap_star rap_star_idem hF _ htail color
    exact ⟨b, fun n => (hbF n).1, rap_reduction_shift hbred, hbhom⟩

/-- 指标表的像在拼接处可拆回指标表。 -/
theorem rap_map_split : ∀ {xs : List ℕ} {zs₁ zs₂ : List (ℕ ⊕ ℕ)},
    xs.map Sum.inl = zs₁ ++ zs₂ →
    ∃ xs₁ xs₂, xs = xs₁ ++ xs₂ ∧ zs₁ = xs₁.map Sum.inl ∧ zs₂ = xs₂.map Sum.inl := by
  intro xs
  induction xs with
  | nil =>
    intro zs₁ zs₂ h
    simp only [List.map_nil, List.nil_eq_append_iff] at h
    exact ⟨[], [], rfl, by simp [h.1], by simp [h.2]⟩
  | cons n xs ih =>
    intro zs₁ zs₂ h
    cases zs₁ with
    | nil =>
      exact ⟨[], n :: xs, rfl, rfl, h.symm⟩
    | cons z zs₁ =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨xs₁, xs₂, rfl, rfl, rfl⟩ := ih h.2
      exact ⟨n :: xs₁, xs₂, rfl, by simp [h.1], rfl⟩

/-- 坏输入上的有序项仍是坏元素，指标落在输入区间内（估计 (1)）。 -/
theorem rap_orderly_inl_between {xs : List ℕ} {y : ℕ ⊕ ℕ}
    (h : OrderlyValue rap_star (xs.map Sum.inl) y) (hs : xs.Pairwise (· < ·)) :
    ∃ k, y = Sum.inl k ∧ (∃ l ∈ xs, l ≤ k) ∧ (∃ r ∈ xs, k ≤ r) := by
  have key : ∀ {zs : List (ℕ ⊕ ℕ)} {y : ℕ ⊕ ℕ}, OrderlyValue rap_star zs y →
      ∀ {xs : List ℕ}, zs = xs.map Sum.inl → xs.Pairwise (· < ·) →
      ∃ k, y = Sum.inl k ∧ (∃ l ∈ xs, l ≤ k) ∧ (∃ r ∈ xs, k ≤ r) := by
    intro zs y h
    induction h with
    | single x =>
      intro xs hxs _
      cases xs with
      | nil => simp at hxs
      | cons n ns =>
        cases ns with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq] at hxs
          obtain ⟨rfl, -⟩ := hxs
          exact ⟨n, rfl, ⟨n, by simp, le_rfl⟩, ⟨n, by simp, le_rfl⟩⟩
        | cons m ns => simp [List.map_cons] at hxs
    | @app zs₁ zs₂ x y hx hy ihx ihy =>
      intro xs hxs hs
      obtain ⟨xs₁, xs₂, rfl, rfl, rfl⟩ := rap_map_split hxs.symm
      obtain ⟨hLeft, hRight, hcross⟩ := List.pairwise_append.mp hs
      obtain ⟨p, rfl, ⟨l, hl, hle⟩, ⟨r, hr, hre⟩⟩ := ihx rfl hLeft
      obtain ⟨q, rfl, ⟨l', hl', hle'⟩, ⟨r', hr', hre'⟩⟩ := ihy rfl hRight
      have hpq : p < q := lt_of_le_of_lt hre (lt_of_lt_of_le (hcross r hr l' hl') hle')
      rw [rap_star_inl_lt hpq]
      exact ⟨q - 1, rfl, ⟨l, List.mem_append_left _ hl, by omega⟩,
        ⟨r', List.mem_append_right _ hr', by omega⟩⟩
  exact key h rfl hs

theorem rap_first_two {A : Type u} (f : A → A → A) (b : ℕ → A) :
    FiniteReduction f b (f (b 0) (b 1)) := by
  refine ⟨[0, 1], by simp, ?_⟩
  simpa using (OrderlyValue.app (f := f) (OrderlyValue.single (b 0))
    (OrderlyValue.single (b 1)))

/-- 变体整体不是 Ramsey 的：坏列的任一约化指标严格递增，奇偶染色击败之。 -/
theorem rap_variant_not_ramsey : ¬ Ramsey rap_star (Set.univ : Set (ℕ ⊕ ℕ)) := by
  intro h
  let color : Set (ℕ ⊕ ℕ) := {x | ∃ n, x = Sum.inl n ∧ n % 2 = 0}
  obtain ⟨b, _, hb, homo⟩ := h (fun n => Sum.inl n) (fun _ => Set.mem_univ _) color
  obtain ⟨blocks, hbp, hord, he⟩ := hb
  -- 每块的值是坏元素，指标落在块区间内
  have hblock : ∀ i, ∃ k, b i = Sum.inl k ∧
      (∃ l ∈ blocks i, l ≤ k) ∧ (∃ r ∈ blocks i, k ≤ r) := by
    intro i
    have hi : OrderlyValue rap_star ((blocks i).map Sum.inl) (b i) := by
      simpa using he i
    exact rap_orderly_inl_between hi (hbp i)
  choose k hk hkl hkr using hblock
  have hmono : StrictMono k := by
    intro i j hij
    obtain ⟨ri, hri, hri'⟩ := hkr i
    obtain ⟨lj, hlj, hlj'⟩ := hkl j
    exact lt_of_le_of_lt hri' (lt_of_lt_of_le (hord i j hij ri hri lj hlj) hlj')
  have h01 : k 0 < k 1 := hmono (by decide)
  have fr1 := entry_is_finite_reduction rap_star b 1
  have fr01 := rap_first_two rap_star b
  have hstar : rap_star (b 0) (b 1) = Sum.inl (k 1 - 1) := by
    rw [hk 0, hk 1]; exact rap_star_inl_lt h01
  rcases homo with hev | hod
  · obtain ⟨n, hn, hpar⟩ := hev _ fr1
    obtain ⟨m, hm, hmpar⟩ := hev _ fr01
    rw [hk 1] at hn; rw [hstar] at hm
    have : n = k 1 := by injection hn.symm
    have : m = k 1 - 1 := by injection hm.symm
    omega
  · have h1 : ¬ ∃ n, b 1 = Sum.inl n ∧ n % 2 = 0 := hod _ fr1
    have h2 : ¬ ∃ n, rap_star (b 0) (b 1) = Sum.inl n ∧ n % 2 = 0 := hod _ fr01
    rw [hk 1] at h1; rw [hstar] at h2
    push_neg at h1 h2
    have e1 := h1 (k 1) rfl
    have e2 := h2 (k 1 - 1) rfl
    omega

/-- 连续统族：偶指标好元素全取，奇指标按 S 取舍。 -/
def rap_family (S : Set ℕ) : Set (ℕ ⊕ ℕ) :=
  (fun n => Sum.inr (2 * n)) '' Set.univ ∪ (fun n => Sum.inr (2 * n + 1)) '' S

theorem rap_family_subalgebra (S : Set ℕ) : Subalgebra rap_star (rap_family S) := by
  refine ⟨⟨Sum.inr 0, Or.inl ⟨0, Set.mem_univ 0, rfl⟩⟩, ?_⟩
  intro x hx y hy
  obtain ⟨i, rfl⟩ : ∃ i, x = Sum.inr i := by
    rcases hx with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> exact ⟨_, rfl⟩
  obtain ⟨j, rfl⟩ : ∃ j, y = Sum.inr j := by
    rcases hy with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ <;> exact ⟨_, rfl⟩
  rw [rap_star_inr_inr]
  exact hx

theorem rap_family_proper (S : Set ℕ) : rap_family S ≠ Set.univ := by
  apply (Set.ne_univ_iff_exists_notMem _).mpr
  refine ⟨Sum.inl 0, ?_⟩
  rintro (⟨i, _, h⟩ | ⟨i, _, h⟩) <;> simp at h

theorem rap_family_infinite (S : Set ℕ) : (rap_family S).Infinite :=
  Set.Infinite.mono Set.subset_union_left
    (Set.infinite_univ.image (fun a _ b _ hab => by
      have h2 : 2 * a = 2 * b := by injection hab
      omega))

theorem rap_family_injective : Function.Injective rap_family := by
  intro S T hST
  ext n
  have hiff : Sum.inr (2 * n + 1) ∈ rap_family S ↔
      Sum.inr (2 * n + 1) ∈ rap_family T := by rw [hST]
  have hmem : ∀ U : Set ℕ, Sum.inr (2 * n + 1) ∈ rap_family U ↔ n ∈ U := by
    intro U
    constructor
    · rintro (⟨m, _, hm⟩ | ⟨m, hm, hmeq⟩)
      · have h2 : 2 * m = 2 * n + 1 := by injection hm
        omega
      · have h2 : 2 * m + 1 = 2 * n + 1 := by injection hmeq
        have : m = n := by omega
        rwa [this] at hm
    · intro hn
      exact Or.inr ⟨n, hn, rfl⟩
  rw [hmem S, hmem T] at hiff
  exact hiff

/-- 好部的子集都是真子代数；由此有连续统多个无限真子代数。 -/
theorem rap_variant_continuum :
    Cardinal.mk {B : Set (ℕ ⊕ ℕ) // Subalgebra rap_star B ∧ B ≠ Set.univ ∧ B.Infinite}
      = Cardinal.continuum := by
  apply le_antisymm
  · calc Cardinal.mk {B : Set (ℕ ⊕ ℕ) // Subalgebra rap_star B ∧ B ≠ Set.univ ∧ B.Infinite}
        ≤ Cardinal.mk (Set (ℕ ⊕ ℕ)) := Cardinal.mk_subtype_le _
      _ = Cardinal.mk (Set ℕ) := by
          rw [Cardinal.mk_set, Cardinal.mk_set]
          congr 1
          exact Cardinal.mk_congr Equiv.natSumNatEquivNat
      _ = Cardinal.continuum := Cardinal.mk_set_nat
  · rw [← Cardinal.mk_set_nat]
    apply Cardinal.mk_le_of_injective
      (f := fun S : Set ℕ => (⟨rap_family S, rap_family_subalgebra S,
        rap_family_proper S, rap_family_infinite S⟩ :
        {B : Set (ℕ ⊕ ℕ) // Subalgebra rap_star B ∧ B ≠ Set.univ ∧ B.Infinite}))
    intro S T hST
    exact rap_family_injective (Subtype.ext_iff.mp hST)

/-- 穷竭链的第 N 项：C ∪ {d₀,…,d_N}。 -/
def rap_exhaust (N : ℕ) : Set (ℕ ⊕ ℕ) :=
  Set.range Sum.inr ∪ Sum.inl '' Set.Iic N

theorem rap_exhaust_subalgebra (N : ℕ) : Subalgebra rap_star (rap_exhaust N) := by
  refine ⟨⟨Sum.inr 0, Or.inl ⟨0, rfl⟩⟩, ?_⟩
  rintro x (⟨i, rfl⟩ | ⟨n, hn, rfl⟩) y (⟨j, rfl⟩ | ⟨m, hm, rfl⟩)
  · exact Or.inl ⟨i, by rw [rap_star_inr_inr]⟩
  · rw [rap_star_inr_inl]; exact Or.inr ⟨0, Nat.zero_le N, rfl⟩
  · rw [rap_star_inl_inr]; exact Or.inr ⟨n, hn, rfl⟩
  · by_cases h : n = m
    · subst h; rw [rap_star_idem]; exact Or.inr ⟨n, hn, rfl⟩
    · by_cases hlt : n < m
      · rw [rap_star_inl_lt hlt]
        exact Or.inr ⟨m - 1, by simp at hm ⊢; omega, rfl⟩
      · rw [rap_star_inl_gt (by omega : m < n)]
        exact Or.inl ⟨n - 1, rfl⟩

theorem rap_exhaust_proper (N : ℕ) : rap_exhaust N ≠ Set.univ := by
  apply (Set.ne_univ_iff_exists_notMem _).mpr
  refine ⟨Sum.inl (N + 1), ?_⟩
  rintro (⟨i, h⟩ | ⟨n, hn, h⟩)
  · simp at h
  · have : n = N + 1 := by injection h
    simp at hn; omega

theorem rap_exhaust_infinite (N : ℕ) : (rap_exhaust N).Infinite :=
  Set.Infinite.mono Set.subset_union_left
    (Set.infinite_range_of_injective Sum.inr_injective)

theorem rap_exhaust_strictMono : StrictMono rap_exhaust := by
  apply strictMono_nat_of_lt_succ
  intro N
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases hx with h | ⟨n, hn, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨n, by simp at hn ⊢; omega, rfl⟩
  · intro hsub
    have hmem : Sum.inl (N + 1) ∈ rap_exhaust N :=
      hsub (Or.inr ⟨N + 1, by simp, rfl⟩)
    rcases hmem with ⟨i, h⟩ | ⟨n, hn, h⟩
    · simp at h
    · have : n = N + 1 := by injection h
      simp at hn; omega

/-- 每有限集属于穷竭链的某一项（真、无限子代数）。 -/
theorem rap_every_finite_in_exhaust (F : Set (ℕ ⊕ ℕ)) (hF : F.Finite) :
    ∃ N, F ⊆ rap_exhaust N := by
  have hbad : {n | Sum.inl n ∈ F}.Finite :=
    Set.Finite.of_finite_image (hF.subset (by
      rintro x ⟨n, hn, rfl⟩; exact hn)) (fun a _ b _ hab => by injection hab)
  obtain ⟨N, hN⟩ := hbad.bddAbove
  refine ⟨N, fun x hx => ?_⟩
  cases x with
  | inr i => exact Or.inl ⟨i, rfl⟩
  | inl n => exact Or.inr ⟨n, hN hx, rfl⟩

/-- 第一构造真子代数的精确分类：单点集或有限非单点初始段。 -/
theorem rap_proper_classification {B : Set ℕ}
    (hB : Subalgebra op B) (hp : B ≠ Set.univ) :
    (∃ c, B = {c}) ∨ ∃ m, 1 ≤ m ∧ B = Set.Iic m := by
  by_cases h0 : 0 ∈ B
  · have hfin := proper_subalgebra_finite hB hp
    obtain ⟨c, hc⟩ := hB.1
    let m := hfin.toFinset.max' ⟨c, by
      rw [Set.Finite.mem_toFinset]; exact hc⟩
    have hm : m ∈ B := by
      have h := hfin.toFinset.max'_mem ⟨c, by
        rw [Set.Finite.mem_toFinset]; exact hc⟩
      rwa [Set.Finite.mem_toFinset] at h
    have hle : ∀ k ∈ B, k ≤ m := by
      intro k hk
      apply Finset.le_max'
      rw [Set.Finite.mem_toFinset]; exact hk
    have hBI : B = Set.Iic m := by
      ext k
      exact ⟨fun hk => hle k hk, fun hk => downward_closed hB h0 m hm k hk⟩
    by_cases hm0 : m = 0
    · exact Or.inl ⟨0, by rw [hBI, hm0]; ext k; simp⟩
    · exact Or.inr ⟨m, by omega, hBI⟩
  · obtain ⟨c, hc⟩ := hB.1
    refine Or.inl ⟨c, ?_⟩
    ext x
    constructor
    · intro hx
      by_contra hne
      simp only [Set.mem_singleton_iff] at hne
      rcases lt_or_gt_of_ne hne with hl | hg
      · have hz := hB.2 c hc x hx
        rw [op_gt hl] at hz; exact h0 hz
      · have hz := hB.2 x hx c hc
        rw [op_gt hg] at hz; exact h0 hz
    · intro hx
      simp only [Set.mem_singleton_iff] at hx
      rwa [hx]

/-- 加强变体主定理：整体不 Ramsey、每真子代数 Ramsey、
连续统多个无限真子代数、严格递增的无限真子代数穷竭链、
每有限集属于其中一项。 -/
theorem rap_variant_main :
    ¬ Ramsey rap_star (Set.univ : Set (ℕ ⊕ ℕ)) ∧
    (∀ B : Set (ℕ ⊕ ℕ), Subalgebra rap_star B → B ≠ Set.univ → Ramsey rap_star B) ∧
    Cardinal.mk {B : Set (ℕ ⊕ ℕ) // Subalgebra rap_star B ∧ B ≠ Set.univ ∧ B.Infinite}
      = Cardinal.continuum ∧
    StrictMono rap_exhaust ∧
    (∀ N, Subalgebra rap_star (rap_exhaust N) ∧ rap_exhaust N ≠ Set.univ ∧
      (rap_exhaust N).Infinite) ∧
    (∀ F : Set (ℕ ⊕ ℕ), F.Finite → ∃ N, F ⊆ rap_exhaust N) :=
  ⟨rap_variant_not_ramsey, fun _ => rap_variant_proper_ramsey,
   rap_variant_continuum, rap_exhaust_strictMono,
   fun N => ⟨rap_exhaust_subalgebra N, rap_exhaust_proper N, rap_exhaust_infinite N⟩,
   rap_every_finite_in_exhaust⟩

end ProperSubalgebras
