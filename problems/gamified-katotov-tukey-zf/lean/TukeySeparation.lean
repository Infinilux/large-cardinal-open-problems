/-
Formalization of §2 (Tukey separation) and §3 (Tukey equivalence) of
`problems/gamified-katotov-tukey-zf/paper/GamifiedKatetovTukeyInZF.md`
in Infinilux/xiaoti-kuangzuo.

Scope: only the Tukey-order parts.
* §2: `Fin` has a countable cofinal sequence, while
  `Fin ⊗ Fin = {B ⊆ ω² : {i | Bᵢ infinite} finite}` has none; hence
  `Fin ⊗ Fin ≰_Tuk Fin`.
* §3: the summable ideals `ℋ` (weights `h n = 1/(n+1)`) and `𝒲`
  (weights `w n = 1/⌈√(n+1)⌉`) are Tukey equivalent, via the explicit
  monotone cofinal maps `ψ(B) = q⁻¹[B]`, `q(n) = (n+1)² - 1`, and
  `θ(B) = {n | Iₙ ⊆ B}` for the blocks `Iₙ = [kₙ, kₙ₊₁)` of the paper.

The gamified Katětov (LT) parts (§2 game equivalence, §4, §5) are
formalized in the companion file `GamifiedKatetov.lean`, which imports
this file; together they cover the whole paper.  Tukey `P ≤_Tuk Q` is encoded as in the paper's §1: a
monotone map `Q → P` with cofinal image.  Ideals are subtypes ordered
by inclusion.  No `sorry`, no extra axioms.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace TukeySeparation

attribute [local instance] Classical.propDecidable

open scoped Topology

/-- `P ≤_Tuk Q`: a monotone map `Q → P` with cofinal image (paper §1). -/
def TukeyLE (P Q : Type*) [Preorder P] [Preorder Q] : Prop :=
  ∃ φ : Q → P, Monotone φ ∧ ∀ p : P, ∃ q : Q, p ≤ φ q

/-- The ideal `Fin` of finite subsets of `ω`. -/
abbrev FinIdeal : Type := {A : Set ℕ // A.Finite}

/-- The Fubini square `Fin ⊗ Fin` on `ω²`. -/
abbrev ProdIdeal : Type :=
  {B : Set (ℕ × ℕ) // {i | {j | (i, j) ∈ B}.Infinite}.Finite}

/-- The summable ideal for a weight function `f`. -/
abbrev SummableIdeal (f : ℕ → ℝ) : Type :=
  {A : Set ℕ // Summable (A.indicator f)}

/-! ## §2: `Fin` has a countable cofinal sequence, `Fin ⊗ Fin` does not -/

/-- `Fin` has the explicit countable cofinal sequence `([0,n])`. -/
theorem fin_countable_cofinal :
    ∀ A : FinIdeal, ∃ n : ℕ, A ≤ ⟨Set.Iic n, Set.finite_Iic n⟩ := by
  intro A
  obtain ⟨n, hn⟩ := A.2.bddAbove
  exact ⟨n, fun a ha => hn ha⟩

section Diagonal

variable (B : ℕ → Set (ℕ × ℕ))
  (hB : ∀ n, {i | {j | (i, j) ∈ B n}.Infinite}.Finite)

/-- A finite subset of `ℕ` misses some natural. -/
theorem exists_not_mem_of_finite {s : Set ℕ} (hs : s.Finite) : ∃ a, a ∉ s := by
  obtain ⟨n, hn⟩ := hs.bddAbove
  exact ⟨n + 1, fun h => Nat.not_succ_le_self n (hn h)⟩

/-- Above any bound there is a row in which `B n` is finite. -/
theorem exists_good_row_ge (B : ℕ → Set (ℕ × ℕ)) (hB : ∀ n, {i | {j | (i, j) ∈ B n}.Infinite}.Finite) (n b : ℕ) :
    ∃ i ≥ b, {j | (i, j) ∈ B n}.Finite := by
  obtain ⟨i, hi⟩ := exists_not_mem_of_finite ((hB n).union (Set.finite_Iio b))
  simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_Iio, not_or, not_lt] at hi
  exact ⟨i, hi.2, Set.not_infinite.mp hi.1⟩

/-- The least good row for `B n` at or above `b`. -/
noncomputable def nextRow (B : ℕ → Set (ℕ × ℕ)) (hB : ∀ n, {i | {j | (i, j) ∈ B n}.Infinite}.Finite) (n b : ℕ) : ℕ :=
  Nat.find (exists_good_row_ge B hB n b)

theorem nextRow_spec (B : ℕ → Set (ℕ × ℕ)) (hB : ∀ n, {i | {j | (i, j) ∈ B n}.Infinite}.Finite) (n b : ℕ) :
    nextRow B hB n b ≥ b ∧ {j | (nextRow B hB n b, j) ∈ B n}.Finite :=
  Nat.find_spec (exists_good_row_ge B hB n b)

/-- Bounds increasing past each chosen row. -/
noncomputable def boundSeq (B : ℕ → Set (ℕ × ℕ)) (hB : ∀ n, {i | {j | (i, j) ∈ B n}.Infinite}.Finite) : ℕ → ℕ
  | 0 => 0
  | n + 1 => nextRow B hB n (boundSeq B hB n) + 1

/-- The chosen rows `iₙ`: distinct, with `(B n)ᵢₙ` finite. -/
noncomputable def rowSeq (B : ℕ → Set (ℕ × ℕ)) (hB : ∀ n, {i | {j | (i, j) ∈ B n}.Infinite}.Finite) (n : ℕ) : ℕ := nextRow B hB n (boundSeq B hB n)

theorem boundSeq_lt_succ (B : ℕ → Set (ℕ × ℕ)) (hB : ∀ n, {i | {j | (i, j) ∈ B n}.Infinite}.Finite) (n : ℕ) : boundSeq B hB n < boundSeq B hB (n + 1) := by
  have h := (nextRow_spec B hB n (boundSeq B hB n)).1
  simp only [boundSeq]
  omega

theorem boundSeq_strictMono (B : ℕ → Set (ℕ × ℕ)) (hB : ∀ n, {i | {j | (i, j) ∈ B n}.Infinite}.Finite) : StrictMono (boundSeq B hB) :=
  strictMono_nat_of_lt_succ (boundSeq_lt_succ B hB)

theorem rowSeq_ge (B : ℕ → Set (ℕ × ℕ)) (hB : ∀ n, {i | {j | (i, j) ∈ B n}.Infinite}.Finite) (n : ℕ) : boundSeq B hB n ≤ rowSeq B hB n :=
  (nextRow_spec B hB n (boundSeq B hB n)).1

theorem rowSeq_lt (B : ℕ → Set (ℕ × ℕ)) (hB : ∀ n, {i | {j | (i, j) ∈ B n}.Infinite}.Finite) (n : ℕ) : rowSeq B hB n < boundSeq B hB (n + 1) := by
  simp only [rowSeq, boundSeq]
  omega

theorem rowSeq_injective (B : ℕ → Set (ℕ × ℕ)) (hB : ∀ n, {i | {j | (i, j) ∈ B n}.Infinite}.Finite) : Function.Injective (rowSeq B hB) := by
  intro n m hnm
  rcases lt_trichotomy n m with h | h | h
  · exfalso
    have h1 := rowSeq_lt B hB n
    have h2 : boundSeq B hB (n + 1) ≤ boundSeq B hB m :=
      (boundSeq_strictMono B hB).monotone h
    have h3 := rowSeq_ge B hB m
    omega
  · exact h
  · exfalso
    have h1 := rowSeq_lt B hB m
    have h2 : boundSeq B hB (m + 1) ≤ boundSeq B hB n :=
      (boundSeq_strictMono B hB).monotone h
    have h3 := rowSeq_ge B hB n
    omega

theorem rowSeq_good (B : ℕ → Set (ℕ × ℕ)) (hB : ∀ n, {i | {j | (i, j) ∈ B n}.Infinite}.Finite) (n : ℕ) : {j | (rowSeq B hB n, j) ∈ B n}.Finite :=
  (nextRow_spec B hB n (boundSeq B hB n)).2

/-- The least column `jₙ` missing from the row `(B n)ᵢₙ`. -/
noncomputable def colSeq (B : ℕ → Set (ℕ × ℕ)) (hB : ∀ n, {i | {j | (i, j) ∈ B n}.Infinite}.Finite) (n : ℕ) : ℕ :=
  Nat.find (exists_not_mem_of_finite (rowSeq_good B hB n))

theorem colSeq_not_mem (B : ℕ → Set (ℕ × ℕ)) (hB : ∀ n, {i | {j | (i, j) ∈ B n}.Infinite}.Finite) (n : ℕ) : (rowSeq B hB n, colSeq B hB n) ∉ B n :=
  Nat.find_spec (exists_not_mem_of_finite (rowSeq_good B hB n))

/-- The diagonal set `C = {(iₙ, jₙ)}` lies in `Fin ⊗ Fin`:
    every row contains at most one point of `C`. -/
theorem diagonal_mem (B : ℕ → Set (ℕ × ℕ)) (hB : ∀ n, {i | {j | (i, j) ∈ B n}.Infinite}.Finite) :
    {i | {j | (i, j) ∈ Set.range (fun n => (rowSeq B hB n, colSeq B hB n))}.Infinite}.Finite := by
  have hfin : ∀ i, {j | (i, j) ∈ Set.range (fun n => (rowSeq B hB n, colSeq B hB n))}.Finite := by
    intro i
    by_cases hi : ∃ n, rowSeq B hB n = i
    · obtain ⟨n, rfl⟩ := hi
      apply Set.Finite.subset (Set.finite_singleton (colSeq B hB n))
      rintro j ⟨m, hm⟩
      have h1 : rowSeq B hB m = rowSeq B hB n := congrArg Prod.fst hm
      have h2 : m = n := rowSeq_injective B hB h1
      subst h2
      have h3 : colSeq B hB m = j := congrArg Prod.snd hm
      rw [Set.mem_singleton_iff]
      exact h3.symm
    · push_neg at hi
      have : {j | (i, j) ∈ Set.range (fun n => (rowSeq B hB n, colSeq B hB n))} = ∅ := by
        ext j
        simp only [Set.mem_setOf_eq, Set.mem_range, Set.mem_empty_iff_false, iff_false]
        rintro ⟨m, hm⟩
        exact hi m (congrArg Prod.fst hm)
      rw [this]
      exact Set.finite_empty
  have : {i | {j | (i, j) ∈ Set.range (fun n => (rowSeq B hB n, colSeq B hB n))}.Infinite} = ∅ := by
    ext i
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h => h (hfin i)
  rw [this]
  exact Set.finite_empty

end Diagonal

/-- `Fin ⊗ Fin` has no countable cofinal sequence. -/
theorem prodIdeal_no_countable_cofinal (B : ℕ → ProdIdeal) :
    ∃ C : ProdIdeal, ∀ n, ¬ C ≤ B n := by
  refine ⟨⟨Set.range (fun n => (rowSeq (fun n => (B n).1) (fun n => (B n).2) n,
      colSeq (fun n => (B n).1) (fun n => (B n).2) n)),
    diagonal_mem _ _⟩, fun n hle => ?_⟩
  exact colSeq_not_mem (fun n => (B n).1) (fun n => (B n).2) n
    (hle ⟨n, rfl⟩)

/-- Hence `Fin ⊗ Fin ≰_Tuk Fin`. -/
theorem not_tukeyLE_prodIdeal_finIdeal : ¬ TukeyLE ProdIdeal FinIdeal := by
  rintro ⟨φ, hmono, hcof⟩
  obtain ⟨C, hC⟩ := prodIdeal_no_countable_cofinal
    (fun n => φ ⟨Set.Iic n, Set.finite_Iic n⟩)
  obtain ⟨A, hA⟩ := hcof C
  obtain ⟨n, hn⟩ := fin_countable_cofinal A
  exact hC n (hA.trans (hmono hn))

/-! ## §3: the summable ideals `ℋ` and `𝒲` are Tukey equivalent -/

/-- Harmonic weights `h n = 1/(n+1)`. -/
noncomputable def hWeight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- Weights `w n = 1/⌈√(n+1)⌉`. -/
noncomputable def wWeight (n : ℕ) : ℝ :=
  1 / (Nat.ceil (Real.sqrt ((n : ℝ) + 1)) : ℝ)

theorem hWeight_pos (n : ℕ) : 0 < hWeight n := by
  unfold hWeight
  positivity

theorem ceil_sqrt_pos (n : ℕ) : 0 < Nat.ceil (Real.sqrt ((n : ℝ) + 1)) :=
  Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by positivity))

theorem wWeight_pos (n : ℕ) : 0 < wWeight n := by
  unfold wWeight
  positivity

theorem ceil_sqrt_le (n : ℕ) : Nat.ceil (Real.sqrt ((n : ℝ) + 1)) ≤ n + 1 := by
  rw [Nat.ceil_le]
  have h1 : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    have h2 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    nlinarith [Real.sqrt_nonneg ((n : ℝ) + 1),
      Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)]
  exact_mod_cast h1

/-- The explicit injection `q n = (n+1)² - 1`. -/
def qMap (n : ℕ) : ℕ := (n + 1) ^ 2 - 1

theorem qMap_add_one (n : ℕ) : qMap n + 1 = (n + 1) ^ 2 := by
  unfold qMap
  have : 0 < (n + 1) ^ 2 := pow_pos (Nat.succ_pos n) 2
  omega

theorem qMap_injective : Function.Injective qMap := by
  apply StrictMono.injective
  apply strictMono_nat_of_lt_succ
  intro n
  have e1 : qMap n = n ^ 2 + 2 * n := by
    have h := qMap_add_one n
    nlinarith [h]
  have e2 : qMap (n + 1) = (n + 1) ^ 2 + 2 * (n + 1) := by
    have h := qMap_add_one (n + 1)
    nlinarith [h]
  rw [e1, e2]
  nlinarith [Nat.zero_le n]

/-- `w (q n) = h n`, since `⌈√((n+1)²)⌉ = n+1`. -/
theorem wWeight_qMap (n : ℕ) : wWeight (qMap n) = hWeight n := by
  unfold wWeight hWeight
  have h1 : ((qMap n : ℝ) + 1) = ((n : ℝ) + 1) ^ 2 := by
    have h := qMap_add_one n
    have h' : ((qMap n + 1 : ℕ) : ℝ) = (((n + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast congrArg Nat.cast h
    push_cast at h'
    linarith
  rw [h1, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  have h2 : Nat.ceil ((n : ℝ) + 1) = n + 1 := by
    have : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Nat.ceil_natCast]
  rw [h2]
  push_cast
  ring_nf

/-! ### Finite-sum criteria for summable indicators -/

theorem summable_indicator_of_finset_le {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    {A : Set ℕ} {C : ℝ}
    (h : ∀ s : Finset ℕ, (s : Set ℕ) ⊆ A → ∑ i ∈ s, f i ≤ C) :
    Summable (A.indicator f) := by
  classical
  apply summable_of_sum_le (fun n => Set.indicator_nonneg (fun i _ => hf i) n)
  intro s
  have heq : ∑ i ∈ s, A.indicator f i = ∑ i ∈ s.filter (· ∈ A), f i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ A <;> simp [Set.indicator, hi]
  rw [heq]
  exact h _ (fun i hi => (Finset.mem_filter.mp hi).2)

theorem finset_sum_le_tsum_indicator {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    {A : Set ℕ} (hA : Summable (A.indicator f))
    {s : Finset ℕ} (hs : (s : Set ℕ) ⊆ A) :
    ∑ i ∈ s, f i ≤ ∑' i, A.indicator f i := by
  have heq : ∑ i ∈ s, f i = ∑ i ∈ s, A.indicator f i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Set.indicator_of_mem (hs hi)]
  rw [heq]
  exact hA.sum_le_tsum s (fun i _ => Set.indicator_nonneg (fun j _ => hf j) i)

/-! ### The map `ψ : 𝒲 → ℋ`, `ψ(B) = q⁻¹[B]` -/

theorem summable_preimage_qMap {B : Set ℕ} (hB : Summable (B.indicator wWeight)) :
    Summable ((qMap ⁻¹' B).indicator hWeight) := by
  have heq : (qMap ⁻¹' B).indicator hWeight = (B.indicator wWeight) ∘ qMap := by
    funext n
    by_cases hn : qMap n ∈ B
    · simp [Set.indicator, hn, wWeight_qMap]
    · simp [Set.indicator, hn]
  rw [heq]
  exact hB.comp_injective qMap_injective

theorem summable_image_qMap {A : Set ℕ} (hA : Summable (A.indicator hWeight)) :
    Summable ((qMap '' A).indicator wWeight) := by
  rw [← summable_subtype_iff_indicator]
  have hsub : Summable (fun n : A => hWeight n) :=
    summable_subtype_iff_indicator.mpr hA
  have heq : (fun m : qMap '' A => wWeight m) ∘
        (Equiv.Set.image qMap A qMap_injective) = fun n : A => hWeight n := by
    funext n
    show wWeight (qMap n) = hWeight n
    exact wWeight_qMap n
  exact (Equiv.summable_iff _).mp (heq ▸ hsub)

/-- `ℋ ≤_Tuk 𝒲` via `ψ(B) = q⁻¹[B]`, with `ψ(q[A]) = A`. -/
theorem tukeyLE_h_w : TukeyLE (SummableIdeal hWeight) (SummableIdeal wWeight) := by
  refine ⟨fun B => ⟨qMap ⁻¹' B.1, summable_preimage_qMap B.2⟩, ?_, ?_⟩
  · intro B₁ B₂ hle
    exact Set.preimage_mono hle
  · intro A
    exact ⟨⟨qMap '' A.1, summable_image_qMap A.2⟩, by
      show A.1 ⊆ qMap ⁻¹' (qMap '' A.1)
      exact Set.subset_preimage_image qMap A.1⟩

/-! ### The blocks `Iₙ = [kₙ, kₙ₊₁)` and the map `θ : ℋ → 𝒲` -/

/-- A doubling block of harmonic terms sums to at least `1/2`. -/
theorem half_le_sum_Ico_double (a : ℕ) :
    (1 : ℝ) / 2 ≤ ∑ i ∈ Finset.Ico a (2 * a + 2), hWeight i := by
  have hterm : ∀ i ∈ Finset.Ico a (2 * a + 2), (1 : ℝ) / (2 * a + 2) ≤ hWeight i := by
    intro i hi
    simp only [Finset.mem_Ico] at hi
    unfold hWeight
    apply one_div_le_one_div_of_le (by positivity)
    have : i + 1 ≤ 2 * a + 2 := by omega
    have hcast : ((i + 1 : ℕ) : ℝ) ≤ ((2 * a + 2 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast ⊢
    linarith
  have hcard : (Finset.Ico a (2 * a + 2)).card = a + 2 := by
    rw [Nat.card_Ico]
    omega
  calc (1 : ℝ) / 2 ≤ (a + 2 : ℕ) • ((1 : ℝ) / (2 * a + 2)) := by
        rw [nsmul_eq_mul]
        have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
        push_cast
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        nlinarith
    _ ≤ ∑ i ∈ Finset.Ico a (2 * a + 2), hWeight i := by
        rw [← hcard]
        exact Finset.card_nsmul_le_sum _ _ _ hterm

/-- Harmonic block sums are unbounded (iterate doubling blocks). -/
theorem exists_block_sum_ge_aux : ∀ (K a : ℕ),
    ∃ m > a, (K : ℝ) / 2 ≤ ∑ i ∈ Finset.Ico a m, hWeight i := by
  intro K
  induction K with
  | zero =>
    intro a
    refine ⟨a + 1, by omega, ?_⟩
    simp only [Nat.cast_zero, zero_div]
    exact Finset.sum_nonneg (fun i _ => (hWeight_pos i).le)
  | succ K ih =>
    intro a
    obtain ⟨m, hm, hsum⟩ := ih a
    refine ⟨2 * m + 2, by omega, ?_⟩
    have hsplit : ∑ i ∈ Finset.Ico a (2 * m + 2), hWeight i
        = (∑ i ∈ Finset.Ico a m, hWeight i)
          + ∑ i ∈ Finset.Ico m (2 * m + 2), hWeight i :=
      (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
    rw [hsplit]
    have h2 := half_le_sum_Ico_double m
    push_cast
    linarith

/-- Harmonic block sums are unbounded. -/
theorem exists_block_sum_ge (a : ℕ) (t : ℝ) :
    ∃ m > a, t ≤ ∑ i ∈ Finset.Ico a m, hWeight i := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * t)
  obtain ⟨m, hm, hsum⟩ := exists_block_sum_ge_aux K a
  exact ⟨m, hm, by linarith⟩

/-- The right endpoint of the block starting at `a` with `h`-sum at least `t`. -/
noncomputable def blockEnd (a : ℕ) (t : ℝ) : ℕ :=
  Nat.find (exists_block_sum_ge a t)

theorem blockEnd_spec (a : ℕ) (t : ℝ) :
    blockEnd a t > a ∧ t ≤ ∑ i ∈ Finset.Ico a (blockEnd a t), hWeight i :=
  Nat.find_spec (exists_block_sum_ge a t)

/-- Block endpoints `kₙ` of the paper: `k₀ = 0`,
    `kₙ₊₁` least with `∑_{kₙ ≤ i < kₙ₊₁} h i ≥ w n`. -/
noncomputable def kSeq : ℕ → ℕ
  | 0 => 0
  | n + 1 => blockEnd (kSeq n) (wWeight n)

theorem kSeq_lt_succ (n : ℕ) : kSeq n < kSeq (n + 1) :=
  (blockEnd_spec (kSeq n) (wWeight n)).1

theorem kSeq_strictMono : StrictMono kSeq :=
  strictMono_nat_of_lt_succ kSeq_lt_succ

theorem le_kSeq (n : ℕ) : n ≤ kSeq n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have := kSeq_lt_succ n
    omega

/-- The `n`-th block `Iₙ = [kₙ, kₙ₊₁)`. -/
noncomputable def block (n : ℕ) : Set ℕ := Set.Ico (kSeq n) (kSeq (n + 1))

theorem block_nonempty (n : ℕ) : (block n).Nonempty :=
  ⟨kSeq n, by simp [block, kSeq_lt_succ n]⟩

theorem block_pairwise_disjoint : Pairwise (fun n m => Disjoint (block n) (block m)) := by
  intro n m hnm
  rcases lt_or_gt_of_ne hnm with h | h
  · apply Set.disjoint_left.mpr
    rintro i ⟨hi1, hi2⟩ ⟨hi3, -⟩
    have : kSeq (n + 1) ≤ kSeq m := kSeq_strictMono.monotone h
    omega
  · apply Set.disjoint_left.mpr
    rintro i ⟨hi1, -⟩ ⟨hi3, hi4⟩
    have : kSeq (m + 1) ≤ kSeq n := kSeq_strictMono.monotone h
    omega

/-- Lower bound: `w n ≤ ∑_{i ∈ Iₙ} h i`. -/
theorem wWeight_le_block_sum (n : ℕ) :
    wWeight n ≤ ∑ i ∈ Finset.Ico (kSeq n) (kSeq (n + 1)), hWeight i :=
  (blockEnd_spec (kSeq n) (wWeight n)).2

/-- A single term at or after `kₙ` is at most `w n`. -/
theorem hWeight_le_wWeight_of_le {n i : ℕ} (hi : kSeq n ≤ i) :
    hWeight i ≤ wWeight n := by
  unfold hWeight wWeight
  apply one_div_le_one_div_of_le
  · exact_mod_cast ceil_sqrt_pos n
  · have h1 := ceil_sqrt_le n
    have h2 := le_kSeq n
    have h3 : (Nat.ceil (Real.sqrt ((n : ℝ) + 1)) : ℝ) ≤ (i : ℝ) + 1 := by
      have : Nat.ceil (Real.sqrt ((n : ℝ) + 1)) ≤ i + 1 := by omega
      exact_mod_cast this
    exact h3

/-- Upper bound: `∑_{i ∈ Iₙ} h i ≤ 2 * w n` (endpoint minimality). -/
theorem block_sum_le (n : ℕ) :
    ∑ i ∈ Finset.Ico (kSeq n) (kSeq (n + 1)), hWeight i ≤ 2 * wWeight n := by
  set a := kSeq n with ha
  set b := kSeq (n + 1) with hb
  have hab : a < b := kSeq_lt_succ n
  have hsplit : ∑ i ∈ Finset.Ico a b, hWeight i
      = (∑ i ∈ Finset.Ico a (b - 1), hWeight i) + hWeight (b - 1) := by
    have h : b - 1 + 1 = b := by omega
    conv_lhs => rw [← h]
    exact Finset.sum_Ico_succ_top (by omega) _
  have hhead : ∑ i ∈ Finset.Ico a (b - 1), hWeight i ≤ wWeight n := by
    by_cases hcase : b - 1 = a
    · rw [hcase]
      simp [(wWeight_pos n).le]
    · have hlt : ¬ wWeight n ≤ ∑ i ∈ Finset.Ico a (b - 1), hWeight i := by
        intro hge
        have hmin := Nat.find_min (exists_block_sum_ge a (wWeight n))
          (show b - 1 < blockEnd a (wWeight n) by
            show b - 1 < b; omega)
        exact hmin ⟨by omega, hge⟩
      exact (not_le.mp hlt).le
  have hlast : hWeight (b - 1) ≤ wWeight n :=
    hWeight_le_wWeight_of_le (by omega)
  rw [hsplit]
  linarith

theorem finset_block_pairwise_disjoint (s : Finset ℕ) :
    (s : Set ℕ).PairwiseDisjoint
      (fun n => Finset.Ico (kSeq n) (kSeq (n + 1))) := by
  intro n _ m _ hnm
  show Disjoint (Finset.Ico (kSeq n) (kSeq (n + 1)))
    (Finset.Ico (kSeq m) (kSeq (m + 1)))
  rw [Finset.disjoint_left]
  intro i hi him
  simp only [Finset.mem_Ico] at hi him
  rcases lt_or_gt_of_ne hnm with h | h
  · have : kSeq (n + 1) ≤ kSeq m := kSeq_strictMono.monotone h
    omega
  · have : kSeq (m + 1) ≤ kSeq n := kSeq_strictMono.monotone h
    omega

/-- `θ(B) = {n | Iₙ ⊆ B}` is in `𝒲` when `B ∈ ℋ`. -/
theorem summable_theta {B : Set ℕ} (hB : Summable (B.indicator hWeight)) :
    Summable ({n | block n ⊆ B}.indicator wWeight) := by
  apply summable_indicator_of_finset_le (fun n => (wWeight_pos n).le)
    (C := ∑' i, B.indicator hWeight i)
  intro s hs
  calc ∑ n ∈ s, wWeight n
      ≤ ∑ n ∈ s, ∑ i ∈ Finset.Ico (kSeq n) (kSeq (n + 1)), hWeight i :=
        Finset.sum_le_sum fun n _ => wWeight_le_block_sum n
    _ = ∑ i ∈ s.biUnion (fun n => Finset.Ico (kSeq n) (kSeq (n + 1))), hWeight i :=
        (Finset.sum_biUnion (finset_block_pairwise_disjoint s)).symm
    _ ≤ ∑' i, B.indicator hWeight i := by
        apply finset_sum_le_tsum_indicator (fun i => (hWeight_pos i).le) hB
        intro i hi
        simp only [Finset.coe_biUnion, Finset.coe_Ico, Set.mem_iUnion,
          Set.mem_Ico] at hi
        obtain ⟨n, hn, hi1, hi2⟩ := hi
        exact hs (Finset.mem_coe.mpr hn) ⟨hi1, hi2⟩

/-- The union of blocks over `A ∈ 𝒲` is in `ℋ`. -/
theorem summable_block_union {A : Set ℕ} (hA : Summable (A.indicator wWeight)) :
    Summable ((⋃ n ∈ A, block n).indicator hWeight) := by
  classical
  apply summable_indicator_of_finset_le (fun i => (hWeight_pos i).le)
    (C := 2 * ∑' n, A.indicator wWeight n)
  intro s hs
  -- The finitely many blocks meeting `s`.
  set F := (Finset.range (s.sum id + 1)).filter
    (fun n => n ∈ A ∧ ∃ i ∈ s, i ∈ block n) with hF
  have hsF : s ⊆ F.biUnion (fun n => Finset.Ico (kSeq n) (kSeq (n + 1))) := by
    intro i hi
    have hiB : i ∈ ⋃ n ∈ A, block n := hs (Finset.mem_coe.mpr hi)
    simp only [Set.mem_iUnion] at hiB
    obtain ⟨n, hnA, hnblock⟩ := hiB
    simp only [Finset.mem_biUnion, Finset.mem_Ico]
    refine ⟨n, ?_, hnblock.1, hnblock.2⟩
    rw [hF, Finset.mem_filter]
    refine ⟨?_, hnA, i, hi, hnblock⟩
    rw [Finset.mem_range]
    have hni : n ≤ i := le_trans (le_kSeq n) hnblock.1
    have his : i ≤ s.sum id :=
      Finset.single_le_sum (fun j _ => Nat.zero_le j) hi
    omega
  calc ∑ i ∈ s, hWeight i
      ≤ ∑ i ∈ F.biUnion (fun n => Finset.Ico (kSeq n) (kSeq (n + 1))), hWeight i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsF
          (fun i _ _ => (hWeight_pos i).le)
    _ = ∑ n ∈ F, ∑ i ∈ Finset.Ico (kSeq n) (kSeq (n + 1)), hWeight i :=
        Finset.sum_biUnion (finset_block_pairwise_disjoint F)
    _ ≤ ∑ n ∈ F, 2 * wWeight n :=
        Finset.sum_le_sum fun n _ => block_sum_le n
    _ = 2 * ∑ n ∈ F, wWeight n := by rw [Finset.mul_sum]
    _ ≤ 2 * ∑' n, A.indicator wWeight n := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply finset_sum_le_tsum_indicator (fun n => (wWeight_pos n).le) hA
        intro n hn
        exact ((Finset.mem_filter.mp hn).2).1

/-- `θ(⋃_{n ∈ A} Iₙ) = A`. -/
theorem theta_block_union (A : Set ℕ) :
    {n | block n ⊆ ⋃ m ∈ A, block m} = A := by
  ext n
  constructor
  · intro hn
    obtain ⟨k, hk⟩ := block_nonempty n
    have hkU : k ∈ ⋃ m ∈ A, block m := hn hk
    simp only [Set.mem_iUnion] at hkU
    obtain ⟨m, hmA, hkm⟩ := hkU
    by_cases hnm : n = m
    · exact hnm ▸ hmA
    · exfalso
      have hdisj := block_pairwise_disjoint hnm
      exact Set.disjoint_left.mp hdisj hk hkm
  · intro hn
    exact Set.subset_biUnion_of_mem hn

/-- `𝒲 ≤_Tuk ℋ` via `θ(B) = {n | Iₙ ⊆ B}`, with `θ(⋃_{n∈A} Iₙ) = A`. -/
theorem tukeyLE_w_h : TukeyLE (SummableIdeal wWeight) (SummableIdeal hWeight) := by
  refine ⟨fun B => ⟨{n | block n ⊆ B.1}, summable_theta B.2⟩, ?_, ?_⟩
  · intro B₁ B₂ hle n hn
    show block n ⊆ B₂.1
    exact hn.trans hle
  · intro A
    exact ⟨⟨⋃ n ∈ A.1, block n, summable_block_union A.2⟩, by
      show A.1 ⊆ {n | block n ⊆ ⋃ m ∈ A.1, block m}
      rw [theta_block_union]⟩

/-- §3 conclusion: `ℋ ≡_Tuk 𝒲`. -/
theorem tukey_equiv_h_w :
    TukeyLE (SummableIdeal hWeight) (SummableIdeal wWeight) ∧
    TukeyLE (SummableIdeal wWeight) (SummableIdeal hWeight) :=
  ⟨tukeyLE_h_w, tukeyLE_w_h⟩

end TukeySeparation
