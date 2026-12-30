/-
Formalization of §1 (first paragraph) of
`problems/minkowski-sigma-projective/paper/MinkowskiProjectiveComplexity.md`
in the xiaoti-kuangzuo repository.

Scope: for digit supports `I, J ⊆ ℕ` that are disjoint, the sets
`P I = {∑_{k∈I} ε_k 4^{-(k+1)} : ε_k ∈ {0,1}}` (the paper indexes the
positive integers; here positions are `k + 1` for `k : ℕ`, which is the
same coding up to reindexing) have injective addition
`P I × P J → P I + P J`, by uniqueness of base-four expansions with digits
`0, 1`, and this addition map is a homeomorphism onto the Minkowski sum
(continuous bijection from a compact space to a Hausdorff space).
The projective hierarchy, the projection identity (1), and the statement
that each `P I` is a Cantor space are not formalized.
-/
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

namespace MinkowskiSigma

/-- The digit `0` or `1` attached to a boolean. -/
def digit (b : Bool) : ℝ := if b then 1 else 0

/-- The `k`-th summand of the base-four code. -/
noncomputable def term (ε : ℕ → Bool) (k : ℕ) : ℝ := digit (ε k) * (1 / 4 : ℝ) ^ (k + 1)

/-- The base-four code `∑ ε_k 4^{-(k+1)}` of a boolean sequence. -/
noncomputable def code (ε : ℕ → Bool) : ℝ := ∑' k, term ε k

/-- `P I`: codes of boolean sequences supported inside `I`. -/
noncomputable def P (I : Set ℕ) : Set ℝ := code '' {ε | ∀ k ∉ I, ε k = false}

/-- The Minkowski sum `P I + P J` as a set of reals. -/
def sumSet (I J : Set ℕ) : Set ℝ := {x | ∃ p ∈ P I, ∃ q ∈ P J, x = p + q}

lemma digit_nonneg (b : Bool) : 0 ≤ digit b := by
  unfold digit; split <;> norm_num

lemma digit_le_one (b : Bool) : digit b ≤ 1 := by
  unfold digit; split <;> norm_num

lemma term_nonneg (ε : ℕ → Bool) (k : ℕ) : 0 ≤ term ε k :=
  mul_nonneg (digit_nonneg _) (by positivity)

lemma term_le (ε : ℕ → Bool) (k : ℕ) : term ε k ≤ (1 / 4 : ℝ) ^ (k + 1) := by
  unfold term
  calc digit (ε k) * (1 / 4 : ℝ) ^ (k + 1)
      ≤ 1 * (1 / 4 : ℝ) ^ (k + 1) :=
        mul_le_mul_of_nonneg_right (digit_le_one _) (by positivity)
    _ = (1 / 4 : ℝ) ^ (k + 1) := one_mul _

lemma summable_pow_quarter_succ : Summable fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1) := by
  have h := (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1 / 4 by norm_num)
    (show (1:ℝ) / 4 < 1 by norm_num)).mul_left (1 / 4 : ℝ)
  refine h.congr fun k => ?_
  rw [pow_succ']

lemma summable_term (ε : ℕ → Bool) : Summable (term ε) := by
  refine Summable.of_norm_bounded summable_pow_quarter_succ fun k => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg ε k)]
  exact term_le ε k

/-- The maximal tail after position `n` is `(1/3) * 4^{-(n+1)}`, strictly
less than the digit weight `4^{-(n+1)}` at position `n`: no carry can occur. -/
lemma tail_le (ε : ℕ → Bool) (n : ℕ) :
    (∑' j, term ε (j + (n + 1))) ≤ (1 / 3) * (1 / 4 : ℝ) ^ (n + 1) := by
  have hbound : (∑' j, term ε (j + (n + 1)))
      ≤ ∑' j, (1 / 4 : ℝ) ^ (j + (n + 1) + 1) :=
    Summable.tsum_le_tsum (fun j => term_le ε _)
      ((summable_term ε).comp_injective
        (fun a b hab => Nat.add_right_cancel hab : Function.Injective fun j => j + (n + 1)))
      (summable_pow_quarter_succ.comp_injective
        (fun a b hab => Nat.add_right_cancel hab : Function.Injective fun j => j + (n + 1)))
  refine hbound.trans_eq ?_
  have hterm : ∀ j : ℕ, (1 / 4 : ℝ) ^ (j + (n + 1) + 1)
      = (1 / 4 : ℝ) ^ (n + 2) * (1 / 4 : ℝ) ^ j := by
    intro j
    rw [show j + (n + 1) + 1 = (n + 2) + j by ring, pow_add]
  rw [tsum_congr hterm, tsum_mul_left,
    tsum_geometric_of_lt_one (show (0:ℝ) ≤ 1 / 4 by norm_num)
      (show (1:ℝ) / 4 < 1 by norm_num)]
  field_simp
  ring

/-- If `ε` and `δ` first differ at `n`, with `ε n = true` and `δ n = false`,
then `code δ < code ε`. -/
lemma code_lt_of_first_diff {ε δ : ℕ → Bool} {n : ℕ}
    (hbefore : ∀ k < n, ε k = δ k) (hε : ε n = true) (hδ : δ n = false) :
    code δ < code ε := by
  have hsplit : ∀ η : ℕ → Bool,
      code η = (∑ k ∈ Finset.range (n + 1), term η k)
        + ∑' j, term η (j + (n + 1)) := by
    intro η
    unfold code
    exact (Summable.sum_add_tsum_nat_add (n + 1) (summable_term η)).symm
  have hfin : (∑ k ∈ Finset.range (n + 1), term δ k)
      + (1 / 4 : ℝ) ^ (n + 1) = ∑ k ∈ Finset.range (n + 1), term ε k := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hrange : (∑ k ∈ Finset.range n, term δ k)
        = ∑ k ∈ Finset.range n, term ε k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      unfold term
      rw [hbefore k hk]
    have htermδ : term δ n = 0 := by simp [term, digit, hδ]
    have htermε : term ε n = (1 / 4 : ℝ) ^ (n + 1) := by simp [term, digit, hε]
    rw [hrange, htermδ, htermε]
    ring
  have hpos : (0:ℝ) < (1 / 4 : ℝ) ^ (n + 1) := by positivity
  rw [hsplit δ, hsplit ε, ← hfin]
  have htailδ := tail_le δ n
  have htailε : 0 ≤ ∑' j, term ε (j + (n + 1)) :=
    tsum_nonneg fun j => term_nonneg ε _
  linarith

/-- Uniqueness of base-four expansions with digits `0, 1`: the code map is
injective on all boolean sequences. -/
theorem code_injective : Function.Injective code := by
  intro ε δ h
  by_contra hne
  obtain ⟨m, hm⟩ : ∃ n, ε n ≠ δ n := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  classical
  let n := Nat.find (p := fun n => ε n ≠ δ n) ⟨m, hm⟩
  have hdiff : ε n ≠ δ n := Nat.find_spec (p := fun n => ε n ≠ δ n) ⟨m, hm⟩
  have hbefore : ∀ k < n, ε k = δ k := by
    intro k hk
    by_contra hne'
    exact Nat.find_min (p := fun n => ε n ≠ δ n) ⟨m, hm⟩ hk hne'
  rcases Bool.eq_false_or_eq_true (ε n) with hε | hε <;>
    rcases Bool.eq_false_or_eq_true (δ n) with hδ | hδ
  · exact hdiff (by rw [hε, hδ])
  · have := code_lt_of_first_diff hbefore hε hδ
    rw [h] at this
    exact lt_irrefl _ this
  · have := code_lt_of_first_diff (fun k hk => (hbefore k hk).symm) hδ hε
    rw [h] at this
    exact lt_irrefl _ this
  · exact hdiff (by rw [hε, hδ])

/-- The code of a pointwise `or` of two sequences that are never both `true`
is the sum of the codes. -/
lemma code_or_of_disjoint {ε δ : ℕ → Bool}
    (hdisj : ∀ k, ε k = true → δ k = false) :
    code (fun k => ε k || δ k) = code ε + code δ := by
  unfold code
  rw [← (summable_term ε).tsum_add (summable_term δ)]
  refine tsum_congr fun k => ?_
  unfold term digit
  rcases Bool.eq_false_or_eq_true (ε k) with hε | hε <;>
    rcases Bool.eq_false_or_eq_true (δ k) with hδ | hδ <;>
    simp [hε, hδ]
  · exact absurd (hdisj k hε) (by rw [hδ]; simp)

/-- Addition `P I × P J → ℝ` is injective when the digit supports `I, J`
are disjoint. -/
theorem add_injective {I J : Set ℕ} (hdisj : Disjoint I J)
    {p p' q q' : ℝ} (hp : p ∈ P I) (hp' : p' ∈ P I)
    (hq : q ∈ P J) (hq' : q' ∈ P J) (h : p + q = p' + q') :
    p = p' ∧ q = q' := by
  obtain ⟨ε, hε, rfl⟩ := hp
  obtain ⟨ε', hε', rfl⟩ := hp'
  obtain ⟨δ, hδ, rfl⟩ := hq
  obtain ⟨δ', hδ', rfl⟩ := hq'
  have hIJ : ∀ k ∈ I, k ∉ J := fun k hk => Set.disjoint_left.mp hdisj hk
  have hJI : ∀ k ∈ J, k ∉ I := fun k hk => Set.disjoint_left.mp hdisj.symm hk
  have hor : ∀ η θ : ℕ → Bool, (∀ k ∉ I, η k = false) →
      (∀ k ∉ J, θ k = false) → ∀ k, η k = true → θ k = false := by
    intro η θ hη hθ k hk
    by_contra hθk
    have hkI : k ∈ I := by
      by_contra hkI
      rw [hη k hkI] at hk
      exact Bool.false_ne_true hk
    have hkJ : k ∈ J := by
      by_contra hkJ
      exact hθk (hθ k hkJ)
    exact hIJ k hkI hkJ
  have hcode : code (fun k => ε k || δ k) = code (fun k => ε' k || δ' k) := by
    rw [code_or_of_disjoint (hor ε δ hε hδ),
      code_or_of_disjoint (hor ε' δ' hε' hδ')]
    exact h
  have hpoint : ∀ k, (ε k || δ k) = (ε' k || δ' k) := by
    have := code_injective hcode
    intro k
    exact congrFun this k
  have hεε' : ε = ε' := by
    funext k
    by_cases hk : k ∈ I
    · have hδk : δ k = false := hδ k (hIJ k hk)
      have hδ'k : δ' k = false := hδ' k (hIJ k hk)
      have := hpoint k
      rw [hδk, hδ'k, Bool.or_false, Bool.or_false] at this
      exact this
    · rw [hε k hk, hε' k hk]
  have hδδ' : δ = δ' := by
    funext k
    by_cases hk : k ∈ J
    · have hεk : ε k = false := hε k (hJI k hk)
      have hε'k : ε' k = false := hε' k (hJI k hk)
      have := hpoint k
      rw [hεk, hε'k, Bool.false_or, Bool.false_or] at this
      exact this
    · rw [hδ k hk, hδ' k hk]
  exact ⟨by rw [hεε'], by rw [hδδ']⟩

/-- The code map from Cantor space `ℕ → Bool` to `ℝ` is continuous:
uniform convergence of the digit series. -/
theorem continuous_code : Continuous code := by
  have hbound : ∀ k (ε : ℕ → Bool), ε ∈ (Set.univ : Set (ℕ → Bool)) →
      ‖term ε k‖ ≤ (1 / 4 : ℝ) ^ (k + 1) := by
    intro k ε _
    rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg ε k)]
    exact term_le ε k
  have hunif := tendstoUniformlyOn_tsum summable_pow_quarter_succ hbound
  refine continuousOn_univ.mp (hunif.continuousOn ?_)
  refine (Filter.Eventually.of_forall fun s => ?_).frequently
  refine Continuous.continuousOn ?_
  have hterm : ∀ k, Continuous fun ε : ℕ → Bool => term ε k := by
    intro k
    unfold term
    exact (((continuous_of_discreteTopology : Continuous digit).comp (continuous_apply k)).mul
      continuous_const)
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterm a).add ih

/-- Each `P I` is compact: a continuous image of a closed subset of
Cantor space. -/
theorem isCompact_P (I : Set ℕ) : IsCompact (P I) := by
  have hclosed : IsClosed {ε : ℕ → Bool | ∀ k ∉ I, ε k = false} := by
    have heq : {ε : ℕ → Bool | ∀ k ∉ I, ε k = false}
        = ⋂ k, ⋂ _ : k ∉ I, {ε : ℕ → Bool | ε k = false} := by
      ext ε
      simp [Set.mem_iInter]
    rw [heq]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply k) continuous_const
  exact hclosed.isCompact.image continuous_code

/-- Addition is a homeomorphism `P I × P J ≃ₜ P I + P J` for disjoint
digit supports `I, J`. -/
noncomputable def addHomeomorph {I J : Set ℕ} (hdisj : Disjoint I J) :
    (↥(P I) × ↥(P J)) ≃ₜ ↥(sumSet I J) := by
  haveI : CompactSpace ↥(P I) := isCompact_iff_compactSpace.mp (isCompact_P I)
  haveI : CompactSpace ↥(P J) := isCompact_iff_compactSpace.mp (isCompact_P J)
  let f : ↥(P I) × ↥(P J) → ↥(sumSet I J) :=
    fun pq => ⟨pq.1.1 + pq.2.1, pq.1.1, pq.1.2, pq.2.1, pq.2.2, rfl⟩
  have hf_inj : Function.Injective f := by
    intro ⟨p, q⟩ ⟨p', q'⟩ h
    have hsum : p.1 + q.1 = p'.1 + q'.1 := congrArg Subtype.val h
    obtain ⟨hp, hq⟩ := add_injective hdisj p.2 p'.2 q.2 q'.2 hsum
    exact Prod.ext (Subtype.ext hp) (Subtype.ext hq)
  have hf_surj : Function.Surjective f := by
    intro ⟨x, p, hp, q, hq, hx⟩
    exact ⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, Subtype.ext hx.symm⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd)) _
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩) hf_cont

end MinkowskiSigma
