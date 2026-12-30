import Mathlib.Tactic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Basic

/-!
# The selecting number: the ZFC lower bound `𝔡 ≤ 𝔰𝔢𝔩`

Formalization of §1 of
`problems/ultrafilter-selecting-number/paper/UltrafilterSelectingNumber.md`
in Infinilux/xiaoti-kuangzuo.  The source question is Sobota's
(MathOverflow 301575): for a base `ℬ` of a free ultrafilter `𝒰`, a
family `ℱ ⊆ [ω]^ω` is *selecting* for `ℬ` when every strictly
decreasing sequence `B₀ ⊋ B₁ ⊋ ⋯` from `ℬ` admits `F ∈ ℱ` with
`|F ∖ Bₙ| ≤ n + 1` for all `n`; `𝔰𝔢𝔩(𝒰)` is the least size of a
family selecting for some base of `𝒰`, and `𝔰𝔢𝔩` its minimum over
free ultrafilters.

What is formalized here is exactly the ZFC inequality of §1, in the
form: for every free ultrafilter `𝒰`, every base `ℬ` of `𝒰`, and
every family `ℱ` selecting for `ℬ`,

  `𝔡 ≤ |ℱ|`,

where `𝔡` is the dominating number.  Since `𝒰` and `ℬ` are
arbitrary, this gives `𝔡 ≤ 𝔰𝔢𝔩(𝒰)` for every free `𝒰`, hence
`𝔡 ≤ 𝔰𝔢𝔩`.  The negation of `𝔰𝔢𝔩 = 𝔲` in §2 additionally uses
the Blass–Shelah consistency of `𝔲 < 𝔡`; that cited consistency
result, and the characterization in §3, are **not** formalized.

Definitions, following the paper:
* free ultrafilter: `(𝒰 : Filter ℕ) ≤ Filter.cofinite`, i.e. every
  cofinite set belongs to `𝒰`;
* base: `ℬ ⊆ 𝒰` and every member of `𝒰` contains a member of `ℬ`
  (inclusion base, as in the paper, not modulo finite);
* selecting: every `F ∈ ℱ` is infinite, and every strictly
  decreasing chain from `ℬ` admits `F ∈ ℱ` with
  `(F ∖ Bₙ).encard ≤ n + 1` for all `n` (`encard` is used so that
  the bound really says `F ∖ Bₙ` is finite of size at most `n + 1`);
* `𝔡`: the least cardinal `κ` such that some family of functions
  `ω → ω` of size `≤ κ` eventually dominates every `g : ω → ω`.
  The proof in fact produces a family dominating *pointwise*, which
  is stronger; the least cardinal is the same either way, since a
  pointwise dominating family is eventually dominating and an
  eventually dominating family can be closed under finite
  modifications without increasing its infinite cardinal.  We define
  `𝔡` with eventual domination, as in the paper.

Proof (the paper's): given `g`, choose a strictly decreasing chain
`Bₙ ∈ ℬ` with `Bₙ ∩ {0, …, g(n)} = ∅`, using freeness at each step.
A selected `F` then has at most `n + 1` elements `≤ g(n)`, so its
increasing enumeration `e_F` (here `Nat.nth (· ∈ F)`) satisfies
`e_F(n + 1) > g(n)` for all `n`.  Hence
`{n ↦ e_F(n + 1) : F ∈ ℱ}` dominates every `g` pointwise and has
size `≤ |ℱ|`.

No `sorry`, no custom axioms.
-/

namespace UltrafilterSelecting

open Filter Cardinal

/-- A free ultrafilter on `ℕ`: one containing every cofinite set. -/
def IsFree (U : Ultrafilter ℕ) : Prop :=
  (U : Filter ℕ) ≤ Filter.cofinite

/-- An inclusion base for an ultrafilter: members of the ultrafilter,
cofinal under inclusion. -/
def IsBase (U : Ultrafilter ℕ) (B : Set (Set ℕ)) : Prop :=
  (∀ b ∈ B, b ∈ U) ∧ ∀ s ∈ U, ∃ b ∈ B, b ⊆ s

/-- A family `ℱ` of infinite sets selecting for the base `B`:
every strictly decreasing chain from `B` admits `F ∈ ℱ` with
`|F ∖ Bₙ| ≤ n + 1` for all `n`. -/
def IsSelecting (B ℱ : Set (Set ℕ)) : Prop :=
  (∀ F ∈ ℱ, F.Infinite) ∧
  ∀ Bseq : ℕ → Set ℕ, (∀ n, Bseq n ∈ B) →
    (∀ n, Bseq (n + 1) ⊂ Bseq n) →
    ∃ F ∈ ℱ, ∀ n, (F \ Bseq n).encard ≤ n + 1

/-- A family of functions `ω → ω` eventually dominating every
function. -/
def DominatingFamily (D : Set (ℕ → ℕ)) : Prop :=
  ∀ g : ℕ → ℕ, ∃ f ∈ D, ∀ᶠ n in Filter.atTop, g n ≤ f n

/-- The dominating number `𝔡`: least size of an eventually
dominating family. -/
noncomputable def dominatingNumber : Cardinal :=
  sInf {κ | ∃ D : Set (ℕ → ℕ), DominatingFamily D ∧ Cardinal.mk D ≤ κ}

variable {U : Ultrafilter ℕ} {B ℱ : Set (Set ℕ)}

/-- In a free ultrafilter, every cofinite set is a member. -/
theorem mem_of_compl_finite (hU : IsFree U) {s : Set ℕ}
    (hs : sᶜ.Finite) : s ∈ U :=
  hU (Filter.mem_cofinite.mpr hs)

/-- Members of a free ultrafilter are infinite. -/
theorem infinite_of_mem (hU : IsFree U) {s : Set ℕ} (hs : s ∈ U) :
    s.Infinite := by
  intro hfin
  have hcompl : sᶜ ∈ U := mem_of_compl_finite hU (by simpa using hfin)
  have : (∅ : Set ℕ) ∈ U := by
    have h := Filter.inter_mem hs hcompl
    rwa [Set.inter_compl_self] at h
  exact absurd this (by simp)

/-- Below any member of `𝒰` there is a base element avoiding
`{0, …, k}`. -/
theorem exists_base_avoiding (hU : IsFree U) (hB : IsBase U B)
    {s : Set ℕ} (hs : s ∈ U) (k : ℕ) :
    ∃ b ∈ B, b ⊆ s ∧ ∀ x ∈ b, k < x := by
  have hmem : s \ Set.Iic k ∈ U := by
    rw [Set.sdiff_eq]
    exact Filter.inter_mem hs
      (mem_of_compl_finite hU (by simp [Set.finite_Iic]))
  obtain ⟨b, hbB, hb⟩ := hB.2 _ hmem
  exact ⟨b, hbB, fun x hx => (hb hx).1,
    fun x hx => by
      have := (hb hx).2
      simp only [Set.mem_Iic, not_le] at this
      exact this⟩

/-- Below any base element there is a strictly smaller base element
avoiding `{0, …, k}`: delete one point of the given element first,
using freeness. -/
theorem exists_base_strict_avoiding (hU : IsFree U) (hB : IsBase U B)
    {p : Set ℕ} (hp : p ∈ B) (k : ℕ) :
    ∃ b ∈ B, b ⊂ p ∧ ∀ x ∈ b, k < x := by
  have hpU : p ∈ U := hB.1 p hp
  obtain ⟨x, hx⟩ := (infinite_of_mem hU hpU).nonempty
  have hmem : p \ {x} ∈ U := by
    rw [Set.sdiff_eq]
    exact Filter.inter_mem hpU
      (mem_of_compl_finite hU (by simp))
  obtain ⟨b, hbB, hb, hgt⟩ := exists_base_avoiding hU hB hmem k
  refine ⟨b, hbB, ⟨fun y hy => (hb hy).1, ?_⟩, hgt⟩
  intro hsub
  have hxb : x ∈ b := hsub hx
  exact (hb hxb).2 rfl

/-- The chain from the paper: a strictly decreasing sequence of base
elements with `Bₙ ∩ {0, …, g(n)} = ∅` for a given `g`. -/
theorem exists_chain_avoiding (hU : IsFree U) (hB : IsBase U B)
    (g : ℕ → ℕ) :
    ∃ Bseq : ℕ → Set ℕ, (∀ n, Bseq n ∈ B) ∧
      (∀ n, Bseq (n + 1) ⊂ Bseq n) ∧
      ∀ n, ∀ x ∈ Bseq n, g n < x := by
  obtain ⟨b₀, hb₀B, -, hb₀gt⟩ :=
    exists_base_avoiding hU hB Filter.univ_mem (g 0)
  have step : ∀ p : {b // b ∈ B}, ∀ k : ℕ,
      ∃ q : {b // b ∈ B}, q.1 ⊂ p.1 ∧ ∀ x ∈ q.1, k < x := by
    intro p k
    obtain ⟨b, hbB, hsub, hgt⟩ := exists_base_strict_avoiding hU hB p.2 k
    exact ⟨⟨b, hbB⟩, hsub, hgt⟩
  choose next hnext using step
  obtain ⟨seq, hseq0, hseqsucc⟩ :
      ∃ seq : ℕ → {b // b ∈ B}, seq 0 = ⟨b₀, hb₀B⟩ ∧
        ∀ n, seq (n + 1) = next (seq n) (g (n + 1)) :=
    ⟨fun n => Nat.rec (motive := fun _ => {b // b ∈ B}) ⟨b₀, hb₀B⟩
      (fun n p => next p (g (n + 1))) n, rfl, fun _ => rfl⟩
  refine ⟨fun n => (seq n).1, fun n => (seq n).2, ?_, ?_⟩
  · intro n
    show (seq (n + 1)).1 ⊂ (seq n).1
    rw [hseqsucc n]
    exact (hnext (seq n) (g (n + 1))).1
  · intro n
    induction n with
    | zero =>
      show ∀ x ∈ (seq 0).1, g 0 < x
      rw [hseq0]
      exact hb₀gt
    | succ n _ =>
      show ∀ x ∈ (seq (n + 1)).1, g (n + 1) < x
      rw [hseqsucc n]
      exact (hnext (seq n) (g (n + 1))).2

/-- If `F` is infinite, `B` lies entirely above `k`, and
`|F ∖ B| ≤ n + 1`, then the `(n + 1)`-st element of `F` (counting
from `0`) exceeds `k`: otherwise `F` would have `n + 2` elements
`≤ k`, all outside `B`. -/
theorem lt_nth_succ {F B : Set ℕ} (hF : F.Infinite) {k n : ℕ}
    (hB : ∀ x ∈ B, k < x) (hcard : (F \ B).encard ≤ n + 1) :
    k < Nat.nth (· ∈ F) (n + 1) := by
  by_contra hle
  push Not at hle
  have hmono : Monotone (Nat.nth (· ∈ F)) :=
    (Nat.nth_strictMono (by simpa using hF)).monotone
  have hsub : (Nat.nth (· ∈ F)) '' Set.Iic (n + 1) ⊆ F \ B := by
    rintro y ⟨i, hi, rfl⟩
    have hmem : Nat.nth (· ∈ F) i ∈ F :=
      Nat.nth_mem_of_infinite (by simpa using hF) i
    refine ⟨hmem, fun hBin => ?_⟩
    have hle' : Nat.nth (· ∈ F) i ≤ k :=
      le_trans (hmono hi) hle
    exact absurd (hB _ hBin) (not_lt.mpr hle')
  have hencard : ((Nat.nth (· ∈ F)) '' Set.Iic (n + 1)).encard
      = ((n + 2 : ℕ) : ℕ∞) := by
    rw [Set.InjOn.encard_image
      ((Nat.nth_strictMono (by simpa using hF)).injective.injOn)]
    simp only [← Finset.coe_Iic, Set.encard_coe_eq_coe_finsetCard,
      Nat.card_Iic]
  have hle2 : ((n + 2 : ℕ) : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) := by
    calc ((n + 2 : ℕ) : ℕ∞)
        = ((Nat.nth (· ∈ F)) '' Set.Iic (n + 1)).encard := hencard.symm
      _ ≤ (F \ B).encard := Set.encard_le_encard hsub
      _ ≤ n + 1 := hcard
      _ = ((n + 1 : ℕ) : ℕ∞) := by norm_cast
  have : n + 2 ≤ n + 1 := by exact_mod_cast hle2
  omega

/-- **§1 of the paper**: any family selecting for a base of a free
ultrafilter has size at least `𝔡`.  The shifted enumerations of its
members dominate every `g : ω → ω` pointwise. -/
theorem dominatingNumber_le_mk_selecting (hU : IsFree U)
    (hB : IsBase U B) (hℱ : IsSelecting B ℱ) :
    dominatingNumber ≤ Cardinal.mk ℱ := by
  apply csInf_le ⟨0, fun _ _ => bot_le⟩
  refine ⟨(fun F => fun n => Nat.nth (· ∈ F) (n + 1)) '' ℱ, ?_,
    Cardinal.mk_image_le⟩
  intro g
  obtain ⟨Bseq, hBseqB, hBseqdec, hBseqgt⟩ :=
    exists_chain_avoiding hU hB g
  obtain ⟨F, hFℱ, hFcard⟩ := hℱ.2 Bseq hBseqB hBseqdec
  refine ⟨fun n => Nat.nth (· ∈ F) (n + 1), ⟨F, hFℱ, rfl⟩,
    Filter.Eventually.of_forall fun n => ?_⟩
  exact le_of_lt (lt_nth_succ (hℱ.1 F hFℱ) (hBseqgt n) (hFcard n))

end UltrafilterSelecting
