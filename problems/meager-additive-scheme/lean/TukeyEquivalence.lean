import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Choose

/-!
# Cardona–Mejía–Rivera-Madrid, Question 3.10

Source: *Directed schemes of ideals and cardinal characteristics, I:
the meager additive ideal*, arXiv:2512.00235v3. We give a Tukey connection
in each direction between the ideals in Definition 3.3, with no assumption
on the original interval partitions. The key common-index containment lemma
is proved directly by rewriting binary sequences, rather than taken as an
assumption from Main Lemma 3.6.
-/

namespace MeagerAdditiveScheme

open Set

structure IntervalPartition where
  cut : ℕ → ℕ
  zero : cut 0 = 0
  strictMono : StrictMono cut

def IntervalPartition.block (I : IntervalPartition) (n : ℕ) : Set ℕ :=
  Ico (I.cut n) (I.cut (n+1))

theorem cut_ge (I : IntervalPartition) (n : ℕ) : n ≤ I.cut n :=
  I.strictMono.le_apply

theorem start_mem (I : IntervalPartition) (n : ℕ) : I.cut n ∈ I.block n :=
  ⟨le_rfl,I.strictMono (Nat.lt_succ_self n)⟩

theorem block_cover (I : IntervalPartition) (m : ℕ) : ∃ n, m ∈ I.block n := by
  induction m with
  | zero =>
    exact ⟨0,by simpa only [I.zero] using start_mem I 0⟩
  | succ m ih =>
    obtain ⟨n,hm⟩ := ih
    change I.cut n ≤ m ∧ m < I.cut (n+1) at hm
    by_cases h : m+1 < I.cut (n+1)
    · exact ⟨n,le_trans hm.1 (Nat.le_succ m),h⟩
    · have he : m+1 = I.cut (n+1) := by omega
      refine ⟨n+1,?_⟩
      rw [he]
      exact start_mem I (n+1)

theorem block_unique (I : IntervalPartition) {m n k : ℕ}
    (hn : m ∈ I.block n) (hk : m ∈ I.block k) : n = k := by
  change I.cut n ≤ m ∧ m < I.cut (n+1) at hn
  change I.cut k ≤ m ∧ m < I.cut (k+1) at hk
  rcases lt_trichotomy n k with h | h | h
  · have hh : I.cut (n+1) ≤ I.cut k := I.strictMono.monotone (Nat.succ_le_of_lt h)
    omega
  · exact h
  · have hh : I.cut (k+1) ≤ I.cut n := I.strictMono.monotone (Nat.succ_le_of_lt h)
    omega

noncomputable def blockIndex (I : IntervalPartition) (m : ℕ) : ℕ :=
  (block_cover I m).choose

theorem mem_index (I : IntervalPartition) (m : ℕ) : m ∈ I.block (blockIndex I m) :=
  (block_cover I m).choose_spec

theorem blockIndex_eq (I : IntervalPartition) {m n : ℕ} (h : m ∈ I.block n) :
    blockIndex I m = n := block_unique I (mem_index I m) h

/-- Each fine block is wholly included in a coarse block. Together with the
coverage and disjointness of interval partitions, this is exact coarsening. -/
def Coarsens (I J : IntervalPartition) : Prop :=
  ∀ k, ∃ n, I.block k ⊆ J.block n

theorem fine_block_in_coarse {I J : IntervalPartition} (h : Coarsens I J)
    {m n : ℕ} (hm : m ∈ J.block n) : I.block (blockIndex I m) ⊆ J.block n := by
  obtain ⟨k,hk⟩ := h (blockIndex I m)
  have he := block_unique J (hk (mem_index I m)) hm
  simpa [he] using hk

abbrev RealCode := ℕ → Bool

def Match (I J : IntervalPartition) (y x : RealCode) (n : ℕ) : Prop :=
  ∃ k, I.block k ⊆ J.block n ∧ Set.EqOn x y (I.block k)

/-- Source Definition 3.3. -/
def Basic (I J : IntervalPartition) (y : RealCode) : Set RealCode :=
  {x | ∃ N, ∀ n ≥ N, Match I J y x n}

def singleton : IntervalPartition where
  cut := id
  zero := rfl
  strictMono := strictMono_id

theorem singleton_block (k : ℕ) : singleton.block k = {k} := by
  ext m
  change (k ≤ m ∧ m < k+1) ↔ m = k
  omega

def PointMatch (J : IntervalPartition) (y x : RealCode) (n : ℕ) : Prop :=
  ∃ m ∈ J.block n, x m = y m

def PointBasic (J : IntervalPartition) (y : RealCode) : Set RealCode :=
  {x | ∃ N, ∀ n ≥ N, PointMatch J y x n}

theorem singleton_basic (J : IntervalPartition) (y : RealCode) :
    Basic singleton J y = PointBasic J y := by
  ext x
  show (∃ N, ∀ n ≥ N, Match singleton J y x n) ↔
    (∃ N, ∀ n ≥ N, PointMatch J y x n)
  simp only [Match, PointMatch, singleton_block, Set.singleton_subset_iff,
    Set.eqOn_singleton]

/-- A shared, exact coarsening. Each target block contains a source block
whose index is at least the target index. -/
def coarseningIndex (I J : IntervalPartition) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (coarseningIndex I J n + 1)
      (J.cut (I.cut (coarseningIndex I J n) + 1))

theorem coarseningIndex_strict (I J : IntervalPartition) :
    StrictMono (coarseningIndex I J) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

def indexPartition (I J : IntervalPartition) : IntervalPartition :=
  ⟨coarseningIndex I J,rfl,coarseningIndex_strict I J⟩

def commonCoarse (I J : IntervalPartition) : IntervalPartition where
  cut n := I.cut (coarseningIndex I J n)
  zero := I.zero
  strictMono := I.strictMono.comp (coarseningIndex_strict I J)

theorem commonCoarse_coarsens (I J : IntervalPartition) : Coarsens I (commonCoarse I J) := by
  intro k
  obtain ⟨n,hn⟩ := block_cover (indexPartition I J) k
  change coarseningIndex I J n ≤ k ∧ k < coarseningIndex I J (n+1) at hn
  refine ⟨n,?_⟩
  intro m hm
  change I.cut k ≤ m ∧ m < I.cut (k+1) at hm
  change I.cut (coarseningIndex I J n) ≤ m ∧ m < I.cut (coarseningIndex I J (n+1))
  exact ⟨le_trans (I.strictMono.monotone hn.1) hm.1,
    lt_of_lt_of_le hm.2 (I.strictMono.monotone (Nat.succ_le_of_lt hn.2))⟩

theorem commonCoarse_covers_source (I J : IntervalPartition) (n : ℕ) :
    ∃ j ≥ n, J.block j ⊆ (commonCoarse I J).block n := by
  let j := I.cut (coarseningIndex I J n)
  have hj : n ≤ j := le_trans (cut_ge (indexPartition I J) n) (cut_ge I _)
  refine ⟨j,hj,?_⟩
  intro m hm
  change J.cut j ≤ m ∧ m < J.cut (j+1) at hm
  change j ≤ m ∧ m < I.cut (coarseningIndex I J (n+1))
  refine ⟨le_trans (cut_ge J j) hm.1,lt_of_lt_of_le hm.2 ?_⟩
  exact le_trans (le_max_right _ _) (cut_ge I _)

theorem basic_enlarge (B J K : IntervalPartition) (y : RealCode)
    (h : ∀ n, ∃ j ≥ n, J.block j ⊆ K.block n) :
    Basic B J y ⊆ Basic B K y := by
  rintro x ⟨N,hN⟩
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨j,hj,hjk⟩ := h n
  obtain ⟨k,hk,he⟩ := hN j (le_trans hn hj)
  exact ⟨k,Subset.trans hk hjk,he⟩

/-- Common-coarsening inclusion equivalence. In the forward direction start
with a point-match code and change each fine block to the source pattern
whenever it has any matching point. A whole-block match to the target then
implies a point match of the original code. -/
theorem inclusion_to_point {I J K : IntervalPartition} (hJ : Coarsens I J)
    {y z : RealCode} (h : Basic I J y ⊆ Basic I K z) :
    PointBasic J y ⊆ PointBasic K z := by
  classical
  rintro x ⟨N,hN⟩
  let x' : RealCode := fun m =>
    if ∃ u ∈ I.block (blockIndex I m), x u = y u then y m else x m
  have hx' : x' ∈ Basic I J y := by
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨m,hm,he⟩ := hN n hn
    let k := blockIndex I m
    refine ⟨k,fine_block_in_coarse hJ hm,?_⟩
    intro u hu
    have ei : blockIndex I u = k := blockIndex_eq I hu
    dsimp [x']
    rw [ei,ite_eq_left ⟨m,mem_index I m,he⟩]
  obtain ⟨N',hN'⟩ := h hx'
  refine ⟨N',?_⟩
  intro n hn
  obtain ⟨k,hk,he⟩ := hN' n hn
  by_cases hm : ∃ m ∈ I.block k, x m = y m
  · obtain ⟨m,hm,hxy⟩ := hm
    have hmk : blockIndex I m = k := blockIndex_eq I hm
    have hxz := he hm
    dsimp [x'] at hxz
    rw [hmk,ite_eq_left ⟨m,hm,hxy⟩] at hxz
    exact ⟨m,hk hm,hxy.trans hxz⟩
  · let m := I.cut k
    have hmb : m ∈ I.block k := start_mem I k
    have hmk : blockIndex I m = k := blockIndex_eq I hmb
    have hxz := he hmb
    dsimp [x'] at hxz
    rw [hmk,ite_eq_right hm] at hxz
    exact ⟨m,hk hmb,hxz⟩

/-- Reverse direction: change a code to the pointwise complement of the
target pattern on every target block failing to have a whole-block match.
Each original source-block match still provides a point match, since a
fine block in a failing target block must contain a disagreement. -/
theorem inclusion_from_point {I J K : IntervalPartition} (hK : Coarsens I K)
    {y z : RealCode} (h : PointBasic J y ⊆ PointBasic K z) :
    Basic I J y ⊆ Basic I K z := by
  classical
  rintro x ⟨N,hN⟩
  let x' : RealCode := fun m =>
    if Match I K z x (blockIndex K m) then x m else !z m
  have hx' : x' ∈ PointBasic J y := by
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨k,hk,he⟩ := hN n hn
    obtain ⟨l,hl⟩ := hK k
    by_cases hh : Match I K z x l
    · let m := I.cut k
      have hm : m ∈ I.block k := start_mem I k
      have hml : blockIndex K m = l := blockIndex_eq K (hl hm)
      refine ⟨m,hk hm,?_⟩
      dsimp [x']
      rw [hml,ite_eq_left hh]
      exact he hm
    · have hbad : ¬ Set.EqOn x z (I.block k) := fun hh' => hh ⟨k,hl,hh'⟩
      have he' : ∃ m ∈ I.block k, x m ≠ z m := by
        by_contra! hb
        exact hbad hb
      obtain ⟨m,hm,hxz⟩ := he'
      have hml : blockIndex K m = l := blockIndex_eq K (hl hm)
      have hxy := he hm
      refine ⟨m,hk hm,?_⟩
      dsimp [x']
      rw [hml,ite_eq_right hh,← hxy]
      cases hxm : x m <;> cases hzm : z m <;> simp_all
  obtain ⟨N',hN'⟩ := h hx'
  refine ⟨N',?_⟩
  intro n hn
  obtain ⟨m,hm,he⟩ := hN' n hn
  by_contra hh
  have hmn := blockIndex_eq K hm
  dsimp [x'] at he
  rw [hmn,ite_eq_right hh] at he
  cases hzm : z m <;> simp [hzm] at he

theorem inclusion_equiv {I J K : IntervalPartition} (hJ : Coarsens I J)
    (hK : Coarsens I K) (y z : RealCode) :
    (Basic I J y ⊆ Basic I K z) ↔
    (Basic singleton J y ⊆ Basic singleton K z) := by
  rw [singleton_basic,singleton_basic]
  exact ⟨inclusion_to_point hJ,inclusion_from_point hK⟩

/-- Exactly the family of subsets in source Definition 3.3. -/
def Scheme (I : IntervalPartition) : Set (Set RealCode) :=
  {A | ∃ J y, A ⊆ Basic I J y}

abbrev Carrier (I : IntervalPartition) := ↥(Scheme I)

def TukeyLE (I J : IntervalPartition) : Prop :=
  ∃ f : Carrier I → Carrier J, ∃ g : Carrier J → Carrier I,
    ∀ a b, b.val ⊇ (f a).val → a.val ⊆ (g b).val

def TukeyEquivalent (I J : IntervalPartition) : Prop :=
  TukeyLE I J ∧ TukeyLE J I

theorem tukey_trans {I J K : IntervalPartition} (h : TukeyLE I J) (h' : TukeyLE J K) :
    TukeyLE I K := by
  obtain ⟨f,g,hfg⟩ := h
  obtain ⟨f',g',hfg'⟩ := h'
  exact ⟨f' ∘ f,g ∘ g',fun a b hb => hfg a (g' b) (hfg' (f a) b hb)⟩

theorem common_cover (C I : IntervalPartition) (a : Carrier I) :
    ∃ J y, Coarsens C J ∧ a.val ⊆ Basic I J y := by
  obtain ⟨J,y,h⟩ := a.property
  refine ⟨commonCoarse C J,y,commonCoarse_coarsens C J,?_⟩
  exact Subset.trans h (basic_enlarge I J _ y (commonCoarse_covers_source C J))

/-- Abstract common-cofinal-family proof, producing the two functions in
the source definition of a Tukey connection on the actual set families. -/
theorem tukey_from_common (C I J : IntervalPartition)
    (h : ∀ P Q, Coarsens C P → Coarsens C Q → ∀ y z,
      Basic J P y ⊆ Basic J Q z → Basic I P y ⊆ Basic I Q z) :
    TukeyLE I J := by
  classical
  choose P y hP hp using common_cover C I
  choose Q z hQ hq using common_cover C J
  let f : Carrier I → Carrier J := fun a =>
    ⟨Basic J (P a) (y a),⟨P a,y a,Subset.rfl⟩⟩
  let g : Carrier J → Carrier I := fun b =>
    ⟨Basic I (Q b) (z b),⟨Q b,z b,Subset.rfl⟩⟩
  refine ⟨f,g,?_⟩
  intro a b hab
  change Basic J (P a) (y a) ⊆ b.val at hab
  change a.val ⊆ Basic I (Q b) (z b)
  exact Subset.trans (hp a) (h _ _ (hP a) (hQ b) _ _ (Subset.trans hab (hq b)))

theorem equivalent_singleton (I : IntervalPartition) : TukeyEquivalent I singleton := by
  constructor
  · apply tukey_from_common I
    intro P Q hP hQ y z
    exact (inclusion_equiv hP hQ y z).mpr
  · apply tukey_from_common I
    intro P Q hP hQ y z
    exact (inclusion_equiv hP hQ y z).mp

/-- Stronger affirmative answer to Q3.10: no comparison of interval
partitions is required. -/
theorem question_3_10 (I J : IntervalPartition) : TukeyLE J I :=
  tukey_trans (equivalent_singleton J).1 (equivalent_singleton I).2

/-- The source's interval partition relation `I ⊑ J`: all sufficiently
late J-blocks contain an entire I-block. -/
def EventuallyContains (I J : IntervalPartition) : Prop :=
  ∃ N, ∀ n ≥ N, ∃ k, I.block k ⊆ J.block n

/-- The original question's literal implication. -/
theorem question_3_10_as_stated (I J : IntervalPartition)
    (_h : EventuallyContains I J) : TukeyLE J I :=
  question_3_10 I J

theorem all_equivalent (I J : IntervalPartition) : TukeyEquivalent I J :=
  ⟨question_3_10 J I,question_3_10 I J⟩

#print axioms commonCoarse_coarsens
#print axioms inclusion_equiv
#print axioms equivalent_singleton
#print axioms question_3_10
#print axioms question_3_10_as_stated
#print axioms all_equivalent

end MeagerAdditiveScheme
