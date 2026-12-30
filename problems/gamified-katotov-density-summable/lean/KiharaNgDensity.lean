import KiharaNgPIdeal
import Mathlib.Topology.Instances.Real.Lemmas

namespace KiharaNg
open Set Classical Filter

noncomputable def below (A : Set ℕ) (n : ℕ) : Finset ℕ := (Finset.range n).filter (· ∈ A)
noncomputable def countBelow (A : Set ℕ) (n : ℕ) : ℕ := (below A n).card

@[simp] theorem mem_below {A : Set ℕ} {n x : ℕ} : x ∈ below A n ↔ x<n ∧ x∈A := by
  simp [below]

theorem count_mono {A B : Set ℕ} (h : A⊆B) (n : ℕ) : countBelow A n ≤ countBelow B n :=
  Finset.card_le_card (fun _x hx => mem_below.mpr ⟨(mem_below.mp hx).1,h (mem_below.mp hx).2⟩)

theorem count_range (A : Set ℕ) (n : ℕ) : countBelow A n ≤ n := by
  unfold countBelow
  simpa [below] using Finset.card_le_card (Finset.filter_subset (fun x => x∈A) (Finset.range n))

theorem below_union (A B : Set ℕ) (n : ℕ) : below (A∪B) n = below A n ∪ below B n := by
  ext x
  simp only [mem_below,mem_union,Finset.mem_union]
  tauto

theorem count_union_le (A B : Set ℕ) (n : ℕ) : countBelow (A∪B) n ≤ countBelow A n + countBelow B n := by
  unfold countBelow
  rw [below_union]
  exact Finset.card_union_le _ _

theorem below_univ (n : ℕ) : below univ n = Finset.range n := by
  ext x
  simp

theorem count_univ (n : ℕ) : countBelow univ n = n := by simp [countBelow,below_univ]

def ZeroDensity (A : Set ℕ) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, k*countBelow A n ≤ n

/-- The integral test is exactly the standard asymptotic-density zero definition. -/
theorem zeroDensity_iff_tendsto (A : Set ℕ) : ZeroDensity A ↔
    Tendsto (fun n : ℕ => (countBelow A n : ℝ) / n) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
    have hkpos : (0 : ℝ) < k := lt_trans (by positivity) hk
    obtain ⟨N,hN⟩ := h k
    refine ⟨max N 1,fun n hn => ?_⟩
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hn))
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
    have hh : (k : ℝ)*countBelow A n ≤ n := by exact_mod_cast hN n ((le_max_left _ _).trans hn)
    apply (div_lt_iff₀ hnpos).2
    have h' : 1 < (k:ℝ)*ε := by
      have := (div_lt_iff₀ hε).1 hk
      nlinarith
    nlinarith [mul_pos hnpos (sub_pos.mpr h')]
  · intro h k
    by_cases hk : k=0
    · simp [hk]
    have hkpos : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    obtain ⟨N,hN⟩ := h (1/k) (by positivity)
    refine ⟨max N 1,fun n hn => ?_⟩
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hn))
    have hh := hN n ((le_max_left _ _).trans hn)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hh
    have hh' := (div_lt_iff₀ hnpos).1 hh
    have hh'' := (lt_div_iff₀ hkpos).1 (show (countBelow A n : ℝ) / n < 1/k from hh)
    have hh''' : (k:ℝ)*countBelow A n ≤ n := by
      rw [div_mul_eq_mul_div,div_lt_iff₀ hnpos] at hh''
      nlinarith
    exact_mod_cast hh'''

theorem zero_finite {A : Set ℕ} (hA : A.Finite) : ZeroDensity A := by
  intro k
  refine ⟨k*hA.toFinset.card,fun n hn => le_trans (Nat.mul_le_mul_left _ ?_) hn⟩
  apply Finset.card_le_card
  intro x hx
  simpa using (mem_below.mp hx).2

theorem zero_mono {A B : Set ℕ} (hAB : A⊆B) (hB : ZeroDensity B) : ZeroDensity A := by
  intro k
  obtain ⟨N,hN⟩ := hB k
  exact ⟨N,fun n hn => (Nat.mul_le_mul_left _ (count_mono hAB n)).trans (hN n hn)⟩

theorem zero_union {A B : Set ℕ} (hA : ZeroDensity A) (hB : ZeroDensity B) : ZeroDensity (A∪B) := by
  intro k
  obtain ⟨NA,hNA⟩ := hA (2*k)
  obtain ⟨NB,hNB⟩ := hB (2*k)
  refine ⟨max NA NB,fun n hn => ?_⟩
  have h1 := hNA n ((le_max_left _ _).trans hn)
  have h2 := hNB n ((le_max_right _ _).trans hn)
  have h3 := Nat.mul_le_mul_left k (count_union_le A B n)
  simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul] at h1 h2 h3
  omega

theorem not_zero_univ : ¬ ZeroDensity univ := by
  intro h
  obtain ⟨N,hN⟩ := h 2
  specialize hN (N+1) (by omega)
  rw [count_univ] at hN
  omega

noncomputable def densityIdeal : IdealOn ℕ where
  small := ZeroDensity
  finite := zero_finite
  mono := zero_mono
  union := zero_union
  proper := not_zero_univ

def initUnion (H : ℕ → Set ℕ) : ℕ → Set ℕ
  | 0 => H 0
  | n+1 => initUnion H n ∪ H (n+1)

theorem initUnion_spec (H : ℕ → Set ℕ) (n : ℕ) : initUnion H n = ⋃ i : {i : ℕ // i≤n}, H i := by
  induction n with
  | zero =>
    ext x
    simp only [initUnion,mem_iUnion,Subtype.exists]
    constructor
    · exact fun hx => ⟨0,le_rfl,hx⟩
    · rintro ⟨i,hi,hx⟩
      rwa [show i=0 by omega] at hx
  | succ n ih =>
    rw [initUnion,ih]
    ext x
    simp only [mem_union,mem_iUnion,Subtype.exists]
    constructor
    · rintro (⟨i,hi,hx⟩|hx)
      · exact ⟨i,by omega,hx⟩
      · exact ⟨n+1,le_rfl,hx⟩
    · rintro ⟨i,hi,hx⟩
      by_cases h : i≤n
      · exact Or.inl ⟨i,h,hx⟩
      · exact Or.inr ((show i=n+1 by omega) ▸ hx)

theorem initUnion_zero {H : ℕ→Set ℕ} (hH : ∀ n, ZeroDensity (H n)) (n : ℕ) : ZeroDensity (initUnion H n) := by
  induction n with
  | zero => exact hH 0
  | succ n ih => exact zero_union ih (hH _)

theorem density_pIdeal : IsPIdeal densityIdeal := by
  classical
  intro H hH
  have hzero : ∀ n, ZeroDensity (H n) := hH
  choose L hL using fun n => initUnion_zero hzero n n
  let N : ℕ→ℕ := fun n => max n (L n)
  let A : Set ℕ := ⋃ i : ℕ, H i ∩ {x | N i ≤ x}
  refine ⟨A,?_,?_⟩
  · change ZeroDensity A
    intro k
    refine ⟨N k,fun n hn => ?_⟩
    let m := Nat.findGreatest (fun i => N i ≤ n) n
    have hkn : k≤n := (le_max_left _ _).trans hn
    have hkm : k≤m := Nat.le_findGreatest hkn hn
    have hmn : N m ≤ n := Nat.findGreatest_spec (P:=fun i => N i ≤ n) hkn hn
    have hsub : below A n ⊆ below (initUnion H m) n := by
      intro x hx
      obtain ⟨hxn,hxA⟩ := mem_below.mp hx
      obtain ⟨i,hi,hNi⟩ := mem_iUnion.mp hxA
      have hiN : N i≤n := hNi.trans hxn.le
      have hin : i≤n := (le_max_left _ _).trans hiN
      have him : i≤m := Nat.le_findGreatest hin hiN
      apply mem_below.mpr
      refine ⟨hxn,?_⟩
      rw [initUnion_spec]
      exact mem_iUnion.mpr ⟨⟨i,him⟩,hi⟩
    have hcount : countBelow A n ≤ countBelow (initUnion H m) n := Finset.card_le_card hsub
    exact (Nat.mul_le_mul hkm hcount).trans (hL m n ((le_max_right _ _).trans hmn))
  · intro n
    apply (Set.finite_lt_nat (N n)).subset
    intro x hx
    change x < N n
    by_contra! h
    exact hx.2 (mem_iUnion.mpr ⟨n,hx.1,h⟩)

end KiharaNg

#print axioms KiharaNg.density_pIdeal
