import Mathlib.Data.Nat.Count
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Compactness.Bases
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Choose

set_option maxHeartbeats 1000000

namespace DensityThinning
open Set
noncomputable section
local instance (p : ℕ → Prop) : DecidablePred p := Classical.decPred p

def count (A : Set ℕ) (n : ℕ) : ℕ := Nat.count (· ∈ A) n

def Small (A : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, (count A n : ℝ) ≤ ε * n

/-- Positive upper asymptotic density, written in the quantifier form rather than
through limsup. This is exactly the complement of the usual density-zero ideal. -/
def Positive (A : Set ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N, δ * n ≤ (count A n : ℝ)

theorem not_small_iff_positive (A : Set ℕ) : ¬ Small A ↔ Positive A := by
  constructor
  · intro h
    unfold Small at h
    push Not at h
    obtain ⟨δ,hp,hq⟩ := h
    exact ⟨δ,hp,fun N => by
      obtain ⟨n,hn,hh⟩ := hq N
      exact ⟨n,hn,hh.le⟩⟩
  · rintro ⟨δ,hδ,h⟩ hs
    obtain ⟨N,hN⟩ := hs (δ/2) (by positivity)
    obtain ⟨n,hn,hh⟩ := h (N+1)
    have hnn : N ≤ n := by omega
    have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h' := hN n hnn
    nlinarith

theorem count_le (A : Set ℕ) (n : ℕ) : count A n ≤ n := Nat.count_le _

theorem count_mono {A B : Set ℕ} (h : A ⊆ B) (n : ℕ) :
    count A n ≤ count B n := Nat.count_mono_left (fun _ _ hx => h hx)

theorem count_union (A B : Set ℕ) (n : ℕ) :
    count (A ∪ B) n ≤ count A n + count B n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    simp only [count, Nat.count_succ] at ih ⊢
    by_cases ha : n ∈ A <;> by_cases hb : n ∈ B <;>
      simp_all [Set.mem_union] <;> omega

theorem small_mono {A B : Set ℕ} (h : A ⊆ B) (hb : Small B) : Small A := by
  intro ε hε
  obtain ⟨N,hN⟩ := hb ε hε
  exact ⟨N,fun n hn => le_trans (by exact_mod_cast count_mono h n) (hN n hn)⟩

theorem small_union {A B : Set ℕ} (ha : Small A) (hb : Small B) : Small (A ∪ B) := by
  intro ε hε
  obtain ⟨N,hN⟩ := ha (ε/2) (by positivity)
  obtain ⟨M,hM⟩ := hb (ε/2) (by positivity)
  refine ⟨max N M,fun n hn => ?_⟩
  have h1 := hN n (le_trans (le_max_left _ _) hn)
  have h2 := hM n (le_trans (le_max_right _ _) hn)
  have h3 : (count (A ∪ B) n : ℝ) ≤ (count A n : ℝ) + count B n := by
    exact_mod_cast count_union A B n
  linarith

theorem small_finite {A : Set ℕ} (h : A.Finite) : Small A := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt ((h.toFinset.card : ℝ)/ε)
  refine ⟨N,fun n hn => ?_⟩
  have h1 : count A n ≤ h.toFinset.card := Nat.count_le_card h n
  have h2 : (h.toFinset.card : ℝ) ≤ ε * n := by
    have h3 : (N : ℝ) ≤ n := by exact_mod_cast hn
    calc
      _ = ε * ((h.toFinset.card : ℝ)/ε) := by field_simp
      _ ≤ ε * n := mul_le_mul_of_nonneg_left (le_trans hN.le h3) hε.le
  exact le_trans (by exact_mod_cast h1) h2

theorem not_small_univ : ¬ Small (univ : Set ℕ) := by
  intro h
  obtain ⟨N,hN⟩ := h (1/2) (by norm_num)
  have h' := hN (N+1) (by omega)
  have hn : count (univ : Set ℕ) (N+1) = N+1 := by simp [count]
  rw [hn] at h'
  push_cast at h'
  linarith

def thin (A : Set ℕ) (d : ℕ) : Set ℕ :=
  {k | k ∈ A ∧ d ∣ count A (k+1)}

theorem count_thin (A : Set ℕ) (d : ℕ) (_hd : 0 < d) (n : ℕ) :
    count (thin A d) n = count A n / d := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    change Nat.count (· ∈ thin A d) (n+1) = _
    rw [Nat.count_succ]
    change count (thin A d) n + (if n ∈ thin A d then 1 else 0) = _
    rw [ih]
    by_cases ha : n ∈ A
    · have h : count A (n+1) = count A n + 1 := by simp [count,Nat.count_succ,ha]
      rw [h]
      simp only [thin,mem_ofPred_eq,ha,true_and,h,Nat.succ_div]
    · have h : count A (n+1) = count A n := by simp [count,Nat.count_succ,ha]
      simp [thin,ha,h]

theorem thin_subset (A : Set ℕ) (d : ℕ) : thin A d ⊆ A := fun _ h => h.1

theorem thin_bound (A : Set ℕ) (d : ℕ) (hd : 0 < d) (n : ℕ) :
    (count (thin A d) n : ℝ) ≤ (n : ℝ)/d := by
  rw [count_thin A d hd]
  apply (le_div_iff₀ (by exact_mod_cast hd)).2
  exact_mod_cast le_trans (Nat.div_mul_le_self (count A n) d) (count_le A n)

theorem thin_positive {A : Set ℕ} (ha : ¬ Small A) (d : ℕ) (hd : 0 < d) :
    ¬ Small (thin A d) := by
  intro h
  apply ha
  intro ε hε
  obtain ⟨N,hN⟩ := h (ε/(2*d)) (by positivity)
  obtain ⟨M,hM⟩ := exists_nat_gt (2*(d:ℝ)/ε)
  refine ⟨max N M,fun n hn => ?_⟩
  have h1 := hN n (le_trans (le_max_left _ _) hn)
  rw [count_thin A d hd] at h1
  have h2 : (count A n : ℝ) ≤ (count A n / d : ℕ) * (d : ℝ) + d := by
    exact_mod_cast (show count A n ≤ count A n / d * d + d by
      have hmod := Nat.mod_add_div (count A n) d
      rw [Nat.mul_comm d] at hmod
      have := Nat.mod_lt (count A n) hd
      omega)
  have h3 : (d : ℝ) ≤ ε*n/2 := by
    have hm : (M:ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right N M) hn
    have := (div_le_iff₀ hε).mp (le_trans hM.le hm)
    linarith
  have h5 : (count A n / d : ℕ) * (d:ℝ) ≤ ε*n/2 := by
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    calc
      _ ≤ (ε/(2*d) * n) * d := mul_le_mul_of_nonneg_right h1 hd'.le
      _ = _ := by field_simp
  linarith

def rows (U : ℕ → Set ℕ) (j : ℕ) : Set ℕ := thin (U j) (2^(j+1))

theorem row_count (U : ℕ → Set ℕ) (j n : ℕ) :
    (count (rows U j) n : ℝ) ≤ (n : ℝ) * (1/2 : ℝ)^(j+1) := by
  have h := thin_bound (U j) (2^(j+1)) (by positivity) n
  unfold rows
  push_cast at h
  rw [div_pow]
  simpa [div_eq_mul_inv, inv_pow] using h

def window (U : ℕ → Set ℕ) (m l : ℕ) : Set ℕ :=
  ⋃ j ∈ Ico m (m+l), rows U j

theorem window_succ (U : ℕ → Set ℕ) (m l : ℕ) :
    window U m (l+1) = window U m l ∪ rows U (m+l) := by
  ext x
  simp only [window,mem_iUnion,mem_Ico,mem_union]
  constructor
  · rintro ⟨j,⟨hj,hj'⟩,hx⟩
    by_cases h : j = m+l
    · exact Or.inr (h ▸ hx)
    · exact Or.inl ⟨j,⟨hj,by omega⟩,hx⟩
  · rintro (⟨j,⟨hj,hj'⟩,hx⟩ | hx)
    · exact ⟨j,⟨hj,by omega⟩,hx⟩
    · exact ⟨m+l,⟨by omega,by omega⟩,hx⟩

theorem window_bound (U : ℕ → Set ℕ) (m l n : ℕ) :
    (count (window U m l) n : ℝ) ≤
      (n : ℝ) * ((1/2 : ℝ)^m - (1/2 : ℝ)^(m+l)) := by
  induction l with
  | zero => simp [window,count]
  | succ l ih =>
    rw [window_succ]
    have hc : (count (window U m l ∪ rows U (m+l)) n : ℝ) ≤
        (count (window U m l) n : ℝ) + count (rows U (m+l)) n := by
      exact_mod_cast count_union (window U m l) (rows U (m+l)) n
    have hr := row_count U (m+l) n
    rw [show m+(l+1) = m+l+1 by omega,pow_succ]
    rw [pow_succ] at hr
    linarith

theorem row_absent (U : ℕ → Set ℕ) {j k n : ℕ} (hj : n ≤ j) (hk : k < n) :
    k ∉ rows U j := by
  intro h
  have hp : j+1 < 2^(j+1) := by
    exact Nat.lt_two_pow_self
  have hn : count (U j) (k+1) < 2^(j+1) := by
    have := count_le (U j) (k+1)
    omega
  have hpos : 0 < count (U j) (k+1) := by
    have hmem := h.1
    unfold count
    rw [Nat.count_succ]
    simp [hmem]
  have hh := Nat.le_of_dvd hpos h.2
  omega

theorem tail_bound (U : ℕ → Set ℕ) (m n : ℕ) :
    (count (⋃ j ≥ m, rows U j) n : ℝ) ≤ (n : ℝ)*(1/2 : ℝ)^m := by
  have hc : count (⋃ j ≥ m, rows U j) n ≤ count (window U m n) n := by
    apply Nat.count_mono_left
    intro k hk h
    obtain ⟨j,hj'⟩ := mem_iUnion.mp h
    obtain ⟨hjm,hrow⟩ := mem_iUnion.mp hj'
    have hjn : j < n := by
      by_contra! he
      exact row_absent U he hk hrow
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨⟨hjm,by omega⟩,hrow⟩⟩
  have hb := window_bound U m n n
  have hc' : (count (⋃ j ≥ m, rows U j) n : ℝ) ≤ count (window U m n) n := by
    exact_mod_cast hc
  have hh : 0 ≤ (n:ℝ) * (1/2:ℝ)^(m+n) := by positivity
  linarith

theorem head_small (U : ℕ → Set ℕ) (V : Set ℕ) (h : ∀ j, Small (V ∩ U j)) (m : ℕ) :
    Small (V ∩ window U 0 m) := by
  induction m with
  | zero => simpa [window] using small_finite (A := ∅) finite_empty
  | succ m ih =>
    rw [window_succ,inter_union_distrib_left,zero_add]
    exact small_union ih (small_mono (A := V ∩ rows U m) (B := V ∩ U m) (fun _ hx => ⟨hx.1,hx.2.1⟩) (h m))

theorem thinning (U : ℕ → Set ℕ) (h : ∀ j, ¬ Small (U j)) :
    ∃ A : Set ℕ, (∀ j, ¬ Small (A ∩ U j)) ∧
      ∀ V : Set ℕ, (∀ j, Small (V ∩ U j)) → Small (A ∩ V) := by
  refine ⟨⋃ j, rows U j, ?_, ?_⟩
  · intro j hs
    have hp : ¬ Small (rows U j) := thin_positive (h j) (2^(j+1)) (by positivity)
    apply hp
    refine small_mono (A := rows U j) (B := (⋃ j, rows U j) ∩ U j) ?_ hs
    intro x hx
    exact ⟨mem_iUnion.mpr ⟨j,hx⟩,hx.1⟩
  · intro V hv ε hε
    obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε/2 by positivity) (show (1/2:ℝ) < 1 by norm_num)
    obtain ⟨N,hN⟩ := head_small U V hv m (ε/2) (by positivity)
    refine ⟨N,fun n hn => ?_⟩
    have hb : (⋃ j, rows U j) ∩ V ⊆ (V ∩ window U 0 m) ∪ (⋃ j ≥ m, rows U j) := by
      rintro x ⟨hx,hv'⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      by_cases hmj : j < m
      · exact Or.inl ⟨hv',mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨⟨Nat.zero_le _,by simpa using hmj⟩,hj⟩⟩⟩
      · exact Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨by omega,hj⟩⟩)
    have h1 : (count ((⋃ j, rows U j) ∩ V) n : ℝ) ≤
        count ((V ∩ window U 0 m) ∪ (⋃ j ≥ m, rows U j)) n := by
      exact_mod_cast count_mono hb n
    have h2 : (count ((V ∩ window U 0 m) ∪ (⋃ j ≥ m, rows U j)) n : ℝ) ≤
        count (V ∩ window U 0 m) n + (count (⋃ j ≥ m, rows U j) n : ℝ) := by
      exact_mod_cast count_union (V ∩ window U 0 m) (⋃ j ≥ m, rows U j) n
    have h3 := tail_bound U m n
    have h4 := mul_le_mul_of_nonneg_left hm.le (show 0 ≤ (n:ℝ) by positivity)
    have h5 := hN n hn
    linarith

#print axioms not_small_iff_positive
#print axioms thinning

end
end DensityThinning

/-!
Hart--van Mill P18, generic topological obstruction.
We use Mathlib's actual compact Hausdorff topology on Ultrafilter ℕ.
The ideal-avoiding and free-ultrafilter spaces carry their inherited
subspace topology. Every clopen is represented by membership of a
single subset of ℕ. A separate thinning proof supplies ThinProperty
for the density-zero ideal.
-/

open Set Filter Topology

namespace IdealRemainder

structure NatIdeal where
  small : Set ℕ → Prop
  downward : ∀ {A B : Set ℕ}, A ⊆ B → small B → small A
  union : ∀ {A B : Set ℕ}, small A → small B → small (A ∪ B)
  finite : ∀ {A : Set ℕ}, A.Finite → small A
  univ_not : ¬ small univ

def finIdeal : NatIdeal where
  small := Set.Finite
  downward := fun h hs => hs.subset h
  union := fun ha hb => ha.union hb
  finite := id
  univ_not := Set.infinite_univ.not_finite

/-- Closed subspace of ultrafilters which avoid the ideal. -/
def Avoid (I : NatIdeal) : Set (Ultrafilter ℕ) :=
  {u | ∀ A : Set ℕ, I.small A → A ∉ u}

abbrev Space (I : NatIdeal) := ↥(Avoid I)
abbrev Free := Space finIdeal

theorem avoid_fin_iff_not_principal (u : Ultrafilter ℕ) :
    u ∈ Avoid finIdeal ↔ ∀ n : ℕ, u ≠ pure n := by
  constructor
  · intro hu n he
    have hn : ({n} : Set ℕ) ∉ u := hu _ (finite_singleton _)
    apply hn
    rw [he]
    exact Ultrafilter.mem_pure.mpr (mem_singleton n)
  · intro hu A hfin ha
    obtain ⟨n, _, he⟩ := Ultrafilter.eq_pure_of_finite_mem hfin ha
    exact hu n he

theorem avoid_is_free (I : NatIdeal) (u : Space I) :
    (u.val : Ultrafilter ℕ) ∈ Avoid finIdeal :=
  fun A ha => u.property A (I.finite ha)

theorem avoid_closed (I : NatIdeal) : IsClosed (Avoid I) := by
  have he : Avoid I =
      ⋂ A : {A : Set ℕ // I.small A}, {u : Ultrafilter ℕ | A.valᶜ ∈ u} := by
    ext u
    simp only [Avoid, mem_ofPred_eq, mem_iInter, Ultrafilter.compl_mem_iff_notMem]
    exact ⟨fun h A => h A.val A.property, fun h A ha => h ⟨A, ha⟩⟩
  rw [he]
  exact isClosed_iInter (fun A => ultrafilter_isClosed_basic A.valᶜ)

instance (I : NatIdeal) : CompactSpace (Space I) :=
  isCompact_iff_compactSpace.mp (avoid_closed I).isCompact

/-- The clopen in the remainder cut out by a subset of the integers. -/
def basic (I : NatIdeal) (A : Set ℕ) : Set (Space I) :=
  {u | A ∈ u.val}

@[simp] theorem mem_basic {I : NatIdeal} {A : Set ℕ} {u : Space I} :
    u ∈ basic I A ↔ A ∈ u.val := Iff.rfl

theorem basic_clopen (I : NatIdeal) (A : Set ℕ) : IsClopen (basic I A) := by
  change IsClopen (Subtype.val ⁻¹' {u : Ultrafilter ℕ | A ∈ u})
  exact (show IsClopen {u : Ultrafilter ℕ | A ∈ u} from
    ⟨ultrafilter_isClosed_basic A, ultrafilter_isOpen_basic A⟩).preimage continuous_subtype_val

theorem basic_basis (I : NatIdeal) :
    TopologicalSpace.IsTopologicalBasis (range (basic I)) := by
  have hb := isTopologicalBasis_subtype (α := Ultrafilter ℕ)
    ultrafilterBasis_is_basis (fun u => u ∈ Avoid I)
  convert hb using 1
  ext S
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨{u : Ultrafilter ℕ | A ∈ u}, ⟨A, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨A, rfl⟩, rfl⟩
    exact ⟨A, rfl⟩

def dualFilter (I : NatIdeal) : Filter ℕ where
  sets := {A | I.small Aᶜ}
  univ_sets := by simpa using I.finite (A := ∅) finite_empty
  sets_of_superset := fun ha hab => I.downward (compl_subset_compl.mpr hab) ha
  inter_sets := by
    intro A B ha hb
    change I.small (A ∩ B)ᶜ
    rw [compl_inter]
    exact I.union ha hb

theorem mem_dualFilter {I : NatIdeal} {A : Set ℕ} :
    A ∈ dualFilter I ↔ I.small Aᶜ := Iff.rfl

/-- Every positive set has an ideal-avoiding ultrafilter containing it.
The proper filter used is the dual filter intersected with its
principal filter. This proves the quotient nonzero test, not merely
one direction. -/
theorem basic_nonempty_iff (I : NatIdeal) (A : Set ℕ) :
    (basic I A).Nonempty ↔ ¬ I.small A := by
  constructor
  · rintro ⟨u, hu⟩ hA
    exact u.property A hA hu
  · intro hA
    have : (dualFilter I ⊓ 𝓟 A).NeBot := by
      apply Filter.inf_principal_neBot_iff.mpr
      intro U hU
      by_contra hn
      have hsub : A ⊆ Uᶜ := by
        intro x hx hxu
        exact hn ⟨x, hxu, hx⟩
      exact hA (I.downward hsub (mem_dualFilter.mp hU))
    obtain ⟨u, hu⟩ := Filter.exists_ultrafilter_le (dualFilter I ⊓ 𝓟 A)
    have havo : u ∈ Avoid I := by
      intro B hB
      apply Ultrafilter.compl_mem_iff_notMem.mp
      have hmem : Bᶜ ∈ dualFilter I := mem_dualFilter.mpr (by simpa using hB)
      exact (hu.trans inf_le_left) hmem
    refine ⟨⟨u, havo⟩, ?_⟩
    exact (hu.trans inf_le_right) (Filter.mem_principal_self A)

theorem basic_empty_iff (I : NatIdeal) (A : Set ℕ) :
    basic I A = ∅ ↔ I.small A := by
  rw [← Set.not_nonempty_iff_eq_empty, basic_nonempty_iff, not_not]

theorem basic_inter (I : NatIdeal) (A B : Set ℕ) :
    basic I (A ∩ B) = basic I A ∩ basic I B := by
  ext u
  exact Filter.inter_mem_iff (f := u.val.toFilter)

/-- Every clopen in the ideal-avoiding subspace is a single basic
clopen: compactness gives a finite cover, and an ultrafilter converts
a finite union of sets into a finite disjunction of membership. -/
theorem clopen_rep (I : NatIdeal) (U : Set (Space I)) (hU : IsClopen U) :
    ∃ A : Set ℕ, U = basic I A := by
  obtain ⟨s, hs, he⟩ := eq_finite_iUnion_of_isTopologicalBasis_of_isCompact_open
    (basic I) (basic_basis I) U hU.1.isCompact hU.2
  refine ⟨⋃₀ s, ?_⟩
  rw [he]
  ext u
  simp only [mem_iUnion, mem_basic, exists_prop]
  exact (Ultrafilter.finite_sUnion_mem_iff (f := u.val) hs).symm

theorem basic_mono (I : NatIdeal) {A B : Set ℕ} (hab : A ⊆ B) :
    basic I A ⊆ basic I B :=
  fun _ hu => mem_of_superset hu hab

/-- The infinite rows of a partition, using a genuine explicit
bijection ℕ × ℕ ≃ ℕ. -/
def row (j : ℕ) : Set ℕ :=
  range (fun n : ℕ => Nat.pairEquiv (j, n))

theorem row_infinite (j : ℕ) : (row j).Infinite :=
  Set.infinite_range_of_injective (fun _a _b hab =>
    congrArg Prod.snd (Nat.pairEquiv.injective hab))

theorem row_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (row i) (row j) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  exact hij (congrArg Prod.fst (Nat.pairEquiv.injective hb.symm))

/-- Generic thinning property needed for the topological obstruction.
The explicit density-zero thinning lemma establishes this property
for that particular ideal. -/
def ThinProperty (I : NatIdeal) : Prop :=
  ∀ U : ℕ → Set ℕ, (∀ j, ¬ I.small (U j)) →
    ∃ A : Set ℕ, (∀ j, ¬ I.small (A ∩ U j)) ∧
      ∀ V : Set ℕ, (∀ j, I.small (V ∩ U j)) → I.small (A ∩ V)

/-- Select one point in each of the disjoint infinite rows. The
resulting infinite subset of C has finite intersection with every row. -/
theorem transversal (C : Set ℕ) (hC : ∀ j, (C ∩ row j).Infinite) :
    ∃ B : Set ℕ, B ⊆ C ∧ B.Infinite ∧ ∀ j, (B ∩ row j).Finite := by
  classical
  choose b hb using (fun j => (hC j).nonempty)
  have hinj : Function.Injective b := by
    intro i j hij
    by_contra hn
    have hi : b i ∈ row i := (hb i).2
    have hj : b i ∈ row j := hij.symm ▸ (hb j).2
    exact Set.disjoint_left.mp (row_disjoint hn) hi hj
  refine ⟨range b, ?_, Set.infinite_range_of_injective hinj, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact (hb j).1
  · intro j
    apply (finite_singleton (b j)).subset
    rintro x ⟨⟨k, hk⟩, hx⟩
    subst x
    have hkj : k = j := by
      by_contra hn
      exact Set.disjoint_left.mp (row_disjoint hn) (hb k).2 hx
    simp [hkj]

/-- This is the actual topological statement, with continuity,
openness and surjectivity on the inherited topology of ultrafilters.
It follows from ThinProperty without requiring any countable
preservation of clopen unions or quotient-algebra joins. -/
theorem no_open_surjection (I : NatIdeal) (hthin : ThinProperty I) :
    ¬ ∃ g : Space I → Free, Continuous g ∧ IsOpenMap g ∧ Function.Surjective g := by
  classical
  rintro ⟨g, hg, hgOpen, hgSurj⟩

  -- Pull back each row-clopen and represent the clopen by U_j.
  have hrep : ∀ j : ℕ, ∃ U : Set ℕ, g ⁻¹' basic finIdeal (row j) = basic I U :=
    fun j => clopen_rep I _ ((basic_clopen finIdeal (row j)).preimage hg)
  choose U hU using hrep
  have hUpositive : ∀ j, ¬ I.small (U j) := by
    intro j
    apply (basic_nonempty_iff I (U j)).mp
    obtain ⟨y, hy⟩ := (basic_nonempty_iff finIdeal (row j)).mpr (row_infinite j).not_finite
    obtain ⟨x, hx⟩ := hgSurj y
    refine ⟨x, ?_⟩
    rw [← hU j]
    change g x ∈ basic finIdeal (row j)
    rw [hx]
    exact hy

  obtain ⟨A, hArow, hAavoid⟩ := hthin U hUpositive

  -- The image of a compact clopen is closed by Hausdorffness and
  -- open by the assumed openness of g. Hence it has a clopen code C.
  have hImg : IsClopen (g '' basic I A) := by
    refine ⟨?_, hgOpen _ (basic_clopen I A).2⟩
    exact ((basic_clopen I A).1.isCompact.image hg).isClosed
  obtain ⟨C, hC⟩ := clopen_rep finIdeal _ hImg

  -- The image meets every row-clopen, so C meets every row infinitely.
  have hCrows : ∀ j, (C ∩ row j).Infinite := by
    intro j
    apply (basic_nonempty_iff finIdeal (C ∩ row j)).mp
    obtain ⟨x, hx⟩ := (basic_nonempty_iff I (A ∩ U j)).mpr (hArow j)
    rw [basic_inter] at hx
    refine ⟨g x, ?_⟩
    rw [basic_inter]
    constructor
    · rw [← hC]
      exact ⟨x, hx.1, rfl⟩
    · have hu : x ∈ basic I (U j) := hx.2
      rw [← hU j] at hu
      exact hu

  obtain ⟨B, hBC, hBinf, hBrow⟩ := transversal C hCrows
  obtain ⟨V, hV⟩ := clopen_rep I (g ⁻¹' basic finIdeal B)
    ((basic_clopen finIdeal B).preimage hg)

  -- B intersects each row only finitely, so its preimage meets
  -- every U_j only in an ideal-small set.
  have hVrow : ∀ j, I.small (V ∩ U j) := by
    intro j
    apply Classical.byContradiction
    intro hn
    obtain ⟨x, hx⟩ := (basic_nonempty_iff I (V ∩ U j)).mpr hn
    rw [basic_inter] at hx
    have hb : x ∈ basic I V := hx.1
    have hu : x ∈ basic I (U j) := hx.2
    rw [← hV] at hb
    rw [← hU j] at hu
    have hb' : g x ∈ basic finIdeal (B ∩ row j) := by
      rw [basic_inter]
      exact ⟨hb, hu⟩
    exact (g x).property (B ∩ row j) (hBrow j) hb'

  have hAV : I.small (A ∩ V) := hAavoid V hVrow

  -- Yet B ⊆ C is infinite. Choose a point of B*, necessarily in
  -- the image g[X_A]. It lifts to a point of X_A ∩ X_V, impossible.
  obtain ⟨y, hy⟩ := (basic_nonempty_iff finIdeal B).mpr hBinf.not_finite
  have hyC : y ∈ basic finIdeal C := basic_mono finIdeal hBC hy
  rw [← hC] at hyC
  obtain ⟨x, hxA, hxy⟩ := hyC
  have hxV : x ∈ basic I V := by
    rw [← hV]
    change g x ∈ basic finIdeal B
    rw [hxy]
    exact hy
  have hxAV : x ∈ basic I (A ∩ V) := by
    rw [basic_inter]
    exact ⟨hxA, hxV⟩
  exact x.property (A ∩ V) hAV hxAV

#print axioms avoid_closed
#print axioms basic_nonempty_iff
#print axioms clopen_rep
#print axioms no_open_surjection

end IdealRemainder

/-!
# Hart–van Mill, Problems on βN, Question 18 (density-zero case)

Source: Topology and its Applications 364 (2025), 109092,
DOI 10.1016/j.topol.2024.109092, arXiv:2205.11204.
This file answers the explicit density-zero open-map question in the comments
to Question 18. It does not assert the analogous summable-ideal problem or
the general classification of compact zero-dimensional F-spaces.

Mathlib's Ultrafilter ℕ carries the actual Stone–Čech topology. The target
is the subspace of nonprincipal ultrafilters, the source is the subspace
whose members all have positive upper asymptotic density.
-/

namespace DensityZeroRemainder

def densityIdeal : IdealRemainder.NatIdeal where
  small := DensityThinning.Small
  downward := fun h hs => DensityThinning.small_mono h hs
  union := fun ha hb => DensityThinning.small_union ha hb
  finite := fun h => DensityThinning.small_finite h
  univ_not := DensityThinning.not_small_univ

theorem avoid_iff_positive (u : Ultrafilter ℕ) :
    u ∈ IdealRemainder.Avoid densityIdeal ↔
    ∀ A : Set ℕ, A ∈ u → DensityThinning.Positive A := by
  constructor
  · intro h A hA
    exact (DensityThinning.not_small_iff_positive A).mp (fun hs => h A hs hA)
  · intro h A hs hA
    exact (DensityThinning.not_small_iff_positive A).mpr (h A hA) hs

/-- Full precise negative answer to the density-zero subquestion of Q18. -/
theorem problem_18_density_zero :
    ¬ ∃ g : IdealRemainder.Space densityIdeal → IdealRemainder.Free,
      Continuous g ∧ IsOpenMap g ∧ Function.Surjective g :=
  IdealRemainder.no_open_surjection densityIdeal (by
    intro U hU
    exact DensityThinning.thinning U hU)

#print axioms avoid_iff_positive
#print axioms problem_18_density_zero

end DensityZeroRemainder
