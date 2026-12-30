import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Uzcátegui Q8.13 (Klinga--Nowik)

Conditional convergence below means convergence of the psum sums
in the original natural-number order, together with failure of
absolute summability.  It is not Lean's unordered `HasSum` notion.
-/

namespace ConditionalSubseriesIdeal
open Filter Set Function
open scoped BigOperators Topology
noncomputable section

def psum (a : ℕ→ℝ) (n : ℕ) : ℝ := ∑ i∈Finset.range n, a i
def Converges (a : ℕ→ℝ) : Prop := ∃ L : ℝ, Tendsto (psum a) atTop (𝓝 L)
def Conditional (a : ℕ→ℝ) : Prop := Converges a ∧ ¬ Summable (fun i => |a i|)
def Diverges (a : ℕ→ℝ) : Prop := Tendsto (psum a) atTop atTop

def restrict (s : Set ℕ) (a : ℕ→ℝ) : ℕ→ℝ := by
  classical
  exact fun i => if i∈s then a i else 0

structure IdealNat where
  sets : Set (Set ℕ)
  finite_mem : ∀ A : Set ℕ, A.Finite → A∈sets
  proper : univ∉sets
  down : ∀ {A B}, A⊆B → B∈sets → A∈sets
  union : ∀ {A B}, A∈sets → B∈sets → A∪B∈sets

/-- In fact only the +infinity clause of the source's property R
will be used, so we express that clause separately. -/
def PropertyRPlus (I : IdealNat) : Prop :=
  ∀ a : ℕ→ℝ, Conditional a →
    ∃ π : Equiv.Perm ℕ, {i | π i≠i}∈I.sets ∧ Diverges (a ∘ π)

/-- Full property R from §8, including both infinite and all finite limits. -/
def PropertyR (I : IdealNat) : Prop :=
  PropertyRPlus I ∧
  (∀ a : ℕ→ℝ, Conditional a → ∃ π : Equiv.Perm ℕ,
    {i | π i≠i}∈I.sets ∧ Tendsto (psum (a ∘ π)) atTop atBot) ∧
  (∀ a : ℕ→ℝ, Conditional a → ∀ r : ℝ, ∃ π : Equiv.Perm ℕ,
    {i | π i≠i}∈I.sets ∧ Tendsto (psum (a ∘ π)) atTop (𝓝 r))

lemma partial_add (a b : ℕ→ℝ) : psum (fun n => a n+b n) = fun n => psum a n+psum b n := by
  funext n
  exact Finset.sum_add_distrib

lemma partial_sub (a b : ℕ→ℝ) : psum (fun n => a n-b n) = fun n => psum a n-psum b n := by
  funext n
  unfold psum
  rw [Finset.sum_sub_distrib]

lemma partial_neg (a : ℕ→ℝ) : psum (fun n => -a n) = fun n => -psum a n := by
  funext n
  unfold psum
  rw [Finset.sum_neg_distrib]

lemma converges_add {a b : ℕ→ℝ} (ha : Converges a) (hb : Converges b) :
    Converges (fun n => a n+b n) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  exact ⟨x+y,by rw [partial_add]; exact hx.add hy⟩

lemma converges_neg {a : ℕ→ℝ} (ha : Converges a) : Converges (fun n => -a n) := by
  obtain ⟨x,hx⟩ := ha
  exact ⟨-x,by rw [partial_neg]; exact hx.neg⟩

lemma converges_of_abs_summable {a : ℕ→ℝ} (h : Summable fun n => |a n|) : Converges a := by
  have hs : Summable a := h.of_norm
  exact ⟨_,hs.hasSum.tendsto_sum_nat⟩

lemma not_summable_iff_diverges {a : ℕ→ℝ} (ha : ∀ n, 0≤a n) :
    ¬ Summable a ↔ Diverges a := not_summable_iff_tendsto_nat_atTop_of_nonneg ha

lemma nonnegative_converges_summable {a : ℕ→ℝ} (ha : ∀ n, 0≤a n) (h : Converges a) : Summable a := by
  obtain ⟨r,hr⟩ := h
  exact ((hasSum_iff_tendsto_nat_of_nonneg ha r).mpr hr).summable

lemma diverges_not_converges {a : ℕ→ℝ} (h : Diverges a) : ¬ Converges a := by
  rintro ⟨r,hr⟩
  exact not_tendsto_atTop_of_tendsto_nhds hr h

lemma restrict_abs (s : Set ℕ) (a : ℕ→ℝ) :
    (fun n => |restrict s a n|) = restrict s (fun n => |a n|) := by
  classical
  funext n
  by_cases h : n∈s <;> simp [restrict,h]

lemma restrict_nonneg {a : ℕ→ℝ} (ha : ∀ n, 0≤a n) (s : Set ℕ) :
    ∀ n, 0≤restrict s a n := by
  classical
  intro n
  by_cases h : n∈s <;> simp [restrict,h,ha]

lemma restrict_mono {s t : Set ℕ} {a : ℕ→ℝ} (hst : s⊆t) (ha : ∀ n, 0≤a n) :
    ∀ n, restrict s a n≤restrict t a n := by
  classical
  intro n
  by_cases hs : n∈s
  · simp [restrict,hs,hst hs]
  · simpa [restrict,hs] using restrict_nonneg ha t n

lemma diverges_mono {a b : ℕ→ℝ} (h : ∀ n, a n≤b n) (ha : Diverges a) : Diverges b :=
  tendsto_atTop_mono (fun _ => Finset.sum_le_sum (fun i _ => h i)) ha

lemma restrict_diverges_mono {s t : Set ℕ} {a : ℕ→ℝ} (hst : s⊆t)
    (ha : ∀ n, 0≤a n) (h : Diverges (restrict s a)) : Diverges (restrict t a) :=
  diverges_mono (restrict_mono hst ha) h

/-- Partitioning a tail into consecutive nonempty blocks. -/
structure Blocks where
  m : ℕ→ℕ
  strict : StrictMono m

def Blocks.interval (P : Blocks) (k : ℕ) : Finset ℕ := Finset.Ico (P.m k) (P.m (k+1))

lemma Blocks.len (P : Blocks) (k : ℕ) : k≤P.m k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (P.strict (Nat.lt_succ_self _)))

lemma Blocks.exists_lt_end (P : Blocks) (n : ℕ) : ∃ k, n<P.m (k+1) :=
  ⟨n,(Nat.lt_succ_self n).trans_le (P.len (n+1))⟩

def Blocks.index (P : Blocks) (n : ℕ) : ℕ := Nat.find (P.exists_lt_end n)

lemma Blocks.lt_end (P : Blocks) (n : ℕ) : n<P.m (P.index n+1) :=
  Nat.find_spec (P.exists_lt_end n)

lemma Blocks.le_start (P : Blocks) {n : ℕ} (hn : P.m 0≤n) : P.m (P.index n)≤n := by
  cases h : P.index n with
  | zero => exact hn
  | succ k =>
    by_contra! hlt
    have hfind : k < Nat.find (P.exists_lt_end n) := by
      change k<P.index n
      omega
    exact (Nat.find_min (P.exists_lt_end n) hfind) (by simpa [h] using hlt)

lemma Blocks.mem_index (P : Blocks) {n : ℕ} (hn : P.m 0≤n) :
    n∈P.interval (P.index n) := Finset.mem_Ico.mpr ⟨P.le_start hn,P.lt_end n⟩

lemma Blocks.index_eq (P : Blocks) {n k : ℕ} (hn : n∈P.interval k) : P.index n=k := by
  have hle : P.index n≤k := Nat.find_min' (P.exists_lt_end n) (Finset.mem_Ico.mp hn).2
  by_contra! he
  have hlt : P.index n<k := lt_of_le_of_ne hle he
  exact (not_lt_of_ge ((P.strict.monotone (Nat.succ_le_of_lt hlt)).trans
    (Finset.mem_Ico.mp hn).1)) (P.lt_end n)

lemma Blocks.index_tendsto (P : Blocks) : Tendsto P.index atTop atTop := by
  refine tendsto_atTop.2 fun K => eventually_atTop.2 ⟨P.m K,fun n hn => ?_⟩
  by_contra! h
  exact (not_lt_of_ge ((P.strict.monotone (Nat.succ_le_of_lt h)).trans hn)) (P.lt_end n)

def Blocks.assemble (P : Blocks) (f : ℕ→ℕ→ℝ) : ℕ→ℝ :=
  fun n => if P.m 0≤n then f (P.index n) n else 0

lemma Blocks.assemble_at (P : Blocks) (f : ℕ→ℕ→ℝ) {k n : ℕ} (hn : n∈P.interval k) :
    P.assemble f n=f k n := by
  have h : P.m 0≤n := (P.strict.monotone (Nat.zero_le k)).trans (Finset.mem_Ico.mp hn).1
  simp [Blocks.assemble,h,P.index_eq hn]

def blockSum (P : Blocks) (a : ℕ→ℝ) (k : ℕ) : ℝ := ∑ i∈P.interval k,a i

lemma blockSum_eq (P : Blocks) (a : ℕ→ℝ) (k : ℕ) :
    blockSum P a k=psum a (P.m (k+1))-psum a (P.m k) :=
  Finset.sum_Ico_eq_sub a (P.strict.monotone (Nat.le_succ _))

lemma partial_blocks (P : Blocks) (a : ℕ→ℝ) (n : ℕ) :
    psum (blockSum P a) n=psum a (P.m n)-psum a (P.m 0) := by
  induction n with
  | zero => simp [psum]
  | succ n ih =>
    change (∑ i∈Finset.range (n+1),blockSum P a i)=_
    rw [Finset.sum_range_succ,show (∑ i∈Finset.range n,blockSum P a i)=_ from ih,blockSum_eq]
    ring

lemma blocks_diverge_iff (P : Blocks) {a : ℕ→ℝ} (ha : ∀ n, 0≤a n) :
    Diverges (blockSum P a) ↔ Diverges a := by
  have hm : Tendsto P.m atTop atTop := P.strict.tendsto_atTop
  have hmon : Monotone (psum a) := by
    intro n m hnm
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hnm)
      (fun i _ _ => ha i)
  constructor
  · intro hb
    have h : Tendsto (fun n => psum a (P.m n)) atTop atTop := by
      refine tendsto_atTop.2 fun r => ?_
      filter_upwards [tendsto_atTop.1 hb (r-psum a (P.m 0))] with n hn
      change r-psum a (P.m 0) ≤ psum (blockSum P a) n at hn
      rw [partial_blocks] at hn
      linarith
    refine tendsto_atTop.2 fun r => ?_
    obtain ⟨n,hn⟩ := (tendsto_atTop.1 h r).exists
    exact eventually_atTop.2 ⟨P.m n,fun m hm => hn.trans (hmon hm)⟩
  · intro hd
    refine tendsto_atTop.2 fun r => ?_
    filter_upwards [tendsto_atTop.1 (hd.comp hm) (r+psum a (P.m 0))] with n hn
    change r ≤ psum (blockSum P a) n
    rw [partial_blocks]
    change r+psum a (P.m 0) ≤ psum a (P.m n) at hn
    linarith

/-- Convergence at block boundaries and vanishing within-block
deviation imply convergence in the actual original order. -/
lemma converges_of_blocks (P : Blocks) {a : ℕ→ℝ} {r : ℝ}
    (hb : Tendsto (fun k => psum a (P.m k)) atTop (𝓝 r))
    {err : ℕ→ℝ} (herr : Tendsto err atTop (𝓝 0))
    (hd : ∀ k n, P.m k≤n → n≤P.m (k+1) →
      |psum a n-psum a (P.m k)|≤err k) : Converges a := by
  refine ⟨r,?_⟩
  have hbound : Tendsto (fun n => err (P.index n)) atTop (𝓝 0) :=
    herr.comp P.index_tendsto
  have hzero : Tendsto (fun n => psum a n-psum a (P.m (P.index n))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (f := fun n => |psum a n-psum a (P.m (P.index n))|)
      (g := fun n => err (P.index n))
    · exact Filter.Eventually.of_forall (fun _ => abs_nonneg _)
    · filter_upwards [eventually_ge_atTop (P.m 0)] with n hn
      exact hd _ n (P.le_start hn) (P.lt_end n).le
    · exact hbound
  have hh := hzero.add (hb.comp P.index_tendsto)
  convert hh using 1
  · funext n; simp only [Function.comp_apply]; ring
  · simp

lemma sum_interval {a : ℕ→ℝ} {m n : ℕ} (hmn : m≤n) :
    (∑ i∈Finset.Ico m n,a i)=psum a n-psum a m := Finset.sum_Ico_eq_sub a hmn

lemma interval_mass_exists {a : ℕ→ℝ} (h : Diverges a) (m : ℕ) (r : ℝ) :
    ∃ n>m, r≤∑ i∈Finset.Ico m n,a i := by
  have hf : ∀ᶠ n in atTop, m<n ∧ psum a m+r≤psum a n :=
    (eventually_gt_atTop m).and (tendsto_atTop.1 h _)
  obtain ⟨n,hn,hb⟩ := hf.exists
  refine ⟨n,hn,?_⟩
  rw [sum_interval hn.le]
  linarith

def massEndpoints {a : ℕ→ℝ} (h : Diverges a) : ℕ→ℕ
  | 0 => 0
  | n+1 => Classical.choose (interval_mass_exists h (massEndpoints h n) 1)

lemma massEndpoints_step {a : ℕ→ℝ} (h : Diverges a) (n : ℕ) :
    massEndpoints h n < massEndpoints h (n+1) ∧
      1≤∑ i∈Finset.Ico (massEndpoints h n) (massEndpoints h (n+1)),a i :=
  Classical.choose_spec (interval_mass_exists h _ 1)

def massBlocks {a : ℕ→ℝ} (h : Diverges a) : Blocks :=
  ⟨massEndpoints h,strictMono_nat_of_lt_succ fun n => (massEndpoints_step h n).1⟩

lemma massBlocks_mass {a : ℕ→ℝ} (h : Diverges a) (k : ℕ) :
    1≤blockSum (massBlocks h) a k := (massEndpoints_step h k).2

def Blocks.pairs (P : Blocks) : Blocks :=
  ⟨fun k => P.m (2*k),fun i j h => P.strict (by omega)⟩

lemma Blocks.pair_interval (P : Blocks) (k : ℕ) : P.pairs.interval k =
    P.interval (2*k) ∪ P.interval (2*k+1) := by
  ext n
  simp only [Blocks.interval,Blocks.pairs,Finset.mem_Ico,Finset.mem_union]
  have he : 2*(k+1)=2*k+1+1 := by omega
  rw [he]
  have h₁ := P.strict (show 2*k<2*k+1 by omega)
  have h₂ := P.strict (show 2*k+1<2*k+1+1 by omega)
  omega

lemma Blocks.pair_disjoint (P : Blocks) (k : ℕ) :
    Disjoint (P.interval (2*k)) (P.interval (2*k+1)) := by
  rw [Finset.disjoint_left]
  intro n hn hn'
  exact (not_lt_of_ge (Finset.mem_Ico.mp hn').1) (Finset.mem_Ico.mp hn).2

def harmonic (k : ℕ) : ℝ := 1/((k:ℝ)+1)

lemma harmonic_pos (k : ℕ) : 0<harmonic k := by unfold harmonic; positivity
lemma harmonic_le_one (k : ℕ) : harmonic k≤1 := by
  unfold harmonic
  rw [div_le_iff₀ (by positivity : 0<(k:ℝ)+1)]
  simp

lemma harmonic_tendsto : Tendsto harmonic atTop (𝓝 0) := by
  exact tendsto_one_div_add_atTop_nhds_zero_nat

lemma harmonic_not_summable : ¬ Summable harmonic := by
  intro h
  have hh : Summable (fun n : ℕ => 1 / ((n+1:ℕ):ℝ)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (show Summable (fun n : ℕ => 1 / ((n:ℝ)+1)) from h)
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hh)

/-- From any divergent nonnegative weights we build a conditionally
convergent series dominated pointwise by those weights. This is a
constructive proof of the consequence of property R used in the note. -/
theorem dominated_conditional {u : ℕ→ℝ} (hu : ∀ i, 0≤u i) (hdiv : Diverges u) :
    ∃ a : ℕ→ℝ, Conditional a ∧ ∀ n, |a n|≤u n := by
  let P := massBlocks hdiv
  let m := fun k => blockSum P u k
  have hm (k : ℕ) : 1≤m k := massBlocks_mass hdiv k
  let f : ℕ→ℕ→ℝ := fun k i =>
    if i<P.m (2*k+1) then harmonic k * u i / m (2*k)
    else -(harmonic k * u i / m (2*k+1))
  let a := P.pairs.assemble f
  have hf (k i : ℕ) : |f k i|≤u i := by
    have hu' := hu i
    have h1 := harmonic_pos k
    have h2 := harmonic_le_one k
    have hmul : harmonic k*u i≤u i := mul_le_of_le_one_left hu' h2
    have hle (j : ℕ) : harmonic k*u i/m j≤u i := by
      rw [div_le_iff₀ (by linarith [hm j] : 0<m j)]
      calc
        harmonic k*u i ≤ u i := hmul
        _ ≤ u i*m j := le_mul_of_one_le_right hu' (hm j)
    have hnn (j : ℕ) : 0≤harmonic k*u i/m j :=
      div_nonneg (mul_nonneg h1.le hu') (by linarith [hm j])
    by_cases h : i<P.m (2*k+1)
    · simpa [f,h,abs_of_nonneg (hnn (2*k))] using hle (2*k)
    · simpa [f,h,abs_of_nonneg (hnn (2*k+1))] using hle (2*k+1)
  have ha (n : ℕ) : |a n|≤u n := by
    by_cases h : P.pairs.m 0≤n
    · simpa [a,Blocks.assemble,h] using hf (P.pairs.index n) n
    · simpa [a,Blocks.assemble,h] using hu n
  have hleft (k : ℕ) : (∑ i∈P.interval (2*k),a i)=harmonic k := by
    have he : (∑ i∈P.interval (2*k),a i)=
        ∑ i∈P.interval (2*k),harmonic k*u i/m (2*k) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i∈P.pairs.interval k := by rw [P.pair_interval]; exact Finset.mem_union.mpr (Or.inl hi)
      rw [show a i=f k i from P.pairs.assemble_at f hi']; simp only [f,ite_eq_left (Finset.mem_Ico.mp hi).2]
    rw [he,← Finset.sum_div,← Finset.mul_sum]
    change harmonic k*m (2*k)/m (2*k)=harmonic k
    field_simp [show m (2*k)≠0 by linarith [hm (2*k)]]
  have hright (k : ℕ) : (∑ i∈P.interval (2*k+1),a i)=-harmonic k := by
    have he : (∑ i∈P.interval (2*k+1),a i)=
        ∑ i∈P.interval (2*k+1),-(harmonic k*u i/m (2*k+1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i∈P.pairs.interval k := by rw [P.pair_interval]; exact Finset.mem_union.mpr (Or.inr hi)
      rw [show a i=f k i from P.pairs.assemble_at f hi']; simp only [f,ite_eq_right (not_lt_of_ge (Finset.mem_Ico.mp hi).1)]
    rw [he,Finset.sum_neg_distrib,← Finset.sum_div,← Finset.mul_sum]
    change -(harmonic k*m (2*k+1)/m (2*k+1))=-harmonic k
    field_simp [show m (2*k+1)≠0 by linarith [hm (2*k+1)]]
  have hsignleft (k i : ℕ) (hi : i∈P.interval (2*k)) : 0≤a i := by
    have hi' : i∈P.pairs.interval k := by rw [P.pair_interval]; exact Finset.mem_union.mpr (Or.inl hi)
    rw [show a i=f k i from P.pairs.assemble_at f hi']; simp only [f,ite_eq_left (Finset.mem_Ico.mp hi).2]
    exact div_nonneg (mul_nonneg (harmonic_pos k).le (hu i)) (by linarith [hm (2*k)])
  have hsignright (k i : ℕ) (hi : i∈P.interval (2*k+1)) : a i≤0 := by
    have hi' : i∈P.pairs.interval k := by rw [P.pair_interval]; exact Finset.mem_union.mpr (Or.inr hi)
    rw [show a i=f k i from P.pairs.assemble_at f hi']; simp only [f,ite_eq_right (not_lt_of_ge (Finset.mem_Ico.mp hi).1)]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg (harmonic_pos k).le (hu i)) (by linarith [hm (2*k+1)]))
  have hblock (k : ℕ) : blockSum P.pairs a k=0 := by
    unfold blockSum
    rw [P.pair_interval,Finset.sum_union (P.pair_disjoint k),hleft,hright,add_neg_cancel]
  have habsblock (k : ℕ) : blockSum P.pairs (fun i => |a i|) k = 2*harmonic k := by
    unfold blockSum
    rw [P.pair_interval,Finset.sum_union (P.pair_disjoint k)]
    have he₁ : (∑ i∈P.interval (2*k),|a i|) = ∑ i∈P.interval (2*k),a i :=
      Finset.sum_congr rfl (fun i hi => abs_of_nonneg (hsignleft k i hi))
    have he₂ : (∑ i∈P.interval (2*k+1),|a i|) = ∑ i∈P.interval (2*k+1),-a i :=
      Finset.sum_congr rfl (fun i hi => abs_of_nonpos (hsignright k i hi))
    rw [he₁,he₂,Finset.sum_neg_distrib,hleft,hright]
    ring
  have hboundary (k : ℕ) : psum a (P.pairs.m k)=psum a (P.pairs.m 0) := by
    have h := partial_blocks P.pairs a k
    have he : psum (blockSum P.pairs a) k=0 := by simp [psum,hblock]
    linarith
  have hc : Converges a := by
    apply converges_of_blocks P.pairs (r := psum a (P.pairs.m 0))
      (err := fun k => 2*harmonic k)
    · simpa only [hboundary] using (tendsto_const_nhds : Tendsto
        (fun _ : ℕ => psum a (P.pairs.m 0)) atTop (𝓝 (psum a (P.pairs.m 0))))
    · simpa using (tendsto_const_nhds (x := (2:ℝ))).mul harmonic_tendsto
    · intro k n hkn hnk
      rw [← sum_interval hkn,← habsblock]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico le_rfl hnk) (fun i _ _ => abs_nonneg (a i)))
  have hd : ¬ Summable (fun i => |a i|) := by
    intro hs
    have hsum : ¬ Summable (blockSum P.pairs fun i => |a i|) := by
      intro h
      have he : blockSum P.pairs (fun i => |a i|) = fun k => 2*harmonic k := funext habsblock
      rw [he] at h
      exact harmonic_not_summable ((summable_mul_left_iff (by norm_num : (2:ℝ)≠0)).mp h)
    have hdiv := (blocks_diverge_iff P.pairs (fun i => abs_nonneg (a i))).mp
      ((not_summable_iff_diverges (fun k => Finset.sum_nonneg fun i _ => abs_nonneg (a i))).mp hsum)
    exact ((not_summable_iff_diverges (fun i => abs_nonneg (a i))).mpr hdiv) hs
  exact ⟨a,⟨hc,hd⟩,ha⟩

/-- Property R prevents containment in any summable ideal, in the
concrete nonnegative-weight formulation needed here. -/
theorem weight_selection {I : IdealNat} (hR : PropertyRPlus I)
    {u : ℕ→ℝ} (hu : ∀ i, 0≤u i) (hdiv : Diverges u) :
    ∃ D∈I.sets, Diverges (restrict D u) := by
  classical
  by_contra! hn
  have hs (D : Set ℕ) (hD : D∈I.sets) : Summable (restrict D u) :=
    not_not.mp (mt (not_summable_iff_diverges (restrict_nonneg hu D)).mp (hn D hD))
  obtain ⟨a,ha,hau⟩ := dominated_conditional hu hdiv
  obtain ⟨π,hπ,hπdiv⟩ := hR a ha
  let D : Set ℕ := {i | π i≠i}
  have hD : D∈I.sets := hπ
  have hsub (n : ℕ) : |restrict D a n|≤restrict D u n := by
    by_cases h : n∈D <;> simp [restrict,h,hau]
  have habs : Summable (fun n => |restrict D a n|) :=
    (hs D hD).of_nonneg_of_le (fun _ => abs_nonneg _) hsub
  have has : Summable (restrict D a) := habs.of_norm
  have hperm : Summable ((restrict D a) ∘ π) := π.summable_iff.mpr has
  have hDinv (n : ℕ) : π n∈D ↔ n∈D := by
    change π (π n)≠π n ↔ π n≠n
    exact π.injective.ne_iff
  have he : (fun n => a (π n)-a n) =
      fun n => ((restrict D a) ∘ π) n-restrict D a n := by
    funext n
    by_cases hn : n∈D
    · simp [restrict,hn,(hDinv n).mpr hn]
    · have h := not_not.mp hn
      change π n=n at h
      simp [restrict,hn,h]
  have hs' : Summable (fun n => a (π n)-a n) := by
    rw [he]
    exact hperm.sub has
  have hc : Converges (a ∘ π) := by
    have heq : a ∘ π = fun n => a n+(a (π n)-a n) := by
      funext n
      simp only [Function.comp_apply]
      ring
    rw [heq]
    exact converges_add ha.1 ⟨_,hs'.hasSum.tendsto_sum_nat⟩
  exact diverges_not_converges hπdiv hc

#print axioms weight_selection

section Rounding

def InUnit (x : ℝ) : Prop := 0≤x ∧ x≤1
def Integral (x : ℝ) : Prop := x=0 ∨ x=1
def Fractional (x : ℝ) : Prop := 0<x ∧ x<1

lemma integral_unit {x : ℝ} (h : Integral x) : InUnit x := by
  rcases h with rfl | rfl <;> constructor <;> norm_num
lemma integral_not_fractional {x : ℝ} (h : Integral x) : ¬ Fractional x := by
  rcases h with rfl | rfl <;> simp [Fractional]
lemma integral_of_not_fractional {x : ℝ} (h : InUnit x) (hn : ¬ Fractional x) : Integral x := by
  unfold Fractional at hn
  rcases le_or_gt x 0 with h0 | h0
  · exact Or.inl (le_antisymm h0 h.1)
  · exact Or.inr (le_antisymm h.2 (not_lt.mp (fun h1 => hn ⟨h0,h1⟩)))

def cap (x u : ℝ) : ℝ := if 0<u then (1-x)/u else (-x)/u

lemma cap_pos {x u : ℝ} (hx : Fractional x) (hu : u≠0) : 0<cap x u := by
  by_cases h : 0<u
  · simpa [cap,h] using div_pos (sub_pos.mpr hx.2) h
  · have hn : u<0 := lt_of_le_of_ne (not_lt.mp h) hu
    simpa [cap,h] using div_pos_of_neg_of_neg (neg_neg_of_pos hx.1) hn

lemma cap_safe {x u t : ℝ} (hx : Fractional x) (hu : u≠0) (ht : 0≤t)
    (htop : t≤cap x u) : InUnit (x+t*u) := by
  by_cases hi : 0<u
  · have htop' : t≤(1-x)/u := by simpa [cap,hi] using htop
    have h := (le_div_iff₀ hi).mp htop'
    exact ⟨by linarith [mul_nonneg ht hi.le,hx.1],by linarith⟩
  · have hn : u<0 := lt_of_le_of_ne (not_lt.mp hi) hu
    have hh : t≤(-x)/u := by simpa [cap,hi] using htop
    have h := (le_div_iff_of_neg hn).mp hh
    exact ⟨by linarith,by linarith [mul_nonpos_of_nonneg_of_nonpos ht hn.le,hx.2]⟩

lemma cap_hits {x u : ℝ} (hu : u≠0) : Integral (x+cap x u*u) := by
  by_cases hi : 0<u
  · right
    rw [cap,ite_eq_left hi,div_mul_cancel₀ _ hu]
    ring
  · left
    rw [cap,ite_eq_right hi,div_mul_cancel₀ _ hu]
    ring

/-- The exact two-variable weighted rounding step. -/
lemma pair_round (a b c d x y : ℝ) (hc : 0≤c) (hd : 0≤d)
    (hx : Fractional x) (hy : Fractional y) :
    ∃ u v, InUnit u ∧ InUnit v ∧ (Integral u ∨ Integral v) ∧
      a*u+b*v=a*x+b*y ∧ c*x+d*y≤c*u+d*v := by
  by_cases ha : a=0
  · exact ⟨1,y,integral_unit (Or.inr rfl),⟨hy.1.le,hy.2.le⟩,Or.inl (Or.inr rfl),
      by simp [ha],by nlinarith [mul_le_mul_of_nonneg_left hy.2.le hd,mul_le_mul_of_nonneg_left hx.2.le hc]⟩
  by_cases hb : b=0
  · exact ⟨x,1,⟨hx.1.le,hx.2.le⟩,integral_unit (Or.inr rfl),Or.inr (Or.inr rfl),
      by simp [hb],by nlinarith [mul_le_mul_of_nonneg_left hy.2.le hd]⟩
  have hex : ∃ u v : ℝ, u≠0 ∧ v≠0 ∧ a*u+b*v=0 ∧ 0≤c*u+d*v := by
    by_cases h : 0≤c*b+d*(-a)
    · exact ⟨b,-a,hb,neg_ne_zero.mpr ha,by ring,h⟩
    · exact ⟨-b,a,neg_ne_zero.mpr hb,ha,by ring,by linarith⟩
  obtain ⟨u,v,hu,hv,he,hgain⟩ := hex
  let t := min (cap x u) (cap y v)
  have ht : 0≤t := le_min (cap_pos hx hu).le (cap_pos hy hv).le
  refine ⟨x+t*u,y+t*v,cap_safe hx hu ht (min_le_left _ _),
    cap_safe hy hv ht (min_le_right _ _),?_ ,?_ ,?_⟩
  · rcases le_total (cap x u) (cap y v) with h | h
    · exact Or.inl (by simpa [t,min_eq_left h] using cap_hits (x := x) hu)
    · exact Or.inr (by simpa [t,min_eq_right h] using cap_hits (x := y) hv)
  · calc
      _ = a*x+b*y+t*(a*u+b*v) := by ring
      _ = _ := by rw [he,mul_zero,add_zero]
  · have h := mul_nonneg ht hgain
    nlinarith

def fractions (n : ℕ) (x : ℕ→ℝ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun i => Fractional (x i))

lemma mem_fractions {n : ℕ} {x : ℕ→ℝ} {i : ℕ} :
    i∈fractions n x ↔ i<n ∧ Fractional (x i) := by
  classical
  simp [fractions]

def Delta (a x y : ℕ→ℝ) (n : ℕ) : ℝ := psum (fun i => a i*(y i-x i)) n

lemma delta_add (a x w y : ℕ→ℝ) (n : ℕ) :
    Delta a x y n=Delta a w y n+Delta a x w n := by
  unfold Delta psum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma utility_delta (b x y : ℕ→ℝ) (n : ℕ) :
    Delta b x y n=psum (fun i => b i*y i) n-psum (fun i => b i*x i) n := by
  unfold Delta psum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma delta_two (a x w : ℕ→ℝ) {i j n : ℕ} (hi : i<n) (hj : j<n) (hne : i≠j)
    (h : ∀ k, k≠i → k≠j → w k=x k) :
    Delta a x w n=a i*(w i-x i)+a j*(w j-x j) := by
  classical
  unfold Delta psum
  have hs : ({i,j} : Finset ℕ) ⊆ Finset.range n := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr ‹_›
  rw [← Finset.sum_subset hs (fun k hk hnot => ?_)]
  · simp [hne]
  · have hne' : k≠i ∧ k≠j := by simpa using hnot
    rw [h k hne'.1 hne'.2,sub_self,mul_zero]

lemma single_error (a x y : ℕ→ℝ) (k i : ℕ) (M : ℝ) (hM : 0≤M)
    (ha : ∀ j<k, |a j|≤M) (hx : ∀ j<k, InUnit (x j)) (hy : ∀ j<k, InUnit (y j))
    (h : ∀ j<k, j≠i → y j=x j) : |Delta a x y k|≤M := by
  classical
  by_cases hi : i<k
  · have he : Delta a x y k=a i*(y i-x i) := by
      unfold Delta psum
      apply Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)
      intro j hj hne
      rw [h j (Finset.mem_range.mp hj) hne,sub_self,mul_zero]
    rw [he,abs_mul]
    have hbound : |y i-x i|≤1 := by
      apply abs_le.mpr
      exact ⟨by linarith [(hy i hi).1,(hx i hi).2],
        by linarith [(hy i hi).2,(hx i hi).1]⟩
    exact (mul_le_of_le_one_right (abs_nonneg _) hbound).trans (ha i hi)
  · have he : Delta a x y k=0 := by
      unfold Delta psum
      apply Finset.sum_eq_zero
      intro j hj
      rw [h j (Finset.mem_range.mp hj) (fun he => hi (he ▸ Finset.mem_range.mp hj)),sub_self,mul_zero]
    simpa [he] using hM

def RoundSpec (n : ℕ) (a b x y : ℕ→ℝ) (M : ℝ) : Prop :=
  (∀ i<n, Integral (y i)) ∧
  (∀ i<n, Integral (x i) → y i=x i) ∧
  psum (fun i => b i*x i) n≤psum (fun i => b i*y i) n ∧
  ∀ k≤n, |Delta a x y k|≤M

/-- The finite rounding lemma with all prefix bounds, not merely a
bound on the total. The induction decreases the number of fractional
coordinates and always acts on the two leftmost ones. -/
theorem finite_round (n : ℕ) (a b x : ℕ→ℝ) (M : ℝ) (hM : 0≤M)
    (ha : ∀ i<n, |a i|≤M) (hb : ∀ i<n, 0≤b i) (hx : ∀ i<n, InUnit (x i)) :
    ∃ y : ℕ→ℝ, RoundSpec n a b x y M := by
  classical
  have aux (N : ℕ) : ∀ (x : ℕ→ℝ), (∀ i<n, InUnit (x i)) →
      (fractions n x).card=N → ∃ y, RoundSpec n a b x y M := by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro x hx hN
      let F := fractions n x
      have hint (i : ℕ) (hi : i<n) (h : i∉F) : Integral (x i) :=
        integral_of_not_fractional (hx i hi) (fun hf => h (mem_fractions.mpr ⟨hi,hf⟩))
      by_cases he : F.Nonempty
      · let i := F.min' he
        have hiF : i∈F := Finset.min'_mem F he
        have hi := (mem_fractions.mp hiF).1
        have hif := (mem_fractions.mp hiF).2
        let G := F.erase i
        by_cases hG : G.Nonempty
        · let j := G.min' hG
          have hjG : j∈G := Finset.min'_mem G hG
          have hjF : j∈F := Finset.mem_of_mem_erase hjG
          have hj := (mem_fractions.mp hjF).1
          have hjf := (mem_fractions.mp hjF).2
          have hji : j≠i := (Finset.mem_erase.mp hjG).1
          have hij : i<j := lt_of_le_of_ne (Finset.min'_le F j hjF) hji.symm
          obtain ⟨u,v,hu,hv,hend,hpres,hgain⟩ :=
            pair_round (a i) (a j) (b i) (b j) (x i) (x j) (hb i hi) (hb j hj) hif hjf
          let w : ℕ→ℝ := fun k => if k=i then u else if k=j then v else x k
          have hwi : w i=u := by simp [w]
          have hwj : w j=v := by simp [w,hji]
          have hw (k : ℕ) (hk : k<n) : InUnit (w k) := by
            by_cases hki : k=i
            · subst k; rwa [hwi]
            · by_cases hkj : k=j
              · subst k; rwa [hwj]
              · simpa [w,hki,hkj] using hx k hk
          have hw_other (k : ℕ) (hi' : k≠i) (hj' : k≠j) : w k=x k := by simp [w,hi',hj']
          have hw_int (k : ℕ) (_hk : k<n) (hkint : Integral (x k)) : w k=x k := by
            have hki : k≠i := fun he => integral_not_fractional (he ▸ hkint) hif
            have hkj : k≠j := fun he => integral_not_fractional (he ▸ hkint) hjf
            exact hw_other k hki hkj
          have hsub : fractions n w⊆F := by
            intro k hk
            obtain ⟨hk,hkf⟩ := mem_fractions.mp hk
            by_contra hn
            have hI := hint k hk hn
            rw [hw_int k hk hI] at hkf
            exact integral_not_fractional hI hkf
          have hss : fractions n w⊂F := by
            apply Finset.ssubset_iff_subset_ne.mpr
            refine ⟨hsub,?_⟩
            intro heq
            rcases hend with hI | hI
            · have hif' := (mem_fractions.mp (heq.symm ▸ hiF)).2
              rw [hwi] at hif'
              exact integral_not_fractional hI hif'
            · have hjf' := (mem_fractions.mp (heq.symm ▸ hjF)).2
              rw [hwj] at hjf'
              exact integral_not_fractional hI hjf'
          have hlt : (fractions n w).card<N := by
            rw [← hN]
            exact Finset.card_lt_card hss
          obtain ⟨y,hy,hyw,hyb,hye⟩ := ih _ hlt w hw rfl
          refine ⟨y,hy,?_ ,?_ ,?_⟩
          · intro k hk hI
            have hh := hw_int k hk hI
            exact (hyw k hk (hh.symm ▸ hI)).trans hh
          · have hδ := delta_two b x w hi hj hij.ne hw_other
            rw [hwi,hwj,utility_delta] at hδ
            linarith
          · intro k hk
            by_cases hjk : j<k
            · have hδ := delta_two a x w (hij.trans hjk) hjk hij.ne hw_other
              rw [hwi,hwj] at hδ
              have hz : Delta a x w k=0 := by linarith
              rw [delta_add a x w y k,hz,add_zero]
              exact hye k hk
            · apply single_error a x y k i M hM
                (fun l hl => ha l (hl.trans_le hk)) (fun l hl => hx l (hl.trans_le hk))
                (fun l hl => integral_unit (hy l (hl.trans_le hk)))
              intro l hl hli
              have hn : l∉F := by
                intro hlf
                have hlG := Finset.mem_erase.mpr ⟨hli,hlf⟩
                have hlj := Finset.min'_le G l hlG
                omega
              have hI := hint l (hl.trans_le hk) hn
              have hew := hw_int l (hl.trans_le hk) hI
              exact (hyw l (hl.trans_le hk) (hew.symm ▸ hI)).trans hew
        · let y : ℕ→ℝ := fun j => if j=i then 1 else x j
          have hn (j : ℕ) (hj : j≠i) : j∉F :=
            fun h => hG ⟨j,Finset.mem_erase.mpr ⟨hj,h⟩⟩
          have hy (j : ℕ) (hj : j<n) : Integral (y j) := by
            by_cases hji : j=i
            · exact Or.inr (by simp [y,hji])
            · simpa [y,hji] using hint j hj (hn j hji)
          refine ⟨y,hy,?_ ,?_ ,?_⟩
          · intro j hj hI
            have hji : j≠i := fun he => integral_not_fractional (he ▸ hI) hif
            simp [y,hji]
          · apply Finset.sum_le_sum
            intro j hj
            by_cases hji : j=i
            · subst j
              simp [y]
              exact mul_le_of_le_one_right (hb i hi) hif.2.le
            · simp [y,hji]
          · intro k hk
            apply single_error a x y k i M hM
              (fun l hl => ha l (hl.trans_le hk)) (fun l hl => hx l (hl.trans_le hk))
              (fun l hl => integral_unit (hy l (hl.trans_le hk)))
            intro j _ hji
            simp [y,hji]
      · have hInt (j : ℕ) (hj : j<n) : Integral (x j) := hint j hj (fun h => he ⟨j,h⟩)
        refine ⟨x,hInt,fun _ _ _ => rfl,le_rfl,?_⟩
        intro k _
        simpa [Delta,psum] using hM
  exact aux _ x hx rfl

#print axioms finite_round

end Rounding

def posPart (a : ℕ→ℝ) (i : ℕ) : ℝ := max (a i) 0
def negPart (a : ℕ→ℝ) (i : ℕ) : ℝ := max (-a i) 0

lemma pos_nonneg (a : ℕ→ℝ) (i : ℕ) : 0≤posPart a i := le_max_right _ _
lemma neg_nonneg (a : ℕ→ℝ) (i : ℕ) : 0≤negPart a i := le_max_right _ _

lemma pos_sub_neg (a : ℕ→ℝ) (i : ℕ) : posPart a i-negPart a i=a i := by
  rcases le_total (a i) 0 with h | h
  · simp [posPart,negPart,max_eq_right h,max_eq_left (_root_.neg_nonneg.mpr h)]
  · simp [posPart,negPart,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]

lemma pos_add_neg (a : ℕ→ℝ) (i : ℕ) : posPart a i+negPart a i=|a i| := by
  rcases le_total (a i) 0 with h | h
  · simp [posPart,negPart,max_eq_right h,max_eq_left (_root_.neg_nonneg.mpr h),abs_of_nonpos h]
  · simp [posPart,negPart,max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h]

lemma psum_pos_neg (a : ℕ→ℝ) (n : ℕ) : psum (posPart a) n-psum (negPart a) n=psum a n := by
  unfold psum
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => pos_sub_neg a i)

lemma pos_diverges {a : ℕ→ℝ} (ha : Conditional a) : Diverges (posPart a) := by
  by_contra h
  have hp : Summable (posPart a) := not_not.mp (mt (not_summable_iff_diverges (pos_nonneg a)).mp h)
  obtain ⟨r,hr⟩ := ha.1
  have hh := hp.hasSum.tendsto_sum_nat.sub hr
  have hneg : Converges (negPart a) := by
    refine ⟨(∑' n, posPart a n)-r,?_⟩
    convert hh using 1
    funext n
    change psum (negPart a) n=psum (posPart a) n-psum a n
    linarith [psum_pos_neg a n]
  have hn := nonnegative_converges_summable (neg_nonneg a) hneg
  have he : (fun i => |a i|) = fun i => posPart a i+negPart a i :=
    funext fun i => (pos_add_neg a i).symm
  exact ha.2 (he.symm ▸ hp.add hn)

lemma conditional_neg {a : ℕ→ℝ} (ha : Conditional a) : Conditional (fun i => -a i) := by
  refine ⟨converges_neg ha.1,?_⟩
  simpa only [abs_neg] using ha.2

lemma neg_diverges {a : ℕ→ℝ} (ha : Conditional a) : Diverges (negPart a) :=
  pos_diverges (conditional_neg ha)

/-- Absolute oscillation of partial sums on a tail. -/
def OscSet (a : ℕ→ℝ) (m : ℕ) : Set ℝ :=
  {r | ∃ u v, m≤u ∧ m≤v ∧ r=|psum a u-psum a v|}
def osc (a : ℕ→ℝ) (m : ℕ) := sSup (OscSet a m)

lemma oscSet_nonempty (a : ℕ→ℝ) (m : ℕ) : (OscSet a m).Nonempty :=
  ⟨0,m,m,le_rfl,le_rfl,by simp⟩

lemma psum_bounded {a : ℕ→ℝ} (ha : Converges a) : ∃ C : ℝ, ∀ n, |psum a n|≤C := by
  obtain ⟨r,hr⟩ := ha
  obtain ⟨N,hN⟩ := (Metric.cauchySeq_iff.mp hr.cauchySeq) 1 zero_lt_one
  let C := |psum a N|+1+∑ i∈Finset.range N, |psum a i|
  have hs : 0≤∑ i∈Finset.range N, |psum a i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨C,fun n => ?_⟩
  by_cases h : N≤n
  · have h' := hN n h N le_rfl
    rw [Real.dist_eq] at h'
    have hh : |psum a n| ≤ |psum a n-psum a N|+|psum a N| := by
      have hh := abs_add_le (psum a n-psum a N) (psum a N)
      have he : psum a n-psum a N+psum a N=psum a n := by ring
      rwa [he] at hh
    dsimp [C]
    linarith
  · have hm := Finset.single_le_sum (fun i _ => abs_nonneg (psum a i))
      (Finset.mem_range.mpr (not_le.mp h))
    dsimp [C]
    linarith [abs_nonneg (psum a N)]

lemma oscSet_bounded {a : ℕ→ℝ} (ha : Converges a) (m : ℕ) : BddAbove (OscSet a m) := by
  obtain ⟨C,hC⟩ := psum_bounded ha
  refine ⟨2*C,?_⟩
  rintro r ⟨u,v,_,_,rfl⟩
  have hh := abs_sub_le (psum a u) 0 (psum a v)
  simp at hh
  linarith [hC u,hC v]

lemma osc_diff {a : ℕ→ℝ} (ha : Converges a) {m u v : ℕ} (hu : m≤u) (hv : m≤v) :
    |psum a u-psum a v|≤osc a m :=
  le_csSup (oscSet_bounded ha m) ⟨u,v,hu,hv,rfl⟩

lemma osc_nonneg {a : ℕ→ℝ} (ha : Converges a) (m : ℕ) : 0≤osc a m :=
  le_csSup (oscSet_bounded ha m) ⟨m,m,le_rfl,le_rfl,by simp⟩

lemma osc_term {a : ℕ→ℝ} (ha : Converges a) {m n : ℕ} (hn : m≤n) :
    |a n|≤osc a m := by
  have h := osc_diff ha hn (hn.trans (Nat.le_succ n))
  have he : psum a (n+1) = psum a n+a n := Finset.sum_range_succ a n
  rw [he] at h
  simpa [abs_neg,show psum a n-(psum a n+a n) = -a n by ring] using h

lemma osc_tendsto {a : ℕ→ℝ} (ha : Converges a) : Tendsto (osc a) atTop (𝓝 0) := by
  obtain ⟨r,hr⟩ := ha
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := (Metric.cauchySeq_iff.mp hr.cauchySeq) (ε/2) (by positivity)
  refine eventually_atTop.2 ⟨N,fun m hm => ?_⟩
  have hh : osc a m≤ε/2 := by
    apply csSup_le (oscSet_nonempty a m)
    rintro _ ⟨u,v,hu,hv,rfl⟩
    have hlt : |psum a u-psum a v|<ε/2 := by simpa only [Real.dist_eq] using hN u (hm.trans hu) v (hm.trans hv)
    exact hlt.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (osc_nonneg (show Converges a from ⟨r,hr⟩) m)]
  linarith

lemma osc_pos {a : ℕ→ℝ} (ha : Conditional a) (m : ℕ) : 0<osc a m := by
  by_contra! h
  have hz (n : ℕ) (hn : m≤n) : |a n|=0 := le_antisymm ((osc_term ha.1 hn).trans h) (abs_nonneg _)
  apply ha.2
  apply nonnegative_converges_summable (fun n => abs_nonneg (a n))
  refine ⟨psum (fun i => |a i|) m,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  have he : (∑ i∈Finset.Ico m n, |a i|)=0 :=
    Finset.sum_eq_zero (fun i hi => hz i (Finset.mem_Ico.mp hi).1)
  rw [sum_interval hn] at he
  linarith

lemma sqrt_bound {e : ℝ} (he : 0≤e) (hle : e≤1/4) : 2*e≤Real.sqrt e := by
  have hs := Real.sq_sqrt he
  have hnn := Real.sqrt_nonneg e
  have hl : Real.sqrt e≤1/2 := by
    by_contra! h
    nlinarith
  nlinarith

def balanceStart {a : ℕ→ℝ} (ha : Conditional a) : ℕ :=
  Classical.choose ((eventually_atTop.mp
    ((osc_tendsto ha.1).eventually_le_const (by norm_num : (0:ℝ)<1/4))))

lemma balanceStart_bound {a : ℕ→ℝ} (ha : Conditional a) {n : ℕ}
    (hn : balanceStart ha≤n) : osc a n≤1/4 :=
  Classical.choose_spec ((eventually_atTop.mp
    ((osc_tendsto ha.1).eventually_le_const (by norm_num : (0:ℝ)<1/4)))) n hn

lemma balance_exists {a : ℕ→ℝ} (ha : Conditional a) (m : ℕ) :
    ∃ n, m<n ∧ Real.sqrt (osc a m)≤∑ i∈Finset.Ico m n,posPart a i := by
  obtain ⟨n,hn,hm⟩ := interval_mass_exists (pos_diverges ha) m (Real.sqrt (osc a m))
  exact ⟨n,hn,hm⟩

def balanceEnd {a : ℕ→ℝ} (ha : Conditional a) (m : ℕ) : ℕ := Nat.find (balance_exists ha m)
lemma balanceEnd_spec {a : ℕ→ℝ} (ha : Conditional a) (m : ℕ) :
    m<balanceEnd ha m ∧ Real.sqrt (osc a m)≤∑ i∈Finset.Ico m (balanceEnd ha m),posPart a i :=
  Nat.find_spec (balance_exists ha m)

lemma balanceEnd_upper {a : ℕ→ℝ} (ha : Conditional a) (m : ℕ) :
    (∑ i∈Finset.Ico m (balanceEnd ha m),posPart a i)≤Real.sqrt (osc a m)+osc a m := by
  have hlt := (balanceEnd_spec ha m).1
  obtain ⟨l,hl⟩ : ∃ l, balanceEnd ha m=l+1 := ⟨balanceEnd ha m-1,by omega⟩
  have hml : m≤l := by omega
  have hprev : (∑ i∈Finset.Ico m l,posPart a i)<Real.sqrt (osc a m) := by
    by_cases he : m=l
    · subst l
      simp
      exact osc_pos ha m
    · have hfind : l<Nat.find (balance_exists ha m) := by
        change l<balanceEnd ha m
        omega
      have hh := Nat.find_min (balance_exists ha m) hfind
      exact lt_of_not_ge (fun hb => hh ⟨lt_of_le_of_ne hml he,hb⟩)
  have hb : posPart a l≤osc a m :=
    (max_le (le_abs_self _) (abs_nonneg _)).trans (osc_term ha.1 hml)
  rw [hl,Finset.sum_Ico_succ_top hml]
  linarith

def balancedEndpoints {a : ℕ→ℝ} (ha : Conditional a) : ℕ→ℕ
  | 0 => balanceStart ha
  | k+1 => balanceEnd ha (balancedEndpoints ha k)

def balancedBlocks {a : ℕ→ℝ} (ha : Conditional a) : Blocks :=
  ⟨balancedEndpoints ha,strictMono_nat_of_lt_succ fun _ => (balanceEnd_spec ha _).1⟩

lemma balanced_properties {a : ℕ→ℝ} (ha : Conditional a) :
    let P := balancedBlocks ha
    (∀ k, 0<blockSum P (posPart a) k ∧ 0<blockSum P (negPart a) k ∧
        blockSum P (posPart a) k≤2*blockSum P (negPart a) k) ∧
    Tendsto (fun k => blockSum P (posPart a) k+blockSum P (negPart a) k) atTop (𝓝 0) := by
  let P := balancedBlocks ha
  let p := blockSum P (posPart a)
  let q := blockSum P (negPart a)
  let e := fun k => osc a (P.m k)
  have he0 (k : ℕ) : 0<e k := osc_pos ha _
  have hle (k : ℕ) : e k≤1/4 := balanceStart_bound ha (P.strict.monotone (Nat.zero_le k))
  have hp_low (k : ℕ) : Real.sqrt (e k)≤p k := (balanceEnd_spec ha _).2
  have hp_up (k : ℕ) : p k≤Real.sqrt (e k)+e k := balanceEnd_upper ha _
  have hd (k : ℕ) : |p k-q k|≤e k := by
    have he : p k-q k = psum a (P.m (k+1))-psum a (P.m k) := by
      unfold p q blockSum
      rw [← Finset.sum_sub_distrib,← sum_interval (P.strict.monotone (Nat.le_succ _))]
      exact Finset.sum_congr rfl (fun i _ => pos_sub_neg a i)
    rw [he]
    exact osc_diff ha.1 (P.strict.monotone (Nat.le_succ _)) le_rfl
  refine ⟨fun k => ?_,?_⟩
  · have hsqrt := sqrt_bound (he0 k).le (hle k)
    have hpos : 0<Real.sqrt (e k) := Real.sqrt_pos.mpr (he0 k)
    have hdc := abs_le.mp (hd k)
    exact ⟨by linarith [hp_low k],by linarith [hp_low k],by linarith [hp_low k]⟩
  · have ht : Tendsto e atTop (𝓝 0) := (osc_tendsto ha.1).comp P.strict.tendsto_atTop
    have ht' : Tendsto (fun k => Real.sqrt (e k)) atTop (𝓝 0) := by
      change Tendsto (Real.sqrt ∘ e) atTop (𝓝 0)
      simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp ht
    have hbound : Tendsto (fun k => 2*Real.sqrt (e k)+3*e k) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (2:ℝ))).mul ht').add
        ((tendsto_const_nhds (x := (3:ℝ))).mul ht)
    apply squeeze_zero (g := fun k => 2*Real.sqrt (e k)+3*e k)
    · intro k
      exact add_nonneg (Finset.sum_nonneg fun i _ => pos_nonneg a i)
        (Finset.sum_nonneg fun i _ => neg_nonneg a i)
    · intro k
      have hdc := abs_le.mp (hd k)
      linarith [hp_up k]
    · exact hbound

#print axioms balanced_properties

lemma diverges_scale {a : ℕ→ℝ} (h : Diverges a) {c : ℝ} (hc : 0<c) :
    Diverges (fun i => c*a i) := by
  refine tendsto_atTop.2 fun r => ?_
  filter_upwards [tendsto_atTop.1 h (r/c)] with n hn
  change r ≤ ∑ i∈Finset.range n,c*a i
  rw [← Finset.mul_sum]
  exact (div_le_iff₀ hc).mp hn |>.trans_eq (mul_comm _ _)

def fractionT (p q : ℝ) := min 1 (q/p)
def fractionR (p q : ℝ) := fractionT p q*p/q

lemma fraction_balance {p q N β : ℝ} (hp : 0≤p) (hq : 0≤q) (hN : 0<N)
    (hβ : 0≤β) (hpN : p≤2*N) (hqN : q≤N) (hz : p=0 → β=0) :
    InUnit (fractionT p q) ∧ InUnit (fractionR p q) ∧
      fractionT p q*p=fractionR p q*q ∧
      (1/2:ℝ)*(β*q/N)≤fractionT p q*β := by
  let t := fractionT p q
  let r := fractionR p q
  have ht : InUnit t := ⟨le_min zero_le_one (div_nonneg hq hp),min_le_left _ _⟩
  have htp : t*p≤q := by
    by_cases h : p=0
    · simp [h,hq]
    · exact (le_div_iff₀ (lt_of_le_of_ne hp (Ne.symm h))).mp (min_le_right _ _)
  have hr : InUnit r := by
    refine ⟨div_nonneg (mul_nonneg ht.1 hp) hq,?_⟩
    by_cases h : q=0
    · simp [r,fractionR,h]
    · exact (div_le_iff₀ (lt_of_le_of_ne hq (Ne.symm h))).mpr (by simpa using htp)
  have he : t*p=r*q := by
    by_cases hq' : q=0
    · simp [t,r,fractionT,fractionR,hq']
    · unfold r fractionR t
      rw [div_mul_cancel₀ _ hq']
  have hweight : (1/2:ℝ)*(β*q/N)≤t*β := by
    by_cases h : p=0
    · simp [hz h]
    · have hp' : 0<p := lt_of_le_of_ne hp (Ne.symm h)
      have ht' : q/(2*N)≤t := le_min ((div_le_iff₀ (by positivity : 0<2*N)).mpr (by linarith))
        (div_le_div_of_nonneg_left hq hp' hpN)
      calc
        _ = q/(2*N)*β := by field_simp [hN.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right ht' hβ
  exact ⟨ht,hr,he,hweight⟩

/-- A fractional selection supported on one ideal member. -/
def FractionalWitness (I : IdealNat) (a b : ℕ→ℝ) : Prop :=
  ∃ S∈I.sets, ∃ x : ℕ→ℝ, (∀ n, InUnit (x n)) ∧
    (∀ n, n∉S → x n=0) ∧ Converges (fun n => a n*x n) ∧ Diverges (fun n => b n*x n)

lemma fractional_positive {I : IdealNat} (hR : PropertyRPlus I)
    {a b : ℕ→ℝ} (ha : Conditional a) (hb : ∀ n, 0≤b n)
    {B : Set ℕ} (hB : B∈I.sets) (hBpos : ∀ i∈B, 0<a i)
    (hBdiv : Diverges (restrict B b)) : FractionalWitness I a b := by
  classical
  let P := balancedBlocks ha
  have hprop := balanced_properties ha
  let N := blockSum P (negPart a)
  let p := blockSum P (restrict B (posPart a))
  let β := blockSum P (restrict B b)
  have hN (k : ℕ) : 0<N k := (hprop.1 k).2.1
  have hp (k : ℕ) : 0≤p k := Finset.sum_nonneg fun i _ => restrict_nonneg (pos_nonneg a) B i
  have hβ (k : ℕ) : 0≤β k := Finset.sum_nonneg fun i _ => restrict_nonneg hb B i
  have hpN (k : ℕ) : p k≤2*N k := by
    calc
      _ ≤ blockSum P (posPart a) k := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : i∈B <;> simp [restrict,h,pos_nonneg]
      _ ≤ _ := (hprop.1 k).2.2
  have hp_zero (k : ℕ) (hz : p k=0) : β k=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hbi : i∈B
    · have h := Finset.single_le_sum (fun j _ => restrict_nonneg (pos_nonneg a) B j) hi
      change restrict B (posPart a) i ≤ p k at h
      have hh := hBpos i hbi
      simp [restrict,hbi,posPart,max_eq_left hh.le,hz] at h
      linarith
    · simp [restrict,hbi]
  let u := P.assemble (fun k i => β k*negPart a i/N k)
  have hu (i : ℕ) : 0≤u i := by
    by_cases hi : P.m 0 ≤ i
    · rw [show u i=β (P.index i)*negPart a i/N (P.index i) from by simp [u,Blocks.assemble,hi]]
      exact div_nonneg (mul_nonneg (hβ _) (neg_nonneg a i)) (hN _).le
    · simp [u,Blocks.assemble,hi]
  have hub (k : ℕ) : blockSum P u k=β k := by
    have he : blockSum P u k=∑ i∈P.interval k,β k*negPart a i/N k :=
      Finset.sum_congr rfl (fun i hi => P.assemble_at _ hi)
    rw [he,← Finset.sum_div,← Finset.mul_sum]
    change β k*N k/N k=β k
    field_simp [(hN k).ne']
  have hudiv : Diverges u := by
    apply (blocks_diverge_iff P hu).mp
    rw [funext hub]
    exact (blocks_diverge_iff P (restrict_nonneg hb B)).mpr hBdiv
  obtain ⟨C0,hC0,hCdiv⟩ := weight_selection hR hu hudiv
  let C := C0∩{i | a i<0}
  have hC : C∈I.sets := I.down Set.inter_subset_left hC0
  have hCneg (i : ℕ) (hi : i∈C) : a i<0 := hi.2
  have hCu : restrict C u = restrict C0 u := by
    funext i
    by_cases h : a i<0
    · simp [C,restrict,h]
    · have hz : negPart a i=0 := by simp [negPart,max_eq_right (neg_nonpos.mpr (not_lt.mp h))]
      have hu0 : u i=0 := by simp [u,Blocks.assemble,hz]
      simp [restrict,hu0]
  have hCdiv' : Diverges (restrict C u) := hCu.symm ▸ hCdiv
  let q := blockSum P (restrict C (negPart a))
  have hq (k : ℕ) : 0≤q k := Finset.sum_nonneg fun i _ => restrict_nonneg (neg_nonneg a) C i
  have hqN (k : ℕ) : q k≤N k := by
    apply Finset.sum_le_sum
    intro i _
    by_cases h : i∈C <;> simp [restrict,h,neg_nonneg]
  have hgamma (k : ℕ) : blockSum P (restrict C u) k=β k*q k/N k := by
    have he : blockSum P (restrict C u) k=
        ∑ i∈P.interval k,β k*restrict C (negPart a) i/N k := by
      apply Finset.sum_congr rfl
      intro i hi
      have he := P.assemble_at (fun k i => β k*negPart a i/N k) hi
      change u i=β k*negPart a i/N k at he
      by_cases h : i∈C <;> simp [restrict,h,he]
    rw [he,← Finset.sum_div,← Finset.mul_sum]
    rfl
  have hgdiv : Diverges (fun k => β k*q k/N k) := by
    rw [← funext hgamma]
    exact (blocks_diverge_iff P (restrict_nonneg hu C)).mpr hCdiv'
  let t := fun k => fractionT (p k) (q k)
  let r := fun k => fractionR (p k) (q k)
  have hcoeff (k : ℕ) := fraction_balance (hp k) (hq k) (hN k) (hβ k) (hpN k) (hqN k) (hp_zero k)
  let f : ℕ→ℕ→ℝ := fun k i => if i∈B then t k else if i∈C then r k else 0
  let x := P.assemble f
  have hx (i : ℕ) : InUnit (x i) := by
    by_cases hi : P.m 0 ≤ i
    · rw [show x i=f (P.index i) i by simp [x,Blocks.assemble,hi]]
      dsimp [f]
      split_ifs
      · exact (hcoeff _).1
      · exact (hcoeff _).2.1
      · exact ⟨le_rfl,zero_le_one⟩
    · simp [x,Blocks.assemble,hi,InUnit]
  have hsupport (i : ℕ) (hi : i∉B∪C) : x i=0 := by
    have hn : i∉B ∧ i∉C := by simpa using hi
    simp [x,Blocks.assemble,f,hn.1,hn.2]
  have hblock (k : ℕ) : blockSum P (fun i => a i*x i) k=0 := by
    have he : blockSum P (fun i => a i*x i) k =
        ∑ i∈P.interval k,(t k*restrict B (posPart a) i-r k*restrict C (negPart a) i) := by
      apply Finset.sum_congr rfl
      intro i hi
      change a i*x i = _
      rw [show x i=f k i from P.assemble_at f hi]
      by_cases hbi : i∈B
      · have hpos := hBpos i hbi
        have hnc : i∉C := fun hc => (not_lt_of_ge hpos.le) (hCneg i hc)
        simp [f,hbi,hnc,restrict,posPart,max_eq_left hpos.le,mul_comm]
      · by_cases hci : i∈C
        · have hneg := hCneg i hci
          simp [f,hbi,hci,restrict,negPart,max_eq_left (_root_.neg_nonneg.mpr hneg.le)]
          ring
        · simp [f,hbi,hci,restrict]
    rw [he,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
    change t k*p k-r k*q k=0
    exact sub_eq_zero.mpr (hcoeff k).2.2.1
  have hboundary (k : ℕ) : psum (fun i => a i*x i) (P.m k)=psum (fun i => a i*x i) (P.m 0) := by
    have h := partial_blocks P (fun i => a i*x i) k
    have hh : psum (blockSum P (fun i => a i*x i)) k=0 := by simp [psum,hblock]
    linarith
  have hconv : Converges (fun i => a i*x i) := by
    apply converges_of_blocks P (r := psum (fun i => a i*x i) (P.m 0))
      (err := fun k => blockSum P (posPart a) k+blockSum P (negPart a) k)
    · simpa only [hboundary] using (tendsto_const_nhds : Tendsto
        (fun _ : ℕ => psum (fun i => a i*x i) (P.m 0)) atTop (𝓝 (psum (fun i => a i*x i) (P.m 0))))
    · exact hprop.2
    · intro k n hkn hnk
      rw [← sum_interval hkn]
      calc
        _ ≤ ∑ i∈Finset.Ico (P.m k) n, |a i*x i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i∈Finset.Ico (P.m k) n, (posPart a i+negPart a i) := by
          apply Finset.sum_le_sum
          intro i _
          rw [pos_add_neg,abs_mul,abs_of_nonneg (hx i).1]
          exact mul_le_of_le_one_right (abs_nonneg _) (hx i).2
        _ ≤ ∑ i∈P.interval k,(posPart a i+negPart a i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl hnk)
            (fun i _ _ => add_nonneg (pos_nonneg a i) (neg_nonneg a i))
        _ = _ := Finset.sum_add_distrib
  have hmass (k : ℕ) : t k*β k≤blockSum P (fun i => b i*x i) k := by
    calc
      _ = ∑ i∈P.interval k,t k*restrict B b i := by unfold β blockSum; rw [Finset.mul_sum]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [show x i=f k i from P.assemble_at f hi]
        by_cases hbi : i∈B
        · simp [restrict,hbi,f,mul_comm]
        · simp [restrict,hbi]
          exact mul_nonneg (hb i) (by
            by_cases hci : i∈C
            · simpa [f,hbi,hci] using (hcoeff k).2.1.1
            · simp [f,hbi,hci])
  have hdiv : Diverges (fun i => b i*x i) := by
    apply (blocks_diverge_iff P (fun i => mul_nonneg (hb i) (hx i).1)).mp
    exact diverges_mono (fun k => ((hcoeff k).2.2.2).trans (hmass k))
      (diverges_scale hgdiv (by norm_num : (0:ℝ)<1/2))
  exact ⟨B∪C,I.union hB hC,x,hx,hsupport,hconv,hdiv⟩

#print axioms fractional_positive

lemma fractional_exists {I : IdealNat} (hR : PropertyRPlus I)
    {a b : ℕ→ℝ} (ha : Conditional a) (hb : ∀ n, 0≤b n) (hdiv : Diverges b) :
    FractionalWitness I a b := by
  classical
  obtain ⟨B,hB,hBd⟩ := weight_selection hR hb hdiv
  let Bp := B∩{i | 0<a i}
  let Bn := B∩{i | a i<0}
  let Bz := B∩{i | a i=0}
  by_cases hp : Diverges (restrict Bp b)
  · exact fractional_positive hR ha hb (I.down Set.inter_subset_left hB)
      (fun i hi => hi.2) hp
  by_cases hn : Diverges (restrict Bn b)
  · obtain ⟨S,hS,x,hx,hxs,hconv,hd⟩ := fractional_positive hR (conditional_neg ha) hb
      (I.down (show Bn⊆B from Set.inter_subset_left) hB) (fun i hi => neg_pos.mpr hi.2) hn
    refine ⟨S,hS,x,hx,hxs,?_ ,hd⟩
    have hh := converges_neg hconv
    simpa only [neg_mul,neg_neg] using hh
  by_cases hz : Diverges (restrict Bz b)
  · let x := restrict Bz (fun _ => 1)
    refine ⟨Bz,I.down Set.inter_subset_left hB,x,?_ ,?_ ,?_ ,?_⟩
    · intro i; by_cases hi : i∈Bz <;> simp [x,restrict,hi,InUnit]
    · intro i hi; simp [x,restrict,hi]
    · have heq : (fun i => a i*x i) = fun _ => 0 := by
        funext i
        by_cases hi : i∈Bz
        · have hzero : a i=0 := hi.2
          simp [x,restrict,hi,hzero]
        · simp [x,restrict,hi]
      rw [heq]
      refine ⟨0,?_⟩
      have hzero : psum (fun _ => 0) = fun _ => 0 := by funext n; simp [psum]
      rw [hzero]
      exact tendsto_const_nhds
    · have heq : (fun i => b i*x i)=restrict Bz b := by
        funext i
        by_cases hi : i∈Bz <;> simp [x,restrict,hi]
      rwa [heq]
  exfalso
  have hps : Summable (restrict Bp b) :=
    not_not.mp (mt (not_summable_iff_diverges (restrict_nonneg hb Bp)).mp hp)
  have hns : Summable (restrict Bn b) :=
    not_not.mp (mt (not_summable_iff_diverges (restrict_nonneg hb Bn)).mp hn)
  have hzs : Summable (restrict Bz b) :=
    not_not.mp (mt (not_summable_iff_diverges (restrict_nonneg hb Bz)).mp hz)
  have he : restrict B b=fun i => restrict Bp b i+restrict Bn b i+restrict Bz b i := by
    funext i
    by_cases hi : i∈B
    · rcases lt_trichotomy (a i) 0 with h | h | h
      · simp [restrict,Bp,Bn,Bz,hi,h,h.ne,not_lt_of_ge h.le]
      · simp [restrict,Bp,Bn,Bz,hi,h]
      · simp [restrict,Bp,Bn,Bz,hi,h,h.ne',not_lt_of_ge h.le]
    · simp [restrict,Bp,Bn,Bz,hi]
  exact ((not_summable_iff_diverges (restrict_nonneg hb B)).mpr hBd)
    (he.symm ▸ (hps.add hns).add hzs)

lemma convergent_terms_zero {a : ℕ→ℝ} (ha : Converges a) : Tendsto a atTop (𝓝 0) := by
  obtain ⟨r,hr⟩ := ha
  have hh := (hr.comp (tendsto_add_atTop_nat 1)).sub hr
  convert hh using 1
  · funext n
    change a n=psum a (n+1)-psum a n
    rw [show psum a (n+1)=psum a n+a n from Finset.sum_range_succ a n]
    ring
  · simp

def geom (k : ℕ) : ℝ := (1/2:ℝ)^k
lemma geom_pos (k : ℕ) : 0<geom k := by unfold geom; positivity
lemma geom_tendsto : Tendsto geom atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
lemma geom_summable : Summable geom := summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma cut_exists {a : ℕ→ℝ} (ha : Tendsto a atTop (𝓝 0)) (k : ℕ) :
    ∃ N, ∀ n≥N, |a n|≤geom k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp ha) (geom k) (geom_pos k))
  exact ⟨N,fun n hn => by simpa only [Real.dist_eq,sub_zero] using (hN n hn).le⟩

def roundingEndpoints {a : ℕ→ℝ} (ha : Tendsto a atTop (𝓝 0)) : ℕ→ℕ
  | 0 => Classical.choose (cut_exists ha 0)
  | k+1 => max (roundingEndpoints ha k+1) (Classical.choose (cut_exists ha (k+1)))

def roundingBlocks {a : ℕ→ℝ} (ha : Tendsto a atTop (𝓝 0)) : Blocks :=
  ⟨roundingEndpoints ha,strictMono_nat_of_lt_succ fun k =>
    (Nat.lt_succ_self (roundingEndpoints ha k)).trans_le (le_max_left _ _)⟩

lemma roundingBlock_bound {a : ℕ→ℝ} (ha : Tendsto a atTop (𝓝 0)) (k : ℕ)
    {n : ℕ} (hn : (roundingBlocks ha).m k≤n) : |a n|≤geom k := by
  cases k with
  | zero => exact Classical.choose_spec (cut_exists ha 0) n hn
  | succ k =>
    apply Classical.choose_spec (cut_exists ha (k+1)) n
    exact (le_max_right _ _).trans hn

def mask (m : ℕ) (f : ℕ→ℝ) (i : ℕ) : ℝ :=
  if m ≤ i then f i else 0

lemma masked_psum (m n : ℕ) (f : ℕ→ℝ) :
    psum (mask m f) n = ∑ i∈Finset.Ico m n,f i := by
  classical
  have hsub : Finset.Ico m n⊆Finset.range n :=
    fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  unfold psum
  rw [← Finset.sum_subset hsub (fun i hi hnot => ?_)]
  · exact Finset.sum_congr rfl (fun i hi => by simp [mask,(Finset.mem_Ico.mp hi).1])
  · have hnm : ¬ (m ≤ i) := fun h => hnot (Finset.mem_Ico.mpr ⟨h,Finset.mem_range.mp hi⟩)
    simp [mask,hnm]

set_option maxHeartbeats 1000000 in
/-- Infinite rounding with genuine convergence at every natural index.
The coarse block bounds are summable and tend to zero. -/
theorem rounded_selection {I : IdealNat} {a b : ℕ→ℝ} (ha : Converges a)
    (hb : ∀ n, 0≤b n) (hfrac : FractionalWitness I a b) :
    ∃ W∈I.sets, Converges (restrict W a) ∧ Diverges (restrict W b) := by
  classical
  obtain ⟨S,hS,x,hx,hxs,hxconv,hxdiv⟩ := hfrac
  let P := roundingBlocks (convergent_terms_zero ha)
  let A := fun k => mask (P.m k) a
  let B := fun k => mask (P.m k) b
  let U := fun k => mask (P.m k) x
  have hA (k i : ℕ) (_hi : i<P.m (k+1)) : |A k i|≤geom k := by
    by_cases h : P.m k ≤ i
    · simpa [A,mask,h] using roundingBlock_bound (convergent_terms_zero ha) k h
    · simp [A,mask,h,(geom_pos k).le]
  have hB (k i : ℕ) (_hi : i<P.m (k+1)) : 0≤B k i := by
    by_cases h : P.m k ≤ i <;> simp [B,mask,h,hb]
  have hU (k i : ℕ) (_hi : i<P.m (k+1)) : InUnit (U k i) := by
    by_cases h : P.m k ≤ i
    · simpa [U,mask,h] using hx i
    · simp [U,mask,h,InUnit]
  have he (k : ℕ) : ∃ Y : ℕ→ℝ, RoundSpec (P.m (k+1)) (A k) (B k) (U k) Y (geom k) :=
    finite_round _ _ _ _ _ (geom_pos k).le (hA k) (hB k) (hU k)
  choose Y hY using he
  let y := P.assemble Y
  have hy (n : ℕ) : Integral (y n) := by
    by_cases h : P.m 0 ≤ n
    · rw [show y n=Y (P.index n) n from P.assemble_at Y (P.mem_index h)]
      exact (hY (P.index n)).1 n (P.lt_end n)
    · exact Or.inl (by simp [y,Blocks.assemble,h])
  have hys (n : ℕ) (hn : n∉S) : y n=0 := by
    by_cases h : P.m 0 ≤ n
    · rw [show y n=Y (P.index n) n from P.assemble_at Y (P.mem_index h)]
      have hU0 : U (P.index n) n=0 := by simp [U,mask,hxs n hn]
      exact ((hY _).2.1 n (P.lt_end n) (Or.inl hU0)).trans hU0
    · simp [y,Blocks.assemble,h]
  let W : Set ℕ := {n | y n=1}
  have hW : W∈I.sets := I.down (fun n hn => by
    by_contra h
    exact zero_ne_one (by rw [← hys n h]; exact hn)) hS
  have hrestrict (f : ℕ→ℝ) : restrict W f = fun i => f i*y i := by
    funext i
    rcases hy i with h | h
    · have hn : i∉W := by simp [W,h]
      simp [restrict,hn,h]
    · have hn : i∈W := h
      simp [restrict,hn,h]
  have hutility (k : ℕ) : blockSum P (fun i => b i*x i) k≤blockSum P (fun i => b i*y i) k := by
    have heq₁ : (fun i => B k i*U k i)=mask (P.m k) (fun i => b i*x i) := by
      funext i
      by_cases hi : P.m k ≤ i <;> simp [mask,B,U,hi]
    have heq₂ : (fun i => B k i*Y k i)=mask (P.m k) (fun i => b i*Y k i) := by
      funext i
      by_cases hi : P.m k ≤ i <;> simp [mask,B,hi]
    have h := (hY k).2.2.1
    rw [heq₁,heq₂,masked_psum,masked_psum] at h
    have heq₃ : blockSum P (fun i => b i*y i) k=∑ i∈P.interval k,b i*Y k i := by
      apply Finset.sum_congr rfl
      intro i hi
      have he := P.assemble_at Y hi
      change y i=Y k i at he
      simp [he]
    rw [heq₃]
    exact h
  have hdiv : Diverges (fun i => b i*y i) :=
    (blocks_diverge_iff P (fun i => mul_nonneg (hb i) (integral_unit (hy i)).1)).mp
      (diverges_mono hutility
        ((blocks_diverge_iff P (fun i => mul_nonneg (hb i) (hx i).1)).mpr hxdiv))
  let err : ℕ→ℝ := fun i => a i*(y i-x i)
  have hprefix (k j : ℕ) (hl : P.m k≤j) (hr : j≤P.m (k+1)) :
      |psum err j-psum err (P.m k)|≤geom k := by
    have heq : (fun i => A k i*(Y k i-U k i)) =
        mask (P.m k) (fun i => a i*(Y k i-x i)) := by
      funext i
      by_cases h : P.m k ≤ i <;> simp [A,U,mask,h]
    have hd : Delta (A k) (U k) (Y k) j =
        ∑ i∈Finset.Ico (P.m k) j,err i := by
      unfold Delta
      rw [heq,masked_psum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i∈P.interval k := Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp hi).1,((Finset.mem_Ico.mp hi).2.trans_le hr)⟩
      have h := P.assemble_at Y hi'
      change y i=Y k i at h
      simp [err,h]
    rw [← sum_interval hl,← hd]
    exact (hY k).2.2.2 j hr
  have herrabs : Summable (fun k => |blockSum P err k|) := by
    apply geom_summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    intro k
    rw [blockSum_eq]
    exact hprefix k (P.m (k+1)) (P.strict.monotone (Nat.le_succ _)) le_rfl
  have herrsum : Summable (blockSum P err) := herrabs.of_norm
  have hbnd : Tendsto (fun k => psum err (P.m k)) atTop
      (𝓝 ((∑' k,blockSum P err k)+psum err (P.m 0))) := by
    have ht := herrsum.hasSum.tendsto_sum_nat.add (tendsto_const_nhds (x := psum err (P.m 0)))
    convert ht using 1
    funext k
    change psum err (P.m k)=psum (blockSum P err) k+psum err (P.m 0)
    rw [partial_blocks]
    ring
  have herrconv : Converges err := converges_of_blocks P hbnd geom_tendsto hprefix
  have hconv : Converges (fun i => a i*y i) := by
    have heq : (fun i => a i*y i)=fun i => a i*x i+err i := by
      funext i; simp only [err]; ring
    rw [heq]
    exact converges_add hxconv herrconv
  exact ⟨W,hW,by rwa [hrestrict],by rwa [hrestrict]⟩

theorem convergent_divergent_subseries {I : IdealNat} (hR : PropertyRPlus I)
    {a b : ℕ→ℝ} (ha : Conditional a) (hb : ∀ n, 0≤b n) (hd : Diverges b) :
    ∃ W∈I.sets, Converges (restrict W a) ∧ Diverges (restrict W b) :=
  rounded_selection ha.1 hb (fractional_exists hR ha hb hd)

/-- The full original question, actually conditional (not possibly
absolute) and divergent in the second series, in their original order. -/
theorem question813 {I : IdealNat} (hR : PropertyR I)
    {a b : ℕ→ℝ} (ha : Conditional a) (hb : ∀ n, 0<b n) (hd : Diverges b) :
    ∃ W∈I.sets, Conditional (restrict W a) ∧ Diverges (restrict W b) := by
  classical
  obtain ⟨W0,hW0,hconv,hwdiv⟩ := convergent_divergent_subseries hR.1 ha
    (fun n => (hb n).le) hd
  by_cases h0 : Summable (fun n => |restrict W0 a n|)
  · have hdivabs := (not_summable_iff_diverges (fun n => abs_nonneg (a n))).mp ha.2
    obtain ⟨W1,hW1,hc1,hd1⟩ := convergent_divergent_subseries hR.1 ha
      (fun n => abs_nonneg (a n)) hdivabs
    let W := W0∪W1
    have hs : Summable (fun n => |restrict (W0\W1) a n|) := by
      rw [restrict_abs] at h0 ⊢
      exact h0.of_nonneg_of_le (restrict_nonneg (fun n => abs_nonneg (a n)) _)
        (restrict_mono Set.sdiff_subset (fun n => abs_nonneg (a n)))
    have heq : restrict W a=fun n => restrict W1 a n+restrict (W0\W1) a n := by
      funext n
      by_cases h0 : n∈W0 <;> by_cases h1 : n∈W1 <;> simp [W,restrict,h0,h1]
    have hcw : Converges (restrict W a) := by
      rw [heq]
      exact converges_add hc1 (converges_of_abs_summable hs)
    have hdivW : Diverges (restrict W (fun n => |a n|)) :=
      restrict_diverges_mono Set.subset_union_right (fun n => abs_nonneg (a n)) hd1
    have hnot : ¬ Summable (fun n => |restrict W a n|) := by
      rw [restrict_abs]
      exact (not_summable_iff_diverges (restrict_nonneg (fun n => abs_nonneg (a n)) W)).mpr hdivW
    exact ⟨W,I.union hW0 hW1,⟨hcw,hnot⟩,
      restrict_diverges_mono Set.subset_union_left (fun n => (hb n).le) hwdiv⟩
  · exact ⟨W0,hW0,⟨hconv,h0⟩,hwdiv⟩

#print axioms rounded_selection
#print axioms question813

end
end ConditionalSubseriesIdeal
