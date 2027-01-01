module

public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Topology.ClopenBox
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Logic.Equiv.List
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Brendle–Hrušák–Parente Q3.16：随机代数分划到 localization 的 Tukey 方向 -/
@[expose] public section
namespace RandomRefinement

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology symmDiff Classical

abbrev X := ℕ → ZMod 2
noncomputable def R_μ : Measure X :=
  Measure.addHaarMeasure ⟨⟨univ,isCompact_univ⟩,by simp⟩
local instance : IsProbabilityMeasure R_μ := ⟨Measure.addHaarMeasure_self⟩
local notation "μ₀" => R_μ

/-- 可数 Borel 分划的标签；零测纤维允许存在，精确细化只要求几乎处处。 -/
abbrev R_Label := {f : X → ℕ // Measurable f}
def R_exact (p q : R_Label) : Prop := ∃ l : ℕ → ℕ, ∀ᵐ x ∂μ₀, p.1 x = l (q.1 x)
def R_merge (s : Finset ℕ) (j : ℕ) := if j∈s then 0 else j+1
def R_almost (p q : R_Label) : Prop :=
  ∃ s : Finset ℕ, ∃ l : ℕ → ℕ, ∀ᵐ x ∂μ₀, R_merge s (p.1 x) = l (q.1 x)

def R_err (p q : X → ℕ) : Set X := {x | p x ≠ q x}

private theorem R_factor (p q : X → ℕ) (S : Set X)
    (h : ∀ x∈S, ∀ y∈S, q x=q y → p x=p y) :
    ∃ l : ℕ → ℕ, ∀ x∈S, p x=l (q x) := by
  classical
  let l (j : ℕ) := if h : ∃ x∈S, q x=j then p h.choose else 0
  refine ⟨l,fun x hx => ?_⟩
  have h' : ∃ a∈S, q a=q x := ⟨x,hx,rfl⟩
  rw [show l (q x) = p h'.choose by simp [l,h']]
  exact h x hx h'.choose h'.choose_spec.1 h'.choose_spec.2.symm

/-- 标签的精确细化等价于每个目标纤维几乎处处落在单一源纤维。 -/
theorem R_exact_iff (p q : R_Label) :
    R_exact p q ↔ ∀ j, ∃ k, ∀ᵐ x ∂μ₀, q.1 x=j → p.1 x=k := by
  constructor
  · rintro ⟨l,hl⟩ j
    exact ⟨l j,hl.mono fun x hx hj => hj ▸ hx⟩
  · intro h
    choose l hl using h
    exact ⟨l,(ae_all_iff.mpr hl).mono fun x hx => hx (q.1 x) rfl⟩

private theorem R_tail {f : X → ℕ} (hf : Measurable f) {ε : ℝ≥0∞} (hε : 0<ε) :
    ∃ n, μ₀ {x | n ≤ f x} < ε := by
  let S (n : ℕ) := {x | n ≤ f x}
  have hs (n) : MeasurableSet (S n) := measurableSet_le measurable_const hf
  have hm : Antitone S := fun a b hab x hx => hab.trans hx
  have he : (⋂ n, S n) = ∅ := by
    ext x
    simp [S]
    exact ⟨f x+1,by omega⟩
  have ht := tendsto_measure_iInter_atTop (μ := μ₀) (fun n => (hs n).nullMeasurableSet) hm
    ⟨0,measure_ne_top μ₀ _⟩
  rw [he,measure_empty] at ht
  exact (ht.eventually (gt_mem_nhds hε)).exists

private theorem R_clopen {D : Set X} (hD : MeasurableSet D) {ε : ℝ≥0∞} (hε : 0<ε) :
    ∃ q : Clopens X, μ₀ ((q : Set X) ∆ D) < ε := by
  let C : Set (Set X) := {s | IsClopen s}
  have hC : IsSetAlgebra C := ⟨isClopen_empty,fun _ h => h.compl,fun _ _ h k => h.union k⟩
  obtain ⟨q,hq,h⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ₀)
    hC.isSetRing ⟨{univ},countable_singleton _,by simp [C,isClopen_univ],by simp⟩
    (BorelSpace.measurable_eq.trans isTopologicalBasis_isClopen.borel_eq_generateFrom) hD hε
  exact ⟨⟨q,hq⟩,h⟩

/-- 用有限开闭集表编码局部常值标签：第一个命中的开闭集下标。 -/
noncomputable def R_eval : List (Clopens X) → X → ℕ
  | [],_ => 0
  | a::l,x => if x∈a then 0 else R_eval l x+1

private theorem R_eval_meas (l : List (Clopens X)) : Measurable (R_eval l) := by
  classical
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    exact Measurable.ite a.2.2.measurableSet measurable_const (ih.add measurable_const)

private theorem R_eval_match (l : List (Clopens X)) (x : X) (i : ℕ) (hi : i<l.length)
    (h : ∀ j : Fin l.length, x∈l[j] ↔ j.1=i) : R_eval l x=i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => have ha := (h ⟨0,by simp⟩).mpr rfl; simp [R_eval] at ha ⊢; exact ha
    | succ i =>
      have ha : x∉a := fun ha => by have he := (h ⟨0,by simp⟩).mp ha; simp at he
      have he : R_eval l x=i := ih i (by simpa using hi)
        (fun j => by simpa using h ⟨j+1,by simp⟩)
      simp [R_eval,ha,he]

private theorem R_eval_approx (p : R_Label) {ε : ℝ≥0} (hε : 0<ε) :
    ∃ l : List (Clopens X), μ₀ (R_err p.1 (R_eval l)) < ε := by
  classical
  obtain ⟨N,hN⟩ := R_tail p.2 (show 0<(↑(ε/2) : ℝ≥0∞) by exact_mod_cast (by positivity : 0<ε/2))
  let δ : ℝ≥0 := ε / (2*(N+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hf (i : Fin N) : ∃ q : Clopens X, μ₀ ((q : Set X) ∆ {x | p.1 x=i.1}) < δ :=
    R_clopen (measurableSet_eq_fun p.2 measurable_const) (by exact_mod_cast hδ)
  choose q hq using hf
  let l := List.ofFn q
  have hsub : R_err p.1 (R_eval l) ⊆
      {x | N≤p.1 x} ∪ ⋃ i : Fin N, ((q i : Set X) ∆ {x | p.1 x=i.1}) := by
    intro x hx
    by_contra hh
    have he : p.1 x < N := not_le.mp (fun h => hh (Or.inl h))
    apply hx
    symm
    apply R_eval_match l x (p.1 x) (by simpa [l] using he)
    intro j
    have hj : j.1<N := by simpa [l] using j.2
    have hiff : x∈q ⟨j.1,hj⟩ ↔ p.1 x=j.1 := by
      have hn := fun h => hh (Or.inr (mem_iUnion.mpr ⟨⟨j.1,hj⟩,h⟩))
      simp only [Set.mem_symmDiff,Set.mem_ofPred_eq] at hn
      tauto
    simpa [l,eq_comm] using hiff
  refine ⟨l,(measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt ?_)⟩
  have hsum : μ₀ (⋃ i : Fin N, ((q i : Set X) ∆ {x | p.1 x=i.1})) ≤ (N : ℝ≥0∞)*δ :=
    (measure_iUnion_fintype_le μ₀ _).trans (by
      calc
        _ ≤ ∑ i : Fin N, (δ : ℝ≥0∞) := Finset.sum_le_sum fun i _ => (hq i).le
        _ = _ := by simp [nsmul_eq_mul])
  have hd : (N : ℝ≥0∞)*δ ≤ ↑(ε/2) := by
    norm_cast
    dsimp [δ]
    calc
      _ ≤ ((N:ℝ≥0)+1)*(ε/(2*((N:ℝ≥0)+1))) := by gcongr; simp
      _ = ε/2 := by field_simp
  exact (ENNReal.add_lt_add_of_lt_of_le (measure_ne_top μ₀ _) hN (hsum.trans hd)).trans_eq (by norm_cast; exact add_halves ε)

/-- 以配对函数编码有限标签向量，等码必有各对应分量相同。 -/
def R_vec : List R_Label → X → ℕ
  | [],_ => 0
  | p::L,x => Nat.pair (p.1 x) (R_vec L x)

theorem R_pair_meas {f g : X → ℕ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => Nat.pair (f x) (g x)) :=
  (measurable_of_countable (fun p : ℕ × ℕ => Nat.pair p.1 p.2)).comp (hf.prodMk hg)

theorem R_vec_meas (L : List R_Label) : Measurable (R_vec L) := by
  induction L with
  | nil => exact measurable_const
  | cons p L ih => exact R_pair_meas p.2 ih

private theorem R_vec_eq (L : List R_Label) {x y : X} (h : R_vec L x=R_vec L y)
    {p : R_Label} (hp : p∈L) : p.1 x=p.1 y := by
  induction L with
  | nil => simp at hp
  | cons a L ih =>
    have he := Nat.pair_eq_pair.mp h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact he.1
    · exact ih he.2 hp

def R_pack (t : R_Label) (L : ℕ → List R_Label) : R_Label :=
  ⟨fun x => Nat.pair (t.1 x) (R_vec (L (t.1 x)) x),
    R_pair_meas t.2 ((measurable_from_prod_countable_left (f := fun p : X × ℕ => R_vec (L p.2) p.1) (fun n => R_vec_meas (L n))).comp
      (measurable_id.prodMk t.2))⟩

/-- Borel–Cantelli 后以最小稳定层编号；在零测例外集上赋任意值。 -/
private theorem R_stage (D : ℕ → Set X) (hD : ∀ n, MeasurableSet (D n))
    (hs : (∑' n, μ₀ (D n)ᶜ) ≠ ∞) (k : ℕ) :
    ∃ t : R_Label, ∀ᵐ x ∂μ₀, k≤t.1 x ∧ ∀ m≥t.1 x, x∈D m := by
  classical
  let P (n : ℕ) := {x : X | k≤n ∧ ∀ m≥n, x∈D m}
  have hP (n) : MeasurableSet (P n) := by
    have he : P n = (if k≤n then ⋂ m : {m : ℕ // n≤m}, D m.1 else ∅) := by
      ext x
      by_cases h : k≤n <;> simp [P,h,Subtype.forall]
    rw [he]
    split
    · exact MeasurableSet.iInter fun m => hD m
    · exact MeasurableSet.empty
  let S := ⋃ n, P n
  have hS : MeasurableSet S := MeasurableSet.iUnion hP
  have hcov (x : X) : ∃ n, x∈P n ∪ Sᶜ := by
    by_cases hx : x∈S
    · obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact ⟨n,Or.inl hn⟩
    · exact ⟨0,Or.inr hx⟩
  let t : R_Label := ⟨fun x => Nat.find (hcov x),
    measurable_find hcov fun n => (hP n).union hS.compl⟩
  refine ⟨t,?_⟩
  filter_upwards [ae_eventually_notMem hs] with x hx
  obtain ⟨n,hn⟩ := eventually_atTop.mp hx
  have hxS : x∈S := mem_iUnion.mpr ⟨max k n,le_max_left ..,fun m hm => by
    exact not_not.mp (hn m ((le_max_right _ _).trans hm))⟩
  exact (Nat.find_spec (hcov x)).resolve_right (by simpa using hxS)

/-- 可和误差取几何权重再除以相邻两层的最大边数。 -/
noncomputable def R_eps (n : ℕ) : ℝ≥0 := (2⁻¹)^n / (((n : ℝ≥0)+1)*((n : ℝ≥0)+2))

private theorem R_eps_pos (n) : 0<R_eps n := by unfold R_eps; positivity
private theorem R_eps_bound (n) : R_eps n ≤ (2⁻¹ : ℝ≥0)^n := by
  unfold R_eps
  apply div_le_self
  · positivity
  · exact one_le_mul_of_one_le_of_one_le (by simp) (by exact_mod_cast (by omega : 1≤n+2))
private theorem R_eps_step (n) : R_eps (n+1) ≤ R_eps n := by
  unfold R_eps
  have hp : (2⁻¹ : ℝ≥0)^(n+1) ≤ (2⁻¹ : ℝ≥0)^n :=
    pow_le_pow_right_of_le_one' (by norm_num) (Nat.le_succ n)
  have hd : (((n : ℝ≥0)+1)*((n : ℝ≥0)+2)) ≤
      (((↑(n+1) : ℝ≥0)+1)*((↑(n+1) : ℝ≥0)+2)) := by
    push_cast
    gcongr <;> simp
  exact div_le_div₀ (by positivity) hp (by positivity) hd

private theorem R_summable {s : ℕ → Set X} (h : ∀ n, μ₀ (s n) ≤ (2⁻¹ : ℝ≥0∞)^n) :
    (∑' n, μ₀ (s n)) ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric_two]; simp) (tsum_le_tsum h)

abbrev R_Slalom := {σ : ℕ → Finset ℕ // ∀ n, (σ n).card ≤ n+1}

noncomputable def R_edge (q : ℕ → R_Label) (n : ℕ) (p : ℕ × ℕ) : Set X :=
  if μ₀ (R_err (q p.1).1 (q p.2).1) ≤ ↑(2*R_eps n) then R_err (q p.1).1 (q p.2).1 else ∅

noncomputable def R_bad (q : ℕ → R_Label) (σ : R_Slalom) (n : ℕ) : Set X :=
  ⋃ p∈(σ.1 n).product (σ.1 (n+1)), R_edge q n p

private theorem R_bad_meas (q : ℕ → R_Label) (σ : R_Slalom) (n : ℕ) :
    MeasurableSet (R_bad q σ n) := by
  apply MeasurableSet.iUnion
  intro p
  apply MeasurableSet.iUnion
  intro _
  unfold R_edge
  split
  · exact (measurableSet_eq_fun (q p.1).2 (q p.2).2).compl
  · exact MeasurableSet.empty

private theorem R_bad_sum (q : ℕ → R_Label) (σ : R_Slalom) :
    (∑' n, μ₀ (R_bad q σ n)) ≠ ∞ := by
  have h (n : ℕ) : μ₀ (R_bad q σ n) ≤ 2*(2⁻¹ : ℝ≥0∞)^n := by
    have hb (p : ℕ × ℕ) : μ₀ (R_edge q n p) ≤ ↑(2*R_eps n) := by
      unfold R_edge
      split <;> simp_all
    calc
      _ ≤ ∑ p∈(σ.1 n).product (σ.1 (n+1)), μ₀ (R_edge q n p) :=
        measure_biUnion_finset_le _ _
      _ ≤ ∑ _p∈(σ.1 n).product (σ.1 (n+1)), (↑(2*R_eps n) : ℝ≥0∞) :=
        Finset.sum_le_sum fun p _ => hb p
      _ ≤ 2*(2⁻¹ : ℝ≥0∞)^n := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        have he : (↑((n+1)*(n+2)) : ℝ≥0)* (2*R_eps n) = 2*(2⁻¹ : ℝ≥0)^n := by
          unfold R_eps
          push_cast
          field_simp
        calc
          _ ≤ (↑((n+1)*(n+2)) : ℝ≥0∞)*↑(2*R_eps n) := by
            gcongr
            have hc := Finset.card_product (σ.1 n) (σ.1 (n+1))
            change ((σ.1 n).product (σ.1 (n+1))).card = (σ.1 n).card*(σ.1 (n+1)).card at hc
            rw [hc]
            exact Nat.mul_le_mul (σ.2 n) (σ.2 (n+1))
          _ = _ := by
            rw [← ENNReal.coe_natCast,← ENNReal.coe_mul,he]
            simp only [ENNReal.coe_mul,ENNReal.coe_two,ENNReal.coe_pow,ENNReal.coe_inv_two]
  apply ne_top_of_le_ne_top _ (tsum_le_tsum h)
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
  finiteness

/-- 同一 slalom 的同一尾部，给出一个同时精确细化所有合法极限标签的分划。 -/
theorem R_uniform_refine (q : ℕ → R_Label) (σ : R_Slalom) (k : ℕ) :
    ∃ b : R_Label, ∀ (p : R_Label) (a : ℕ → ℕ),
      (∀ n, μ₀ (R_err p.1 (q (a n)).1) < R_eps n) →
      (∀ n≥k, a n∈σ.1 n) → R_exact p b := by
  obtain ⟨t,ht⟩ := R_stage (fun n => (R_bad q σ n)ᶜ) (fun n => (R_bad_meas q σ n).compl)
    (by simpa using R_bad_sum q σ) k
  let L (n : ℕ) := (σ.1 n).toList.map q
  let b := R_pack t L
  refine ⟨b,fun p a ha hσ => ?_⟩
  have hlim : ∀ᵐ x ∂μ₀, ∀ᶠ n in atTop, p.1 x=(q (a n)).1 x :=
    by
      have hs := R_summable (s := fun n => R_err p.1 (q (a n)).1) fun n =>
        (ha n).le.trans (by simpa only [ENNReal.coe_pow,ENNReal.coe_inv_two] using ENNReal.coe_le_coe.mpr (R_eps_bound n))
      simpa only [R_err,mem_ofPred_eq,not_not] using ae_eventually_notMem hs
  have h_edge (n) (hn : k≤n) :
      R_err (q (a n)).1 (q (a (n+1))).1 ⊆ R_bad q σ n := by
    intro x hx
    have hsub : R_err (q (a n)).1 (q (a (n+1))).1 ⊆
        R_err p.1 (q (a n)).1 ∪ R_err p.1 (q (a (n+1))).1 := by
      intro y hy; by_contra h
      exact hy ((not_not.mp (fun h' => h (Or.inl h'))).symm.trans (not_not.mp (fun h' => h (Or.inr h'))))
    have hm := (measure_mono (μ := μ₀) hsub).trans (measure_union_le _ _)
    have he : μ₀ (R_err (q (a n)).1 (q (a (n+1))).1) ≤ ↑(2*R_eps n) := by
      have hpstep : (↑(R_eps (n+1)) : ℝ≥0∞) ≤ ↑(R_eps n) := ENNReal.coe_le_coe.mpr (R_eps_step n)
      refine hm.trans ((add_le_add (ha n).le ((ha (n+1)).le.trans hpstep)).trans_eq ?_)
      norm_cast
      ring
    exact mem_iUnion₂.mpr ⟨(a n,a (n+1)),Finset.mem_product.mpr ⟨hσ n hn,hσ _ (by omega)⟩,
      by rw [R_edge,ite_eq_left he]; exact hx⟩
  have hval : ∀ᵐ x ∂μ₀, k≤t.1 x ∧ p.1 x=(q (a (t.1 x))).1 x := by
    filter_upwards [ht,hlim] with x hx hy
    obtain ⟨N,hN⟩ := eventually_atTop.mp hy
    have he (m) (hm : t.1 x ≤ m) : (q (a (t.1 x))).1 x=(q (a m)).1 x := by
      induction m,hm using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
        exact ih.trans (not_not.mp fun h => hx.2 m hm (h_edge m (hx.1.trans hm) h))
    exact ⟨hx.1,(hN (max N (t.1 x)) (le_max_left ..)).trans (he _ (le_max_right ..)).symm⟩
  let S := {x | k≤t.1 x ∧ p.1 x=(q (a (t.1 x))).1 x}
  obtain ⟨f,hf⟩ := R_factor p.1 b.1 S (fun x hx y hy he => by
    change Nat.pair (t.1 x) (R_vec (L (t.1 x)) x) = Nat.pair (t.1 y) (R_vec (L (t.1 y)) y) at he
    have hh := Nat.pair_eq_pair.mp he
    have ht' : t.1 x=t.1 y := hh.1
    have hv : R_vec (L (t.1 x)) x=R_vec (L (t.1 x)) y := by
      simpa [← ht'] using hh.2
    have hmem : q (a (t.1 x))∈L (t.1 x) :=
      List.mem_map.mpr ⟨a (t.1 x),Finset.mem_toList.mpr (hσ _ hx.1),rfl⟩
    exact hx.2.trans ((R_vec_eq _ hv hmem).trans (by simpa [← ht'] using hy.2.symm)))
  exact ⟨f,hval.mono fun x hx => hf x hx⟩

/-- 可数个分划的共同几乎细化：在每个好区域上所有标签均取有限多值；
对固定分划，较早区域上涉及的源纤维并成一个即可。 -/
theorem R_fold (p : ℕ → R_Label) : ∃ b : R_Label, ∀ i, R_almost (p i) b := by
  classical
  let L (n : ℕ) := (List.range (n+1)).map p
  have hmem (i n : ℕ) (h : i≤n) : p i ∈ L n :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩
  choose N hN using fun n : ℕ => R_tail (R_vec_meas (L n))
    (show 0<(2⁻¹ : ℝ≥0∞)^n from ENNReal.pow_pos (by simp) _)
  let D (n : ℕ) := {x | R_vec (L n) x < N n}
  have hD (n) : MeasurableSet (D n) := measurableSet_lt (R_vec_meas _) measurable_const
  have hD' (n) : (D n)ᶜ = {x | N n ≤ R_vec (L n) x} := by ext x; simp [D]
  obtain ⟨t,ht⟩ := R_stage D hD (R_summable fun n => by rw [hD']; exact (hN n).le) 0
  let b := R_pack t L
  refine ⟨b,fun i => ?_⟩
  obtain ⟨l,hl⟩ := R_factor (p i).1 (R_vec (L i)) univ
    (fun x _ y _ h => R_vec_eq _ h (hmem i i le_rfl))
  let s := (Finset.range (N i)).image l
  have hsmall (x : X) (hx : x∈D i) : (p i).1 x ∈ s :=
    Finset.mem_image.mpr ⟨R_vec (L i) x,Finset.mem_range.mpr hx,(hl x trivial).symm⟩
  let S := {x : X | 0≤t.1 x ∧ ∀ m≥t.1 x, x∈D m}
  obtain ⟨f,hf⟩ := R_factor (fun x => R_merge s ((p i).1 x)) b.1 S (by
    intro x hx y hy he
    change Nat.pair (t.1 x) (R_vec (L (t.1 x)) x) = Nat.pair (t.1 y) (R_vec (L (t.1 y)) y) at he
    have hh := Nat.pair_eq_pair.mp he
    have ht' := hh.1
    by_cases hi : i≤t.1 x
    · have hv : R_vec (L (t.1 x)) x=R_vec (L (t.1 x)) y := by simpa [← ht'] using hh.2
      exact congrArg (R_merge s) (R_vec_eq _ hv (hmem i _ hi))
    · have hx' := hsmall x (hx.2 i (by omega))
      have hy' := hsmall y (hy.2 i (by omega))
      simp [R_merge,hx',hy'])
  exact ⟨s,f,ht.mono hf⟩

/-- 先精确细化，再几乎细化，等于把有限被合并纤维在源标签中的像并起来。 -/
theorem R_exact_almost {p q r : R_Label} (hpq : R_exact p q) (hqr : R_almost q r) :
    R_almost p r := by
  obtain ⟨l,hl⟩ := hpq
  obtain ⟨s,f,hf⟩ := hqr
  let s' := s.image l
  let v (j : ℕ) := if j=0 then 0 else R_merge s' (l (j-1))
  have he (j : ℕ) : R_merge s' (l j)=v (R_merge s j) := by
    by_cases hj : j∈s
    · have hlj : l j∈s' := Finset.mem_image.mpr ⟨j,hj,rfl⟩
      simp [R_merge,v,hj,hlj]
    · simp [R_merge,v,hj]
  refine ⟨s',v ∘ f,?_⟩
  filter_upwards [hl,hf] with x hx hy
  rw [hx,he,hy]
  rfl

/-- 全部新的 Tukey 方向（不借用定位数与零测理想的外部等价）。 -/
theorem R_tukey :
    ∃ φ : R_Label → (ℕ → ℕ), ∃ ψ : R_Slalom → R_Label,
      ∀ p σ, (∀ᶠ n in atTop, φ p n∈σ.1 n) → R_almost p (ψ σ) := by
  classical
  let : Countable (Clopens X) := (Clopens.countable_iff_secondCountable).mpr inferInstance
  obtain ⟨e,he⟩ := exists_surjective_nat (List (Clopens X))
  let q (j : ℕ) : R_Label := ⟨R_eval (e j),R_eval_meas _⟩
  have happrox (p : R_Label) (n : ℕ) : ∃ j, μ₀ (R_err p.1 (q j).1) < R_eps n := by
    obtain ⟨l,hl⟩ := R_eval_approx p (R_eps_pos n)
    obtain ⟨j,rfl⟩ := he l
    exact ⟨j,hl⟩
  choose φ hφ using happrox
  choose b hb using fun (σ : R_Slalom) (k : ℕ) => R_uniform_refine q σ k
  choose ψ hψ using fun σ => R_fold (b σ)
  refine ⟨φ,ψ,fun p σ hs => ?_⟩
  obtain ⟨k,hk⟩ := eventually_atTop.mp hs
  exact R_exact_almost (hb σ k p (φ p) (hφ p) hk) (hψ σ k)

/-- 随机代数的 ccc：任意正测、两两模零不交的 Borel 族至多可数。 -/
theorem R_antichain_countable {I : Type*} (D : I → Set X) (hD : ∀ i, MeasurableSet (D i))
    (hpos : ∀ i, 0<μ₀ (D i)) (hd : ∀ i j, i≠j → μ₀ (D i ∩ D j)=0) : Countable I := by
  have h := Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top₀ μ₀
    (fun i => (hD i).nullMeasurableSet) (fun i j hij => hd i j hij) (measure_ne_top μ₀ _)
  exact countable_univ_iff.mp (by simpa [hpos] using h)

/-- 最大性正是并集余部零测，故以下标签表示涵盖所有最大反链。 -/
theorem R_maximal_cover {I : Type*} [Countable I] (D : I → Set X) (hD : ∀ i, MeasurableSet (D i)) :
    (∀ U : Set X, MeasurableSet U → (∀ i, μ₀ (U ∩ D i)=0) → μ₀ U=0) ↔
      ∀ᵐ x ∂μ₀, ∃ i, x∈D i := by
  constructor
  · intro h
    have hz := h (⋃ i, D i)ᶜ (MeasurableSet.iUnion hD).compl fun i => by
      have he : (⋃ j, D j)ᶜ ∩ D i = ∅ :=
        disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun x hx hy => hx (mem_iUnion.mpr ⟨i,hy⟩))
      rw [he,measure_empty]
    exact (ae_iff.mpr hz : ∀ᵐ x ∂μ₀, x∈⋃ i,D i).mono fun _ hx => mem_iUnion.mp hx
  · intro h U _ hU
    have hz : μ₀ (⋃ i,D i)ᶜ =0 := ae_iff.mp (h.mono fun _ hx => mem_iUnion.mpr hx)
    have he : μ₀ (U ∩ ⋃ i,D i)=0 := by rw [inter_iUnion]; exact measure_iUnion_null hU
    exact measure_mono_null (fun x hx => by
      by_cases h : x∈⋃ i,D i
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr h) (measure_union_null he hz)

/-- 任何可数 Borel 模零分划的纤维都有上述标签表示；
所以 Tukey 定理不是只对某类特别分划。 -/
theorem R_label_of_partition (D : ℕ → Set X) (hD : ∀ i, MeasurableSet (D i))
    (hd : ∀ i j, i≠j → μ₀ (D i ∩ D j)=0)
    (hcover : ∀ᵐ x ∂μ₀, ∃ i, x∈D i) :
    ∃ p : R_Label, ∀ i, ∀ᵐ x ∂μ₀, p.1 x=i ↔ x∈D i := by
  classical
  let S := ⋃ i, D i
  let D' (i : ℕ) := D i ∪ Sᶜ
  have hS : MeasurableSet S := MeasurableSet.iUnion hD
  have hcov (x : X) : ∃ i, x∈D' i := by
    by_cases hx : x∈S
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact ⟨i,Or.inl hi⟩
    · exact ⟨0,Or.inr hx⟩
  let p : R_Label := ⟨fun x => Nat.find (hcov x),
    measurable_find hcov fun i => (hD i).union hS.compl⟩
  have hpair (i j : ℕ) : ∀ᵐ x ∂μ₀, i≠j → ¬(x∈D i ∧ x∈D j) := by
    by_cases he : i=j
    · simp [he]
    · exact (ae_iff.mpr (show μ₀ {x | ¬¬(x∈D i ∧ x∈D j)}=0 by simpa using hd i j he)).mono
        fun x hx _ => hx
  have huniq : ∀ᵐ x ∂μ₀, ∀ i j, i≠j → ¬(x∈D i ∧ x∈D j) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hpair i)
  refine ⟨p,fun i => ?_⟩
  filter_upwards [hcover,huniq] with x hx h
  have hxS : x∈S := mem_iUnion.mpr hx
  have hp : x∈D (p.1 x) := (Nat.find_spec (hcov x)).resolve_right (by exact not_not.mpr hxS)
  exact ⟨fun e => e ▸ hp,fun hi => by_contra fun hn => h _ _ hn ⟨hp,hi⟩⟩

/-- 双向精确细化恰把同一组非零测纤维的不同标签识别起来。 -/
def R_same (p q : R_Label) : Prop := R_exact p q ∧ R_exact q p

theorem R_exact_trans {p q r : R_Label} (h : R_exact p q) (h' : R_exact q r) :
    R_exact p r := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨l',hl'⟩ := h'
  exact ⟨l ∘ l',by filter_upwards [hl,hl'] with x hx hy using hx.trans (congrArg l hy)⟩

private theorem R_almost_exact {p q r : R_Label} (h : R_almost p q) (h' : R_exact q r) :
    R_almost p r := by
  obtain ⟨s,l,hl⟩ := h
  obtain ⟨f,hf⟩ := h'
  exact ⟨s,l ∘ f,by filter_upwards [hl,hf] with x hx hy using hx.trans (congrArg l hy)⟩

theorem R_same_fibers (p q : R_Label) :
    R_same p q ↔
      (∀ i, 0<μ₀ {x | p.1 x=i} → ∃ j, ∀ᵐ x ∂μ₀, p.1 x=i ↔ q.1 x=j) ∧
      (∀ j, 0<μ₀ {x | q.1 x=j} → ∃ i, ∀ᵐ x ∂μ₀, q.1 x=j ↔ p.1 x=i) := by
  have forward (p q : R_Label) (h : R_exact p q) (h' : R_exact q p) (i : ℕ)
      (hi : 0<μ₀ {x | p.1 x=i}) : ∃ j, ∀ᵐ x ∂μ₀, p.1 x=i ↔ q.1 x=j := by
    obtain ⟨l,hl⟩ := h
    obtain ⟨f,hf⟩ := h'
    have he : l (f i)=i := by
      by_contra hn
      have hz' : ∀ᵐ x ∂μ₀, p.1 x≠i := by
        filter_upwards [hl,hf] with x hx hy
        intro hp
        exact hn (by rw [← hp,← hy,← hx])
      have hz : μ₀ {x | p.1 x=i}=0 := by simpa only [not_not] using ae_iff.mp hz'
      exact hi.ne' hz
    refine ⟨f i,?_⟩
    filter_upwards [hl,hf] with x hx hy
    exact ⟨fun hp => hp ▸ hy,fun hq => hx.trans (by rw [hq,he])⟩
  have backward (p q : R_Label)
      (h : ∀ j, 0<μ₀ {x | q.1 x=j} → ∃ i, ∀ᵐ x ∂μ₀, q.1 x=j ↔ p.1 x=i) :
      R_exact p q := by
    apply (R_exact_iff p q).mpr
    intro j
    by_cases hj : 0<μ₀ {x | q.1 x=j}
    · obtain ⟨i,hi⟩ := h j hj
      exact ⟨i,hi.mono fun x hx => hx.mp⟩
    · refine ⟨0,?_⟩
      have hz : ∀ᵐ x ∂μ₀, q.1 x≠j := ae_iff.mpr (by simpa using nonpos_iff_eq_zero.mp (not_lt.mp hj))
      exact hz.mono fun x hx he => (hx he).elim
  exact ⟨fun h => ⟨forward p q h.1 h.2,forward q p h.2 h.1⟩,
    fun h => ⟨backward p q h.2,backward q p h.1⟩⟩

def R_setoid : Setoid R_Label :=
  ⟨R_same,⟨fun _ => ⟨⟨id,ae_of_all _ fun _ => rfl⟩,⟨id,ae_of_all _ fun _ => rfl⟩⟩,
    fun h => ⟨h.2,h.1⟩,fun h h' => ⟨R_exact_trans h.1 h'.1,R_exact_trans h'.2 h.2⟩⟩⟩

/-- 随机代数的最大反链：所有 Borel 标签按其非零纤维的模零相等取商。 -/
abbrev R_Part := Quotient R_setoid

theorem R_almost_congr {p p' q q' : R_Label} (hp : R_same p p') (hq : R_same q q') :
    R_almost p q ↔ R_almost p' q' :=
  ⟨fun h => R_almost_exact (R_exact_almost hp.2 h) hq.1,
   fun h => R_almost_exact (R_exact_almost hp.1 h) hq.2⟩

def R_part_almost (p q : R_Part) : Prop :=
  Quotient.liftOn₂ p q R_almost fun _ _ _ _ hp hq => propext (R_almost_congr hp hq)

/-- 用真正的无标签模零分划商表述 Tukey 连接。 -/
theorem R_tukey_part :
    ∃ φ : R_Part → (ℕ → ℕ), ∃ ψ : R_Slalom → R_Part,
      ∀ p σ, (∀ᶠ n in atTop, φ p n∈σ.1 n) → R_part_almost p (ψ σ) := by
  classical
  obtain ⟨φ,ψ,h⟩ := R_tukey
  refine ⟨fun p => φ p.out,fun σ => Quotient.mk R_setoid (ψ σ),fun p σ hp => ?_⟩
  have he : Quotient.mk R_setoid p.out=p := Quotient.out_eq p
  rw [← he]
  exact h p.out σ hp

end RandomRefinement
