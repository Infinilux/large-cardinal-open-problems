import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Michalski–Rałowski–Żeberski, APAL 177 (2026), Problem 2.
A Haar-null set whose sum with the body of every splitting subtree of one
fixed splitting tree is the whole Cantor group. -/

open Set Filter MeasureTheory BigOperators
open scoped ENNReal
namespace NullSplittingSums

abbrev Bit := ZMod 2
abbrev Config := ℕ → Bit
abbrev Label (k : ℕ) := Fin (k+1) → Bit

lemma bit_cases (a : Bit) : a = 0 ∨ a = 1 := by
  have h := ZMod.val_lt a
  have h' : a.val = 0 ∨ a.val = 1 := by omega
  rcases h' with h' | h'
  · exact Or.inl (ZMod.val_injective 2 (h'.trans ZMod.val_zero.symm))
  · exact Or.inr (ZMod.val_injective 2 (h'.trans (ZMod.val_one 2).symm))

lemma bit_double (a : Bit) : a + a = 0 := by
  rcases bit_cases a with h | h <;> rw [h] <;> decide

lemma config_double (x : Config) : x+x=0 := by
  funext n
  exact bit_double (x n)

def start : ℕ → ℕ
  | 0 => 0
  | k+1 => start k + 2^(k+1)

lemma start_step (k : ℕ) : start k < start (k+1) := by
  change start k < start k + 2^(k+1)
  have : 0 < 2^(k+1) := Nat.pow_pos (by decide)
  omega

lemma start_strict : StrictMono start := strictMono_nat_of_lt_succ start_step

lemma le_start (k : ℕ) : k ≤ start k := by
  induction k with
  | zero => simp
  | succ k ih => have := start_step k; omega

lemma label_card (k : ℕ) : Fintype.card (Label k) = 2^(k+1) := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

noncomputable def labelEquiv (k : ℕ) : Label k ≃ Fin (2^(k+1)) :=
  (Fintype.equivFin _).trans (finCongr (label_card k))

noncomputable def coord (k : ℕ) (v : Label k) : ℕ :=
  start k + (labelEquiv k v).val

lemma start_le_coord (k : ℕ) (v : Label k) : start k ≤ coord k v := by
  unfold coord; omega

lemma coord_lt_end (k : ℕ) (v : Label k) : coord k v < start (k+1) := by
  have h := (labelEquiv k v).isLt
  change start k + (labelEquiv k v).val < start k + 2^(k+1)
  omega

lemma coord_injective (k : ℕ) : Function.Injective (coord k) := by
  intro u v huv
  apply (labelEquiv k).injective
  apply Fin.ext
  exact Nat.add_left_cancel huv

lemma coord_ne_of_ne {k l : ℕ} (hkl : k ≠ l) (u : Label k) (v : Label l) :
    coord k u ≠ coord l v := by
  rcases lt_or_gt_of_ne hkl with h | h
  · have h1 := coord_lt_end k u
    have h2 : start (k+1) ≤ start l := start_strict.monotone (Nat.succ_le_of_lt h)
    have h3 := start_le_coord l v
    omega
  · have h1 := coord_lt_end l v
    have h2 : start (l+1) ≤ start k := start_strict.monotone (Nat.succ_le_of_lt h)
    have h3 := start_le_coord k u
    omega

lemma coord_surjective (n : ℕ) : ∃ (k : ℕ) (v : Label k), coord k v = n := by
  have he : ∃ k, n < start (k+1) := ⟨n, by have := le_start (n+1); omega⟩
  let k := Nat.find he
  have hend : n < start (k+1) := Nat.find_spec he
  have hstart : start k ≤ n := by
    by_contra! h
    cases hk : k with
    | zero => simp [hk, start] at h
    | succ l =>
      have hlt : l < Nat.find he := by change l < k; omega
      have hh := Nat.find_min he hlt
      rw [hk] at h
      exact hh h
  have hd : n-start k < 2^(k+1) := by
    change n < start k + 2^(k+1) at hend
    omega
  let v := (labelEquiv k).symm ⟨n-start k,hd⟩
  refine ⟨k,v,?_⟩
  unfold coord v
  simp
  omega

noncomputable def oneHot (x : Config) : Prop :=
  ∀ k, ∃ v : Label k, ∀ u : Label k, x (coord k u) = if u=v then 1 else 0

noncomputable def selected (f : ∀ k, Label k) : Config :=
  by
  classical
  exact fun n => if ∃ k, n = coord k (f k) then 1 else 0

lemma selected_bit (f : ∀ k, Label k) (k : ℕ) (v : Label k) :
    selected f (coord k v) = if v=f k then 1 else 0 := by
  classical
  by_cases h : v = f k
  · have hh : ∃ l, coord k v = coord l (f l) := ⟨k, by rw [h]⟩
    rw [selected, ite_eq_left hh, ite_eq_left h]
  · have hh : ¬∃ l, coord k v = coord l (f l) := by
      rintro ⟨l,hl⟩
      by_cases hkl : k=l
      · subst l
        exact h (coord_injective k hl)
      · exact coord_ne_of_ne hkl v (f l) hl
    simp [selected, h, hh]

lemma selected_oneHot (f : ∀ k, Label k) : oneHot (selected f) :=
  fun k => ⟨f k, selected_bit f k⟩

noncomputable def replaceBlock (x : Config) (k : ℕ) (v : Label k) : Config :=
  fun n => if n ∈ range (coord k) then (if n = coord k v then 1 else 0) else x n

lemma replaceBlock_here (x : Config) (k : ℕ) (u v : Label k) :
    replaceBlock x k v (coord k u) = if u=v then 1 else 0 := by
  classical
  have hmem : coord k u ∈ range (coord k) := mem_range_self u
  have heq : coord k u = coord k v ↔ u = v := (coord_injective k).eq_iff
  simp [replaceBlock, hmem, heq]

lemma replaceBlock_else (x : Config) (k : ℕ) (v : Label k) (n : ℕ)
    (h : n ∉ range (coord k)) : replaceBlock x k v n = x n := by
  simp [replaceBlock,h]

lemma replaceBlock_oneHot {x : Config} (hx : oneHot x) (k : ℕ) (v : Label k) :
    oneHot (replaceBlock x k v) := by
  intro l
  by_cases he : k=l
  · subst l
    exact ⟨v, fun u => replaceBlock_here x k u v⟩
  · obtain ⟨w, hw⟩ := hx l
    refine ⟨w, fun u => ?_⟩
    rw [replaceBlock_else,hw]
    rintro ⟨z,hz⟩
    exact coord_ne_of_ne he z u hz

structure Node where
  len : ℕ
  val : Fin len → Bit

def takeNode (x : Config) (n : ℕ) : Node := ⟨n, fun i => x i⟩

def Ext (s t : Node) : Prop :=
  s.len ≤ t.len ∧ ∀ i (hs : i<s.len) (ht : i<t.len), s.val ⟨i,hs⟩=t.val ⟨i,ht⟩

def ExtConfig (s : Node) (x : Config) : Prop :=
  ∀ i : Fin s.len, s.val i = x i

lemma ext_refl (s : Node) : Ext s s := ⟨le_rfl, by intros; rfl⟩

lemma ext_trans {s t u : Node} (h : Ext s t) (h' : Ext t u) : Ext s u := by
  refine ⟨h.1.trans h'.1, fun i hi hu => ?_⟩
  exact (h.2 i hi (lt_of_lt_of_le hi h.1)).trans (h'.2 i (lt_of_lt_of_le hi h.1) hu)

lemma ext_config_trans {s t : Node} {x : Config} (h : Ext s t) (hx : ExtConfig t x) :
    ExtConfig s x := by
  intro i
  exact (h.2 i i.isLt (lt_of_lt_of_le i.isLt h.1)).trans (hx ⟨i,lt_of_lt_of_le i.isLt h.1⟩)

lemma prefix_ext {x : Config} {n : ℕ} {s : Node} (h : n≤s.len) (hx : ExtConfig s x) :
    Ext (takeNode x n) s := by
  exact ⟨h,fun i _ hi => (hx ⟨i,hi⟩).symm⟩

def IsSplitting (S : Set Node) : Prop :=
  S.Nonempty ∧ (∀ {s t}, t∈S → Ext s t → s∈S) ∧
  ∀ s∈S, ∃ N : ℕ, ∀ n≥N, ∀ a : Bit,
    ∃ t∈S, Ext s t ∧ ∃ hn : n<t.len, t.val ⟨n,hn⟩=a

/-- The paper's strict threshold convention is equivalent to our inclusive one. -/
lemma isSplitting_iff_strict_threshold (S : Set Node) : IsSplitting S ↔
    S.Nonempty ∧ (∀ {s t}, t∈S → Ext s t → s∈S) ∧
      ∀ s∈S, ∃ N : ℕ, ∀ n>N, ∀ a : Bit,
        ∃ t∈S, Ext s t ∧ ∃ hn : n<t.len, t.val ⟨n,hn⟩=a := by
  constructor
  · rintro ⟨h0,h1,h2⟩
    refine ⟨h0,h1,fun s hs => ?_⟩
    obtain ⟨N,hN⟩ := h2 s hs
    exact ⟨N,fun n hn => hN n hn.le⟩
  · rintro ⟨h0,h1,h2⟩
    refine ⟨h0,h1,fun s hs => ?_⟩
    obtain ⟨N,hN⟩ := h2 s hs
    exact ⟨N+1,fun n hn => hN n (by omega)⟩

def body (S : Set Node) : Set Config := {x | ∀ n, takeNode x n ∈ S}

def tree : Set Node := {s | ∃ x : Config, oneHot x ∧ ExtConfig s x}

lemma tree_splitting : IsSplitting tree := by
  refine ⟨⟨takeNode (selected fun _ => 0) 0, ?_⟩, ?_, ?_⟩
  · exact ⟨_, selected_oneHot _, fun _ => rfl⟩
  · rintro s t ⟨x,hx,ht⟩ h
    exact ⟨x,hx,ext_config_trans h ht⟩
  · rintro s ⟨x,hx,hs⟩
    obtain ⟨l,v,hl⟩ := coord_surjective s.len
    refine ⟨start (l+1), ?_⟩
    intro n hn a
    obtain ⟨k,u,hku⟩ := coord_surjective n
    have hkl : l<k := by
      by_contra! h
      have h1 : start (k+1) ≤ start (l+1) := start_strict.monotone (Nat.succ_le_succ h)
      have h2 := coord_lt_end k u
      omega
    have hstart : s.len < start k := by
      have h1 := coord_lt_end l v
      have h2 : start (l+1) ≤ start k := start_strict.monotone (Nat.succ_le_of_lt hkl)
      omega
    obtain ⟨w,hw⟩ : ∃ w : Label k, (if u=w then (1:Bit) else 0)=a := by
      classical
      rcases bit_cases a with rfl | rfl
      · obtain ⟨w,hw⟩ := exists_ne u
        exact ⟨w,ite_eq_right hw.symm⟩
      · exact ⟨u,ite_eq_left rfl⟩
    let y := replaceBlock x k w
    have hy : oneHot y := replaceBlock_oneHot hx k w
    have hys : ExtConfig s y := by
      intro i
      rw [hs i]
      change x i = replaceBlock x k w i
      rw [replaceBlock_else]
      rintro ⟨z,hz⟩
      have hcoord := start_le_coord k z
      have hi := i.isLt
      omega
    have hny : y n = a := by
      change replaceBlock x k w n = a
      rw [← hku, replaceBlock_here, hw]
    refine ⟨takeNode y (n+1), ⟨y,hy,fun _ => rfl⟩, ?_, ?_⟩
    · have hcn := start_le_coord k u
      exact ⟨by change s.len ≤ n+1; omega, fun i hi _ => hys ⟨i,hi⟩⟩
    · exact ⟨by change n<n+1; omega, hny⟩

noncomputable def code (k : ℕ) (x : Config) : Label k :=
  ∑ v : Label k, x (coord k v) • v

lemma code_add (k : ℕ) (x y : Config) :
    code k (x+y) = code k x + code k y := by
  simp only [code, Pi.add_apply, add_smul, Finset.sum_add_distrib]

lemma code_oneHot {k : ℕ} {x : Config} {v : Label k}
    (h : ∀ u : Label k, x (coord k u) = if u=v then 1 else 0) : code k x = v := by
  classical
  unfold code
  rw [Finset.sum_eq_single v]
  · simp [h]
  · intro b _ hb
    simp [h,hb]
  · simp

lemma code_surjective (k : ℕ) : Function.Surjective (code k) := by
  intro v
  classical
  exact ⟨replaceBlock 0 k v, code_oneHot (fun u => replaceBlock_here 0 k u v)⟩

def nullSet : Set Config := {x | ∀ N : ℕ, ∃ k≥N, code k x = 0}

lemma long_extension {S : Set Node} (hS : IsSplitting S) {s : Node} (hs : s∈S) (m : ℕ) :
    ∃ t∈S, Ext s t ∧ m<t.len := by
  obtain ⟨N,hN⟩ := hS.2.2 s hs
  obtain ⟨t, ht, he, hn, _⟩ := hN (max N m) (le_max_left ..) 0
  exact ⟨t, ht, he, lt_of_le_of_lt (le_max_right ..) hn⟩

lemma extend_code {S : Set Node} (hS : IsSplitting S) (hsub : S ⊆ tree)
    {s : Node} (hs : s∈S) (x : Config) (m : ℕ) :
    ∃ t∈S, Ext s t ∧ m<t.len ∧
      ∃ k≥m, ∀ b : Config, ExtConfig t b → code k b = code k x := by
  obtain ⟨N,hN⟩ := hS.2.2 s hs
  let k := max N m
  let j := coord k (code k x)
  have hj : N≤j := le_trans (le_max_left ..) ((le_start k).trans (start_le_coord ..))
  obtain ⟨u,hu,hsu,hjlen,hbit⟩ := hN j hj 1
  obtain ⟨t,ht,hut,hlen⟩ := long_extension hS hu (max m (start (k+1)))
  have hmlen : m<t.len := lt_of_le_of_lt (le_max_left ..) hlen
  have hblock : start (k+1)<t.len := lt_of_le_of_lt (le_max_right ..) hlen
  have hjt : j<t.len := hjlen.trans_le hut.1
  have hbit' : t.val ⟨j,hjt⟩ = 1 := (hut.2 j hjlen hjt).symm.trans hbit
  obtain ⟨y,hy,hty⟩ := hsub ht
  have hyj : y j = 1 := (hty ⟨j,hjt⟩).symm.trans hbit'
  obtain ⟨v,hv⟩ := hy k
  have hveq : code k x = v := by
    classical
    by_contra hne
    have h0 := hv (code k x)
    rw [ite_eq_right hne] at h0
    change y j = 0 at h0
    exact (by decide : (0:Bit) ≠ 1) (h0.symm.trans hyj)
  refine ⟨t,ht,ext_trans hsu hut,hmlen,k,le_max_right ..,fun b hb => ?_⟩
  apply code_oneHot
  intro w
  have hwlen : coord k w<t.len := (coord_lt_end k w).trans hblock
  rw [← hb ⟨coord k w,hwlen⟩, hty ⟨coord k w,hwlen⟩, hv, hveq]

noncomputable def chain (S : Set Node) (hS : IsSplitting S) (hsub : S ⊆ tree)
    (x : Config) : ℕ → S
  | 0 => ⟨hS.1.choose,hS.1.choose_spec⟩
  | n+1 =>
    let s := chain S hS hsub x n
    let h := extend_code hS hsub s.property x n
    ⟨h.choose,h.choose_spec.1⟩

lemma chain_step (S : Set Node) (hS : IsSplitting S) (hsub : S ⊆ tree)
    (x : Config) (n : ℕ) :
    Ext (chain S hS hsub x n).val (chain S hS hsub x (n+1)).val ∧
    n < (chain S hS hsub x (n+1)).val.len ∧
      ∃ k≥n, ∀ b : Config, ExtConfig (chain S hS hsub x (n+1)).val b →
        code k b = code k x :=
  (extend_code hS hsub (chain S hS hsub x n).property x n).choose_spec.2

lemma ext_chain {s : ℕ → Node} (h : ∀ n, Ext (s n) (s (n+1))) {i j : ℕ} (hij : i≤j) :
    Ext (s i) (s j) := by
  induction j, hij using Nat.le_induction with
  | base => exact ext_refl _
  | succ j _ ih => exact ext_trans ih (h j)

noncomputable def fused (S : Set Node) (hS : IsSplitting S) (hsub : S ⊆ tree)
    (x : Config) : Config :=
  fun n => (chain S hS hsub x (n+1)).val.val ⟨n,(chain_step S hS hsub x n).2.1⟩

lemma fused_ext (S : Set Node) (hS : IsSplitting S) (hsub : S ⊆ tree)
    (x : Config) (m : ℕ) : ExtConfig (chain S hS hsub x m).val (fused S hS hsub x) := by
  intro i
  have hi := (chain_step S hS hsub x i).2.1
  change (chain S hS hsub x m).val.val i =
    (chain S hS hsub x (i+1)).val.val ⟨i,hi⟩
  rcases le_total m (i.val+1) with h | h
  · have he := ext_chain (s := fun n => (chain S hS hsub x n).val)
      (fun n => (chain_step S hS hsub x n).1) h
    exact he.2 i i.isLt hi
  · have he := ext_chain (s := fun n => (chain S hS hsub x n).val)
      (fun n => (chain_step S hS hsub x n).1) h
    exact (he.2 i hi i.isLt).symm

lemma fused_body (S : Set Node) (hS : IsSplitting S) (hsub : S ⊆ tree)
    (x : Config) : fused S hS hsub x ∈ body S := by
  intro n
  exact hS.2.1 (chain S hS hsub x (n+1)).property
    (prefix_ext ((chain_step S hS hsub x n).2.1.le) (fused_ext S hS hsub x (n+1)))

lemma fused_null (S : Set Node) (hS : IsSplitting S) (hsub : S ⊆ tree)
    (x : Config) : x + fused S hS hsub x ∈ nullSet := by
  intro N
  obtain ⟨k,hk,hcode⟩ := (chain_step S hS hsub x N).2.2
  refine ⟨k,hk,?_⟩
  rw [code_add,hcode _ (fused_ext S hS hsub x (N+1))]
  funext i
  exact bit_double (code k x i)

open scoped Pointwise

theorem full_sum (S : Set Node) (hS : IsSplitting S) (hsub : S ⊆ tree) :
    nullSet + body S = univ := by
  apply eq_univ_of_forall
  intro x
  refine ⟨x+fused S hS hsub x,fused_null S hS hsub x,
    fused S hS hsub x,fused_body S hS hsub x,?_⟩
  change (x+fused S hS hsub x)+fused S hS hsub x=x
  rw [add_assoc,config_double,add_zero]

-- The usual discrete two-point group and its countable product topology.
local instance : TopologicalSpace Bit := ⊥
local instance : DiscreteTopology Bit := ⟨rfl⟩

/-- The fair distribution on the two-point group. -/
noncomputable def bitMeasure : Measure Bit := Measure.addHaarMeasure ⊤

local instance : bitMeasure.IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure _

local instance : IsProbabilityMeasure bitMeasure := ⟨by
  simpa only [bitMeasure, TopologicalSpace.PositiveCompacts.coe_top] using
      (Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Bit)))⟩

lemma bitMeasure_singleton_eq (a : Bit) : bitMeasure {a} = bitMeasure {0} := by
  have he : (fun z : Bit => a+z) ⁻¹' {a} = {0} := by
    ext z
    change a+z=a ↔ z=0
    exact ⟨fun hz => add_left_cancel (hz.trans (add_zero a).symm),fun hz => by rw [hz,add_zero]⟩
  rw [← he,measure_preimage_add]

lemma bitMeasure_fair (a : Bit) : bitMeasure {a} = (2 : ℝ≥0∞)⁻¹ := by
  have hu : ({0} ∪ {1} : Set Bit) = univ := by
    ext z
    simpa only [mem_union, mem_singleton_iff, mem_univ, iff_true] using bit_cases z
  have hd : Disjoint ({0}:Set Bit) {1} := Set.disjoint_singleton.mpr (by decide)
  have hm : bitMeasure ({0} ∪ {1}) = bitMeasure {0} + bitMeasure {1} :=
    measure_union hd (measurableSet_singleton _)
  rw [hu,measure_univ,bitMeasure_singleton_eq 1] at hm
  rw [bitMeasure_singleton_eq]
  apply (ENNReal.mul_right_inj (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp)).mp
  rw [two_mul,←hm]
  exact (ENNReal.mul_inv_cancel (by norm_num) (by simp)).symm

/-- The actual fair independent product probability of the source paper.
It is invariant under all translations of the Cantor group. -/
noncomputable def cantorMeasure : Measure Config := Measure.infinitePi (fun _ => bitMeasure)

lemma cantorMeasure_univ : cantorMeasure univ = 1 := by
  unfold cantorMeasure
  exact measure_univ

local instance : cantorMeasure.IsAddLeftInvariant where
  map_add_left_eq_self := by
    intro g
    change (Measure.infinitePi (fun _ : ℕ => bitMeasure)).map (fun x : Config => g+x) =
      Measure.infinitePi (fun _ : ℕ => bitMeasure)
    rw [show (fun x : Config => g+x) = (fun (x : Config) (i : ℕ) => g i + x i) from rfl]
    rw [Measure.infinitePi_map_pi (fun _ : ℕ => bitMeasure)
      (f := fun i z => g i + z) (fun _ => Measurable.of_discrete)]
    simp_rw [Measure.IsAddLeftInvariant.map_add_left_eq_self]

lemma continuous_code (k : ℕ) : Continuous (code k) := by
  let f : Config → Label k → Bit := fun x v => x (coord k v)
  let g : (Label k → Bit) → Label k := fun a => ∑ v, a v • v
  have hf : Continuous f := continuous_pi (fun v => continuous_apply (coord k v))
  have hg : Continuous g := continuous_of_discreteTopology
  exact hg.comp hf

def fiber (k : ℕ) (v : Label k) : Set Config := {x | code k x = v}

lemma fiber_clopen (k : ℕ) (v : Label k) : IsClopen (fiber k v) := by
  exact (isClopen_discrete ({v} : Set (Label k))).preimage (continuous_code k)

lemma fiber_measurable (k : ℕ) (v : Label k) : MeasurableSet (fiber k v) :=
  (fiber_clopen k v).1.measurableSet

lemma fiber_measure_eq_zeroFiber (k : ℕ) (v : Label k) :
    cantorMeasure (fiber k v) = cantorMeasure (fiber k 0) := by
  obtain ⟨x,hx⟩ := code_surjective k v
  have he : (fun y => x+y) ⁻¹' fiber k v = fiber k 0 := by
    ext y
    change code k (x+y)=v ↔ code k y=0
    rw [code_add,hx]
    exact ⟨fun h => add_left_cancel (h.trans (add_zero v).symm),fun h => by rw [h,add_zero]⟩
  rw [← he, measure_preimage_add]

lemma fiber_measure (k : ℕ) (v : Label k) :
    cantorMeasure (fiber k v) = ((2 : ℝ≥0∞) ^ (k+1))⁻¹ := by
  have hUnion : (⋃ w : Label k, fiber k w) = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨code k x,rfl⟩
  have hDisj : Pairwise (Function.onFun Disjoint (fiber k)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro x ha hb
    exact hab ((show code k x=a from ha).symm.trans (show code k x=b from hb))
  have hMass : (∑' w : Label k, cantorMeasure (fiber k w)) = 1 := by
    rw [← measure_iUnion hDisj (fiber_measurable k), hUnion,cantorMeasure_univ]
  simp_rw [fiber_measure_eq_zeroFiber k] at hMass
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,label_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hMass
  rw [fiber_measure_eq_zeroFiber k]
  apply (ENNReal.mul_right_inj (by positivity : (2:ℝ≥0∞)^(k+1)≠0) (by simp)).mp
  rw [hMass,ENNReal.mul_inv_cancel (by positivity) (by simp)]

lemma fiber_mass_sum_ne_top : (∑' k : ℕ, cantorMeasure (fiber k 0)) ≠ ⊤ := by
  simp_rw [fiber_measure,ENNReal.inv_pow,pow_succ,mul_comm ((2:ℝ≥0∞)⁻¹ ^ _) ((2:ℝ≥0∞)⁻¹)]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  apply ENNReal.mul_ne_top
  · norm_num
  · rw [ENNReal.inv_ne_top]
    norm_num

theorem nullSet_null : cantorMeasure nullSet = 0 := by
  have h : nullSet = {x | ∃ᶠ k in atTop, code k x=0} := by
    ext x
    exact Filter.frequently_atTop.symm
  rw [h]
  exact measure_setOfPred_frequently_eq_zero fiber_mass_sum_ne_top

theorem nullSet_gdelta : IsGδ nullSet := by
  have he : nullSet = ⋂ N : ℕ, ⋃ k : ℕ, ⋃ (_ : N≤k), fiber k 0 := by
    ext x
    simp [nullSet,fiber]
  rw [he]
  exact IsGδ.iInter_of_isOpen (fun N => isOpen_iUnion fun k => isOpen_iUnion fun _ => (fiber_clopen k 0).2)

/-- Negative answer to the source Problem 2, already for one sum. -/
theorem problem2_counterexample :
    ∃ F : Set Config, ∃ T : Set Node,
      IsGδ F ∧ cantorMeasure F=0 ∧ IsSplitting T ∧
      ∀ S : Set Node, IsSplitting S → S⊆T → F+body S=univ :=
  ⟨nullSet,tree,nullSet_gdelta,nullSet_null,tree_splitting,full_sum⟩

/-- Adding exactly n copies of B, with zero copies interpreted as F. -/
def repeatedSum (F B : Set Config) : ℕ → Set Config
  | 0 => F
  | n+1 => repeatedSum F B n + B

lemma repeated_full_sum (S : Set Node) (hS : IsSplitting S) (hsub : S⊆tree) (n : ℕ) :
    repeatedSum nullSet (body S) (n+1) = univ := by
  induction n with
  | zero => exact full_sum S hS hsub
  | succ n ih =>
    change repeatedSum nullSet (body S) (n+1) + body S = univ
    rw [ih]
    apply eq_univ_of_forall
    intro x
    let b := fused S hS hsub 0
    refine ⟨x-b,mem_univ _,b,fused_body S hS hsub 0,?_⟩
    change x-b+b=x
    exact sub_add_cancel x b

/-- The repeated sum has full measure for every positive n and every splitting
subtree. This is the negative answer under the source's n-fold formulation. -/
theorem problem2_all_positive_counterexample :
    ∃ F : Set Config, ∃ T : Set Node, IsGδ F ∧ cantorMeasure F=0 ∧ IsSplitting T ∧
      ∀ S : Set Node, IsSplitting S → S⊆T → ∀ n : ℕ,
       cantorMeasure (repeatedSum F (body S) (n+1)) = 1 := by
  refine ⟨nullSet,tree,nullSet_gdelta,nullSet_null,tree_splitting,fun S hS hsub n => ?_⟩
  rw [repeated_full_sum S hS hsub n,cantorMeasure_univ]

#print axioms problem2_all_positive_counterexample
#print axioms problem2_counterexample
#print axioms full_sum
#print axioms fiber_measure
#print axioms bitMeasure_fair

end NullSplittingSums
