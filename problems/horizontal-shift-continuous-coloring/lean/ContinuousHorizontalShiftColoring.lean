import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Clopen
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
# Schneider's Question 7.4: continuous finite horizontal shift coloring

arXiv:2611.20267v1, §7, Question 7.4. We prove the question on a larger
shift-invariant domain, then restrict to the exact source domain.
-/

open Set Function
open scoped Topology

namespace HorizontalShiftColoring

variable {J : ℕ}

/-- Arrays in the product of finite discrete alphabets. -/
abbrev Array (J : ℕ) := ℕ → ℕ → Fin J

def changes (x : Array J) (i j : ℕ) : Prop := x i j ≠ x (i+1) j

def EventuallyConstant (x : Array J) (j : ℕ) : Prop :=
  ∃ N : ℕ, ∀ i ≥ N, x i j = x N j

def ActiveRow (x : Array J) (j : ℕ) : Prop :=
  ∀ N : ℕ, ∃ i ≥ N, changes x i j

lemma activeRow_iff (x : Array J) (j : ℕ) :
    ActiveRow x j ↔ ¬ EventuallyConstant x j := by
  constructor
  · rintro h ⟨N,hN⟩
    obtain ⟨i,hi,hc⟩ := h N
    exact hc ((hN i hi).trans (hN (i+1) (by omega)).symm)
  · intro h N
    by_contra! hc
    apply h
    refine ⟨N,fun i hi => ?_⟩
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      exact ((not_not.mp (hc i hi))).symm.trans ih

/-- Larger domain: at least one row is not eventually constant. -/
def LargeDomain (J : ℕ) := {x : Array J // ∃ j, ActiveRow x j}

/-- Exact domain of the source: infinitely many non-eventually-constant rows. -/
def SourceDomain (J : ℕ) :=
  {x : Array J // Set.Infinite {j : ℕ | ¬ EventuallyConstant x j}}

def shiftRaw (x : Array J) : Array J := fun i j => x (i+1) j

lemma shift_active {x : Array J} {j : ℕ} (hx : ActiveRow x j) :
    ActiveRow (shiftRaw x) j := by
  intro N
  obtain ⟨i,hi,hc⟩ := hx (N+1)
  refine ⟨i-1,by omega,?_⟩
  have heq : i-1+1=i := by omega
  simpa [changes,shiftRaw,heq,Nat.add_assoc] using hc

def shift (x : LargeDomain J) : LargeDomain J :=
  ⟨shiftRaw x.val, let ⟨j,hj⟩ := x.property; ⟨j,shift_active hj⟩⟩

def Y (J : ℕ) : Set (Array J) := {x | ∃ j, ActiveRow x j}

/- The domain uses its actual subspace topology. -/
instance : TopologicalSpace (LargeDomain J) := inferInstanceAs (TopologicalSpace (Y J))

instance : TopologicalSpace (SourceDomain J) :=
  inferInstanceAs (TopologicalSpace {x : Array J // Set.Infinite {j | ¬ EventuallyConstant x j}})

lemma shiftRaw_continuous : Continuous (shiftRaw (J := J)) := by
  exact continuous_pi (fun i => continuous_apply (i+1))

lemma shift_continuous : Continuous (shift (J := J)) :=
  (shiftRaw_continuous.comp continuous_subtype_val).subtype_mk _

lemma change_shift (x : LargeDomain J) (i j : ℕ) :
    changes (shift x).val i j ↔ changes x.val (i+1) j := Iff.rfl

def changeSet (i j : ℕ) : Set (LargeDomain J) := {x | changes x.val i j}

lemma eval_continuous (i j : ℕ) : Continuous (fun x : LargeDomain J => x.val i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

lemma changeSet_clopen (i j : ℕ) : IsClopen (changeSet (J := J) i j) := by
  have hc := (eval_continuous (J := J) i j).prodMk (eval_continuous (i+1) j)
  let U : Set (Fin J × Fin J) := {p | p.1 ≠ p.2}
  change IsClopen ((fun x : LargeDomain J => (x.val i j,x.val (i+1) j)) ⁻¹' U)
  exact ⟨(isClosed_discrete U).preimage hc,(isOpen_discrete U).preimage hc⟩

/-- Finite set of possible positions on a diagonal. -/
def W (n : ℕ) : Set (LargeDomain J) :=
  ⋃ i : Fin (n+1), changeSet i (n-i)

lemma W_iff (x : LargeDomain J) (n : ℕ) :
    x ∈ W n ↔ ∃ i j : ℕ, i+j=n ∧ changes x.val i j := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact ⟨i,n-i,by omega,hi⟩
  · rintro ⟨i,j,hij,hc⟩
    have hlt : i < n+1 := by omega
    refine mem_iUnion.mpr ⟨⟨i,hlt⟩,?_⟩
    have heq : n-i=j := by omega
    simpa [changeSet,heq] using hc

lemma W_clopen (n : ℕ) : IsClopen (W (J := J) n) :=
  ⟨isClosed_iUnion_of_finite (fun i => (changeSet_clopen i (n-i)).isClosed),
   isOpen_iUnion (fun i => (changeSet_clopen i (n-i)).isOpen)⟩

lemma exists_weight (x : LargeDomain J) : ∃ n, x ∈ W n := by
  obtain ⟨j,hj⟩ := x.property
  obtain ⟨i,_,hi⟩ := hj 0
  exact ⟨i+j,(W_iff x (i+j)).mpr ⟨i,j,rfl,hi⟩⟩

noncomputable def m (x : LargeDomain J) : ℕ := by
  classical
  exact Nat.find (exists_weight x)

lemma m_spec (x : LargeDomain J) : x ∈ W (m x) := by
  classical
  exact Nat.find_spec (exists_weight x)

lemma m_le (x : LargeDomain J) {i j : ℕ} (h : changes x.val i j) : m x ≤ i+j := by
  classical
  exact Nat.find_min' (exists_weight x) ((W_iff x (i+j)).mpr ⟨i,j,rfl,h⟩)

lemma m_eq_iff (x : LargeDomain J) (n : ℕ) :
    m x = n ↔ x ∈ W n ∧ ∀ k < n, x ∉ W k := by
  classical
  exact Nat.find_eq_iff (exists_weight x)

lemma m_continuous : Continuous (m (J := J)) := by
  apply continuous_discrete_rng.mpr
  intro n
  have heq : m (J := J) ⁻¹' {n} = (W n) ∩ ⋂ k : Fin n, (W k)ᶜ := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,mem_inter_iff,mem_iInter,mem_compl_iff]
    rw [m_eq_iff]
    constructor
    · exact fun ⟨h,hn⟩ => ⟨h,fun k => hn k k.isLt⟩
    · exact fun ⟨h,hn⟩ => ⟨h,fun k hk => hn ⟨k,hk⟩⟩
  rw [heq]
  exact (W_clopen n).isOpen.inter (isOpen_iInter_of_finite fun k => (W_clopen k).compl.isOpen)

/-- A positive horizontal coordinate on the given diagonal has a change. -/
def P (n : ℕ) : Set (LargeDomain J) :=
  ⋃ i : Fin n, changeSet (i+1) (n-(i+1))

lemma P_iff (x : LargeDomain J) (n : ℕ) :
    x ∈ P n ↔ ∃ i j : ℕ, 0 < i ∧ i+j=n ∧ changes x.val i j := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact ⟨i+1,n-(i+1),by omega,by omega,hi⟩
  · rintro ⟨i,j,hi,hij,hc⟩
    have hlt : i-1 < n := by omega
    refine mem_iUnion.mpr ⟨⟨i-1,hlt⟩,?_⟩
    have h₁ : i-1+1=i := by omega
    have h₂ : n-i=j := by omega
    simpa [changeSet,h₁,h₂] using hc

lemma P_clopen (n : ℕ) : IsClopen (P (J := J) n) :=
  ⟨isClosed_iUnion_of_finite (fun i => (changeSet_clopen (i+1) (n-(i+1))).isClosed),
   isOpen_iUnion (fun i => (changeSet_clopen (i+1) (n-(i+1))).isOpen)⟩

/-- The tie-break of the diagonal search selects a change at horizontal
coordinate zero iff there is no positive-coordinate minimum-weight change. -/
def B (x : LargeDomain J) : Prop := x ∉ P (m x)

lemma B_clopen : IsClopen {x : LargeDomain J | B x} := by
  classical
  have h₁ : {x : LargeDomain J | B x} = ⋃ n, (m ⁻¹' {n}) ∩ (P n)ᶜ := by
    ext x
    simp only [mem_ofPred_eq,B,mem_iUnion,mem_inter_iff,mem_preimage,
      mem_singleton_iff,mem_compl_iff]
    exact ⟨fun h => ⟨m x,rfl,h⟩,fun ⟨n,heq,h⟩ => heq.symm ▸ h⟩
  have h₂ : {x : LargeDomain J | B x}ᶜ = ⋃ n, (m ⁻¹' {n}) ∩ (P n) := by
    ext x
    simp only [mem_compl_iff,mem_ofPred_eq,B,not_not,mem_iUnion,
      mem_inter_iff,mem_preimage,mem_singleton_iff]
    exact ⟨fun h => ⟨m x,rfl,h⟩,fun ⟨n,heq,h⟩ => heq.symm ▸ h⟩
  have hOpenCompl : IsOpen ({x : LargeDomain J | B x}ᶜ) := by
    rw [h₂]
    exact isOpen_iUnion (fun n => ((isOpen_discrete _).preimage m_continuous).inter (P_clopen n).isOpen)
  refine ⟨by simpa using hOpenCompl.isClosed_compl,?_⟩
  rw [h₁]
  exact isOpen_iUnion (fun n => ((isOpen_discrete _).preimage m_continuous).inter (P_clopen n).compl.isOpen)

lemma B_change (x : LargeDomain J) (hx : B x) : changes x.val 0 (m x) := by
  obtain ⟨i,j,heq,hc⟩ := (W_iff x (m x)).mp (m_spec x)
  have hi : i=0 := by
    by_contra hi
    exact hx ((P_iff x (m x)).mpr ⟨i,j,by omega,heq,hc⟩)
  subst i
  have hj : j=m x := by omega
  simpa [hj] using hc

lemma minimum_shift_general (x : LargeDomain J) : m x ≤ m (shift x)+1 := by
  obtain ⟨i,j,heq,hc⟩ := (W_iff (shift x) _).mp (m_spec (shift x))
  have hh := m_le x ((change_shift x i j).mp hc)
  omega

lemma m_shift_notB (x : LargeDomain J) (hx : ¬ B x) :
    m (shift x)+1=m x := by
  classical
  obtain ⟨i,j,hi,heq,hc⟩ := (P_iff x _).mp (not_not.mp hx)
  have h₁ : i-1+1=i := by omega
  have hc' : changes (shift x).val (i-1) j :=
    (change_shift x (i-1) j).mpr (h₁.symm ▸ hc)
  have hle := m_le (shift x) hc'
  have hge := minimum_shift_general x
  omega

lemma m_shift_B (x : LargeDomain J) (hx : B x) : m x ≤ m (shift x) := by
  by_contra hn
  have heq : m (shift x)+1=m x := by
    have hge := minimum_shift_general x
    omega
  obtain ⟨i,j,hij,hc⟩ := (W_iff (shift x) _).mp (m_spec (shift x))
  exact hx ((P_iff x _).mpr ⟨i+1,j,by omega,by omega,(change_shift x i j).mp hc⟩)



def M (x : LargeDomain J) : Prop :=
  B x ∧ (¬ B (shift x) ∨ m (shift x) = m x)

def N (x : LargeDomain J) : Prop := B x ∧ ¬ M x

lemma marker_clopen : IsClopen {x : LargeDomain J | M x} := by
  have hc := (m_continuous (J := J)).comp shift_continuous
  have hp := hc.prodMk (m_continuous (J := J))
  let D : Set (ℕ × ℕ) := {p | p.1 = p.2}
  have heq : IsClopen {x : LargeDomain J | m (shift x) = m x} :=
    ⟨(isClosed_discrete D).preimage hp,(isOpen_discrete D).preimage hp⟩
  exact (B_clopen (J := J)).inter ((B_clopen.preimage shift_continuous).compl.union heq)

lemma N_clopen : IsClopen {x : LargeDomain J | N x} :=
  B_clopen.inter marker_clopen.compl

lemma N_step (x : LargeDomain J) (hx : N x) :
    B (shift x) ∧ m x < m (shift x) := by
  classical
  have hb : B (shift x) := by
    by_contra h
    exact hx.2 ⟨hx.1,Or.inl h⟩
  have hm : m (shift x) ≠ m x := fun heq => hx.2 ⟨hx.1,Or.inr heq⟩
  exact ⟨hb,lt_of_le_of_ne (m_shift_B x hx.1) hm.symm⟩

lemma iterate_shift_apply (x : LargeDomain J) (n i j : ℕ) :
    ((shift^[n]) x).val i j = x.val (i+n) j := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (((shift^[n]) x).val (i+1) j) = x.val (i+(n+1)) j
    rw [ih]
    have heq : i+1+n=i+(n+1) := by omega
    rw [heq]

/-- Starting in the unmarked boundary, a marker must occur at a finite
forward time. Otherwise minimum weight grows and all rows stop changing. -/
lemma exists_marker (x : LargeDomain J) (hx : N x) :
    ∃ n : ℕ, M ((shift^[n]) x) := by
  classical
  by_contra! hn
  have hall : ∀ n : ℕ, N ((shift^[n]) x) := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(N_step _ ih).1,by simpa only [Function.iterate_succ_apply'] using hn (n+1)⟩
  have hge : ∀ n : ℕ, n ≤ m ((shift^[n]) x) := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hh := (N_step _ (hall n)).2
      omega
  obtain ⟨j,hj⟩ := x.property
  obtain ⟨i,hi,hc⟩ := hj (j+1)
  have hchange : changes ((shift^[i]) x).val 0 j := by
    unfold changes at *
    rw [iterate_shift_apply,iterate_shift_apply]
    simpa [Nat.add_comm] using hc
  have hle := m_le ((shift^[i]) x) hchange
  have hge' := hge i
  omega

/-- First marker time, set to zero off the unmarked boundary. -/
noncomputable def t (x : LargeDomain J) : ℕ := by
  classical
  exact if hx : N x then Nat.find (exists_marker x hx) else 0

lemma t_eq_iff (x : LargeDomain J) (hx : N x) (n : ℕ) :
    t x = n ↔ M ((shift^[n]) x) ∧ ∀ k < n, ¬ M ((shift^[k]) x) := by
  classical
  rw [t,dite_eq_left hx]
  exact Nat.find_eq_iff (exists_marker x hx)

lemma t_pos (x : LargeDomain J) (hx : N x) : 0 < t x := by
  by_contra! hh
  have hzero : t x = 0 := by omega
  exact hx.2 ((t_eq_iff x hx 0).mp hzero).1

lemma t_zero_of_notN (x : LargeDomain J) (hx : ¬ N x) : t x = 0 := by
  classical
  simp [t,hx]

lemma t_shift (x : LargeDomain J) (hx : N x) (hy : N (shift x)) :
    t x=t (shift x)+1 := by
  have h := (t_eq_iff (shift x) hy _).mp rfl
  apply (t_eq_iff x hx _).mpr
  refine ⟨?_,?_⟩
  · rw [Function.iterate_succ_apply]
    exact h.1
  · intro k hk
    cases k with
    | zero => exact hx.2
    | succ k =>
      rw [Function.iterate_succ_apply]
      exact h.2 k (by omega)

lemma t_continuous : Continuous (t (J := J)) := by
  classical
  apply continuous_discrete_rng.mpr
  intro n
  by_cases hn : n=0
  · subst n
    have heq : t (J := J) ⁻¹' {0} = {x : LargeDomain J | N x}ᶜ := by
      ext x
      change t x = 0 ↔ ¬ N x
      exact ⟨fun hh hx => by have := t_pos x hx; omega,t_zero_of_notN x⟩
    rw [heq]
    exact N_clopen.compl.isOpen
  · have heq : t (J := J) ⁻¹' {n} =
        {x : LargeDomain J | N x} ∩
          ((shift^[n]) ⁻¹' {x : LargeDomain J | M x}) ∩
          ⋂ k : Fin n, (((shift^[k.val]) ⁻¹' {x : LargeDomain J | M x})ᶜ) := by
      ext x
      simp only [mem_preimage,mem_singleton_iff,mem_inter_iff,mem_ofPred_eq,
        mem_iInter,mem_compl_iff]
      constructor
      · intro hh
        have hx : N x := by
          by_contra hx
          exact hn (hh.symm.trans (t_zero_of_notN x hx))
        have h := (t_eq_iff x hx n).mp hh
        exact ⟨⟨hx,h.1⟩,fun k => h.2 k k.isLt⟩
      · rintro ⟨⟨hx,hm⟩,havoid⟩
        exact (t_eq_iff x hx n).mpr ⟨hm,fun k hk => havoid ⟨k,hk⟩⟩
    rw [heq]
    exact (N_clopen.isOpen.inter
      (marker_clopen.isOpen.preimage (shift_continuous.iterate n))).inter
        (isOpen_iInter_of_finite fun k =>
          (marker_clopen.preimage (shift_continuous.iterate k.val)).compl.isOpen)



/-- The letter used on the marked boundary. -/
noncomputable def markerLetter (x : LargeDomain J) : Fin J := x.val 0 (m x)

lemma markerLetter_continuous : Continuous (markerLetter (J := J)) := by
  classical
  apply continuous_discrete_rng.mpr
  intro a
  have heq : markerLetter (J := J) ⁻¹' {a} =
      ⋃ n, (m ⁻¹' {n}) ∩ ((fun x : LargeDomain J => x.val 0 n) ⁻¹' {a}) := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,markerLetter,mem_iUnion,mem_inter_iff]
    exact ⟨fun h => ⟨m x,rfl,h⟩,fun ⟨n,heq,h⟩ => heq.symm ▸ h⟩
  rw [heq]
  exact isOpen_iUnion (fun n =>
    ((isOpen_discrete _).preimage m_continuous).inter
      ((isOpen_discrete _).preimage (eval_continuous 0 n)))

lemma continuous_if_clopen {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (p : X → Prop) [DecidablePred p] (hp : IsClopen {x | p x})
    {f g : X → Z} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => if p x then f x else g x) := by
  apply Continuous.if _ hf hg
  intro x hx
  rw [isClopen_iff_frontier_eq_empty.mp hp] at hx
  exact False.elim hx

def outerColor (J n : ℕ) : Fin (J+4) := ⟨n%2,by omega⟩
def middleColor (J n : ℕ) : Fin (J+4) := ⟨2+n%2,by omega⟩
def markedColor (a : Fin J) : Fin (J+4) := ⟨4+a.val,by omega⟩

/-- Three disjoint clopen palettes, of sizes 2, 2, J. -/
noncomputable def coloring (x : LargeDomain J) : Fin (J+4) := by
  classical
  exact if B x then
      (if M x then markedColor (markerLetter x) else middleColor J (t x))
    else outerColor J (m x)

theorem coloring_continuous : Continuous (coloring (J := J)) := by
  classical
  unfold coloring
  apply continuous_if_clopen _ B_clopen
  · apply continuous_if_clopen _ marker_clopen
    · exact (continuous_of_discreteTopology : Continuous (markedColor : Fin J → Fin (J+4))).comp markerLetter_continuous
    · exact (continuous_of_discreteTopology : Continuous (middleColor J)).comp t_continuous
  · exact (continuous_of_discreteTopology : Continuous (outerColor J)).comp m_continuous

theorem coloring_proper (x : LargeDomain J) :
    coloring x ≠ coloring (shift x) := by
  classical
  intro h
  have heq := congrArg Fin.val h
  by_cases hb : B x
  · by_cases hs : B (shift x)
    · by_cases hm : M x
      · by_cases hms : M (shift x)
        · have hmin : m (shift x) = m x := hm.2.resolve_left (not_not.mpr hs)
          simp [coloring,hb,hs,hm,hms,markedColor,markerLetter,hmin] at heq
          have heq' : x.val 0 (m x) = x.val 1 (m x) := Fin.ext (by
            change (x.val 0 (m x)).val = ((shift x).val 0 (m x)).val
            omega)
          exact B_change x hb heq'
        · simp [coloring,hb,hs,hm,hms,markedColor,middleColor] at heq
          omega
      · by_cases hms : M (shift x)
        · simp [coloring,hb,hs,hm,hms,markedColor,middleColor] at heq
          omega
        · have ht := t_shift x ⟨hb,hm⟩ ⟨hs,hms⟩
          simp [coloring,hb,hs,hm,hms,middleColor] at heq
          omega
    · by_cases hm : M x
      · simp [coloring,hb,hs,hm,markedColor,outerColor] at heq
        omega
      · simp [coloring,hb,hs,hm,middleColor,outerColor] at heq
        omega
  · by_cases hs : B (shift x)
    · by_cases hms : M (shift x)
      · simp [coloring,hb,hs,hms,outerColor,markedColor] at heq
        omega
      · simp [coloring,hb,hs,hms,outerColor,middleColor] at heq
        omega
    · have hh := m_shift_notB x hb
      simp [coloring,hb,hs,outerColor] at heq
      omega

/-- Restrict the larger-domain construction to the actual domain in
Definition 7.2 of the paper. -/
def sourceToLarge (x : SourceDomain J) : LargeDomain J :=
  ⟨x.val, let ⟨j,hj⟩ := x.property.nonempty; ⟨j,(activeRow_iff x.val j).mpr hj⟩⟩

lemma sourceToLarge_continuous : Continuous (sourceToLarge (J := J)) :=
  continuous_subtype_val.subtype_mk _

/-- Horizontal graph: symmetrization of the directed shift, restricted
to the source domain. -/
def SourceEdge (x y : SourceDomain J) : Prop :=
  shiftRaw x.val = y.val ∨ shiftRaw y.val = x.val

/-- Full affirmative answer to Question 7.4, uniformly for all finite
alphabet sizes (in particular every J≥2 in the question). -/
theorem question74 (J : ℕ) :
    ∃ c : SourceDomain J → Fin (J+4), Continuous c ∧
      ∀ x y : SourceDomain J, SourceEdge x y → c x ≠ c y := by
  refine ⟨coloring ∘ sourceToLarge,coloring_continuous.comp sourceToLarge_continuous,?_⟩
  intro x y h
  rcases h with h | h
  · have heq : shift (sourceToLarge x) = sourceToLarge y := Subtype.ext h
    simpa only [Function.comp_apply,heq] using coloring_proper (sourceToLarge x)
  · have heq : shift (sourceToLarge y) = sourceToLarge x := Subtype.ext h
    simpa only [Function.comp_apply,heq] using (coloring_proper (sourceToLarge y)).symm

#print axioms exists_marker
#print axioms coloring_proper
#print axioms question74



/-- For K≥3 two forbidden colors can always be avoided by one of 0,1,2. -/
def avoidTwo {K : ℕ} (hK : 3 ≤ K) (a d : Fin (K+1)) : Fin K :=
  if a.val ≠ 0 ∧ d.val ≠ 0 then ⟨0,by omega⟩
  else if a.val ≠ 1 ∧ d.val ≠ 1 then ⟨1,by omega⟩
  else ⟨2,by omega⟩

lemma avoidTwo_ne_left {K : ℕ} (hK : 3 ≤ K) (a d : Fin (K+1)) :
    (avoidTwo hK a d).val ≠ a.val := by
  unfold avoidTwo
  split_ifs
  · change 0 ≠ a.val
    omega
  · change 1 ≠ a.val
    omega
  · change 2 ≠ a.val
    omega

lemma avoidTwo_ne_right {K : ℕ} (hK : 3 ≤ K) (a d : Fin (K+1)) :
    (avoidTwo hK a d).val ≠ d.val := by
  unfold avoidTwo
  split_ifs
  · change 0 ≠ d.val
    omega
  · change 1 ≠ d.val
    omega
  · change 2 ≠ d.val
    omega

/-- Reduce a (K+1)-coloring to K colors by changing the highest color
using the neighboring entries of a length-three forward word. -/
def reduceRule {K : ℕ} (hK : 3 ≤ K) (a b d : Fin (K+1)) : Fin K :=
  if hb : b.val < K then ⟨b.val,hb⟩ else avoidTwo hK a d

lemma reduceRule_overlap {K : ℕ} (hK : 3 ≤ K)
    (a b d e : Fin (K+1)) (hbd : b ≠ d) :
    reduceRule hK a b d ≠ reduceRule hK b d e := by
  intro h
  have heq := congrArg Fin.val h
  have hbd' : b.val ≠ d.val := fun hh => hbd (Fin.ext hh)
  by_cases hb : b.val < K
  · by_cases hd : d.val < K
    · simp [reduceRule,hb,hd] at heq
      exact hbd' heq
    · simp [reduceRule,hb,hd] at heq
      exact avoidTwo_ne_left hK b e heq.symm
  · by_cases hd : d.val < K
    · simp [reduceRule,hb,hd] at heq
      exact avoidTwo_ne_right hK a d heq
    · have hb' := b.isLt
      have hd' := d.isLt
      omega

theorem reduce_one {K : ℕ} (hK : 3 ≤ K) (c : LargeDomain J → Fin (K+1))
    (hc : Continuous c) (hp : ∀ x, c x ≠ c (shift x)) :
    ∃ c' : LargeDomain J → Fin K, Continuous c' ∧
      ∀ x, c' x ≠ c' (shift x) := by
  let c' : LargeDomain J → Fin K := fun x =>
    reduceRule hK (c x) (c (shift x)) (c (shift (shift x)))
  have hform : Continuous fun x => (c x,c (shift x),c (shift (shift x))) :=
    hc.prodMk ((hc.comp shift_continuous).prodMk
      (hc.comp (shift_continuous.comp shift_continuous)))
  have hrule : Continuous (fun q : Fin (K+1) × Fin (K+1) × Fin (K+1) =>
      reduceRule hK q.1 q.2.1 q.2.2) := continuous_of_discreteTopology
  exact ⟨c',hrule.comp hform,fun x =>
    reduceRule_overlap hK _ _ _ _ (hp (shift x))⟩

theorem reduce_to_three (K : ℕ) (hK : 3 ≤ K) :
    (∃ c : LargeDomain J → Fin K, Continuous c ∧
      ∀ x, c x ≠ c (shift x)) →
    (∃ c : LargeDomain J → Fin 3, Continuous c ∧
      ∀ x, c x ≠ c (shift x)) := by
  induction K, hK using Nat.le_induction with
  | base => exact id
  | succ K hK ih =>
    rintro ⟨c,hc,hp⟩
    exact ih (reduce_one hK c hc hp)

/-- The stronger three-color upper bound from the same paper proof.
The lower bound of three in the Borel sense is already Proposition 7.3 of
the source; it is not needed for the affirmative finite-color answer. -/
theorem question74_three (J : ℕ) :
    ∃ c : SourceDomain J → Fin 3, Continuous c ∧
      ∀ x y : SourceDomain J, SourceEdge x y → c x ≠ c y := by
  obtain ⟨c,hc,hp⟩ := reduce_to_three (J := J) (J+4) (by omega)
    ⟨coloring,coloring_continuous,coloring_proper⟩
  refine ⟨c ∘ sourceToLarge,hc.comp sourceToLarge_continuous,?_⟩
  intro x y h
  rcases h with h | h
  · have heq : shift (sourceToLarge x) = sourceToLarge y := Subtype.ext h
    simpa only [Function.comp_apply,heq] using hp (sourceToLarge x)
  · have heq : shift (sourceToLarge y) = sourceToLarge x := Subtype.ext h
    simpa only [Function.comp_apply,heq] using (hp (sourceToLarge y)).symm

#print axioms question74_three

end HorizontalShiftColoring

