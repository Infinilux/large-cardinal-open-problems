import Mathlib.Data.Set.Countable
import Mathlib.Basic.Countable.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# López-Callejas–Navarro-Castillo Q7.4: asymptotic graph rank witnesses

Source: *A rank function for Fraïssé classes and the rank property*,
arXiv:2604.14461v3, Question 7.4.
Every prime extension of a finite induced simple graph is specified by the
set of old vertices adjacent to its new vertex. The finite rank recursion
below is the corresponding finite-ordinal part of Definition 2.3.
-/

namespace GraphRankGrowth
open Finset
open scoped BigOperators
noncomputable section
open Classical

variable {α : Type*} [DecidableEq α]

/-- The new vertex realizes the selected adjacency type over F. -/
def Realizes (G : SimpleGraph α) (F U : Finset α) (w : α) : Prop :=
  w ∉ F ∧ ∀ v ∈ F, G.Adj v w ↔ v ∈ U

def RankGE (G : SimpleGraph α) (F : Finset α) : ℕ → Prop
  | 0 => True
  | n+1 => ∀ U : Finset α, U ⊆ F → ∃ w, Realizes G F U w ∧ RankGE G (insert w F) n

/-- The actual prime extension graph on an option type: the old vertices
are the elements of F and the unique new vertex is `none`. -/
def PrimeOption (G : SimpleGraph α) (F U : Finset α) : SimpleGraph (Option (↥F)) where
  Adj v w := match v,w with
    | none, none => False
    | some a,none => (a : α) ∈ U
    | none,some a => (a : α) ∈ U
    | some a,some b => G.Adj a.val b.val
  symm := ⟨by intro v w h; cases v <;> cases w; exacts [h,h,h,h.symm]⟩
  loopless := ⟨by intro v; cases v <;> simp⟩

/-- The extension has the original induced graph on every old vertex. -/
def IsPrimeOption (G : SimpleGraph α) (F : Finset α)
    (B : SimpleGraph (Option (↥F))) : Prop :=
  ∀ a b : F, B.Adj (some a) (some b) ↔ G.Adj a.val b.val

omit [DecidableEq α] in
theorem prime_option_is_prime (G : SimpleGraph α) (F U : Finset α) :
    IsPrimeOption G F (PrimeOption G F U) := by
  intro a b
  rfl

/-- Every graph on the old vertices and one new vertex is exactly one of the
adjacency-type requests (with U a subset of F). -/
theorem classify_prime_option (G : SimpleGraph α) (F : Finset α)
    (B : SimpleGraph (Option (↥F))) (hB : IsPrimeOption G F B) :
    ∃ U : Finset α, U ⊆ F ∧ B = PrimeOption G F U := by
  let U := F.filter (fun x => ∃ a : F, a.val = x ∧ B.Adj (some a) none)
  have hU (a : F) : a.val ∈ U ↔ B.Adj (some a) none := by
    rw [mem_filter]
    constructor
    · rintro ⟨_,b,hb,hrel⟩
      have he : b = a := Subtype.ext hb
      simpa only [he] using hrel
    · exact fun h => ⟨a.property,a,rfl,h⟩
  refine ⟨U,filter_subset _ _,?_⟩
  ext v w
  cases v with
  | none =>
    cases w with
    | none => simp [PrimeOption]
    | some b =>
      change B.Adj none (some b) ↔ b.val ∈ U
      exact (B.adj_comm none (some b)).trans (hU b).symm
  | some a =>
    cases w with
    | none => exact (hU a).symm
    | some b => exact hB a b

omit [DecidableEq α] in
/-- An option-type prime extension is realized over F iff its new vertex
lies outside F and has precisely the requested adjacency type. -/
theorem realizes_iff_embedding (G : SimpleGraph α) (F U : Finset α) (w : α) :
    Realizes G F U w ↔
      ∃ e : PrimeOption G F U ↪g G,
        e none = w ∧ ∀ a : F, e (some a) = a.val := by
  constructor
  · intro h
    let f : Option (↥F) → α := fun
      | none => w
      | some a => a.val
    have hf : Function.Injective f := by
      intro a b he
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some b =>
          change w = b.val at he
          exact False.elim (h.1 (he ▸ b.property))
      | some a =>
        cases b with
        | none =>
          change a.val = w at he
          exact False.elim (h.1 (he ▸ a.property))
        | some b =>
          exact congrArg some (Subtype.ext he)
    let e : PrimeOption G F U ↪g G :=
      { toFun := f
        inj' := hf
        map_rel_iff' := by
          intro a b
          cases a with
          | none =>
            cases b with
            | none =>
              change G.Adj w w ↔ False
              simp
            | some b =>
              change G.Adj w b.val ↔ b.val ∈ U
              exact (G.adj_comm w b.val).trans (h.2 b.val b.property)
          | some a =>
            cases b with
            | none => exact h.2 a.val a.property
            | some b => rfl }
    exact ⟨e,rfl,fun _ => rfl⟩
  · rintro ⟨e,he,hold⟩
    refine ⟨?_,?_⟩
    · intro hw
      have heq : e none = e (some (⟨w,hw⟩ : F)) := he.trans (hold (⟨w,hw⟩ : F)).symm
      have hbad := e.injective heq
      cases hbad
    · intro v hv
      have h := e.map_adj_iff (v := some (⟨v,hv⟩ : F)) (w := none)
      rw [he,hold] at h
      exact h

/-- Every arbitrary carrier prime extension (one vertex outside the old
embedding) is isomorphic over the old vertices to an option-type request. -/
theorem arbitrary_prime_option {β : Type*} (G : SimpleGraph α) (F : Finset α)
    (B : SimpleGraph β) (i : (G.induce (↑F : Set α)) ↪g B)
    (b : β) (hb : b ∉ Set.range i) (hall : ∀ x : β, x = b ∨ x ∈ Set.range i) :
    ∃ U : Finset α, U ⊆ F ∧
      ∃ e : PrimeOption G F U ≃g B,
        e none = b ∧ ∀ a : F, e (some a) = i a := by
  let f : Option (↥F) → β := fun
    | none => b
    | some a => i a
  have hfi : Function.Injective f := by
    intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => exact False.elim (hb ⟨y,h.symm⟩)
    | some x =>
      cases y with
      | none => exact False.elim (hb ⟨x,h⟩)
      | some y => exact congrArg some (i.injective h)
  have hfs : Function.Surjective f := by
    intro x
    rcases hall x with h | ⟨y,h⟩
    · exact ⟨none,h.symm⟩
    · exact ⟨some y,h⟩
  let e₀ : Option (↥F) ≃ β := Equiv.ofBijective f ⟨hfi,hfs⟩
  have hB : IsPrimeOption G F (B.comap e₀) := by
    intro a z
    exact i.map_adj_iff
  obtain ⟨U,hU,he⟩ := classify_prime_option G F _ hB
  let e : PrimeOption G F U ≃g B :=
    { toEquiv := e₀
      map_rel_iff' := by
        intro x y
        change (B.comap e₀).Adj x y ↔ (PrimeOption G F U).Adj x y
        rw [he] }
  exact ⟨U,hU,e,rfl,fun _ => rfl⟩

/-- Def. 2.3's actual finite-ordinal recursion using prime extensions and
over-F graph embeddings, rather than adjacency subsets. -/
def PrimeRankGE (G : SimpleGraph α) (F : Finset α) : ℕ → Prop
  | 0 => True
  | n+1 => ∀ B : SimpleGraph (Option (↥F)), IsPrimeOption G F B →
      ∃ e : B ↪g G, (∀ a : F, e (some a) = a.val) ∧
        PrimeRankGE G (insert (e none) F) n

theorem rank_iff_prime_recursion (G : SimpleGraph α) (F : Finset α) (n : ℕ) :
    RankGE G F n ↔ PrimeRankGE G F n := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    constructor
    · intro h B hB
      obtain ⟨U,hU,rfl⟩ := classify_prime_option G F B hB
      obtain ⟨w,hw,hr⟩ := h U hU
      obtain ⟨e,he,hold⟩ := (realizes_iff_embedding G F U w).mp hw
      exact ⟨e,hold,he.symm ▸ (ih _).mp hr⟩
    · intro h U _
      obtain ⟨e,hold,hr⟩ := h (PrimeOption G F U) (prime_option_is_prime G F U)
      exact ⟨e none,(realizes_iff_embedding G F U (e none)).mpr ⟨e,rfl,hold⟩,
        (ih _).mpr hr⟩

/-- Rank lower bounds transfer along induced graph embeddings. -/
theorem rank_embedding {β : Type*} [DecidableEq β]
    {G : SimpleGraph α} {H : SimpleGraph β} (e : G ↪g H) (n : ℕ)
    (F : Finset α) (h : RankGE G F n) : RankGE H (F.map e.toEmbedding) n := by
  induction n generalizing F with
  | zero => trivial
  | succ n ih =>
    intro V hV
    let U := F.filter (fun v => e v ∈ V)
    obtain ⟨w,hw,hr⟩ := h U (filter_subset _ _)
    refine ⟨e w,⟨?_,?_⟩,?_⟩
    · intro hm
      obtain ⟨v,hv,hev⟩ := mem_map.mp hm
      exact hw.1 (e.injective hev ▸ hv)
    · intro v hv
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hv
      change H.Adj (e a) (e w) ↔ e a ∈ V
      rw [e.map_adj_iff,hw.2 a ha]
      simp [U,ha]
    · change RankGE H (insert (e.toEmbedding w) (F.map e.toEmbedding)) n
      rw [← map_insert]
      exact ih _ hr

/-- A finite layered graph: one independent level of all binary vectors
on the preceding levels. -/
abbrev LayerVertex (n : ℕ) := Σ i : Fin n, Fin i.val → Bool

def layered (n : ℕ) : SimpleGraph (LayerVertex n) where
  Adj v w :=
    (∃ h : v.1.val < w.1.val, w.2 ⟨v.1.val,h⟩ = true) ∨
    (∃ h : w.1.val < v.1.val, v.2 ⟨w.1.val,h⟩ = true)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by intro v; simp⟩

def EarlyPosition {n : ℕ} (F : Finset (LayerVertex n)) (j : ℕ) : Prop :=
  (∀ v ∈ F, v.1.val < j) ∧
    ∀ v ∈ F, ∀ w ∈ F, v.1.val = w.1.val → v = w

theorem layer_rank (n r j : ℕ) (F : Finset (LayerVertex n))
    (hF : EarlyPosition F j) (hjn : j+r ≤ n) : RankGE (layered n) F r := by
  induction r generalizing j F with
  | zero => trivial
  | succ r ih =>
    intro U hU
    have hjn' : j < n := by omega
    let w : LayerVertex n := ⟨⟨j,hjn'⟩,
      fun i => decide (∃ v ∈ U, v.1.val = i.val)⟩
    have hlev : w.1.val = j := rfl
    have hw : w ∉ F := by
      intro h
      exact (Nat.lt_irrefl j) (hF.1 w h)
    refine ⟨w,⟨hw,?_⟩,?_⟩
    · intro v hv
      have hvl : v.1.val < j := hF.1 v hv
      constructor
      · rintro (⟨_,h⟩ | ⟨h,_⟩)
        · change decide (∃ a ∈ U, a.1.val = v.1.val) = true at h
          obtain ⟨a,ha,he⟩ := of_decide_eq_true h
          exact hF.2 a (hU ha) v hv he ▸ ha
        · exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt hvl) h)
      · intro h
        exact Or.inl ⟨hvl,decide_eq_true ⟨v,h,rfl⟩⟩
    · apply ih (j+1) (insert w F)
      · constructor
        · intro v hv
          rcases mem_insert.mp hv with rfl | hv
          · exact Nat.lt_succ_self j
          · exact Nat.lt_trans (hF.1 v hv) (Nat.lt_succ_self j)
        · intro a ha b hb he
          rcases mem_insert.mp ha with rfl | ha <;>
            rcases mem_insert.mp hb with rfl | hb
          · rfl
          · change j = b.1.val at he
            have hh := hF.1 b hb
            omega
          · change a.1.val = j at he
            have hh := hF.1 a ha
            omega
          · exact hF.2 a ha b hb he
      · omega

theorem layered_rank (n : ℕ) : RankGE (layered n) ∅ n := by
  apply layer_rank n n 0
  · simp [EarlyPosition]
  · omega

theorem geometric_sum (n : ℕ) : (∑ i ∈ range n, 2^i) = 2^n-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,pow_succ]
    have h := Nat.one_le_pow n 2 (by decide)
    omega

theorem layered_card (n : ℕ) : Fintype.card (LayerVertex n) = 2^n-1 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [Fin.sum_univ_eq_sum_range]
  exact geometric_sum n

/-- Source universality predicate, one induced copy of every graph of size N. -/
def ContainsAll (G : SimpleGraph α) (N : ℕ) : Prop :=
  ∀ H : SimpleGraph (Fin N), Nonempty (H ↪g G)

theorem rank_upper_witness (G : SimpleGraph α) (n : ℕ)
    (h : ContainsAll G (2^n-1)) : RankGE G ∅ n := by
  let e₀ : LayerVertex n ≃ Fin (2^n-1) :=
    (Fintype.equivFin _).trans (finCongr (layered_card n))
  let H : SimpleGraph (Fin (2^n-1)) := (layered n).comap e₀.symm
  obtain ⟨e⟩ := h H
  let f : layered n ↪g G :=
    { toFun := fun v => e (e₀ v)
      inj' := e.injective.comp e₀.injective
      map_rel_iff' := by
        intro v w
        change G.Adj (e (e₀ v)) (e (e₀ w)) ↔ (layered n).Adj v w
        rw [e.map_adj_iff]
        change (layered n).Adj (e₀.symm (e₀ v)) (e₀.symm (e₀ w)) ↔ _
        simp }
  simpa using rank_embedding f n ∅ (layered_rank n)

section FiniteBounds
variable [Fintype α]

/-- Candidate vertices in the specified cell, restricted to an arbitrary
ambient fiber D (take D=univ for unrestricted cells). -/
def Cell (G : SimpleGraph α) (D F U : Finset α) : Finset α :=
  D.filter (Realizes G F U)

omit [DecidableEq α] [Fintype α] in
@[simp] theorem mem_cell {G : SimpleGraph α} {D F U : Finset α} {w : α} :
    w ∈ Cell G D F U ↔ w ∈ D ∧ Realizes G F U w := mem_filter

omit [Fintype α] in
/-- A vertex w realizing U creates two disjoint refined cells according to
whether future vertices are adjacent to w. Both remain in the old cell. -/
theorem split_card (G : SimpleGraph α) (D F U : Finset α) {w : α}
    (hU : U ⊆ F) (hw : w ∈ Cell G D F U) :
    1 + (Cell G D (insert w F) U).card +
      (Cell G D (insert w F) (insert w U)).card ≤ (Cell G D F U).card := by
  rw [mem_cell] at hw
  let A := Cell G D (insert w F) U
  let B := Cell G D (insert w F) (insert w U)
  have hwnU : w ∉ U := fun hm => hw.2.1 (hU hm)
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro t ha hb
    have ha' := (mem_cell.mp ha).2.2 w (mem_insert_self _ _)
    have hb' := (mem_cell.mp hb).2.2 w (mem_insert_self _ _)
    exact hwnU (ha'.mp (hb'.mpr (mem_insert_self _ _)))
  have hnA : w ∉ A := fun h => (mem_cell.mp h).2.1 (mem_insert_self _ _)
  have hnB : w ∉ B := fun h => (mem_cell.mp h).2.1 (mem_insert_self _ _)
  have hsub : insert w (A ∪ B) ⊆ Cell G D F U := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact mem_cell.mpr hw
    · rcases mem_union.mp ht with ha | hb
      · rw [mem_cell] at ha ⊢
        exact ⟨ha.1,fun hm => ha.2.1 (mem_insert_of_mem hm),
          fun v hv => ha.2.2 v (mem_insert_of_mem hv)⟩
      · rw [mem_cell] at hb ⊢
        refine ⟨hb.1,fun hm => hb.2.1 (mem_insert_of_mem hm),?_⟩
        intro v hv
        rw [hb.2.2 v (mem_insert_of_mem hv),mem_insert]
        have hvw : v ≠ w := fun he => hw.2.1 (he ▸ hv)
        simp [hvw]
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem (by simp [hnA,hnB]),card_union_of_disjoint hd] at hcard
  change 1 + A.card + B.card ≤ _
  omega

theorem full_cell_lower (G : SimpleGraph α) (r : ℕ) (F U : Finset α)
    (hU : U ⊆ F) (hr : RankGE G F r) :
    2^r-1 ≤ (Cell G univ F U).card := by
  induction r generalizing F U with
  | zero => simp
  | succ r ih =>
    obtain ⟨w,hw,hr'⟩ := hr U hU
    have hsplit := split_card G univ F U hU (mem_cell.mpr ⟨mem_univ _,hw⟩)
    have h₀ := ih (insert w F) U (hU.trans (subset_insert _ _)) hr'
    have h₁ := ih (insert w F) (insert w U)
      (insert_subset_iff.mpr ⟨mem_insert_self _ _,hU.trans (subset_insert _ _)⟩) hr'
    rw [pow_succ]
    have hp := Nat.one_le_pow r 2 (by decide)
    omega

variable {γ : Type*} [DecidableEq γ]

def Fiber (label : α → γ) (c : γ) : Finset α := univ.filter (fun v => label v = c)

omit [DecidableEq α] in
@[simp] theorem mem_fiber {label : α → γ} {c : γ} {v : α} :
    v ∈ Fiber label c ↔ label v = c := by simp [Fiber]

omit [Fintype α] [DecidableEq γ] in
/-- Across different labels there are no edges; a positive-rank position
cannot meet two different labels, because the all-neighbors request exists. -/
theorem positive_rank_one_label (G : SimpleGraph α) {label : α → γ}
    (hlabel : ∀ v w, G.Adj v w → label v = label w)
    {r : ℕ} {F : Finset α} (hr : RankGE G F (r+1)) :
    ∀ v ∈ F, ∀ w ∈ F, label v = label w := by
  obtain ⟨x,hx,_⟩ := hr F Subset.rfl
  intro v hv w hw
  exact (hlabel v x ((hx.2 v hv).mpr hv)).trans
    (hlabel w x ((hx.2 w hw).mpr hw)).symm

/-- Every nonempty adjacency type over a position of one label has all
realizations in the same fiber. -/
theorem nonzero_cell_lower (G : SimpleGraph α) (label : α → γ)
    (hlabel : ∀ v w, G.Adj v w → label v = label w)
    (c : γ) (r : ℕ) (F U : Finset α) (hF : ∀ v ∈ F, label v = c)
    (hU : U ⊆ F) (hne : U.Nonempty) (hr : RankGE G F r) :
    2^r-1 ≤ (Cell G (Fiber label c) F U).card := by
  have h := full_cell_lower G r F U hU hr
  apply le_trans h (card_le_card ?_)
  intro w hw
  obtain ⟨v,hv⟩ := hne
  obtain ⟨_,hreal⟩ := mem_cell.mp hw
  exact mem_cell.mpr ⟨mem_fiber.mpr
    ((hlabel v w ((hreal.2 v (hU hv)).mpr hv)).symm.trans (hF v (hU hv))),hreal⟩

/-- The zero type still needs 2^r−2 internal realizers. At its first
positive-rank refinement the realizing vertex is forced into the fiber,
and the two refined cells give the recursive lower bound. -/
theorem zero_cell_lower (G : SimpleGraph α) (label : α → γ)
    (hlabel : ∀ v w, G.Adj v w → label v = label w)
    (c : γ) (r : ℕ) (F : Finset α) (hFn : F.Nonempty)
    (hF : ∀ v ∈ F, label v = c) (hr : RankGE G F r) :
    2^r-2 ≤ (Cell G (Fiber label c) F ∅).card := by
  induction r generalizing F with
  | zero => simp
  | succ r ih =>
    cases r with
    | zero => simp
    | succ r =>
      obtain ⟨w,hw,hr'⟩ := hr ∅ (empty_subset _)
      obtain ⟨v,hv⟩ := hFn
      have hwc := (positive_rank_one_label G hlabel hr' w (mem_insert_self _ _)
        v (mem_insert_of_mem hv)).trans (hF v hv)
      have hF' : ∀ u ∈ insert w F, label u = c := by
        intro u hu
        rcases mem_insert.mp hu with rfl | hu
        · exact hwc
        · exact hF u hu
      have hs := split_card G (Fiber label c) F ∅ (empty_subset _)
        (mem_cell.mpr ⟨mem_fiber.mpr hwc,hw⟩)
      have h₀ := ih (insert w F) (⟨w,mem_insert_self _ _⟩) hF' hr'
      have h₁ := nonzero_cell_lower G label hlabel c (r+1) (insert w F) (insert w ∅)
        hF' (insert_subset_iff.mpr ⟨mem_insert_self _ _,empty_subset _⟩)
        ⟨w,mem_insert_self _ _⟩ hr'
      rw [pow_succ]
      have hp : 2 ≤ 2^(r+1) := by
        rw [pow_succ]
        have h := Nat.one_le_pow r 2 (by decide)
        omega
      omega

/-- A finite graph with fibers of size at most N and no cross-fiber edges
cannot have rank n≥2 unless N≥2^n−2. -/
theorem fiber_rank_lower (G : SimpleGraph α) (label : α → γ)
    (hlabel : ∀ v w, G.Adj v w → label v = label w)
    (N n : ℕ) (hN : ∀ c, (Fiber label c).card ≤ N)
    (hn : 2 ≤ n) (hr : RankGE G ∅ n) :
    2^n-2 ≤ N := by
  obtain ⟨r,rfl⟩ : ∃ r, n = r+1 := ⟨n-1,by omega⟩
  obtain ⟨v,hv,hr'⟩ := hr ∅ (empty_subset _)
  let c := label v
  have hF : ∀ u ∈ ({v} : Finset α), label u = c := by simp [c]
  have h₀ := zero_cell_lower G label hlabel c r {v} ⟨v,mem_singleton_self _⟩ hF hr'
  have h₁ := nonzero_cell_lower G label hlabel c r {v} {v} hF Subset.rfl
    ⟨v,mem_singleton_self _⟩ hr'
  have hs := split_card G (Fiber label c) ∅ ∅ (empty_subset _)
    (mem_cell.mpr ⟨mem_fiber.mpr rfl,hv⟩)
  simp only [insert_empty_eq] at hs
  have hD : Cell G (Fiber label c) ∅ ∅ = Fiber label c := by
    ext w
    simp [Cell,Realizes]
  rw [hD] at hs
  have hp : 2 ≤ 2^r := by
    obtain ⟨s,rfl⟩ : ∃ s, r = s+1 := ⟨r-1,by omega⟩
    rw [pow_succ]
    have h := Nat.one_le_pow s 2 (by decide)
    omega
  rw [pow_succ]
  have hh := hN c
  omega

end FiniteBounds

/-- The disjoint union of one copy of every finite graph of size N. -/
abbrev UniversalVertex (N : ℕ) := SimpleGraph (Fin N) × Fin N

def universalGraph (N : ℕ) : SimpleGraph (UniversalVertex N) where
  Adj v w := v.1 = w.1 ∧ v.1.Adj v.2 w.2
  symm := ⟨by
    rintro ⟨a,v⟩ ⟨b,w⟩ ⟨h,he⟩
    change a = b at h
    subst b
    exact ⟨rfl,he.symm⟩⟩
  loopless := ⟨by intro v; simp⟩

theorem universal_contains_all (N : ℕ) : ContainsAll (universalGraph N) N := by
  intro H
  exact ⟨{ toFun := fun v => (H,v), inj' := fun _ _ h => congrArg Prod.snd h,
           map_rel_iff' := by
             intro v w
             change (H = H ∧ H.Adj v w) ↔ H.Adj v w
             simp }⟩

theorem universal_fiber_card (N : ℕ) (c : SimpleGraph (Fin N)) :
    (Fiber (Prod.fst : UniversalVertex N → SimpleGraph (Fin N)) c).card = N := by
  let f : Fin N ↪ UniversalVertex N := ⟨fun v => (c,v), fun _ _ h => congrArg Prod.snd h⟩
  have h : Fiber (Prod.fst : UniversalVertex N → SimpleGraph (Fin N)) c =
      (univ : Finset (Fin N)).map f := by
    ext v
    rcases v with ⟨d,v⟩
    rw [mem_fiber,mem_map]
    constructor
    · intro he
      change d = c at he
      subst d
      exact ⟨v,mem_univ _,rfl⟩
    · rintro ⟨w,_,he⟩
      exact (congrArg Prod.fst he).symm
  rw [h,card_map,card_univ,Fintype.card_fin]

theorem universal_rank_lower (N n : ℕ) (hn : 2 ≤ n)
    (hr : RankGE (universalGraph N) ∅ n) : 2^n-2 ≤ N := by
  apply fiber_rank_lower (universalGraph N) Prod.fst (fun _ _ h => h.1) N n
    (fun c => le_of_eq (universal_fiber_card N c)) hn hr

/-- The carrier of a member of the sigma-class of finite graphs is exactly
a countable type. Every monotone finite cover gives the chain of induced
graphs; every countable type has such a cover. -/
theorem sigma_class_carrier_iff :
    Countable α ↔ ∃ P : ℕ → Finset α, Monotone P ∧ ∀ v : α, ∃ n, v ∈ P n := by
  constructor
  · intro hc
    rcases isEmpty_or_nonempty α with he | hn
    · exact ⟨fun _ => ∅,fun _ _ _ => le_rfl,fun v => (he.false v).elim⟩
    · let _ : Nonempty α := hn
      obtain ⟨f,hf⟩ := countable_iff_exists_surjective.mp hc
      let P : ℕ → Finset α := fun n => (range n).image f
      refine ⟨P,fun _ _ h => image_subset_image (range_mono h),?_⟩
      intro v
      obtain ⟨k,hk⟩ := hf v
      exact ⟨k+1,mem_image.mpr ⟨k,mem_range.mpr (Nat.lt_succ_self _),hk⟩⟩
  · rintro ⟨P,_,hP⟩
    have he : (⋃ n, (↑(P n) : Set α)) = Set.univ :=
      Set.iUnion_eq_univ_iff.mpr hP
    have hc : (⋃ n, (↑(P n) : Set α)).Countable :=
      Set.countable_iUnion (fun n => (P n).finite_toSet.countable)
    rw [he] at hc
    exact Set.countable_univ_iff.mp hc

/-- N witnesses rank at least n in every at-most-countable simple graph.
The explicit counterexample is finite (so belongs to the class). -/
def IsWitness (n N : ℕ) : Prop :=
  ∀ (β : Type) [DecidableEq β] [Countable β] (G : SimpleGraph β),
    ContainsAll G N → RankGE G ∅ n

theorem witness_exists (n : ℕ) : ∃ N, IsWitness n N :=
  ⟨2^n-1,by intro β _ _ G h; exact rank_upper_witness G n h⟩

/-- The exact minimum asked for in Question 7.4. -/
def N (n : ℕ) : ℕ := Nat.find (witness_exists n)

theorem N_bounds (n : ℕ) (hn : 2 ≤ n) : 2^n-2 ≤ N n ∧ N n ≤ 2^n-1 := by
  refine ⟨?_,Nat.find_min' (witness_exists n) (by intro β _ _ G h; exact rank_upper_witness G n h)⟩
  have hw := Nat.find_spec (witness_exists n)
  exact universal_rank_lower (N n) n hn
    (hw (UniversalVertex (N n)) (universalGraph (N n)) (universal_contains_all (N n)))

/-- The same witness property expressed in the source finite-prime-extension
recursion. This makes the final bound independent of which presentation
of the rank recursion is used. -/
def SourceWitness (n N : ℕ) : Prop :=
  ∀ (β : Type) [DecidableEq β] [Countable β] (G : SimpleGraph β),
    ContainsAll G N → PrimeRankGE G ∅ n

theorem witness_iff_source (n m : ℕ) : IsWitness n m ↔ SourceWitness n m := by
  constructor
  · intro h β _ _ G hG
    exact (rank_iff_prime_recursion G ∅ n).mp (h β G hG)
  · intro h β _ _ G hG
    exact (rank_iff_prime_recursion G ∅ n).mpr (h β G hG)

theorem source_witness_exists (n : ℕ) : ∃ m, SourceWitness n m := by
  obtain ⟨m,hm⟩ := witness_exists n
  exact ⟨m,(witness_iff_source n m).mp hm⟩

def SourceN (n : ℕ) : ℕ := Nat.find (source_witness_exists n)

theorem source_N_eq (n : ℕ) : SourceN n = N n := by
  apply le_antisymm
  · exact Nat.find_min' (source_witness_exists n)
      ((witness_iff_source n (N n)).mp (Nat.find_spec (witness_exists n)))
  · exact Nat.find_min' (witness_exists n)
      ((witness_iff_source n (SourceN n)).mpr (Nat.find_spec (source_witness_exists n)))

/-- Q7.4, expressed directly through the prime-extension recursion:
the exact minimum lies between two consecutive integers, giving growth
equivalent to 2^n. -/
theorem question_7_4 (n : ℕ) (hn : 2 ≤ n) :
    2^n-2 ≤ SourceN n ∧ SourceN n ≤ 2^n-1 := by
  rw [source_N_eq]
  exact N_bounds n hn

#print axioms sigma_class_carrier_iff
#print axioms question_7_4
#print axioms arbitrary_prime_option
#print axioms rank_iff_prime_recursion
#print axioms layer_rank
#print axioms layered_card
#print axioms full_cell_lower
#print axioms zero_cell_lower
#print axioms universal_rank_lower
#print axioms N_bounds

end
end GraphRankGrowth
