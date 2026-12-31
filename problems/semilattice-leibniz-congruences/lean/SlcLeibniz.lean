import Mathlib.Order.Preorder.Finite
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Basic.Countable.Basic
import Mathlib.Tactic.Push
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# 局部可数半格的 Leibniz 同余（整题）

原文 `problems/semilattice-leibniz-congruences/paper/CountableSemilatticeLeibniz.md`
全部结论：§1 可比对判据与 Leibniz 同余刻画、§2 可数情形（最大前驱森林 +
分量翻转对角线，仓库已有形式化，本文件复用并改名）、§3 下集相对扩张引理、
§4 主下集可数的半格存在分离二染色且每个同余都是 Leibniz 同余、
§5 Martin 公理假设下基数 ≤κ 的半格（Fn 分量翻转偏序的 ccc 由 Δ-系统引理证）。
任意半格不在结论之列（原文未声称解决）。
-/

namespace Slc

variable {S : Type*} [SemilatticeInf S]

/-- `p` is the greatest strict predecessor ("parent") of `y`. -/
def IsParent (p y : S) : Prop :=
  p < y ∧ ∀ z : S, z < y → z ≤ p

/-- Adjacency in the greatest-predecessor forest. -/
def Adj (x y : S) : Prop :=
  IsParent x y ∨ IsParent y x

theorem isParent_unique {p q y : S} (hp : IsParent p y) (hq : IsParent q y) :
    p = q :=
  le_antisymm (hq.2 p hp.1) (hp.2 q hq.1)

theorem adj_symm {x y : S} (h : Adj x y) : Adj y x :=
  h.symm

theorem adj_ne {x y : S} (h : Adj x y) : x ≠ y := by
  rcases h with h | h
  · exact ne_of_lt h.1
  · exact ne_of_gt h.1

/-- The difference set `D_{a,b}` of the paper. -/
def D (a b : S) : Set S :=
  {y | y ≤ b ∧ ¬ y ≤ a}

/-- A Type II comparison: no element of `D a b` has a parent. -/
def TypeII (a b : S) : Prop :=
  a < b ∧ ∀ y ∈ D a b, ¬ ∃ p, IsParent p y

theorem mem_D_of_lt {a b : S} (h : a < b) : b ∈ D a b :=
  ⟨le_rfl, fun hb => absurd (le_antisymm hb h.le) (ne_of_gt h)⟩

/-- In a Type II comparison, `D a b` is infinite (§2 of the paper). -/
theorem infinite_D_of_typeII {a b : S} (h : TypeII a b) : (D a b).Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨y, hy, hymin⟩ := hfin.exists_minimal ⟨b, mem_D_of_lt h.1⟩
  -- `a ⊓ y` would be the greatest strict predecessor of `y`.
  have hay : a ⊓ y < y := by
    refine lt_of_le_of_ne inf_le_right (fun he => hy.2 ?_)
    rw [← he]; exact inf_le_left
  refine h.2 y hy ⟨a ⊓ y, hay, fun z hz => ?_⟩
  refine le_inf ?_ hz.le
  by_contra hza
  exact (not_le_of_gt hz) (hymin ⟨hz.le.trans hy.1, hza⟩ hz.le)

/-- Connected components of the greatest-predecessor forest, as the quotient
by the reflexive-transitive closure of `Adj`. -/
def compSetoid : Setoid S where
  r x y := Relation.ReflTransGen Adj x y
  iseqv :=
    { refl := fun _ => Relation.ReflTransGen.refl
      symm := by
        intro x y h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hbc ih => exact Relation.ReflTransGen.head (adj_symm hbc) ih
      trans := fun h₁ h₂ => Relation.ReflTransGen.trans h₁ h₂ }

/-- The component of a vertex. -/
def comp (x : S) : Quotient (compSetoid (S := S)) :=
  Quotient.mk _ x

theorem comp_eq_iff {x y : S} :
    comp x = comp y ↔ Relation.ReflTransGen Adj x y :=
  Quotient.eq

theorem comp_eq_of_adj {x y : S} (h : Adj x y) : comp x = comp y :=
  comp_eq_iff.2 (Relation.ReflTransGen.single h)

/-- A vertex with no parent is the least vertex of its component (§2). -/
theorem eq_or_lt_of_no_parent {y z : S} (hy : ¬ ∃ p, IsParent p y)
    (h : Relation.ReflTransGen Adj y z) : z = y ∨ y < z := by
  -- Strengthened invariant: every ancestor of `z` is `≥ y`.
  have key : ∀ {z : S}, Relation.ReflTransGen Adj y z →
      (z = y ∨ y < z) ∧
        ∀ u, Relation.ReflTransGen (fun a b => IsParent b a) z u → y ≤ u := by
    intro z h
    induction h with
    | refl =>
      refine ⟨Or.inl rfl, fun u hu => ?_⟩
      rcases Relation.ReflTransGen.cases_head hu with rfl | ⟨b, hb, -⟩
      · exact le_rfl
      · exact absurd ⟨b, hb⟩ hy
    | @tail z z' _ hadj ih =>
      obtain ⟨ih1, ih2⟩ := ih
      rcases hadj with hpar | hpar
      · -- `z` is the parent of `z'`.
        have hyz' : y < z' := by
          rcases ih1 with rfl | hlt
          · exact hpar.1
          · exact hlt.trans hpar.1
        refine ⟨Or.inr hyz', fun u hu => ?_⟩
        rcases Relation.ReflTransGen.cases_head hu with rfl | ⟨b, hb, hbu⟩
        · exact hyz'.le
        · have hbz : b = z := isParent_unique hb hpar
          subst hbz
          exact ih2 u hbu
      · -- `z'` is the parent of `z`.
        have hyz' : y ≤ z' := ih2 z' (Relation.ReflTransGen.single hpar)
        refine ⟨?_, fun u hu => ih2 u (Relation.ReflTransGen.head hpar hu)⟩
        rcases eq_or_lt_of_le hyz' with he | hlt
        · exact Or.inl he.symm
        · exact Or.inr hlt
  exact (key h).1

/-- Distinct vertices of `D a b` in a Type II comparison lie in distinct
components. -/
theorem comp_injOn_D {a b : S} (h : TypeII a b) : Set.InjOn comp (D a b) := by
  intro y₁ hy₁ y₂ hy₂ hcomp
  rw [comp_eq_iff] at hcomp
  rcases eq_or_lt_of_no_parent (h.2 y₁ hy₁) hcomp with he | hlt
  · exact he.symm
  · rcases eq_or_lt_of_no_parent (h.2 y₂ hy₂)
      (compSetoid.iseqv.symm hcomp) with he | hlt'
    · exact he
    · exact absurd (hlt.trans hlt') (lt_irrefl _)

/-- For `y ∈ D a b` in a Type II comparison, `a ⊓ y` is not in the component
of `y`. -/
theorem comp_inf_ne_comp {a b y : S} (h : TypeII a b) (hy : y ∈ D a b) :
    comp (a ⊓ y) ≠ comp y := by
  intro hcomp
  rw [comp_eq_iff] at hcomp
  have hay : a ⊓ y < y := by
    refine lt_of_le_of_ne inf_le_right (fun he => hy.2 ?_)
    rw [← he]; exact inf_le_left
  rcases eq_or_lt_of_no_parent (h.2 y hy)
      (compSetoid.iseqv.symm hcomp) with he | hlt
  · exact absurd he (ne_of_lt hay)
  · exact absurd (hlt.trans hay) (lt_irrefl _)

/-- Some vertex of `D a b` has component outside any given finite set. -/
theorem exists_mem_D_comp_not_mem {a b : S} (h : TypeII a b)
    (U : Finset (Quotient (compSetoid (S := S)))) :
    ∃ y ∈ D a b, comp y ∉ U := by
  by_contra hcon
  push Not at hcon
  have hsub : D a b ⊆ comp ⁻¹' ↑U := fun y hy => hcon y hy
  have hfin : (comp '' D a b).Finite :=
    Set.Finite.subset U.finite_toSet (Set.image_subset_iff.2 hsub)
  exact infinite_D_of_typeII h (Set.Finite.of_finite_image hfin (comp_injOn_D h))

/-- Every finite set of vertices admits a proper two-coloring of the
greatest-predecessor forest: remove a maximal vertex, whose only possible
neighbor in the set is its parent, and extend by induction. -/
theorem exists_proper_coloring_finset (F : Finset S) :
    ∃ c : S → Bool, ∀ x ∈ F, ∀ y ∈ F, Adj x y → c x ≠ c y := by
  classical
  induction hcard : F.card using Nat.strong_induction_on generalizing F with
  | _ k ih =>
    by_cases hF : F = ∅
    · exact ⟨fun _ => false, by simp [hF]⟩
    · obtain ⟨m, hmF, hmmax⟩ := F.exists_maximal (Finset.nonempty_iff_ne_empty.2 hF)
      have hcard' : (F.erase m).card < k := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hmF
      obtain ⟨c', hc'⟩ := ih _ hcard' (F.erase m) rfl
      by_cases hpar : ∃ p, IsParent p m ∧ p ∈ F.erase m
      · obtain ⟨p, hp, hpF⟩ := hpar
        refine ⟨Function.update c' m (!(c' p)), fun x hx y hy hadj => ?_⟩
        have hxm : x = m ∨ x ∈ F.erase m := by
          by_cases h : x = m
          · exact Or.inl h
          · exact Or.inr (Finset.mem_erase.2 ⟨h, hx⟩)
        have hym : y = m ∨ y ∈ F.erase m := by
          by_cases h : y = m
          · exact Or.inl h
          · exact Or.inr (Finset.mem_erase.2 ⟨h, hy⟩)
        -- A neighbor of `m` inside `F` must be its parent `p`.
        have hneighbor : ∀ z ∈ F, Adj m z → z = p := by
          intro z hz hadj
          rcases hadj with h | h
          · exact absurd (hmmax hz h.1.le) (not_le_of_gt h.1)
          · exact isParent_unique h hp
        rcases hxm with rfl | hx'
        · have hyp : y = p := hneighbor y hy hadj
          subst hyp
          rw [Function.update_self,
            Function.update_of_ne (adj_ne hadj).symm]
          simp
        · rcases hym with rfl | hy'
          · have hxp : x = p := hneighbor x hx (adj_symm hadj)
            subst hxp
            rw [Function.update_of_ne (adj_ne hadj), Function.update_self]
            simp
          · rw [Function.update_of_ne (Finset.mem_erase.1 hx').1,
              Function.update_of_ne (Finset.mem_erase.1 hy').1]
            exact hc' x hx' y hy' hadj
      · -- `m` has no neighbor in `F` at all; color it arbitrarily.
        refine ⟨Function.update c' m false, fun x hx y hy hadj => ?_⟩
        have hneighbor : ∀ z ∈ F, ¬ Adj m z := by
          intro z hz hadj
          rcases hadj with h | h
          · exact absurd (hmmax hz h.1.le) (not_le_of_gt h.1)
          · exact hpar ⟨z, h, Finset.mem_erase.2 ⟨ne_of_lt h.1, hz⟩⟩
        have hxm : x ≠ m := fun h => hneighbor y hy (h ▸ hadj)
        have hym : y ≠ m := fun h => hneighbor x hx (h ▸ adj_symm hadj)
        rw [Function.update_of_ne hxm, Function.update_of_ne hym]
        exact hc' x (Finset.mem_erase.2 ⟨hxm, hx⟩) y
          (Finset.mem_erase.2 ⟨hym, hy⟩) hadj

/-- A proper two-coloring `c₀` of the whole greatest-predecessor forest,
by finite colorability and compactness of `Bool ^ S`. -/
theorem exists_proper_coloring :
    ∃ c₀ : S → Bool, ∀ x y : S, Adj x y → c₀ x ≠ c₀ y := by
  classical
  -- Closed sets of colorings proper on a single edge.
  set A : {p : S × S // Adj p.1 p.2} → Set (S → Bool) :=
    fun e => {c | c e.1.1 ≠ c e.1.2} with hA
  have hclosed : ∀ e, IsClosed (A e) := by
    intro e
    have heq : A e = {c : S → Bool | c e.1.1 = !(c e.1.2)} := by
      ext c
      simp only [hA, Set.mem_ofPred_eq]
      cases c e.1.1 <;> cases c e.1.2 <;> simp
    rw [heq]
    exact isClosed_eq (continuous_apply _)
      (continuous_of_discreteTopology.comp (continuous_apply _))
  have hfin : ∀ u : Finset {p : S × S // Adj p.1 p.2},
      (Set.univ ∩ ⋂ e ∈ u, A e).Nonempty := by
    intro u
    obtain ⟨c, hc⟩ := exists_proper_coloring_finset
      (u.image (fun e => e.1.1) ∪ u.image (fun e => e.1.2))
    refine ⟨c, Set.mem_univ c, ?_⟩
    simp only [Set.mem_iInter]
    intro e he
    exact hc e.1.1 (Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, he, rfl⟩))
      e.1.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, he, rfl⟩)) e.2
  obtain ⟨c₀, -, hc₀⟩ :=
    isCompact_univ.inter_iInter_nonempty A hclosed hfin
  refine ⟨c₀, fun x y hadj => ?_⟩
  have := Set.mem_iInter.1 hc₀ ⟨(x, y), hadj⟩
  exact this

/-- Components of the forest. -/
abbrev Comp (S : Type*) [SemilatticeInf S] :=
  Quotient (compSetoid (S := S))

/-- The coloring obtained from `c₀` by flipping components according to `f`. -/
def colorOf (c₀ : S → Bool) (f : Comp S → Bool) (x : S) : Bool :=
  Bool.xor (c₀ x) (f (comp x))

theorem colorOf_ne_of_adj {c₀ : S → Bool}
    (hc₀ : ∀ x y : S, Adj x y → c₀ x ≠ c₀ y) (f : Comp S → Bool)
    {x z : S} (h : Adj x z) : colorOf c₀ f x ≠ colorOf c₀ f z := by
  intro heq
  apply hc₀ x z h
  unfold colorOf at heq
  rw [comp_eq_of_adj h] at heq
  cases c₀ x <;> cases c₀ z <;> cases f (comp z) <;> simp_all

/-- One diagonal step: given finitely many already-fixed component flips,
extend them so that a Type II comparison acquires a witness, without
changing flips on the already-fixed components. -/
theorem step_exists (c₀ : S → Bool) (U : Finset (Comp S)) (f : Comp S → Bool)
    {a b : S} (h : TypeII a b) :
    ∃ (U' : Finset (Comp S)) (f' : Comp S → Bool) (y : S),
      y ∈ D a b ∧ U ⊆ U' ∧ (∀ γ ∈ U, f' γ = f γ) ∧
        comp y ∈ U' ∧ comp (a ⊓ y) ∈ U' ∧
        colorOf c₀ f' y ≠ colorOf c₀ f' (a ⊓ y) := by
  classical
  obtain ⟨y, hy, hyU⟩ := exists_mem_D_comp_not_mem h U
  set t : Bool := !(Bool.xor (Bool.xor (c₀ y) (c₀ (a ⊓ y))) (f (comp (a ⊓ y))))
    with ht
  refine ⟨insert (comp y) (insert (comp (a ⊓ y)) U),
    Function.update f (comp y) t, y, hy,
    fun γ hγ => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hγ),
    fun γ hγ => Function.update_of_ne (fun he : γ = comp y => hyU (he ▸ hγ)) _ _,
    Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
  have hne : comp (a ⊓ y) ≠ comp y := comp_inf_ne_comp h hy
  unfold colorOf
  rw [Function.update_self, Function.update_of_ne hne]
  have key : ∀ p q r : Bool,
      Bool.xor p (!(Bool.xor (Bool.xor p q) r)) ≠ Bool.xor q r := by decide
  exact key _ _ _

/-- Type I comparisons are satisfied by every component flip. -/
theorem typeI_witness {c₀ : S → Bool}
    (hc₀ : ∀ x y : S, Adj x y → c₀ x ≠ c₀ y) (f : Comp S → Bool)
    {a b : S} (h : ∃ y ∈ D a b, ∃ p, IsParent p y) :
    ∃ y ≤ b, colorOf c₀ f y ≠ colorOf c₀ f (a ⊓ y) := by
  obtain ⟨y, hy, p, hp⟩ := h
  have hay : a ⊓ y < y := by
    refine lt_of_le_of_ne inf_le_right (fun he => hy.2 ?_)
    rw [← he]; exact inf_le_left
  have hmeet : a ⊓ y = a ⊓ p :=
    le_antisymm (le_inf inf_le_left (hp.2 _ hay))
      (inf_le_inf_left a hp.1.le)
  have hadj : colorOf c₀ f y ≠ colorOf c₀ f p :=
    colorOf_ne_of_adj hc₀ f (Or.inr hp)
  by_cases hpa : p ≤ a
  · refine ⟨y, hy.1, ?_⟩
    rw [hmeet, inf_eq_right.2 hpa]
    exact hadj
  · by_cases hcy : colorOf c₀ f y ≠ colorOf c₀ f (a ⊓ y)
    · exact ⟨y, hy.1, hcy⟩
    · refine ⟨p, hp.1.le.trans hy.1, ?_⟩
      rw [← hmeet]
      push Not at hcy
      rw [← hcy]
      exact Ne.symm hadj

/-- The diagonal recursion: at stage `n`, fix flips for the `n`-th comparison
if it is Type II.  The state is the finite set of fixed components together
with the current flip assignment; the second component records a witness. -/
noncomputable def diagStep (c₀ : S → Bool) (s₀ : S)
    (st : Finset (Comp S) × (Comp S → Bool)) (a b : S) :
    (Finset (Comp S) × (Comp S → Bool)) × S :=
  letI : Decidable (TypeII a b) := Classical.propDecidable _
  if h : TypeII a b then
    let U' := Classical.choose (step_exists c₀ st.1 st.2 h)
    let f' := Classical.choose
      (Classical.choose_spec (step_exists c₀ st.1 st.2 h))
    let y := Classical.choose
      (Classical.choose_spec
        (Classical.choose_spec (step_exists c₀ st.1 st.2 h)))
    ((U', f'), y)
  else
    (st, s₀)

theorem diagStep_spec {c₀ : S → Bool} {s₀ : S}
    {st : Finset (Comp S) × (Comp S → Bool)} {a b : S} (h : TypeII a b) :
    (diagStep c₀ s₀ st a b).2 ∈ D a b ∧
      st.1 ⊆ (diagStep c₀ s₀ st a b).1.1 ∧
      (∀ γ ∈ st.1, (diagStep c₀ s₀ st a b).1.2 γ = st.2 γ) ∧
      comp (diagStep c₀ s₀ st a b).2 ∈ (diagStep c₀ s₀ st a b).1.1 ∧
      comp (a ⊓ (diagStep c₀ s₀ st a b).2) ∈ (diagStep c₀ s₀ st a b).1.1 ∧
      colorOf c₀ (diagStep c₀ s₀ st a b).1.2 (diagStep c₀ s₀ st a b).2 ≠
        colorOf c₀ (diagStep c₀ s₀ st a b).1.2
          (a ⊓ (diagStep c₀ s₀ st a b).2) := by
  have hspec := Classical.choose_spec
    (Classical.choose_spec
      (Classical.choose_spec (step_exists c₀ st.1 st.2 h)))
  simpa only [diagStep, dite_eq_left, h] using hspec

theorem diagStep_of_not_typeII {c₀ : S → Bool} {s₀ : S}
    {st : Finset (Comp S) × (Comp S → Bool)} {a b : S}
    (h : ¬ TypeII a b) : (diagStep c₀ s₀ st a b).1 = st := by
  simp [diagStep, h]

/-- States of the diagonal recursion over an enumeration of comparisons. -/
noncomputable def diagSeq (c₀ : S → Bool) (s₀ : S) (enum : ℕ → S × S) :
    ℕ → Finset (Comp S) × (Comp S → Bool)
  | 0 => (∅, fun _ => false)
  | n + 1 => (diagStep c₀ s₀ (diagSeq c₀ s₀ enum n)
      (enum n).1 (enum n).2).1

theorem diagSeq_succ (c₀ : S → Bool) (s₀ : S) (enum : ℕ → S × S) (n : ℕ) :
    diagSeq c₀ s₀ enum (n + 1) =
      (diagStep c₀ s₀ (diagSeq c₀ s₀ enum n) (enum n).1 (enum n).2).1 :=
  rfl

/-- **Countable case (§2).** Every countable meet-semilattice has a
two-coloring satisfying the comparable-pair criterion (2): for every
`a < b` there is `y ≤ b` with `c y ≠ c (a ⊓ y)`. -/
theorem slc_exists_coloring_countable [Countable S] :
    ∃ c : S → Bool, ∀ a b : S, a < b → ∃ y ≤ b, c y ≠ c (a ⊓ y) := by
  classical
  by_cases hS : Nonempty S
  · obtain ⟨s₀⟩ := hS
    letI : Nonempty S := ⟨s₀⟩
    obtain ⟨c₀, hc₀⟩ := exists_proper_coloring (S := S)
    obtain ⟨enum, henum⟩ := exists_surjective_nat (S × S)
    -- Abbreviations for the diagonal states.
    set seq := diagSeq c₀ s₀ enum with hseq
    have hstep_mono : ∀ n, (seq n).1 ⊆ (seq (n + 1)).1 := by
      intro n
      rw [hseq, diagSeq_succ]
      by_cases h : TypeII (enum n).1 (enum n).2
      · exact (diagStep_spec h).2.1
      · rw [diagStep_of_not_typeII h]
    have hstep_agree : ∀ n, ∀ γ ∈ (seq n).1,
        (seq (n + 1)).2 γ = (seq n).2 γ := by
      intro n γ hγ
      rw [hseq, diagSeq_succ]
      by_cases h : TypeII (enum n).1 (enum n).2
      · exact (diagStep_spec h).2.2.1 γ hγ
      · rw [diagStep_of_not_typeII h]
    have hmono : ∀ {n m : ℕ}, n ≤ m → (seq n).1 ⊆ (seq m).1 := by
      intro n m hnm
      induction hnm with
      | refl => exact Finset.Subset.refl _
      | step _ ih => exact ih.trans (hstep_mono _)
    have hstable : ∀ {n m : ℕ}, n ≤ m → ∀ γ ∈ (seq n).1,
        (seq m).2 γ = (seq n).2 γ := by
      intro n m hnm
      induction hnm with
      | refl => intro γ _; rfl
      | @step m hnm ih =>
        intro γ hγ
        rw [hstep_agree m γ (hmono hnm hγ), ih γ hγ]
    -- The limit flip assignment.
    set finf : Comp S → Bool := fun γ =>
      if h : ∃ n, γ ∈ (seq n).1 then (seq (Classical.choose h)).2 γ
      else false with hfinf
    have hfinf_eq : ∀ {n : ℕ} {γ : Comp S}, γ ∈ (seq n).1 →
        finf γ = (seq n).2 γ := by
      intro n γ hγ
      have hex : ∃ m, γ ∈ (seq m).1 := ⟨n, hγ⟩
      rw [hfinf]
      simp only [dite_eq_left, hex]
      set m := Classical.choose hex with hm
      have hγm : γ ∈ (seq m).1 := Classical.choose_spec hex
      rcases le_total n m with hnm | hmn
      · rw [hstable hnm γ hγ]
      · rw [hstable hmn γ hγm]
    refine ⟨colorOf c₀ finf, fun a b hab => ?_⟩
    by_cases hII : TypeII a b
    · -- The comparison occurs in the enumeration; use its diagonal witness.
      obtain ⟨n, hn⟩ := henum (a, b)
      have hII' : TypeII (enum n).1 (enum n).2 := by
        rw [hn]; exact hII
      have hspec := diagStep_spec (c₀ := c₀) (s₀ := s₀)
        (st := seq n) hII'
      rw [hn] at hspec
      set y := (diagStep c₀ s₀ (seq n) a b).2 with hy
      have hseqn : seq (n + 1) = (diagStep c₀ s₀ (seq n) a b).1 := by
        rw [hseq, diagSeq_succ, hn]
      refine ⟨y, hspec.1.1, ?_⟩
      have h1 : colorOf c₀ finf y = colorOf c₀ (seq (n + 1)).2 y := by
        unfold colorOf
        rw [hfinf_eq (hseqn.symm ▸ hspec.2.2.2.1)]
      have h2 : colorOf c₀ finf (a ⊓ y) =
          colorOf c₀ (seq (n + 1)).2 (a ⊓ y) := by
        unfold colorOf
        rw [hfinf_eq (hseqn.symm ▸ hspec.2.2.2.2.1)]
      rw [h1, h2, hseqn]
      exact hspec.2.2.2.2.2
    · -- Type I: some element of `D a b` has a parent.
      have hI : ∃ y ∈ D a b, ∃ p, IsParent p y := by
        by_contra hcon
        push Not at hcon
        exact hII ⟨hab, fun y hy hp => hp.elim (fun p hp => hcon y hy p hp)⟩
      exact typeI_witness hc₀ finf hI
  · exact ⟨fun _ => false, fun a _ _ => absurd ⟨a⟩ hS⟩

/-- **Separating form (§1).** The coloring above distinguishes any two
distinct elements by a meet; equivalently, the Leibniz congruence of either
color class is the identity. -/
theorem slc_exists_leibniz_countable [Countable S] :
    ∃ c : S → Bool, ∀ u v : S, u ≠ v → ∃ t, c (u ⊓ t) ≠ c (v ⊓ t) := by
  obtain ⟨c, hc⟩ := slc_exists_coloring_countable (S := S)
  refine ⟨c, fun u v huv => ?_⟩
  by_cases hwv : u ⊓ v < v
  · obtain ⟨y, hy, hcy⟩ := hc (u ⊓ v) v hwv
    refine ⟨y, ?_⟩
    have h1 : u ⊓ y = (u ⊓ v) ⊓ y := by
      rw [inf_assoc, inf_eq_right.2 hy]
    rw [h1, inf_eq_right.2 hy]
    exact Ne.symm hcy
  · have hw : u ⊓ v = v := eq_of_le_of_not_lt inf_le_right hwv
    have hwu : u ⊓ v < u := by
      refine lt_of_le_of_ne inf_le_left (fun he => huv ?_)
      rw [← he, hw]
    obtain ⟨y, hy, hcy⟩ := hc (u ⊓ v) u hwu
    refine ⟨y, ?_⟩
    have h1 : v ⊓ y = (u ⊓ v) ⊓ y := by
      rw [inf_assoc, inf_left_comm, inf_eq_right.2 hy]
    rw [h1, inf_eq_right.2 hy]
    exact hcy



/-- 分离染色：任意两不同元可被某次交区分（§1 的 (1) 为等式）。 -/
def slc_separating (c : S → Bool) : Prop :=
  ∀ u v : S, u ≠ v → ∃ t, c (u ⊓ t) ≠ c (v ⊓ t)

/-- 染色 `c` 的 Leibniz 同余 (1)。 -/
def slc_leibniz (c : S → Bool) (u v : S) : Prop :=
  ∀ t, c (u ⊓ t) = c (v ⊓ t)

/-- 交半格同余：等价关系且与交相容。 -/
structure SlcCong (S : Type*) [SemilatticeInf S] where
  r : S → S → Prop
  refl' : ∀ x, r x x
  symm' : ∀ {x y}, r x y → r y x
  trans' : ∀ {x y z}, r x y → r y z → r x z
  inf' : ∀ {x y} (w : S), r x y → r (x ⊓ w) (y ⊓ w)

/-- §1：Leibniz 关系是尊重染色的同余，且是其中最大者。 -/
theorem slc_leibniz_is_largest (c : S → Bool) :
    (∃ θ : SlcCong S, θ.r = slc_leibniz c ∧
      ∀ u v, θ.r u v → c u = c v) ∧
    ∀ θ : SlcCong S, (∀ u v, θ.r u v → c u = c v) →
      ∀ u v, θ.r u v → slc_leibniz c u v := by
  refine ⟨⟨⟨slc_leibniz c, fun _ _ => rfl, fun h t => (h t).symm,
    fun h₁ h₂ t => (h₁ t).trans (h₂ t), fun {x y} w h t => by
      rw [inf_assoc, inf_assoc]
      exact h (w ⊓ t)⟩, rfl, fun u v h => ?_⟩,
    fun θ hresp u v huv t => hresp _ _ (θ.inf' t huv)⟩
  have h1 := h u
  have h2 := h v
  rw [inf_idem, inf_comm v u] at h1
  rw [inf_idem] at h2
  exact h1.trans h2

/-- §1 可比对判据 (2)：分离 ⟺ 每个 `a < b` 有见证 `y ≤ b`。 -/
theorem slc_separating_iff (c : S → Bool) :
    slc_separating c ↔ ∀ a b : S, a < b → ∃ y ≤ b, c y ≠ c (a ⊓ y) := by
  constructor
  · intro hc a b hab
    obtain ⟨t, ht⟩ := hc a b (ne_of_lt hab)
    refine ⟨b ⊓ t, inf_le_left, ?_⟩
    have : a ⊓ (b ⊓ t) = a ⊓ t := by
      rw [← inf_assoc, inf_eq_left.2 hab.le]
    rw [this]
    exact Ne.symm ht
  · intro hc u v huv
    by_cases h : u ⊓ v < v
    · obtain ⟨y, hy, hcy⟩ := hc (u ⊓ v) v h
      refine ⟨y, ?_⟩
      have h1 : u ⊓ y = (u ⊓ v) ⊓ y := by
        rw [inf_assoc, inf_eq_right.2 hy]
      rw [h1, inf_eq_right.2 hy]
      exact Ne.symm hcy
    · have hw : u ⊓ v = v := eq_of_le_of_not_lt inf_le_right h
      have hwu : u ⊓ v < u :=
        lt_of_le_of_ne inf_le_left (fun he => huv (by rw [← he, hw]))
      obtain ⟨y, hy, hcy⟩ := hc (u ⊓ v) u hwu
      refine ⟨y, ?_⟩
      have h1 : v ⊓ y = (u ⊓ v) ⊓ y := by
        rw [inf_assoc, inf_left_comm, inf_eq_right.2 hy]
      rw [h1, inf_eq_right.2 hy]
      exact hcy

/-- §3 相对扩张引理：下集 `I` 上的分离染色可扩张到 `T`，
只要新元至多可数。按原文：关系 (4) 的类至多含一个旧元，
每类可数、单独染色，必要时整类翻转与旧色一致。 -/
theorem slc_extend {T : Type*} [SemilatticeInf T] {I : Set T}
    (hI : ∀ x ∈ I, ∀ y ≤ x, y ∈ I) {cI : T → Bool}
    (hsep : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ∃ t ∈ I, cI (u ⊓ t) ≠ cI (v ⊓ t))
    (hcount : Countable {x // x ∉ I}) :
    ∃ c : T → Bool, (∀ x ∈ I, c x = cI x) ∧ slc_separating c := by
  classical
  -- 关系 (4)
  set E : T → T → Prop := fun x y => ∀ z ∈ I, cI (x ⊓ z) = cI (y ⊓ z) with hE
  have hE_refl : ∀ x, E x x := fun _ _ _ => rfl
  have hE_symm : ∀ {x y}, E x y → E y x := fun h z hz => (h z hz).symm
  have hE_trans : ∀ {x y w}, E x y → E y w → E x w :=
    fun h₁ h₂ z hz => (h₁ z hz).trans (h₂ z hz)
  have hE_inf : ∀ {x y} (w : T), E x y → E (x ⊓ w) (y ⊓ w) := by
    intro x y w h z hz
    have hwz : w ⊓ z ∈ I := hI z hz _ inf_le_right
    rw [inf_assoc, inf_assoc]
    exact h (w ⊓ z) hwz
  -- 每类至多一个旧元
  have hold_unique : ∀ x ∈ I, ∀ y ∈ I, E x y → x = y := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨t, ht, hct⟩ := hsep x hx y hy hne
    exact hct (hxy t ht)
  letI : Setoid T := ⟨E, hE_refl, hE_symm, hE_trans⟩
  -- 类的商与每类子半格
  set Q := Quotient (inferInstance : Setoid T) with hQ
  have hclass_inf : ∀ (q : Q) (x y : T),
      Quotient.mk (inferInstance : Setoid T) x = q → Quotient.mk (inferInstance : Setoid T) y = q →
      Quotient.mk (inferInstance : Setoid T) (x ⊓ y) = q := by
    intro q x y hx hy
    have hxy : E x y := Quotient.exact (hx.trans hy.symm)
    have : E (x ⊓ y) y := by
      have h := hE_inf y hxy
      rwa [inf_idem] at h
    exact (Quotient.sound this).trans hy
  -- 每类可数：新元可数 + 至多一个旧元
  have hclass_count : ∀ q : Q, Countable {y // Quotient.mk (inferInstance : Setoid T) y = q} := by
    intro q
    have hsub : {y | Quotient.mk (inferInstance : Setoid T) y = q} ⊆
        {y | y ∉ I} ∪ {y | y ∈ I ∧ Quotient.mk (inferInstance : Setoid T) y = q} :=
      fun y hy => by
        by_cases hyI : y ∈ I
        · exact Or.inr ⟨hyI, hy⟩
        · exact Or.inl hyI
    have hnew : {y : T | y ∉ I}.Countable := hcount
    have hold : {y : T | y ∈ I ∧ Quotient.mk (inferInstance : Setoid T) y = q}.Subsingleton := by
      intro x hx y hy
      exact hold_unique x hx.1 y hy.1 (Quotient.exact (hx.2.trans hy.2.symm))
    have hfin : {y : T | Quotient.mk (inferInstance : Setoid T) y = q}.Countable :=
      Set.Countable.mono hsub (hnew.union hold.countable)
    exact Set.Countable.to_subtype hfin
  -- 每类选分离染色
  have hchoice : ∀ q : Q, ∃ d : {y // Quotient.mk (inferInstance : Setoid T) y = q} → Bool,
      ∀ u v : {y // Quotient.mk (inferInstance : Setoid T) y = q}, u ≠ v →
        ∃ t : {y // Quotient.mk (inferInstance : Setoid T) y = q},
          d ⟨u.1 ⊓ t.1, hclass_inf q u.1 t.1 u.2 t.2⟩ ≠
            d ⟨v.1 ⊓ t.1, hclass_inf q v.1 t.1 v.2 t.2⟩ := by
    intro q
    letI : SemilatticeInf {y // Quotient.mk (inferInstance : Setoid T) y = q} :=
      Subtype.semilatticeInf fun x y hx hy => hclass_inf q x y hx hy
    letI : Countable {y // Quotient.mk (inferInstance : Setoid T) y = q} := hclass_count q
    obtain ⟨d, hd⟩ := slc_exists_leibniz_countable
      (S := {y // Quotient.mk (inferInstance : Setoid T) y = q})
    exact ⟨d, fun u v huv => hd u v huv⟩
  choose d hd using hchoice
  have hd_congr : ∀ (q q' : Q) (h : q = q')
      (a : {y // Quotient.mk (inferInstance : Setoid T) y = q})
      (b : {y // Quotient.mk (inferInstance : Setoid T) y = q'}),
      a.1 = b.1 → d q a = d q' b := by
    intro q q' h a b hab
    subst h
    congr 1
    exact Subtype.ext hab
  -- 翻转因子：类含旧元时与旧色对齐
  set flip : Q → Bool := fun q =>
    if h : ∃ x ∈ I, Quotient.mk (inferInstance : Setoid T) x = q then
      Bool.xor (d q ⟨Classical.choose h, (Classical.choose_spec h).2⟩)
        (cI (Classical.choose h))
    else false with hflip
  refine ⟨fun y => Bool.xor (d (Quotient.mk (inferInstance : Setoid T) y) ⟨y, rfl⟩)
    (flip (Quotient.mk (inferInstance : Setoid T) y)), ?_, ?_⟩
  · intro x hx
    have hex : ∃ y ∈ I, Quotient.mk (inferInstance : Setoid T) y = Quotient.mk (inferInstance : Setoid T) x := ⟨x, hx, rfl⟩
    have hchoose : Classical.choose hex = x :=
      hold_unique _ (Classical.choose_spec hex).1 x hx
        (Quotient.exact (Classical.choose_spec hex).2)
    simp only [hflip, dite_eq_left, hex, hchoose]
    cases d (Quotient.mk (inferInstance : Setoid T) x) ⟨x, rfl⟩ <;> cases cI x <;> rfl
  · intro u v huv
    by_cases hclass : Quotient.mk (inferInstance : Setoid T) u = Quotient.mk (inferInstance : Setoid T) v
    · -- 同类：类内见证
      have hne : (⟨u, rfl⟩ : {y // Quotient.mk (inferInstance : Setoid T) y = Quotient.mk (inferInstance : Setoid T) u}) ≠
          ⟨v, hclass.symm⟩ := fun h => huv (Subtype.ext_iff.1 h)
      obtain ⟨t, ht⟩ := hd (Quotient.mk (inferInstance : Setoid T) u) ⟨u, rfl⟩ ⟨v, hclass.symm⟩ hne
      refine ⟨t.1, ?_⟩
      have hmeet_u : Quotient.mk (inferInstance : Setoid T) (u ⊓ t.1) = Quotient.mk (inferInstance : Setoid T) u :=
        hclass_inf _ u t.1 rfl t.2
      have hmeet_v : Quotient.mk (inferInstance : Setoid T) (v ⊓ t.1) = Quotient.mk (inferInstance : Setoid T) u :=
        hclass_inf _ v t.1 hclass.symm t.2
      have key : ∀ (w : T) (hw : Quotient.mk (inferInstance : Setoid T) (w ⊓ t.1) = Quotient.mk (inferInstance : Setoid T) u)
          (hw' : Quotient.mk (inferInstance : Setoid T) w = Quotient.mk (inferInstance : Setoid T) u),
          Bool.xor (d (Quotient.mk (inferInstance : Setoid T) (w ⊓ t.1)) ⟨w ⊓ t.1, rfl⟩)
              (flip (Quotient.mk (inferInstance : Setoid T) (w ⊓ t.1))) =
            Bool.xor (d (Quotient.mk (inferInstance : Setoid T) u)
              ⟨w ⊓ t.1, hclass_inf _ w t.1 hw' t.2⟩)
              (flip (Quotient.mk (inferInstance : Setoid T) u)) := by
        intro w hw hw'
        have hd_eq : d (Quotient.mk (inferInstance : Setoid T) (w ⊓ t.1))
              ⟨w ⊓ t.1, rfl⟩ =
            d (Quotient.mk (inferInstance : Setoid T) u)
              ⟨w ⊓ t.1, hclass_inf _ w t.1 hw' t.2⟩ := by
          exact hd_congr _ _ hw _ _ rfl
        rw [hd_eq, hw]
      dsimp only
      rw [key u hmeet_u rfl, key v hmeet_v hclass.symm]
      intro heq
      apply ht
      revert heq
      cases d (Quotient.mk (inferInstance : Setoid T) u)
          ⟨u ⊓ t.1, hclass_inf _ u t.1 rfl t.2⟩ <;>
        cases d (Quotient.mk (inferInstance : Setoid T) u)
          ⟨v ⊓ t.1, hclass_inf _ v t.1 hclass.symm t.2⟩ <;>
        cases flip (Quotient.mk (inferInstance : Setoid T) u) <;> decide
    · -- 异类：旧元已区分
      have hne : ¬ E u v := fun h => hclass (Quotient.sound h)
      simp only [hE, not_forall, not_imp] at hne
      obtain ⟨z, hz, hcz⟩ := hne
      refine ⟨z, ?_⟩
      have huI : u ⊓ z ∈ I := hI z hz _ inf_le_right
      have hvI : v ⊓ z ∈ I := hI z hz _ inf_le_right
      -- 在旧元上染色与 cI 一致（同上对齐论证）
      have hagree : ∀ x ∈ I,
          Bool.xor (d (Quotient.mk (inferInstance : Setoid T) x) ⟨x, rfl⟩)
            (flip (Quotient.mk (inferInstance : Setoid T) x)) = cI x := by
        intro x hx
        have hex : ∃ y ∈ I, Quotient.mk (inferInstance : Setoid T) y = Quotient.mk (inferInstance : Setoid T) x :=
          ⟨x, hx, rfl⟩
        have hchoose : Classical.choose hex = x :=
          hold_unique _ (Classical.choose_spec hex).1 x hx
            (Quotient.exact (Classical.choose_spec hex).2)
        simp only [hflip, dite_eq_left, hex, hchoose]
        cases d (Quotient.mk (inferInstance : Setoid T) x) ⟨x, rfl⟩ <;> cases cI x <;> rfl
      dsimp only
      rw [hagree _ huI, hagree _ hvI]
      exact hcz

/-- §4：主下集皆可数的半格存在分离二染色。
按原文用下集链扩张；形式化以 Zorn 极大下集代替超限递归：
极大下集若非全集，并入一个主下集后差集可数，与 §3 矛盾。 -/
theorem slc_exists_separating_locally_countable
    (hS : ∀ s : S, Countable (Set.Iic s)) :
    ∃ c : S → Bool, slc_separating c := by
  classical
  -- 部分染色：下集 + 其上分离
  set P : Set S × (S → Bool) → Prop := fun p =>
    (∀ x ∈ p.1, ∀ y ≤ x, y ∈ p.1) ∧
    ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ∃ t ∈ p.1, p.2 (u ⊓ t) ≠ p.2 (v ⊓ t)
    with hP
  set r : {p // P p} → {p // P p} → Prop := fun p q =>
    p.1.1 ⊆ q.1.1 ∧ ∀ x ∈ p.1.1, q.1.2 x = p.1.2 x with hr
  haveI : Std.Refl r := ⟨fun p => ⟨fun _ hx => hx, fun _ _ => rfl⟩⟩
  have hr_trans : ∀ a b c, r a b → r b c → r a c :=
    fun a b c hab hbc =>
      ⟨hab.1.trans hbc.1, fun x hx =>
        (hbc.2 x (hab.1 hx)).trans (hab.2 x hx)⟩
  -- 链的上界：并集下集 + 相干染色
  have hchain : ∀ ch : Set {p // P p}, IsChain r ch →
      ∃ ub, ∀ a ∈ ch, r a ub := by
    intro ch hch
    set I : Set S := ⋃ p ∈ ch, p.1.1 with hI
    set c : S → Bool := fun x =>
      if h : ∃ p ∈ ch, x ∈ p.1.1 then (Classical.choose h).1.2 x
      else false with hc
    have hagree : ∀ p ∈ ch, ∀ x ∈ p.1.1, c x = p.1.2 x := by
      intro p hp x hx
      have hex : ∃ q ∈ ch, x ∈ q.1.1 := ⟨p, hp, hx⟩
      rw [hc]
      simp only [dite_eq_left, hex]
      set q := Classical.choose hex with hq
      have hqch : q ∈ ch := (Classical.choose_spec hex).1
      have hqx : x ∈ q.1.1 := (Classical.choose_spec hex).2
      rcases hch.total hp hqch with h | h
      · exact h.2 x hx
      · exact (h.2 x hqx).symm
    have hP_ub : P (I, c) := by
      constructor
      · intro x hx y hyx
        simp only [hI, Set.mem_iUnion] at hx ⊢
        obtain ⟨p, hp, hxp⟩ := hx
        exact ⟨p, hp, p.2.1 x hxp y hyx⟩
      · intro u hu v hv huv
        simp only [hI, Set.mem_iUnion] at hu hv
        obtain ⟨p, hp, hup⟩ := hu
        obtain ⟨q, hq, hvq⟩ := hv
        rcases hch.total hp hq with h | h
        · obtain ⟨t, ht, hct⟩ := q.2.2 u (h.1 hup) v hvq huv
          refine ⟨t, ?_, ?_⟩
          · simp only [hI, Set.mem_iUnion]
            exact ⟨q, hq, ht⟩
          · show c (u ⊓ t) ≠ c (v ⊓ t)
            rw [hagree q hq (u ⊓ t) (q.2.1 u (h.1 hup) (u ⊓ t) inf_le_left),
              hagree q hq (v ⊓ t) (q.2.1 v hvq (v ⊓ t) inf_le_left)]
            exact hct
        · obtain ⟨t, ht, hct⟩ := p.2.2 u hup v (h.1 hvq) huv
          refine ⟨t, ?_, ?_⟩
          · simp only [hI, Set.mem_iUnion]
            exact ⟨p, hp, ht⟩
          · show c (u ⊓ t) ≠ c (v ⊓ t)
            rw [hagree p hp (u ⊓ t) (p.2.1 u hup (u ⊓ t) inf_le_left),
              hagree p hp (v ⊓ t) (p.2.1 v (h.1 hvq) (v ⊓ t) inf_le_left)]
            exact hct
    refine ⟨⟨(I, c), hP_ub⟩, fun p hp => ⟨?_, fun x hx =>
      hagree p hp x hx⟩⟩
    intro x hx
    simp only [hI, Set.mem_iUnion]
    exact ⟨p, hp, hx⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded hchain (fun hab hbc => hr_trans _ _ _ hab hbc)
  -- 极大下集必为全集
  have hfull : m.1.1 = Set.univ := by
    by_contra hne
    obtain ⟨s, hs⟩ : ∃ s, s ∉ m.1.1 := by
      by_contra hcon
      push Not at hcon
      exact hne (Set.eq_univ_of_forall hcon)
    set J : Set S := m.1.1 ∪ Set.Iic s with hJ
    have hJ_down : ∀ x ∈ J, ∀ y ≤ x, y ∈ J := by
      intro x hx y hyx
      rcases hx with hx | hx
      · exact Or.inl (m.2.1 x hx y hyx)
      · exact Or.inr (hyx.trans hx)
    -- 在子半格 J 上用 §3 扩张
    letI : SemilatticeInf J :=
      Subtype.semilatticeInf fun x y hx hy => hJ_down x hx (x ⊓ y) inf_le_left
    obtain ⟨c', hc'_agree, hc'_sep⟩ := slc_extend
      (T := J) (I := {x : J | x.1 ∈ m.1.1})
      (fun x hx y hyx => m.2.1 x.1 hx y.1 hyx)
      (cI := fun x => m.1.2 x.1)
      (by
        intro u hu v hv huv
        obtain ⟨t, ht, hct⟩ := m.2.2 u.1 hu v.1 hv
          (fun h => huv (Subtype.ext h))
        exact ⟨⟨t, Or.inl ht⟩, ht, hct⟩)
      (by
        -- J \ I 的元都在 ↓s 中
        haveI : Countable (Set.Iic s) := hS s
        have hmem : ∀ x : {x : J // x ∉ {x : J | x.1 ∈ m.1.1}},
            x.1.1 ∈ Set.Iic s := by
          intro x
          rcases x.1.2 with h | h
          · exact absurd h x.2
          · exact h
        exact Function.Injective.countable
          (f := fun x : {x : J // x ∉ {x : J | x.1 ∈ m.1.1}} =>
            (⟨x.1.1, hmem x⟩ : Set.Iic s))
          (fun a b hab => by
            have h1 : a.1.1 = b.1.1 := congrArg (fun z : Set.Iic s => z.1) hab
            exact Subtype.ext (Subtype.ext h1)))
    -- 扩张后的部分染色
    set c'' : S → Bool := fun x =>
      if h : x ∈ J then c' ⟨x, h⟩ else m.1.2 x with hc''
    have hP' : P (J, c'') := by
      refine ⟨hJ_down, fun u hu v hv huv => ?_⟩
      obtain ⟨t, ht⟩ := hc'_sep ⟨u, hu⟩ ⟨v, hv⟩
        (fun h => huv (Subtype.ext_iff.1 h))
      refine ⟨t.1, t.2, ?_⟩
      have e1 : c'' (u ⊓ t.1) = c' (⟨u, hu⟩ ⊓ t) := by
        rw [hc'']
        dsimp only
        rw [dif_pos (hJ_down u hu _ inf_le_left)]
        congr 1
      have e2 : c'' (v ⊓ t.1) = c' (⟨v, hv⟩ ⊓ t) := by
        rw [hc'']
        dsimp only
        rw [dif_pos (hJ_down v hv _ inf_le_left)]
        congr 1
      show c'' (u ⊓ t.1) ≠ c'' (v ⊓ t.1)
      rw [e1, e2]
      exact ht
    have hle : r m ⟨(J, c''), hP'⟩ := by
      refine ⟨fun x hx => Or.inl hx, fun x hx => ?_⟩
      show c'' x = m.1.2 x
      rw [hc'']
      dsimp only
      rw [dif_pos (show x ∈ J from Or.inl hx)]
      exact hc'_agree ⟨x, Or.inl hx⟩ hx
    have hge := hm ⟨(J, c''), hP'⟩ hle
    exact hs (hge.1 (Or.inr le_rfl))
  refine ⟨m.1.2, fun u v huv => ?_⟩
  obtain ⟨t, -, hct⟩ := m.2.2 u (hfull.symm ▸ Set.mem_univ u)
    v (hfull.symm ▸ Set.mem_univ v) huv
  exact ⟨t, hct⟩

/-- 同余商上的交。 -/
def slc_quotientInf (θ : SlcCong S) :
    Quotient ⟨θ.r, θ.refl', θ.symm', θ.trans'⟩ →
    Quotient ⟨θ.r, θ.refl', θ.symm', θ.trans'⟩ →
    Quotient ⟨θ.r, θ.refl', θ.symm', θ.trans'⟩ :=
  Quotient.lift₂ (fun x y : S => Quotient.mk _ (x ⊓ y)) (fun a b c d h₁ h₂ =>
    Quotient.sound (θ.trans' (θ.inf' b h₁) (by
      have h := θ.inf' c h₂
      rwa [inf_comm b c, inf_comm d c] at h)))

theorem slc_quotientInf_mk (θ : SlcCong S) (x y : S) :
    slc_quotientInf θ (Quotient.mk _ x) (Quotient.mk _ y) =
      Quotient.mk _ (x ⊓ y) := rfl

/-- 同余商的半格结构。 -/
def slc_quotientSemilattice (θ : SlcCong S) :
    SemilatticeInf (Quotient ⟨θ.r, θ.refl', θ.symm', θ.trans'⟩) where
  inf := slc_quotientInf θ
  le a b := slc_quotientInf θ a b = a
  lt a b := slc_quotientInf θ a b = a ∧ ¬ slc_quotientInf θ b a = b
  le_refl := by
    intro a
    induction a using Quotient.inductionOn with
    | _ x =>
      rw [slc_quotientInf_mk, inf_idem]
  le_trans := by
    intro a b c hab hbc
    induction a, b, c using Quotient.inductionOn₃ with
    | _ x y z =>
      rw [slc_quotientInf_mk] at hab hbc ⊢
      have h1 : θ.r (x ⊓ y) x := Quotient.exact hab
      have h2 : θ.r (y ⊓ z) y := Quotient.exact hbc
      apply Quotient.sound
      have h3 : θ.r (x ⊓ z) ((x ⊓ y) ⊓ z) := θ.symm' (θ.inf' z h1)
      have h5 : θ.r ((x ⊓ y) ⊓ z) (x ⊓ y) := by
        have h6 := θ.inf' x h2
        have e1 : (y ⊓ z) ⊓ x = (x ⊓ y) ⊓ z := by
          rw [inf_comm (y ⊓ z) x, ← inf_assoc]
        rwa [e1, inf_comm y x] at h6
      exact θ.trans' h3 (θ.trans' h5 h1)
  lt_iff_le_not_ge := fun _ _ => Iff.rfl
  le_antisymm := by
    intro a b hab hba
    induction a, b using Quotient.inductionOn₂ with
    | _ x y =>
      rw [slc_quotientInf_mk] at hab hba
      have h1 : θ.r (x ⊓ y) x := Quotient.exact hab
      have h2 : θ.r (y ⊓ x) y := Quotient.exact hba
      apply Quotient.sound
      rw [inf_comm] at h2
      exact θ.trans' (θ.symm' h1) h2
  inf_le_left := by
    intro a b
    induction a, b using Quotient.inductionOn₂ with
    | _ x y =>
      show slc_quotientInf θ (slc_quotientInf θ _ _) _ = _
      rw [slc_quotientInf_mk, slc_quotientInf_mk,
        show (x ⊓ y) ⊓ x = x ⊓ y by ac_rfl]
  inf_le_right := by
    intro a b
    induction a, b using Quotient.inductionOn₂ with
    | _ x y =>
      show slc_quotientInf θ (slc_quotientInf θ _ _) _ = _
      rw [slc_quotientInf_mk, slc_quotientInf_mk,
        show (x ⊓ y) ⊓ y = x ⊓ y by rw [inf_assoc, inf_idem]]
  le_inf := by
    intro a b c hab hac
    induction a, b, c using Quotient.inductionOn₃ with
    | _ x y z =>
      rw [slc_quotientInf_mk] at hab hac
      show slc_quotientInf θ _ (slc_quotientInf θ _ _) = _
      rw [slc_quotientInf_mk, slc_quotientInf_mk]
      have h1 : θ.r (x ⊓ y) x := Quotient.exact hab
      have h2 : θ.r (x ⊓ z) x := Quotient.exact hac
      apply Quotient.sound
      have h3 : θ.r (x ⊓ (y ⊓ z)) (x ⊓ y) := by
        have h4 := θ.inf' y h2
        have e : (x ⊓ z) ⊓ y = x ⊓ (y ⊓ z) := by ac_rfl
        rwa [e] at h4
      exact θ.trans' h3 h1

/-- 商上的分离染色拉回后，Leibniz 同余恰为原同余。 -/
theorem slc_leibniz_of_quotient (θ : SlcCong S)
    (d : Quotient ⟨θ.r, θ.refl', θ.symm', θ.trans'⟩ → Bool)
    (hd : @slc_separating _ (slc_quotientSemilattice θ) d) :
    ∃ c : S → Bool, ∀ u v, slc_leibniz c u v ↔ θ.r u v := by
  classical
  letI : Setoid S := ⟨θ.r, θ.refl', θ.symm', θ.trans'⟩
  letI : SemilatticeInf (Quotient (inferInstance : Setoid S)) :=
    slc_quotientSemilattice θ
  have hinf_mk : ∀ x y : S,
      (Quotient.mk (inferInstance : Setoid S) x) ⊓
        (Quotient.mk (inferInstance : Setoid S) y) =
      Quotient.mk (inferInstance : Setoid S) (x ⊓ y) := fun _ _ => rfl
  refine ⟨fun x => d (Quotient.mk (inferInstance : Setoid S) x),
    fun u v => ⟨fun h => ?_, fun h t => ?_⟩⟩
  · by_contra hne
    have hmk : Quotient.mk (inferInstance : Setoid S) u ≠
        Quotient.mk (inferInstance : Setoid S) v :=
      fun he => hne (Quotient.exact he)
    obtain ⟨q, hq⟩ := hd _ _ hmk
    obtain ⟨t, ht⟩ := Quotient.exists_rep q
    apply hq
    rw [← ht, hinf_mk, hinf_mk]
    exact h t
  · show d (Quotient.mk (inferInstance : Setoid S) (u ⊓ t)) =
      d (Quotient.mk (inferInstance : Setoid S) (v ⊓ t))
    congr 1
    exact Quotient.sound (θ.inf' t h)

/-- §4 末段：局部可数半格的每个同余都是 Leibniz 同余
（商仍局部可数，分离染色拉回）。 -/
theorem slc_congruence_is_leibniz
    (hS : ∀ s : S, Countable (Set.Iic s)) (θ : SlcCong S) :
    ∃ c : S → Bool, ∀ u v, slc_leibniz c u v ↔ θ.r u v := by
  classical
  letI : Setoid S := ⟨θ.r, θ.refl', θ.symm', θ.trans'⟩
  letI : SemilatticeInf (Quotient (inferInstance : Setoid S)) :=
    slc_quotientSemilattice θ
  have hinf_mk : ∀ x y : S,
      (Quotient.mk (inferInstance : Setoid S) x) ⊓
        (Quotient.mk (inferInstance : Setoid S) y) =
      Quotient.mk (inferInstance : Setoid S) (x ⊓ y) := fun _ _ => rfl
  -- 商的主下集可数：↓s 满射到 ↓[s]
  have hQ : ∀ q : Quotient (inferInstance : Setoid S),
      Countable (Set.Iic q) := by
    intro q
    induction q using Quotient.inductionOn with
    | _ s =>
      haveI : Countable (Set.Iic s) := hS s
      refine Function.Surjective.countable
        (f := fun x : Set.Iic s =>
          (⟨Quotient.mk (inferInstance : Setoid S) x.1, ?_⟩ :
            Set.Iic (Quotient.mk (inferInstance : Setoid S) s))) ?_
      · show (Quotient.mk (inferInstance : Setoid S) x.1) ⊓
            (Quotient.mk (inferInstance : Setoid S) s) =
          Quotient.mk (inferInstance : Setoid S) x.1
        rw [hinf_mk, inf_eq_left.2 x.2]
      · intro q
        obtain ⟨t, ht⟩ := Quotient.exists_rep q.1
        have hle : (Quotient.mk (inferInstance : Setoid S) t) ⊓
            (Quotient.mk (inferInstance : Setoid S) s) =
            Quotient.mk (inferInstance : Setoid S) t := by
          have := q.2
          rw [← ht] at this
          exact this
        rw [hinf_mk] at hle
        refine ⟨⟨s ⊓ t, inf_le_left⟩, ?_⟩
        apply Subtype.ext
        show Quotient.mk (inferInstance : Setoid S) (s ⊓ t) = q.1
        rw [← ht, inf_comm]
        exact hle
  obtain ⟨d, hd⟩ := slc_exists_separating_locally_countable hQ
  exact slc_leibniz_of_quotient θ d hd

/-- §5 的条件：分量集上的有限部分翻转赋值 `Fn(C,2,<ω)`。
序为扩张（强条件更小）。 -/
def SlcCond (C : Type*) : Type _ :=
  {f : C → Option Bool // {γ | (f γ).isSome}.Finite}

namespace SlcCond

variable {C : Type*}

instance : PartialOrder (SlcCond C) where
  le p q := ∀ γ, q.1 γ ≠ none → p.1 γ = q.1 γ
  lt p q := (∀ γ, q.1 γ ≠ none → p.1 γ = q.1 γ) ∧
    ¬ ∀ γ, p.1 γ ≠ none → q.1 γ = p.1 γ
  le_refl _ _ _ := rfl
  le_trans _ _ _ hpq hqr γ hγ := (hpq γ (by
    intro hnone
    exact hγ (by rw [← hqr γ hγ]; exact hnone))).trans (hqr γ hγ)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm p q hpq hqp := by
    apply Subtype.ext
    funext γ
    by_cases hγ : q.1 γ = none
    · by_cases hγ' : p.1 γ = none
      · rw [hγ, hγ']
      · exact (hγ' (by rw [← hqp γ hγ', hγ])).elim
    · exact hpq γ hγ

/-- 条件的定义域（有限集）。 -/
noncomputable def dom (p : SlcCond C) : Finset C := p.2.toFinset

theorem mem_dom {p : SlcCond C} {γ : C} :
    γ ∈ p.dom ↔ p.1 γ ≠ none := by
  simp only [dom, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  cases p.1 γ <;> simp

/-- 两条件相容（有共同扩张）当且仅当在交集上一致。 -/
theorem compatible_iff {p q : SlcCond C} :
    (∃ r, r ≤ p ∧ r ≤ q) ↔
      ∀ γ, p.1 γ ≠ none → q.1 γ ≠ none → p.1 γ = q.1 γ := by
  constructor
  · rintro ⟨r, hrp, hrq⟩ γ hp hq
    rw [← hrp γ hp, ← hrq γ hq]
  · intro h
    refine ⟨⟨fun γ => (p.1 γ).or (q.1 γ), ?_⟩, ?_, ?_⟩
    · refine Set.Finite.subset (p.2.union q.2) ?_
      intro γ hγ
      simp only [Set.mem_setOf_eq, Option.isSome_or] at hγ
      simp only [Set.mem_union, Set.mem_setOf_eq]
      exact Bool.or_eq_true_iff.1 hγ
    · intro γ hγ
      dsimp only
      cases hp : p.1 γ with
      | none => exact absurd hp hγ
      | some b => rfl
    · intro γ hγ
      dsimp only
      cases hp : p.1 γ with
      | none =>
        simp only [hp, Option.none_or]
      | some b =>
        have hthis := h γ (by rw [hp]; simp) hγ
        rw [hp] at hthis
        exact hthis

/-- 删去一个坐标的条件。 -/
noncomputable def erase (p : SlcCond C) (γ : C) : SlcCond C := by
  classical
  exact ⟨fun δ => if δ = γ then none else p.1 δ, by
    refine Set.Finite.subset p.2 ?_
    intro δ hδ
    simp only [Set.mem_setOf_eq] at hδ ⊢
    by_cases hδγ : δ = γ
    · subst hδγ
      simp at hδ
    · rwa [if_neg hδγ] at hδ⟩

theorem erase_apply_ne {p : SlcCond C} {γ δ : C} (h : δ ≠ γ) :
    (p.erase γ).1 δ = p.1 δ := by
  classical
  simp [erase, h]

theorem erase_apply_self {p : SlcCond C} {γ : C} :
    (p.erase γ).1 γ = none := by
  classical
  simp [erase]

open Classical in
theorem dom_erase {p : SlcCond C} {γ : C} :
    (p.erase γ).dom = p.dom.erase γ := by
  ext δ
  simp only [mem_dom, Finset.mem_erase]
  constructor
  · intro h
    have hδγ : δ ≠ γ := by
      rintro rfl
      rw [erase_apply_self] at h
      exact h rfl
    exact ⟨hδγ, by rwa [erase_apply_ne hδγ] at h⟩
  · rintro ⟨hδγ, h⟩
    rwa [erase_apply_ne hδγ]

end SlcCond

/-- Δ-系统论证的弱形式（§5）：不可数个定义域大小相同的条件中
必有两相容。对大小归纳：某坐标被不可数个条件使用时按值细分并删去；
否则任一条件只与可数个条件共享坐标。 -/
theorem slc_exists_compatible_of_uncountable {C : Type*} :
    ∀ (n : ℕ) (A : Set (SlcCond C)), ¬ A.Countable →
      (∀ p ∈ A, p.dom.card = n) →
      ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∃ r, r ≤ p ∧ r ≤ q := by
  classical
  intro n
  induction n with
  | zero =>
    intro A hA hcard
    -- 定义域皆空，条件至多一个，与不可数矛盾
    exfalso
    apply hA
    have hsub : A ⊆ Set.singleton (⟨fun _ => none, by simp⟩ : SlcCond C) := by
      intro p hp
      have hempty : p.dom = ∅ :=
        Finset.card_eq_zero.1 (hcard p hp)
      show p = (⟨fun _ => none, by simp⟩ : SlcCond C)
      apply Subtype.ext
      funext γ
      by_cases hγ : p.1 γ = none
      · rw [hγ]
      · exfalso
        have : γ ∈ p.dom := SlcCond.mem_dom.2 hγ
        rw [hempty] at this
        exact Finset.notMem_empty γ this
    exact Set.Countable.mono hsub (Set.countable_singleton _)
  | succ n ih =>
    intro A hA hcard
    by_cases hcoord : ∃ γ, ¬ {p ∈ A | γ ∈ p.dom}.Countable
    · obtain ⟨γ, hγ⟩ := hcoord
      -- 按 γ 处的值细分，一侧仍不可数
      have hsplit : {p ∈ A | γ ∈ p.dom} ⊆
          {p ∈ A | p.1 γ = some true} ∪ {p ∈ A | p.1 γ = some false} := by
        intro p hp
        have hne : p.1 γ ≠ none := SlcCond.mem_dom.1 hp.2
        cases hval : p.1 γ with
        | none => exact absurd hval hne
        | some b =>
          cases b
          · exact Or.inr ⟨hp.1, hval⟩
          · exact Or.inl ⟨hp.1, hval⟩
      have hside : ¬ {p ∈ A | p.1 γ = some true}.Countable ∨
          ¬ {p ∈ A | p.1 γ = some false}.Countable := by
        by_contra hcon
        push Not at hcon
        exact hγ (Set.Countable.mono hsplit (hcon.1.union hcon.2))
      obtain ⟨b, hb⟩ : ∃ b : Bool,
          ¬ {p ∈ A | p.1 γ = some b}.Countable := by
        rcases hside with h | h
        · exact ⟨true, h⟩
        · exact ⟨false, h⟩
      -- 删去 γ 后用归纳假设
      set A' : Set (SlcCond C) := {p ∈ A | p.1 γ = some b} with hA'
      set B : Set (SlcCond C) := (fun p => p.erase γ) '' A' with hB
      have herase_inj : Set.InjOn (fun p => p.erase γ) A' := by
        intro p hp q hq hpq
        apply Subtype.ext
        funext δ
        by_cases hδ : δ = γ
        · subst hδ
          rw [hp.2, hq.2]
        · have := congrArg (fun r : SlcCond C => r.1 δ) hpq
          rwa [SlcCond.erase_apply_ne hδ, SlcCond.erase_apply_ne hδ] at this
      have hB_unc : ¬ B.Countable := by
        intro hBcount
        apply hb
        haveI : Countable B := hBcount
        exact Function.Injective.countable
          (f := fun p : A' => (⟨p.1.erase γ, p.1, p.2, rfl⟩ : B))
          (fun a b hab => Subtype.ext
            (herase_inj a.2 b.2 (congrArg Subtype.val hab)))
      have hB_card : ∀ p ∈ B, p.dom.card = n := by
        rintro p ⟨q, hq, rfl⟩
        rw [SlcCond.dom_erase, Finset.card_erase_of_mem
          (SlcCond.mem_dom.2 (by rw [hq.2]; simp)), hcard q hq.1]
        omega
      obtain ⟨p', hp'B, q', hq'B, hpq', r', hr'p, hr'q⟩ :=
        ih B hB_unc hB_card
      obtain ⟨p, hpA', rfl⟩ := hp'B
      obtain ⟨q, hqA', rfl⟩ := hq'B
      refine ⟨p, hpA'.1, q, hqA'.1, fun h => hpq' (by rw [h]), ?_⟩
      -- r' 在 γ 处赋 b 得共同扩张
      refine ⟨⟨Function.update r'.1 γ (some b), by
        refine Set.Finite.subset (r'.2.union (Set.finite_singleton γ)) ?_
        intro δ hδ
        simp only [Set.mem_setOf_eq] at hδ
        by_cases hδγ : δ = γ
        · exact Or.inr hδγ
        · refine Or.inl ?_
          simp only [Set.mem_setOf_eq]
          rwa [Function.update_of_ne hδγ] at hδ⟩, ?_, ?_⟩
      · intro δ hδ
        dsimp only
        by_cases hδγ : δ = γ
        · subst hδγ
          rw [Function.update_self, hpA'.2]
        · rw [Function.update_of_ne hδγ]
          have := hr'p δ (by
            rw [SlcCond.erase_apply_ne hδγ]
            exact hδ)
          rwa [SlcCond.erase_apply_ne hδγ] at this
      · intro δ hδ
        dsimp only
        by_cases hδγ : δ = γ
        · subst hδγ
          rw [Function.update_self, hqA'.2]
        · rw [Function.update_of_ne hδγ]
          have := hr'q δ (by
            rw [SlcCond.erase_apply_ne hδγ]
            exact hδ)
          rwa [SlcCond.erase_apply_ne hδγ] at this
    · -- 每坐标只被可数个条件使用：取与 p₀ 定义域不交者
      push Not at hcoord
      obtain ⟨p₀, hp₀⟩ : A.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        exact hA (hempty.symm ▸ Set.countable_empty)
      have hbad : (⋃ γ ∈ p₀.dom, {p ∈ A | γ ∈ p.dom}).Countable :=
        Set.Countable.biUnion p₀.dom.countable_toSet
          (fun γ _ => hcoord γ)
      obtain ⟨q, hqA, hqbad⟩ : ∃ q ∈ A,
          q ∉ ⋃ γ ∈ p₀.dom, {p ∈ A | γ ∈ p.dom} := by
        by_contra hcon
        push Not at hcon
        exact hA (Set.Countable.mono (fun p hp => hcon p hp) hbad)
      have hdisj : ∀ γ, γ ∈ p₀.dom → γ ∉ q.dom := by
        intro γ hγ hγq
        exact hqbad (Set.mem_biUnion hγ ⟨hqA, hγq⟩)
      have hne : p₀ ≠ q := by
        intro h
        subst h
        -- p₀ 的定义域非空（大小 n+1）
        have hcard' := hcard p₀ hp₀
        obtain ⟨γ, hγ⟩ : p₀.dom.Nonempty := by
          rw [← Finset.card_pos, hcard']
          omega
        exact hdisj γ hγ hγ
      refine ⟨p₀, hp₀, q, hqA, hne, SlcCond.compatible_iff.2 ?_⟩
      intro γ hp hq
      exact absurd (SlcCond.mem_dom.2 hq)
        (hdisj γ (SlcCond.mem_dom.2 hp))

/-- §5：`Fn(C,2,<ω)` 满足 ccc。 -/
theorem slc_cond_ccc {C : Type*} (A : Set (SlcCond C))
    (hA : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ ∃ r, r ≤ p ∧ r ≤ q) :
    A.Countable := by
  by_contra hunc
  -- 某定义域大小出现不可数次
  have hex : ∃ n, ¬ {p ∈ A | p.dom.card = n}.Countable := by
    by_contra hcon
    push Not at hcon
    apply hunc
    have hcover : A ⊆ ⋃ n, {p ∈ A | p.dom.card = n} := by
      intro p hp
      exact Set.mem_iUnion.2 ⟨p.dom.card, hp, rfl⟩
    exact Set.Countable.mono hcover
      (Set.countable_iUnion hcon)
  obtain ⟨n, hn⟩ := hex
  obtain ⟨p, hp, q, hq, hpq, hcomp⟩ :=
    slc_exists_compatible_of_uncountable n _ hn (fun p hp => hp.2)
  exact hA p hp.1 q hq.1 hpq hcomp

universe v

/-- Martin 公理（κ 个稠密集版本）：ccc 偏序中至多 κ 个稠密集
被某个滤子同时 meeting。 -/
def slc_MA (κ : Cardinal.{v}) : Prop :=
  ∀ (P : Type v) [PartialOrder P],
    (∀ A : Set P, (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ ∃ r, r ≤ p ∧ r ≤ q) →
      A.Countable) →
    ∀ D : Set (Set P), Cardinal.mk D ≤ κ →
    (∀ d ∈ D, ∀ p, ∃ q ≤ p, q ∈ d) →
    ∃ G : Set P, G.Nonempty ∧ (∀ p ∈ G, ∀ q, p ≤ q → q ∈ G) ∧
      (∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, r ≤ p ∧ r ≤ q) ∧
      ∀ d ∈ D, ∃ p ∈ G, p ∈ d

/-- §5：MA_κ 下基数 ≤κ 的半格有分离染色。
森林分量翻转偏序 Fn(C,2) ccc（上），Type II 比较与每分量
各给一个稠密集，滤子并给出全翻转赋值。 -/
theorem slc_exists_separating_of_MA {κ : Cardinal}
    (hκ : Cardinal.aleph0 ≤ κ) (hMA : slc_MA κ) (hS : Cardinal.mk S ≤ κ) :
    ∃ c : S → Bool, slc_separating c := by
  classical
  obtain ⟨c₀, hc₀⟩ := exists_proper_coloring (S := S)
  -- Type II 比较的稠密集
  set Dcmp : S → S → Set (SlcCond (Comp S)) := fun a b =>
    {p | ∃ y ∈ D a b, ∃ F : Comp S → Bool,
      (∀ γ, p.val γ ≠ none → F γ = (p.val γ).getD false) ∧
      comp y ∈ p.dom ∧ comp (a ⊓ y) ∈ p.dom ∧
      colorOf c₀ F y ≠ colorOf c₀ F (a ⊓ y)} with hDcmp
  set Dcomp : Comp S → Set (SlcCond (Comp S)) := fun γ =>
    {p | γ ∈ p.dom} with hDcomp
  set Dset : Set (Set (SlcCond (Comp S))) :=
    {d | (∃ a b, TypeII a b ∧ d = Dcmp a b) ∨ ∃ γ, d = Dcomp γ} with hDset
  -- 稠密集个数 ≤ κ
  have hcard : Cardinal.mk Dset ≤ κ := by
    have hsub : Dset ⊆ Set.range
        (fun x : (S × S) ⊕ S => Sum.elim (fun ab => Dcmp ab.1 ab.2)
          (fun s => Dcomp (comp s)) x) := by
      rintro d (⟨a, b, -, rfl⟩ | ⟨γ, rfl⟩)
      · exact ⟨Sum.inl (a, b), rfl⟩
      · obtain ⟨s, hs⟩ := Quotient.exists_rep γ
        exact ⟨Sum.inr s, by simp only [Sum.elim_inr]; rw [show comp s = γ from hs]⟩
    refine le_trans (Cardinal.mk_le_mk_of_subset hsub)
      (le_trans Cardinal.mk_range_le ?_)
    rw [Cardinal.mk_sum, Cardinal.mk_prod, Cardinal.lift_id,
      Cardinal.lift_id]
    have hmul : Cardinal.mk S * Cardinal.mk S ≤ κ := by
      refine le_trans (mul_le_mul hS hS bot_le bot_le) ?_
      rw [Cardinal.mul_eq_max hκ hκ, max_self]
    refine le_trans (add_le_add hmul hS) ?_
    rw [Cardinal.add_eq_max hκ, max_self]
  -- 稠密性
  have hdense : ∀ d ∈ Dset, ∀ p : SlcCond (Comp S),
      ∃ q ≤ p, q ∈ d := by
    rintro d (⟨a, b, hab, rfl⟩ | ⟨γ, rfl⟩) p
    · -- Type II：用 step_exists 扩张
      obtain ⟨U', f', y, hy, hUsub, hagree, hyU, hayU, hcolor⟩ :=
        step_exists c₀ p.dom (fun γ => (p.val γ).getD false) hab
      refine ⟨⟨fun γ => if γ ∈ U' then some (f' γ) else p.val γ, by
        refine Set.Finite.subset
          ((U'.finite_toSet).union p.2) ?_
        intro γ hγ
        simp only [Set.mem_setOf_eq] at hγ
        by_cases hγU : γ ∈ U'
        · exact Or.inl hγU
        · refine Or.inr ?_
          simp only [Set.mem_setOf_eq]
          rwa [if_neg hγU] at hγ⟩, ?_, y, hy, f', ?_, ?_, ?_, hcolor⟩
      · intro δ hδ
        show (if δ ∈ U' then some (f' δ) else p.val δ) = p.val δ
        have hδU : δ ∈ U' :=
          hUsub ((SlcCond.mem_dom (p := p) (γ := δ)).2 hδ)
        have hag : f' δ = (p.val δ).getD false :=
          hagree δ ((SlcCond.mem_dom (p := p) (γ := δ)).2 hδ)
        rw [if_pos hδU, hag]
        show some ((p.val δ).getD false) = p.val δ
        have hδ' : p.val δ ≠ none := hδ
        match h : p.val δ, hδ' with
        | some b, _ => rfl
      · intro δ hδ
        show f' δ = ((if δ ∈ U' then some (f' δ)
          else p.val δ).getD false)
        by_cases hδU : δ ∈ U'
        · rw [if_pos hδU]
          rfl
        · have hδ' : (if δ ∈ U' then some (f' δ)
              else p.val δ) ≠ none := hδ
          rw [if_neg hδU] at hδ'
          exact absurd (hUsub ((SlcCond.mem_dom (p := p) (γ := δ)).2 hδ')) hδU
      · apply SlcCond.mem_dom.2
        dsimp only
        rw [if_pos hyU]
        simp
      · apply SlcCond.mem_dom.2
        dsimp only
        rw [if_pos hayU]
        simp
    · -- 每分量被赋值
      by_cases hγ : γ ∈ p.dom
      · exact ⟨p, le_rfl, hγ⟩
      · refine ⟨⟨Function.update p.val γ (some false), by
          refine Set.Finite.subset
            (p.2.union (Set.finite_singleton γ)) ?_
          intro δ hδ
          simp only [Set.mem_setOf_eq] at hδ
          by_cases hδγ : δ = γ
          · exact Or.inr hδγ
          · refine Or.inl ?_
            simp only [Set.mem_setOf_eq]
            rwa [Function.update_of_ne hδγ] at hδ⟩, ?_, ?_⟩
        · intro δ hδ
          dsimp only
          have hδγ : δ ≠ γ := by
            rintro rfl
            exact hγ (SlcCond.mem_dom.2 hδ)
          rw [Function.update_of_ne hδγ]
        · apply SlcCond.mem_dom.2
          dsimp only
          rw [Function.update_self]
          simp
  obtain ⟨G, -, -, hGdir, hGmeet⟩ :=
    hMA (SlcCond (Comp S)) slc_cond_ccc Dset hcard hdense
  -- 滤子并给出全翻转赋值
  have hexists : ∀ γ : Comp S, ∃ p ∈ G, γ ∈ p.dom := by
    intro γ
    obtain ⟨p, hpG, hp⟩ := hGmeet (Dcomp γ) (Or.inr ⟨γ, rfl⟩)
    exact ⟨p, hpG, hp⟩
  set F : Comp S → Bool := fun γ =>
    ((Classical.choose (hexists γ)).1 γ).getD false with hF
  have hF_agree : ∀ p ∈ G, ∀ γ ∈ p.dom,
      F γ = (p.val γ).getD false := by
    intro p hpG γ hγ
    set q := Classical.choose (hexists γ) with hq
    have hqG : q ∈ G := (Classical.choose_spec (hexists γ)).1
    have hqγ : γ ∈ q.dom := (Classical.choose_spec (hexists γ)).2
    obtain ⟨r, -, hrp, hrq⟩ := hGdir p hpG q hqG
    have h1 : r.val γ = p.val γ := hrp γ (SlcCond.mem_dom.1 hγ)
    have h2 : r.val γ = q.val γ := hrq γ (SlcCond.mem_dom.1 hqγ)
    rw [hF]
    simp only
    rw [← h2, h1]
  refine ⟨colorOf c₀ F, (slc_separating_iff _).2 ?_⟩
  intro a b hab
  by_cases hII : TypeII a b
  · obtain ⟨p, hpG, y, hy, F', hF'ext, hyU, hayU, hcolor⟩ :=
      hGmeet (Dcmp a b) (Or.inl ⟨a, b, hII, rfl⟩)
    refine ⟨y, hy.1, ?_⟩
    have e1 : colorOf c₀ F y = colorOf c₀ F' y := by
      unfold colorOf
      rw [hF_agree p hpG _ hyU,
        ← hF'ext _ (SlcCond.mem_dom.1 hyU)]
    have e2 : colorOf c₀ F (a ⊓ y) = colorOf c₀ F' (a ⊓ y) := by
      unfold colorOf
      rw [hF_agree p hpG _ hayU,
        ← hF'ext _ (SlcCond.mem_dom.1 hayU)]
    rw [e1, e2]
    exact hcolor
  · have hI : ∃ y ∈ D a b, ∃ p, IsParent p y := by
      by_contra hcon
      push Not at hcon
      exact hII ⟨hab, fun y hy hp =>
        hp.elim (fun p hp => hcon y hy p hp)⟩
    exact typeI_witness hc₀ F hI

/-- §5 推论：MA_κ 下基数 ≤κ 的半格每个同余都是 Leibniz 同余。 -/
theorem slc_congruence_is_leibniz_of_MA {κ : Cardinal}
    (hκ : Cardinal.aleph0 ≤ κ) (hMA : slc_MA κ) (hS : Cardinal.mk S ≤ κ)
    (θ : SlcCong S) :
    ∃ c : S → Bool, ∀ u v, slc_leibniz c u v ↔ θ.r u v := by
  classical
  letI : Setoid S := ⟨θ.r, θ.refl', θ.symm', θ.trans'⟩
  letI : SemilatticeInf (Quotient (inferInstance : Setoid S)) :=
    slc_quotientSemilattice θ
  have hQcard : Cardinal.mk (Quotient (inferInstance : Setoid S)) ≤ κ :=
    le_trans (Cardinal.mk_le_of_surjective Quotient.mk_surjective) hS
  obtain ⟨d, hd⟩ := slc_exists_separating_of_MA hκ hMA hQcard
  exact slc_leibniz_of_quotient θ d hd

end Slc
