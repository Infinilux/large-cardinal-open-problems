import Mathlib.Order.Preorder.Finite
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Basic.Countable.Basic
import Mathlib.Tactic.Push

/-!
# Separating two-colorings of countable meet-semilattices

Formalization of §1–§2 (the countable case) of
`problems/semilattice-leibniz-congruences/paper/CountableSemilatticeLeibniz.md`
in the repository `Infinilux/xiaoti-kuangzuo`.

Main results:
* `exists_separating_coloring_of_countable`: every countable meet-semilattice
  `S` has a two-coloring `c : S → Bool` such that for every `a < b` there is
  `y ≤ b` with `c y ≠ c (a ⊓ y)` (the comparable-pair criterion (2) of §1).
* `exists_leibniz_coloring_of_countable`: consequently `c` is separating in
  the sense of (1): distinct `u v` are distinguished by some meet, i.e. the
  Leibniz congruence of the color class `c ⁻¹' {true}` is the identity.

Scope: only the countable case (§1–§2) is formalized.  The locally countable
extension (§3–§4) and the Martin's-axiom consequence (§5) are not formalized.

Proof outline (following the paper, with the Baire-category step replaced by
an explicit diagonal construction): form the greatest-predecessor forest
`Adj`; a proper two-coloring `c₀` of the forest is obtained by finite
colorability plus compactness of `Bool ^ S`; flipping whole connected
components preserves properness.  Type I comparisons are satisfied by every
such flip.  For Type II comparisons the difference set `D a b` is infinite
with vertices in pairwise distinct components, so a diagonal recursion over
the countably many comparisons fixes flips on finitely many new components
at each stage; the limit flip satisfies all comparisons.
-/

namespace SemilatticeLeibniz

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
theorem exists_separating_coloring_of_countable [Countable S] :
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
theorem exists_leibniz_coloring_of_countable [Countable S] :
    ∃ c : S → Bool, ∀ u v : S, u ≠ v → ∃ t, c (u ⊓ t) ≠ c (v ⊓ t) := by
  obtain ⟨c, hc⟩ := exists_separating_coloring_of_countable (S := S)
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

end SemilatticeLeibniz
