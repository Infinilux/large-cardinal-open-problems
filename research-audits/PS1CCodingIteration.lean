import Std

/-!
# PS1C, §§1–3: physical scheduling, Cohen blocks and accepted replacements

This file checks the manuscript's reasoning, not the construction of a model
of set theory. `C` indexes the infinite cardinals, `U c` is the carrier of
the ordinal c. Hence the index of a bit of λ is *not* a pair of cardinals.
One works on a sufficiently long hierarchy closed under the indicated
set-indexed suprema, or interprets all statements schematically.

The schedule and activation rule are defined by well-founded recursion.
Neither coverage by stages, preservation of bits, nor correct coding in
the final state is an input. Standard background facts are explicit.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace PS1CCodingIteration
open Std
universe u

variable {C : Type u} [LE C] [LT C]

/-- Supremum of an initial bound and an indexed family. -/
structure Join (C I : Type u) [LE C] where
  sup : C → (I → C) → C
  base : ∀ z f, z ≤ sup z f
  upper : ∀ z f i, f i ≤ sup z f
  least : ∀ z f b, z ≤ b → (∀ i, f i ≤ b) → sup z f ≤ b

structure Ranks (C : Type u) [LE C] [LT C] where
  wf : WellFounded (fun a b : C => a < b)
  succ : C → C
  advance : ∀ a, a < succ a
  least : ∀ {a b}, a < b → succ a ≤ b
  U : C → Type u
  inhabit : ∀ a, Nonempty (U a)
  before : ∀ a, U a → U a → Prop
  wfU : ∀ a, WellFounded (before a)
  triU : ∀ a i j, before a i j ∨ i = j ∨ before a j i

variable (R : Ranks C)

def plus (c : C) : Nat → C
  | 0 => c
  | n + 1 => R.succ (plus c n)

abbrev Row (l : C) := R.U (plus R l 2)
abbrev Bit (l : C) := Row R l × R.U l
abbrev Prior (l : C) := {k : C // k < l}
def lex (l : C) : Bit R l → Bit R l → Prop :=
  Prod.Lex (R.before (plus R l 2)) (R.before l)

theorem lex_wf (l : C) : WellFounded (lex R l) :=
  (Prod.lex ⟨_, R.wfU (plus R l 2)⟩ ⟨_, R.wfU l⟩).wf

theorem lex_tri (l : C) (i j : Bit R l) :
    lex R l i j ∨ i = j ∨ lex R l j i := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  rcases R.triU _ a c with h | h | h
  · exact Or.inl (.left _ _ h)
  · subst c
    rcases R.triU _ b d with h' | h' | h'
    · exact Or.inl (.right _ h')
    · subst d; exact Or.inr (.inl rfl)
    · exact Or.inr (.inr (.right _ h'))
  · exact Or.inr (.inr (.left _ _ h))

structure Suprema (R : Ranks C) where
  blocks : ∀ l : C, Join C (Prior l)
  pairs : ∀ l : C, Join C (Bit R l)

variable (S : Suprema R)

/-- Inputs concerning an inaccessible: limit cardinal and an upper
bound strictly below it for each of the two kinds of small families.
No closure under the coding schedule itself is postulated. -/
structure Inacc (x : C) : Prop where
  limit : ∀ a, a < x → R.succ a < x
  smallBlocks : ∀ l, l < x → ∀ f : Prior l → C,
    (∀ k, f k < x) → ∃ b, b < x ∧ ∀ k, f k ≤ b
  smallPairs : ∀ l, l < x → ∀ f : Bit R l → C,
    (∀ i, f i < x) → ∃ b, b < x ∧ ∀ i, f i ≤ b

variable [IsLinearOrder C] [LawfulOrderLT C]

theorem join_below {I : Type u} (J : Join C I) {x z : C} (hz : z < x)
    (f : I → C) (small : ∃ b, b < x ∧ ∀ i, f i ≤ b) : J.sup z f < x := by
  obtain ⟨b,hb,h⟩ := small
  rcases le_total (a := z) (b := b) with hzb | hbz
  · exact lt_of_le_of_lt (J.least _ _ _ hzb h) hb
  · exact lt_of_le_of_lt (J.least _ _ _ (le_refl z) (fun i => le_trans (h i) hbz)) hz

theorem plus_lt (a : C) {n m : Nat} (h : n < m) : plus R a n < plus R a m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | h'
    · exact lt_trans (ih h') (R.advance _)
    · subst n; exact R.advance _

theorem below_plus (a : C) {m : Nat} (h : 0 < m) : a < plus R a m :=
  plus_lt R a h

theorem plus_below {x a : C} (hx : Inacc R x) (ha : a < x) (n : Nat) :
    plus R a n < x := by
  induction n with
  | zero => exact ha
  | succ n ih => exact hx.limit _ ih

/-- Each bit uses the first cardinal a_i above its earlier supremum.
The total function in the supremum is padded by b on future positions. -/
noncomputable def rawCut (l b : C) (i : Bit R l) : C := by
  classical
  exact (lex_wf R l).fix (C := fun _ => C) (fun j prev =>
    (S.pairs l).sup b (fun k =>
      if h : lex R l k j then plus R (prev k h) 10 else b)) i

theorem rawCut_eq (l b : C) (i : Bit R l) :
    rawCut R S l b i = (S.pairs l).sup b
      (fun k => @ite C (lex R l k i) (Classical.propDecidable _)
        (plus R (rawCut R S l b k) 10) b) := by
  classical
  unfold rawCut
  conv => lhs; rw [WellFounded.fix_eq]
  simp only [dite_eq_ite]

noncomputable def lastBound (l b : C) : C :=
  (S.pairs l).sup b (fun i => plus R (rawCut R S l b i) 10)

/-- Outer recursion on the infinite cardinals. -/
noncomputable def startBound (l : C) : C :=
  R.wf.fix (C := fun _ => C) (fun k prev =>
    (S.blocks k).sup (plus R k 2) (fun j =>
      plus R (lastBound R S j.val (plus R (prev j.val j.property) 3)) 3)) l

noncomputable def beginAt (l : C) : C := plus R (startBound R S l) 3
noncomputable def stopAt (l : C) : C := plus R (lastBound R S l (beginAt R S l)) 3
noncomputable def cut (l : C) (i : Bit R l) : C := rawCut R S l (beginAt R S l) i
noncomputable def slot (l : C) (i : Bit R l) (d : Bool) : C :=
  plus R (cut R S l i) (if d then 7 else 3)
noncomputable def predSlot (l : C) (i : Bit R l) (d : Bool) : C :=
  plus R (cut R S l i) (if d then 6 else 2)
noncomputable def pairEnd (l : C) (i : Bit R l) : C := plus R (cut R S l i) 10

theorem startBound_eq (l : C) :
    startBound R S l = (S.blocks l).sup (plus R l 2) (fun j => stopAt R S j.val) := by
  unfold startBound
  conv => lhs; rw [WellFounded.fix_eq]
  rfl

theorem cut_eq (l : C) (i : Bit R l) :
    cut R S l i = (S.pairs l).sup (beginAt R S l)
      (fun k => @ite C (lex R l k i) (Classical.propDecidable _)
        (pairEnd R S l k) (beginAt R S l)) :=
  rawCut_eq R S l _ i

theorem rows_bound (l : C) : plus R l 2 ≤ startBound R S l := by
  rw [startBound_eq]; exact (S.blocks l).base _ _

theorem earlier_bound {k l : C} (h : k < l) : stopAt R S k ≤ startBound R S l := by
  rw [startBound_eq]
  exact (S.blocks l).upper _ (fun j => stopAt R S j.val) ⟨k,h⟩

theorem begin_gap (l : C) : R.succ (startBound R S l) < beginAt R S l :=
  plus_lt R _ (n := 1) (m := 3) (by decide)

theorem above_rows (l : C) : plus R l 2 < beginAt R S l :=
  lt_of_le_of_lt (rows_bound R S l) (below_plus R _ (m := 3) (by decide))

theorem above (l : C) : l < beginAt R S l :=
  lt_trans (below_plus R l (m := 2) (by decide)) (above_rows R S l)

theorem width (l : C) : beginAt R S l < stopAt R S l :=
  lt_of_le_of_lt ((S.pairs l).base _ (fun i => pairEnd R S l i))
    (below_plus R _ (m := 3) (by decide))

theorem block_order {k l : C} (h : k < l) : stopAt R S k < beginAt R S l :=
  lt_of_le_of_lt (earlier_bound R S h) (below_plus R _ (m := 3) (by decide))

theorem begin_le_reflect {k l : C} (h : beginAt R S k ≤ beginAt R S l) : k ≤ l :=
  not_lt.mp (fun f => not_le_of_gt (lt_trans (width R S l) (block_order R S f)) h)

theorem stop_mono {k l : C} (h : k ≤ l) : stopAt R S k ≤ stopAt R S l := by
  rcases le_iff_lt_or_eq.mp h with h' | h'
  · exact le_of_lt (lt_trans (block_order R S h') (width R S l))
  · subst k; exact le_refl _

theorem begin_cut (l : C) (i : Bit R l) : beginAt R S l ≤ cut R S l i := by
  rw [cut_eq]
  exact (S.pairs l).base _ _

theorem earlier_pair {l : C} {i j : Bit R l} (h : lex R l i j) :
    pairEnd R S l i ≤ cut R S l j := by
  rw [cut_eq]
  have u := (S.pairs l).upper (beginAt R S l) (fun k =>
    @ite C (lex R l k j) (Classical.propDecidable _) (pairEnd R S l k) (beginAt R S l)) i
  simpa only [ite_eq_left h] using u

theorem pair_inside (l : C) (i : Bit R l) : pairEnd R S l i < stopAt R S l :=
  lt_of_le_of_lt ((S.pairs l).upper (beginAt R S l) (fun j => pairEnd R S l j) i)
    (below_plus R _ (m := 3) (by decide))

theorem slot_succ (l : C) (i : Bit R l) (d : Bool) :
    slot R S l i d = R.succ (predSlot R S l i d) := by cases d <;> rfl

theorem slot_gap (l : C) (i : Bit R l) (d : Bool) :
    R.succ (cut R S l i) < predSlot R S l i d := by
  cases d
  · exact plus_lt R _ (n := 1) (m := 2) (by decide)
  · exact plus_lt R _ (n := 1) (m := 6) (by decide)

theorem cut_slot (l : C) (i : Bit R l) (d : Bool) :
    cut R S l i < slot R S l i d :=
  lt_trans (lt_trans (R.advance _) (slot_gap R S l i d)) (by
    rw [slot_succ]; exact R.advance _)

theorem slot_below_pair (l : C) (i : Bit R l) (d : Bool) :
    plus R (slot R S l i d) 2 < pairEnd R S l i := by
  cases d
  · exact plus_lt R _ (n := 5) (m := 10) (by decide)
  · exact plus_lt R _ (n := 9) (m := 10) (by decide)

theorem slot_inside (l : C) (i : Bit R l) (d : Bool) :
    slot R S l i d < stopAt R S l :=
  lt_trans (below_plus R _ (m := 2) (by decide))
    (lt_trans (slot_below_pair R S l i d) (pair_inside R S l i))

theorem distinct_slots (l : C) (i : Bit R l) :
    plus R (slot R S l i false) 2 < slot R S l i true :=
  plus_lt R _ (n := 5) (m := 7) (by decide)

theorem successive_pairs {l : C} {i j : Bit R l} (h : lex R l i j) (d d' : Bool) :
    plus R (slot R S l i d) 2 < slot R S l j d' :=
  lt_trans (slot_below_pair R S l i d)
    (lt_of_le_of_lt (earlier_pair R S h) (cut_slot R S l j d'))

/-- Nested induction, including limit blocks and limit pairs. -/
theorem closed_at_inacc {x : C} (hx : Inacc R x) (l : C) (hl : l < x) :
    stopAt R S l < x := by
  induction l using R.wf.induction with
  | h l ih =>
    have hs : startBound R S l < x := by
      rw [startBound_eq]
      exact join_below _ (plus_below R hx hl 2) _
        (hx.smallBlocks l hl _ (fun k => ih k.val k.property (lt_trans k.property hl)))
    have hb : beginAt R S l < x := plus_below R hx hs 3
    have hp (i : Bit R l) : pairEnd R S l i < x := by
      induction i using (lex_wf R l).induction with
      | h i ih' =>
        apply plus_below R hx _ 10
        rw [cut_eq]
        apply join_below _ hb
        apply hx.smallPairs l hl
        intro k
        classical
        by_cases hk : lex R l k i
        · simpa only [ite_eq_left hk] using ih' k hk
        · simpa only [ite_eq_right hk] using hb
    exact plus_below R hx (join_below (S.pairs l) hb (pairEnd R S l)
      (hx.smallPairs l hl _ hp)) 3

/-- `pick a = some t` describes a Laver tuple passing the local tests
before the gap check. Whatever the test outcomes, there is at most one
tuple at an index; measurable indices are inaccessible. In §4 the image
schedule may have a *different* ceiling from the requested ground κ. -/
structure Plan (R : Ranks C) where
  ceiling : C
  pick : C → Option C
  size : ∀ {a t}, pick a = some t → Inacc R a ∧ a ≤ t ∧ t < ceiling

variable (P : Plan R)

def Suggested (a t : C) : Prop := a = beginAt R S t ∨ P.pick a = some t

/-- The actual execution status is computed, not an extra predicate
assumed to cover the blocks. -/
def Active (a t : C) : Prop :=
  R.wf.fix (C := fun _ => C → Prop) (fun s prev z =>
    Suggested R S P s z ∧ ∀ b (h : b < s) k, prev b h k → stopAt R S k < s) a t

theorem active_iff (a t : C) : Active R S P a t ↔
    Suggested R S P a t ∧ ∀ b, b < a → ∀ k, Active R S P b k → stopAt R S k < a := by
  unfold Active
  conv => lhs; rw [WellFounded.fix_eq]

theorem disjoint {a b k t : C} (ha : Active R S P a k) (hb : Active R S P b t)
    (h : a < b) : stopAt R S k < b :=
  ((active_iff R S P _ _).mp hb).2 a h k ha

theorem no_pick_at_ordinary (l t : C) : P.pick (beginAt R S l) ≠ some t := by
  intro h
  exact not_le_of_gt (closed_at_inacc R S (P.size h).1 l (above R S l))
    (le_of_lt (width R S l))

theorem active_unique {a k t : C} (h : Active R S P a k) (h' : Active R S P a t) :
    k = t := by
  rcases ((active_iff R S P _ _).mp h).1 with he | hp <;>
    rcases ((active_iff R S P _ _).mp h').1 with he' | hp'
  · have ht := he.symm.trans he'
    exact le_antisymm (begin_le_reflect R S (le_of_eq ht))
      (begin_le_reflect R S (le_of_eq ht.symm))
  · rw [he] at hp'; exact (no_pick_at_ordinary R S P k t hp').elim
  · rw [he'] at hp; exact (no_pick_at_ordinary R S P t k hp).elim
  · exact Option.some.inj (hp.symm.trans hp')

theorem starts_early {a t : C} (h : Active R S P a t) : a ≤ beginAt R S t := by
  rcases ((active_iff R S P _ _).mp h).1 with he | hp
  · exact le_of_eq he
  · exact le_trans (P.size hp).2.1 (le_of_lt (above R S t))

theorem prep_interval {a t : C} (h : P.pick a = some t) (l : C) :
    (a < beginAt R S l ∧ beginAt R S l ≤ stopAt R S t) ↔ (a ≤ l ∧ l ≤ t) := by
  constructor
  · intro hits
    refine ⟨not_lt.mp (fun hl => ?_),not_lt.mp (fun ht => ?_)⟩
    · exact not_le_of_gt (closed_at_inacc R S (P.size h).1 l hl)
        (le_of_lt (lt_trans hits.1 (width R S l)))
    · exact not_le_of_gt (block_order R S ht) hits.2
  · rintro ⟨ha,ht⟩
    exact ⟨lt_of_le_of_lt ha (above R S l),
           le_trans (le_of_lt (width R S l)) (stop_mono R S ht)⟩

/-- Decompose the construction without assuming a coverage hypothesis.
An earlier *ordinary* block can never swallow an ordinary stage. -/
theorem covered (l : C) :
    Active R S P (beginAt R S l) l ∨
    ∃ a t, Active R S P a t ∧ P.pick a = some t ∧ a ≤ l ∧ l ≤ t := by
  classical
  by_cases hit : ∃ a t, Active R S P a t ∧ a < beginAt R S l ∧ beginAt R S l ≤ stopAt R S t
  · obtain ⟨a,t,ha,hb,he⟩ := hit
    rcases ((active_iff R S P _ _).mp ha).1 with heq | hp
    · subst a
      have htl := begin_le_reflect R S (le_of_lt hb)
      rcases le_iff_lt_or_eq.mp htl with htl' | htl'
      · exact (not_le_of_gt (block_order R S htl') he).elim
      · subst t; exact (lt_irrefl hb).elim
    · exact Or.inr ⟨a,t,ha,hp,(prep_interval R S P hp l).mp ⟨hb,he⟩⟩
  · left
    refine (active_iff R S P _ _).mpr ⟨Or.inl rfl,?_⟩
    intro a hb t ha
    rcases lt_trichotomy (stopAt R S t) (beginAt R S l) with he | he | he
    · exact he
    · exact (hit ⟨a,t,ha,hb,le_of_eq he.symm⟩).elim
    · exact (hit ⟨a,t,ha,hb,le_of_lt he⟩).elim

/-- A block has a uniquely determined physical owner. -/
def Owns (a t l : C) : Prop :=
  Active R S P a t ∧ a ≤ beginAt R S l ∧ stopAt R S l ≤ stopAt R S t

theorem unique_owner {a t b k l : C} (ha : Owns R S P a t l) (hb : Owns R S P b k l) :
    a = b ∧ t = k := by
  rcases lt_trichotomy a b with h | h | h
  · exact (not_le_of_gt (disjoint R S P ha.1 hb.1 h)
      (le_trans hb.2.1 (le_trans (le_of_lt (width R S l)) ha.2.2))).elim
  · subst b; exact ⟨rfl,active_unique R S P ha.1 hb.1⟩
  · exact (not_le_of_gt (disjoint R S P hb.1 ha.1 h)
      (le_trans ha.2.1 (le_trans (le_of_lt (width R S l)) hb.2.2))).elim

theorem exists_owner (l : C) : ∃ a t, Owns R S P a t l := by
  rcases covered R S P l with ha | ⟨a,t,ha,_,hl,ht⟩
  · exact ⟨_,_,ha,le_refl _,le_refl _⟩
  · exact ⟨a,t,ha,le_trans hl (le_of_lt (above R S l)),stop_mono R S ht⟩

/-- This is the prior-endpoint size bound at an unskipped ordinary
stage. The redundant condition t < λ is proved also for earlier preps. -/
theorem ordinary_prior {l a t : C} (hl : Active R S P (beginAt R S l) l)
    (ha : Active R S P a t) (h : a < beginAt R S l) :
    t < l ∧ stopAt R S t ≤ startBound R S l := by
  have hd := disjoint R S P ha hl h
  have ht : t < l := by
    rcases lt_trichotomy t l with h' | h' | h'
    · exact h'
    · subst t; exact (not_le_of_gt hd (le_of_lt (width R S l))).elim
    · exact (not_le_of_gt hd (le_trans (le_of_lt (width R S l))
        (stop_mono R S (le_of_lt h')))).elim
  exact ⟨ht, earlier_bound R S ht⟩

theorem no_crossing_ceiling (hx : Inacc R P.ceiling) {a t : C}
    (ha : Active R S P a t) (h : a < P.ceiling) : stopAt R S t < P.ceiling := by
  apply closed_at_inacc R S hx
  rcases ((active_iff R S P _ _).mp ha).1 with he | hp
  · subst a; exact lt_trans (above R S t) h
  · exact (P.size hp).2.2

/-- Above κ, the residual consists of ordinary blocks, all of them active. -/
theorem residual_ordinary {l : C} (hl : P.ceiling ≤ l) :
    Active R S P (beginAt R S l) l := by
  rcases covered R S P l with h | ⟨a,t,_,hp,_,ht⟩
  · exact h
  · exact (not_le_of_gt (P.size hp).2.2 (le_trans hl ht)).elim

/-- Any locally eligible target-stage guess with no prior gap really runs;
all later active indices then lie strictly beyond the guessed endpoint. -/
theorem target_stage {k t : C} (hp : P.pick k = some t)
    (agree : ∀ a, a < k → ∀ b, Active R S P a b → stopAt R S b < k) :
    Active R S P k t ∧ ∀ a, k < a → ∀ b, Active R S P a b → stopAt R S t < a := by
  have h := (active_iff R S P k t).mpr ⟨Or.inr hp,agree⟩
  exact ⟨h,fun _ ha _ had => disjoint R S P h had ha⟩


/-! ### Extension data and prefix induction

A state lists precisely the subsets available at that stage. The common
cardinal scale presumes cardinal preservation, not a GCH pattern. AC gives
a bijective listing indexed by the continuum cardinal; Cantor gives its
lower bound. The `expPower` law is (2^b)^a = 2^b for infinite a ≤ b.
-/

def Inj {A B : Type u} (f : A → B) : Prop := ∀ i j, f i = f j → i = j

structure Scale (R : Ranks C) : Prop where
  compare : ∀ a b, a ≤ b ↔ ∃ f : R.U a → R.U b, Inj f

abbrev Sub (l : C) := R.U l → Prop

structure State (R : Ranks C) where
  sets : ∀ l, Sub R l → Prop
  cont : C → C
  cantor : ∀ l, R.succ l ≤ cont l
  list : ∀ l, R.U (cont l) → Sub R l
  unique : ∀ l, Inj (list l)
  complete : ∀ l X, sets l X ↔ ∃ j, list l j = X
  exp : C → C → C
  expPower : ∀ {a b}, a ≤ b → exp (cont b) a = cont b

variable (K : Scale R)

def B (W : State R) : Prop := ∀ n, W.cont n ≤ plus R n 2
def GCH (W : State R) (n : C) : Prop := W.cont n = R.succ n

include K in
theorem lower_bound (W : State R) {n r : C} (f : R.U r → Sub R n)
    (valid : ∀ i, W.sets n (f i)) (inj : Inj f) : r ≤ W.cont n := by
  have exist (i) := (W.complete n (f i)).mp (valid i)
  let g i := Classical.choose (exist i)
  have hg (i) : W.list n (g i) = f i := Classical.choose_spec (exist i)
  exact (K.compare _ _).mpr ⟨g,fun i j h => inj i j
    ((hg i).symm.trans ((congrArg (W.list n) h).trans (hg j)))⟩

include K in
theorem same_size {W V : State R} {n : C} (h : W.sets n = V.sets n) :
    W.cont n = V.cont n := by
  apply le_antisymm
  · refine lower_bound R K V (W.list n) (fun i => ?_) (W.unique n)
    rw [← h]; exact (W.complete n _).mpr ⟨i,rfl⟩
  · refine lower_bound R K W (V.list n) (fun i => ?_) (V.unique n)
    rw [h]; exact (V.complete n _).mpr ⟨i,rfl⟩

theorem B_of_gch {W : State R} (h : ∀ n, GCH R W n) : B R W := by
  intro n
  rw [h n]; exact le_of_lt (R.advance _)

def Separated (A : C → C → Prop) : Prop :=
  ∀ {s t a b}, A s t → A a b → s < a → t < a

/-- Generic local forcing interface for a fixed iteration. `atCut a`
denotes the extension by stages strictly below a. `bounded` is the general
ordinal-code size estimate (no special gap estimate at a selected slot
is assumed). `names` counts nice names by subsets of m×m, for m bounding
both the dense presentation and the requested domain. `closed` and
`tail` are the standard factorization/no-new-subsets input for segments
and the final tail. They do not refer to the required coding pattern,
the bound (B), or a block's correctness. -/
structure Track (R : Ranks C) (W V : State R) (A : C → C → Prop) where
  atCut : C → State R
  size : C → C
  bounded : ∀ a z, (∀ s t, s < a → A s t → t ≤ z) → size a ≤ W.cont z
  names : ∀ a n m, n ≤ m → size a ≤ m → (atCut a).cont n ≤ W.cont m
  trivial : ∀ a, (∀ s t, s < a → ¬ A s t) → atCut a = W
  closed : ∀ a b n, a ≤ b → (∀ s t, a ≤ s → s < b → A s t → n < s) →
    (atCut b).sets n = (atCut a).sets n
  tail : ∀ a n, (∀ s t, a ≤ s → A s t → n < s) → V.sets n = (atCut a).sets n

section Prefix
variable {A : C → C → Prop} {W V : State R} (T : Track R W V A)

/-- Uniform estimate used *twice*: before an ordinary block, and before
each selected slot inside it. -/
theorem fresh_gch {a z n : C} (upper : ∀ s t, s < a → A s t → t ≤ z)
    (hz : GCH R W z) (hn : GCH R W n) (gap : R.succ z ≤ n) :
    GCH R (T.atCut a) n := by
  have hb := T.bounded a z upper
  rw [hz] at hb
  exact le_antisymm (le_trans (T.names a n n (le_refl n) (le_trans hb gap))
    (le_of_eq hn)) ((T.atCut a).cantor n)

/-- Basic estimate also covers the exceptional *singular* case: when
the prefix has size ν⁺ rather than ν, count by 2^(ν⁺) in the ground. -/
theorem bounded_prefix {a n : C} (upper : ∀ s t, s < a → A s t → t ≤ n)
    (gch : ∀ s t, A s t → ∀ k, s ≤ k → GCH R W k)
    (ground : B R W)
    (short : ∀ s t, s < a → A s t → s ≤ n) :
    (T.atCut a).cont n ≤ plus R n 2 := by
  classical
  by_cases h : ∃ s t, s < a ∧ A s t
  · obtain ⟨s,t,hs,ha⟩ := h
    have hsn := short s t hs ha
    have lb := T.bounded a n upper
    rw [gch s t ha n hsn] at lb
    have nm := T.names a n (R.succ n) (le_of_lt (R.advance n)) lb
    rw [gch s t ha _ (le_trans hsn (le_of_lt (R.advance n)))] at nm
    exact nm
  · rw [T.trivial a (fun s t hs ha => h ⟨s,t,hs,ha⟩)]
    exact ground n

include K in
theorem prefix_bound
    (ground : B R W) (gch : ∀ s t, A s t → ∀ k, s ≤ k → GCH R W k)
    (gaps : Separated A)
    (step : ∀ s t, A s t → B R (T.atCut s) → B R (T.atCut (R.succ s)))
    (a : C) : B R (T.atCut a) := by
  classical
  induction a using R.wf.induction with
  | h a ih =>
    intro n
    -- It is enough to count the prefix ending just after n, or at a
    -- if a is smaller. No directed-closure claim about indices ≤ n.
    have cut_exists : ∃ c, c ≤ a ∧ (∀ s, s < c → s ≤ n) ∧
        (∀ s, c ≤ s → s < a → n < s) := by
      rcases le_total (a := R.succ n) (b := a) with h | h
      · refine ⟨R.succ n,h,fun s hs => not_lt.mp (fun hn => not_le_of_gt hs (R.least hn)),
          fun s hs _ => lt_of_lt_of_le (R.advance n) hs⟩
      · exact ⟨a,le_refl _,fun s hs => not_lt.mp (fun hn =>
          not_le_of_gt hs (le_trans h (R.least hn))),fun s hs ha =>
            (not_le_of_gt ha hs).elim⟩
    obtain ⟨c,hca,short,late⟩ := cut_exists
    have he := T.closed c a n hca (fun s _ h k _ => late s h k)
    rw [same_size R K he]
    -- Either one active interval crosses n, or all prior endpoints ≤ n.
    by_cases hit : ∃ s t, s < c ∧ A s t ∧ n < t
    · obtain ⟨s,t,hs,ha,hnt⟩ := hit
      have hrest := T.closed (R.succ s) c n (R.least hs) (by
        intro b k hb _ hk
        exact lt_trans hnt (gaps ha hk (lt_of_lt_of_le (R.advance s) hb)))
      rw [same_size R K hrest]
      exact step s t ha (ih s (lt_of_lt_of_le hs hca)) n
    · exact bounded_prefix R T (fun s t hs ha => not_lt.mp
        (fun hn => hit ⟨s,t,hs,ha,hn⟩)) gch ground (fun s _ hs _ => short s hs)

include K in
theorem final_bound
    (ground : B R W) (gch : ∀ s t, A s t → ∀ k, s ≤ k → GCH R W k)
    (gaps : Separated A)
    (step : ∀ s t, A s t → B R (T.atCut s) → B R (T.atCut (R.succ s))) :
    B R V := by
  intro n
  rw [same_size R K (T.tail (R.succ n) n (fun _ _ h _ => lt_of_lt_of_le (R.advance n) h))]
  exact prefix_bound R K T ground gch gaps step _ n

/-- Total tail, including possibly unboundedly many later stages. -/
theorem unchanged_below {s t n : C} (gaps : Separated A)
    (ha : A s t) (hn : n ≤ t) : V.sets n = (T.atCut (R.succ s)).sets n :=
  T.tail _ _ (fun _ _ h hk => lt_of_le_of_lt hn
    (gaps ha hk (lt_of_lt_of_le (R.advance s) h)))

end Prefix

/-! ### Actual Cohen coordinates

An Add(r,r⁺⁺)-condition is a small partial binary matrix. Ground cardinal
facts used here: inserting one point preserves smallness; projection of
a small domain misses some ordinate in r; for the directed-union lemma,
a union indexed by a family of size < r is small. No chain condition,
generic *distinctness*, or lower bound is built into the readout.
-/

namespace Cohen
variable {I X : Type u}
abbrev Domain (I X : Type u) := I → X → Prop
abbrev Matrix (I X : Type u) := I → X → Option Bool

structure Support (I X : Type u) where
  small : Domain I X → Prop
  empty : small (fun _ _ => False)
  insert : ∀ {d}, small d → ∀ i x, small (fun j y => (j = i ∧ y = x) ∨ d j y)
  fresh : ∀ d, small d → ∃ x, ∀ i, ¬ d i x

def dom (f : Matrix I X) : Domain I X := fun i x => ∃ b, f i x = some b
abbrev Cond (Z : Support I X) := {p : Matrix I X // Z.small (dom p)}
variable {Z : Support I X}

def Ext (q p : Cond Z) : Prop := ∀ i x b, p.val i x = some b → q.val i x = some b

def Split (i j : I) (p : Cond Z) : Prop :=
  ∃ x, p.val i x = some false ∧ p.val j x = some true

def Dense (D : Cond Z → Prop) : Prop := ∀ p, ∃ q, Ext q p ∧ D q

theorem directed_union {J : Type u} (f : J → Cond Z)
    (regular : ∀ d : J → Domain I X, (∀ j, Z.small (d j)) →
      Z.small (fun i x => ∃ j, d j i x))
    (dir : ∀ j k, ∃ q, Ext q (f j) ∧ Ext q (f k)) :
    ∃ q : Cond Z, ∀ j, Ext q (f j) := by
  classical
  let hit (i : I) (x : X) := ∃ j, dom (f j).val i x
  let v (i : I) (x : X) : Option Bool :=
    if h : hit i x then (f (Classical.choose h)).val i x else none
  have present {i x} (h : hit i x) :
      ∃ b, (f (Classical.choose h)).val i x = some b := Classical.choose_spec h
  have dom_eq : dom v = hit := by
    funext i x
    apply propext
    by_cases h : hit i x
    · refine ⟨fun _ => h,fun _ => ?_⟩
      unfold dom v
      rw [dite_eq_left h]; exact present h
    · refine ⟨?_,fun a => (h a).elim⟩
      rintro ⟨b,hb⟩
      simp only [v,dite_eq_right h] at hb
      cases hb
  have hs : Z.small (dom v) := by
    rw [dom_eq]
    exact regular (fun j => dom (f j).val) (fun j => (f j).property)
  refine ⟨⟨v,hs⟩,?_⟩
  intro j i x b h
  have hi : hit i x := ⟨j,b,h⟩
  change v i x = some b
  unfold v
  rw [dite_eq_left hi]
  obtain ⟨c,hc⟩ := present hi
  obtain ⟨q,hj,hk⟩ := dir j (Classical.choose hi)
  exact hc.trans ((hk _ _ _ hc).symm.trans (hj _ _ _ h))

theorem write_new (p : Cond Z) (i : I) (x : X) (b : Bool)
    (free : ¬ dom p.val i x) :
    ∃ q : Cond Z, Ext q p ∧ q.val i x = some b ∧
      ∀ j y, ¬ (j = i ∧ y = x) → q.val j y = p.val j y := by
  classical
  let v : Matrix I X := fun j y => if j = i ∧ y = x then some b else p.val j y
  have hd : dom v = fun j y => (j = i ∧ y = x) ∨ dom p.val j y := by
    funext j y
    apply propext
    by_cases h : j = i ∧ y = x
    · exact ⟨fun _ => Or.inl h,fun _ => ⟨b,ite_eq_left h⟩⟩
    · simp only [dom,v,ite_eq_right h,h,false_or]
  have hs : Z.small (dom v) := by rw [hd]; exact Z.insert p.property i x
  refine ⟨⟨v,hs⟩,?_,ite_eq_left ⟨rfl,rfl⟩,fun _ _ h => ite_eq_right h⟩
  intro j y c h
  have other : ¬ (j = i ∧ y = x) := by
    rintro ⟨rfl,rfl⟩
    exact free ⟨c,h⟩
  exact (ite_eq_right other).trans h

theorem dense_split {i j : I} (hne : i ≠ j) : Dense (Z := Z) (Split i j) := by
  intro p
  obtain ⟨x,hx⟩ := Z.fresh _ p.property
  obtain ⟨q,he,hq,hother⟩ := write_new p i x false (hx i)
  have free : ¬ dom q.val j x := by
    rintro ⟨b,h⟩
    rw [hother j x (fun a => hne a.1.symm)] at h
    exact hx j ⟨b,h⟩
  obtain ⟨v,hv,hb,_⟩ := write_new q j x true free
  exact ⟨v,fun k y b h => hv _ _ _ (he _ _ _ h),x,hv _ _ _ hq,hb⟩

/-- Only the instances of ground genericity needed here, *not* an
assumption that a filter meets every dense set of the extension. -/
structure Reading (I X : Type u) where
  support : Support I X
  G : Cond support → Prop
  directed : ∀ p q, G p → G q → ∃ v, Ext v p ∧ Ext v q
  meet : ∀ i j, i ≠ j → Dense (Z := support) (Split i j) → ∃ p, G p ∧ Split i j p

def row (g : Reading I X) (i : I) : X → Prop :=
  fun x => ∃ p, g.G p ∧ p.val i x = some true

theorem independent_rows (g : Reading I X) : Inj (row g) := by
  intro i j h
  classical
  by_cases he : i = j
  · exact he
  · obtain ⟨p,hp,x,hi,hj⟩ := g.meet i j he (dense_split he)
    have hix : row g i x := h.symm ▸ (show row g j x from ⟨p,hp,hj⟩)
    obtain ⟨q,hq,htrue⟩ := hix
    obtain ⟨v,hvp,hvq⟩ := g.directed p q hp hq
    have bad := (hvp _ _ _ hi).symm.trans (hvq _ _ _ htrue)
    cases bad

end Cohen

/-- Standard local Add inputs *after* establishing the requisite fresh
GCH values. `nice`: each subset of n has n antichains of size ≤ r from
a presentation of size r⁺⁺. For n ≥ r infinite this gives (r⁺⁺)^n.
`small`: if n ≥ the size of the forcing use the unrestricted nice-name
count. Closedness below r and actual evaluation of the G-name for each
Cohen row complete the input list. -/
structure AddFacts (R : Ranks C) (X Y : State R) (r : C) where
  generic : Cohen.Reading (R.U (plus R r 2)) (R.U r)
  evaluated : ∀ i, Y.sets r (Cohen.row generic i)
  closed : ∀ n, n < r → Y.sets n = X.sets n
  nice : ∀ n, r ≤ n → n ≤ R.succ r → Y.cont n ≤ X.exp (plus R r 2) n
  small : ∀ n, plus R r 2 ≤ n → Y.cont n ≤ X.cont n

section Add
variable {X Y : State R} {r : C} (F : AddFacts R X Y r)

include F in
theorem add_upper (h : GCH R X (R.succ r)) (n : C)
    (hr : r ≤ n) (hn : n ≤ R.succ r) : Y.cont n ≤ plus R r 2 := by
  have eq : X.cont (R.succ r) = plus R r 2 := h
  have e := F.nice n hr hn
  rw [← eq, X.expPower hn, eq] at e
  exact e

include F K in
theorem add_exact (h : GCH R X (R.succ r)) :
    Y.cont r = plus R r 2 ∧ GCH R Y (R.succ r) := by
  exact ⟨le_antisymm (add_upper R F h r (le_refl _) (le_of_lt (R.advance _)))
           (lower_bound R K Y _ F.evaluated (Cohen.independent_rows F.generic)),
         le_antisymm (add_upper R F h _ (le_of_lt (R.advance _)) (le_refl _))
           (Y.cantor _)⟩

include F K in
theorem add_preserves_B (h : GCH R X (R.succ r)) (hb : B R X) : B R Y := by
  intro n
  rcases lt_trichotomy n r with hr | hr | hr
  · rw [same_size R K (F.closed n hr)]
    exact hb n
  · subst n; exact le_of_eq (add_exact R K F h).1
  · rcases le_iff_lt_or_eq.mp (R.least hr) with ha | ha
    · exact le_trans (F.small n (R.least ha)) (hb n)
    · subst n
      rw [(add_exact R K F h).2]
      exact le_of_lt (R.advance _)
end Add

/-! ### Building and reading an ordinary block -/

abbrev Bits (l : C) := Bit R l → Bool
def row {l : C} (d : Bits R l) (i : Row R l) : Sub R l := fun x => d (i,x) = true
def Rows (W : State R) (l : C) (d : Bits R l) : Prop :=
  ∀ X, W.sets l X ↔ ∃ i, row R d i = X

include K in
theorem make_rows {W : State R} (h : B R W) (l : C) : ∃ d, Rows R W l d := by
  classical
  obtain ⟨e,hinj⟩ := (K.compare _ _).mp (h l)
  let get (i : Row R l) :=
    if hex : ∃ a, e a = i then Classical.choose hex
    else Classical.choice (R.inhabit (W.cont l))
  have onto (a : R.U (W.cont l)) : get (e a) = a := by
    have he : ∃ b, e b = e a := ⟨a,rfl⟩
    unfold get
    rw [dite_eq_left he]
    exact hinj _ _ (Classical.choose_spec he)
  let d : Bits R l := fun p => decide (W.list l (get p.1) p.2)
  have read (i : Row R l) : row R d i = W.list l (get i) := by
    funext x; apply propext; exact decide_eq_true_iff
  refine ⟨d,fun X => ?_⟩
  rw [W.complete]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨e a, (read _).trans (congrArg (W.list l) (onto a))⟩
  · rintro ⟨i,rfl⟩; exact ⟨get i,(read i).symm⟩

def Positive (W : State R) (r : C) : Prop :=
  ∃ f : R.U (plus R r 2) → Sub R r, Inj f ∧ ∀ i, W.sets r (f i)

include K in
theorem positive_iff (W : State R) (r : C) :
    Positive R W r ↔ plus R r 2 ≤ W.cont r := by
  constructor
  · rintro ⟨f,hf,hv⟩
    exact lower_bound R K W f hv hf
  · intro h
    obtain ⟨f,hf⟩ := (K.compare _ _).mp h
    exact ⟨fun i => W.list r (f i),fun i j hij => hf i j (W.unique r _ _ hij),
      fun i => (W.complete r _).mpr ⟨f i,rfl⟩⟩

def Correct (W : State R) (l : C) : Prop :=
  ∃ d : Bits R l, Rows R W l d ∧ ∀ i b, Positive R W (slot R S l i b) ↔ b = d i

theorem transport {W V : State R} (l : C) (hc : Correct R S W l)
    (same : ∀ n, n < stopAt R S l → V.sets n = W.sets n) : Correct R S V l := by
  obtain ⟨d,hr,hd⟩ := hc
  refine ⟨d,?_,?_⟩
  · unfold Rows; rw [same l (lt_trans (above R S l) (width R S l))]; exact hr
  · intro i b
    rw [← hd i b]; unfold Positive
    rw [same _ (slot_inside R S l i b)]

def Slots (l : C) (d : Bits R l) (s t : C) : Prop :=
  ∃ i, s = slot R S l i (d i) ∧ t = plus R s 2

section Block
variable {l : C} (d : Bits R l)

theorem slot_order {i j : Bit R l} (h : lex R l i j) :
    slot R S l i (d i) < slot R S l j (d j) :=
  lt_trans (below_plus R _ (m := 2) (by decide)) (successive_pairs R S h _ _)

theorem slot_reflect {i j : Bit R l} (h : slot R S l i (d i) < slot R S l j (d j)) :
    lex R l i j := by
  rcases lex_tri R l i j with hh | hh | hh
  · exact hh
  · subst i; exact (lt_irrefl h).elim
  · exact (lt_irrefl (lt_trans h (slot_order R S d hh))).elim

theorem slots_separated : Separated (Slots R S l d) := by
  rintro _ _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩ h
  exact successive_pairs R S (slot_reflect R S d h) _ _

theorem earlier_slots (i : Bit R l) : ∀ s t, s < slot R S l i (d i) →
    Slots R S l d s t → t ≤ cut R S l i := by
  rintro _ _ hs ⟨j,rfl,rfl⟩
  exact le_trans (le_of_lt (slot_below_pair R S l j (d j)))
    (earlier_pair R S (slot_reflect R S d hs))

theorem slots_above {s t : C} (h : Slots R S l d s t) : beginAt R S l < s := by
  obtain ⟨i,rfl,_⟩ := h
  exact lt_of_le_of_lt (begin_cut R S l i) (cut_slot R S l i _)

variable {W V : State R} (T : Track R W V (Slots R S l d))
  (high : ∀ n, beginAt R S l ≤ n → GCH R W n)

/-- A selected stage is Add once the intermediate GCH hypotheses are
available. In particular, this input is NOT a statement about the
other slot, the rest of the iteration, or the final model. -/
def RunsAdd : Prop :=
  ∀ i : Bit R l, let r := slot R S l i (d i)
                  let X := T.atCut r
                  GCH R X (predSlot R S l i (d i)) →
                  GCH R X r → GCH R X (R.succ r) →
                  Nonempty (AddFacts R X (T.atCut (R.succ r)) r)

include high in
theorem before_pair_gch (i : Bit R l) (n : C) (hn : R.succ (cut R S l i) ≤ n) :
    GCH R (T.atCut (slot R S l i (d i))) n := by
  have h := begin_cut R S l i
  exact fresh_gch R T (earlier_slots R S d i) (high _ h)
    (high _ (le_trans h (le_trans (le_of_lt (R.advance _)) hn))) hn

include high in
theorem before_slot_gch (i : Bit R l) (b : Bool) :
    GCH R (T.atCut (slot R S l i (d i))) (slot R S l i b) :=
  before_pair_gch R S d T high i _ (R.least (cut_slot R S l i b))

include high in
theorem before_successor_gch (i : Bit R l) :
    GCH R (T.atCut (slot R S l i (d i))) (R.succ (slot R S l i (d i))) :=
  before_pair_gch R S d T high i _
    (le_trans (R.least (cut_slot R S l i (d i))) (le_of_lt (R.advance _)))

include high in
theorem get_add (run : RunsAdd R S d T) (i : Bit R l) :
    Nonempty (AddFacts R (T.atCut (slot R S l i (d i)))
      (T.atCut (R.succ (slot R S l i (d i)))) (slot R S l i (d i))) :=
  run i (before_pair_gch R S d T high i _ (le_of_lt (slot_gap R S l i _)))
    (before_slot_gch R S d T high i _) (before_successor_gch R S d T high i)

include K high in
theorem block_B (h : B R W) (run : RunsAdd R S d T) : B R V := by
  apply final_bound R K T h (fun _ _ hs n hn =>
    high n (le_trans (le_of_lt (slots_above R S d hs)) hn)) (slots_separated R S d)
  rintro _ _ ⟨i,rfl,rfl⟩ hb
  obtain ⟨F⟩ := get_add R S d T high run i
  exact add_preserves_B R K F (before_successor_gch R S d T high i) hb

theorem unchanged_pair (i : Bit R l) (b : Bool) :
    V.sets (slot R S l i b) =
    (T.atCut (R.succ (slot R S l i (d i)))).sets (slot R S l i b) := by
  apply T.tail
  rintro _ _ hs ⟨j,rfl,rfl⟩
  have h := slot_reflect R S d (lt_of_lt_of_le (R.advance _) hs)
  exact lt_trans (below_plus R _ (m := 2) (by decide)) (successive_pairs R S h _ _)

include T in
theorem unchanged_rows : V.sets l = W.sets l := by
  have h := T.tail (beginAt R S l) l (fun _ _ hs _ => lt_of_lt_of_le (above R S l) hs)
  rw [T.trivial _ (fun s t hs ha => not_le_of_gt hs (le_of_lt (slots_above R S d ha)))] at h
  exact h

include K high in
theorem selected_exact (run : RunsAdd R S d T) (i : Bit R l) :
    V.cont (slot R S l i (d i)) = plus R (slot R S l i (d i)) 2 := by
  obtain ⟨F⟩ := get_add R S d T high run i
  rw [same_size R K (unchanged_pair R S d T i (d i))]
  exact (add_exact R K F (before_successor_gch R S d T high i)).1

/- If the chosen slot is the lower one, use the *size* estimate
at the higher one. In reverse order one needs *closure* instead. -/
include K high in
theorem opposite_gch (run : RunsAdd R S d T) (i : Bit R l) (b : Bool) (hne : b ≠ d i) :
    GCH R V (slot R S l i b) := by
  obtain ⟨F⟩ := get_add R S d T high run i
  unfold GCH
  rw [same_size R K (unchanged_pair R S d T i b)]
  have h := before_slot_gch R S d T high i b
  have cases' : plus R (slot R S l i (d i)) 2 < slot R S l i b ∨
                slot R S l i b < slot R S l i (d i) := by
    cases b <;> cases he : d i <;> simp only [he] at hne
    · exact (hne rfl).elim
    · exact Or.inr (lt_trans (below_plus R _ (m := 2) (by decide)) (distinct_slots R S l i))
    · exact Or.inl (distinct_slots R S l i)
    · exact (hne rfl).elim
  rcases cases' with low | up
  · exact le_antisymm (le_trans (F.small _ (le_of_lt low)) (le_of_eq h))
      ((T.atCut _).cantor _)
  · rw [same_size R K (F.closed _ up)]; exact h

include K high in
theorem block_correct (hr : Rows R W l d) (run : RunsAdd R S d T) : Correct R S V l := by
  refine ⟨d,?_,?_⟩
  · unfold Rows
    rw [unchanged_rows R S d T]; exact hr
  · intro i b
    rw [positive_iff R K]
    constructor
    · intro h
      by_cases he : b = d i
      · exact he
      · rw [opposite_gch R S K d T high run i b he] at h
        exact (not_le_of_gt (R.advance _) h).elim
    · intro he
      subst b
      exact le_of_eq (selected_exact R S K d T high run i).symm
end Block

/-! ### Integrated scheduling and assembly -/

def Live (a z : C) : Prop := ∃ t, Active R S P a t ∧ z = stopAt R S t

theorem live_separated : Separated (Live R S P) := by
  rintro _ _ _ _ ⟨t,ha,rfl⟩ ⟨k,hb,rfl⟩ h
  exact disjoint R S P ha hb h

/-- This is the *local acceptance test* on a guessed preparatory
forcing, only on the range which the guess promises to replace. It
does not assert that such guesses exist or that any of these blocks
survives further forcing. -/
def Passes (X Y : State R) (a t : C) : Prop :=
  (B R X → B R Y) ∧ ∀ l, a ≤ l → l ≤ t → Correct R S Y l

/-- The ordinary-stage rule: a complete list of rows is available by
(B) and Choice, then one such list (not required to be canonical) is
used to run the indicated single-slot Add forcings. This record has
no hypotheses about preservation of (B) or coding by ordinary stages. -/
structure Execution {W V : State R} (T : Track R W V (Live R S P)) : Prop where
  ordinary : ∀ l, Active R S P (beginAt R S l) l →
    (∀ n, beginAt R S l ≤ n → GCH R (T.atCut (beginAt R S l)) n) →
    (∃ d, Rows R (T.atCut (beginAt R S l)) l d) →
    ∃ d, Rows R (T.atCut (beginAt R S l)) l d ∧
      ∃ U : Track R (T.atCut (beginAt R S l)) (T.atCut (R.succ (beginAt R S l)))
        (Slots R S l d), RunsAdd R S d U
  prep : ∀ a t, Active R S P a t → P.pick a = some t →
    Passes R S (T.atCut a) (T.atCut (R.succ a)) a t

section Assembly
variable {W V : State R} (T : Track R W V (Live R S P))
  (ground : ∀ n, GCH R W n) (E : Execution R S P T)

include ground in
theorem fresh_ordinary {l : C} (ha : Active R S P (beginAt R S l) l)
    (n : C) (hn : beginAt R S l ≤ n) : GCH R (T.atCut (beginAt R S l)) n := by
  refine fresh_gch R T (z := startBound R S l) ?_ (ground _) (ground _)
    (le_trans (le_of_lt (begin_gap R S l)) hn)
  rintro a _ h ⟨t,ht,rfl⟩
  exact (ordinary_prior R S P ha ht h).2

include K ground E in
theorem ordinary_result {l : C} (ha : Active R S P (beginAt R S l) l)
    (hb : B R (T.atCut (beginAt R S l))) :
    B R (T.atCut (R.succ (beginAt R S l))) ∧
    Correct R S (T.atCut (R.succ (beginAt R S l))) l := by
  have high := fresh_ordinary R S P T ground ha
  obtain ⟨d,hd,U,hU⟩ := E.ordinary l ha high (make_rows R K hb l)
  exact ⟨block_B R S K d U high hb hU,block_correct R S K d U high hd hU⟩

include K ground E in
theorem live_step (s t : C) (h : Live R S P s t) (hb : B R (T.atCut s)) :
    B R (T.atCut (R.succ s)) := by
  obtain ⟨k,ha,_⟩ := h
  rcases ((active_iff R S P s k).mp ha).1 with he | hp
  · subst s; exact (ordinary_result R S P K T ground E ha hb).1
  · exact (E.prep s k ha hp).1 hb

include K ground E in
theorem all_prefixes (a : C) : B R (T.atCut a) :=
  prefix_bound R K T (B_of_gch R ground) (fun _ _ _ n _ => ground n)
    (live_separated R S P) (live_step R S P K T ground E) a

/- Whether the stage was a guessed prep or an actual block, all later
slots are high enough to freeze both row range and both kinds of bits. -/
include T in
theorem keep_code {a t l : C} (ha : Active R S P a t) (hl : l ≤ t)
    (hc : Correct R S (T.atCut (R.succ a)) l) : Correct R S V l := by
  apply transport R S l hc
  intro n hn
  exact unchanged_below R T (live_separated R S P)
    (show Live R S P a (stopAt R S t) from ⟨t,ha,rfl⟩)
    (le_trans (le_of_lt hn) (stop_mono R S hl))

include K ground E in
theorem integrated_coding : B R V ∧ ∀ l, Correct R S V l := by
  constructor
  · exact final_bound R K T (B_of_gch R ground) (fun _ _ _ n _ => ground n)
      (live_separated R S P) (live_step R S P K T ground E)
  · intro l
    rcases covered R S P l with ha | ⟨a,t,ha,hp,hal,hlt⟩
    · exact keep_code R S P T ha (le_refl l)
        (ordinary_result R S P K T ground E ha (all_prefixes R S P K T ground E _)).2
    · exact keep_code R S P T ha hlt ((E.prep a t ha hp).2 l hal hlt)

/-- Every claimed bit has only a positive injection witness. Neither
negative GCH tests nor correctness of a proposed array are checked by
the reader. `X` is the proposed collection of subsets of l. -/
def Accept (Y : State R) (l : C) (X : Sub R l → Prop) : Prop :=
  ∃ d : Bits R l, (∀ i, Positive R Y (slot R S l i (d i))) ∧
    ∀ Z, X Z ↔ ∃ i, row R d i = Z

include K ground E in
theorem integrated_reader (l : C) (X : Sub R l → Prop) :
    Accept R S V l X ↔ X = V.sets l := by
  obtain ⟨d,hr,hd⟩ := (integrated_coding R S P K T ground E).2 l
  constructor
  · rintro ⟨c,hc,hx⟩
    have he : c = d := funext (fun i => (hd i _).mp (hc i))
    subst c
    exact funext (fun Z => propext ((hx Z).trans (hr Z).symm))
  · intro he
    subst X
    exact ⟨d,fun i => (hd i _).mpr rfl,hr⟩
end Assembly

/-! ### Exact cutting point for the lift -/

theorem residual_interval {t a k : C} (hx : Inacc R P.ceiling) :
    (P.ceiling ≤ a ∧ a < stopAt R S t ∧ Active R S P a k) ↔
      (P.ceiling ≤ k ∧ k ≤ t ∧ a = beginAt R S k) := by
  constructor
  · rintro ⟨ha,he,hs⟩
    rcases ((active_iff R S P a k).mp hs).1 with h | hp
    · subst a
      have hk : P.ceiling ≤ k := by
        apply not_lt.mp
        intro hlt
        have impossible : stopAt R S k < P.ceiling := by
          -- This implication needs inaccessibility of the ambient ceiling.
          exact closed_at_inacc R S hx k hlt
        exact not_le_of_gt impossible (le_trans ha (le_of_lt (width R S k)))
      exact ⟨hk,not_lt.mp (fun htk => lt_irrefl (lt_trans he (block_order R S htk))),rfl⟩
    · exact (not_le_of_gt (P.size hp).2.2 (le_trans ha (P.size hp).2.1)).elim
  · rintro ⟨hk,hkt,rfl⟩
    exact ⟨le_trans hk (le_of_lt (above R S k)),
      lt_of_lt_of_le (width R S k) (stop_mono R S hkt),residual_ordinary R S P hk⟩

/-- Copying the tuple data below κ is enough to copy the activation
history; agreement of the recursively computed stages is not assumed. -/
theorem copied_below (Q : Plan R) {x : C}
    (same : ∀ a, a < x → Q.pick a = P.pick a) {a : C} (ha : a < x) (t : C) :
    Active R S Q a t ↔ Active R S P a t := by
  induction a using R.wf.induction generalizing t with
  | h a ih =>
    rw [active_iff R S Q,active_iff R S P]
    have hs : Suggested R S Q a t ↔ Suggested R S P a t := by
      unfold Suggested; rw [same a ha]
    rw [hs]
    constructor
    · exact fun h => ⟨h.1,fun b hb k h' => h.2 b hb k
        ((ih b hb (lt_trans hb ha) k).mpr h')⟩
    · exact fun h => ⟨h.1,fun b hb k h' => h.2 b hb k
        ((ih b hb (lt_trans hb ha) k).mp h')⟩

theorem image_accepts (Q : Plan R) (hx : Inacc R P.ceiling)
    (same : ∀ a, a < P.ceiling → Q.pick a = P.pick a)
    {t : C} (guess : Q.pick P.ceiling = some t) :
    Active R S Q P.ceiling t ∧
    ∀ a, P.ceiling < a → ∀ b, Active R S Q a b → stopAt R S t < a := by
  refine target_stage R S Q guess ?_
  exact fun _ ha _ hb => no_crossing_ceiling R S P hx
    ((copied_below R S P Q same ha _).mp hb) ha

#print axioms closed_at_inacc
#print axioms unique_owner
#print axioms exists_owner
#print axioms prefix_bound
#print axioms Cohen.directed_union
#print axioms Cohen.independent_rows
#print axioms add_exact
#print axioms add_preserves_B
#print axioms block_correct
#print axioms integrated_coding
#print axioms integrated_reader
#print axioms residual_interval
#print axioms image_accepts

end PS1CCodingIteration
