import PS1CNameCounts

/-!
# PS1C §§2–3: closing a tail with genuinely prefix-dependent factors

This file uses names rather than a Cartesian product: whether x is a
condition in a factor, and whether x extends y, can depend on the entire
earlier part q of the proposed lower bound. The locality laws only
refer to a *single* factor. The proof builds a full Easton-support
condition by recursion. A second recursion produces one condition
deciding all digits of a short name.

Standard background: boundedness for set-sized families and regular
cuts, persistence of forcing under strengthening, the maximum principle
for a name for an individual lower bound, and density of decisions.
The construction is schematic on the cardinal scale of the coding file.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace PS1CCodingIteration.Easton
open Std
universe u

variable {C : Type u} [LE C] [LT C]

/-- Nontrivial entries occur only in a set-sized interval. At a
regular cut χ, a bound is required only if χ has an earlier infinite
cardinal. There are no active coordinates below the first one. -/
def Bounded (S : C → Prop) := ∃ z, ∀ a, S a → a ≤ z
def Easton (reg S : C → Prop) :=
  ∀ x, reg x → (∃ b, b < x) → ∃ z, z < x ∧ ∀ a, S a → a < x → a ≤ z

structure Small (reg : C → Prop) (k : C) (I : Type u) : Prop where
  bounded : ∀ f : I → C, ∃ z, ∀ i, f i ≤ z
  short : ∀ x, reg x → k < x → ∀ f : I → C,
    (∀ i, f i < x) → ∃ z, z < x ∧ ∀ i, f i ≤ z

/-- `ok s q x` and `le s q x y` stand for q forcing the corresponding
assertions about names at s. The trivial name is top, smaller is stronger. -/
structure Coordinates (C : Type u) [LT C] where
  Name : C → Type u
  top : ∀ s, Name s
  ok : ∀ s, (∀ a, a < s → Name a) → Name s → Prop
  le : ∀ s, (∀ a, a < s → Name a) → Name s → Name s → Prop
  live : C → Prop
  reg : C → Prop

variable (D : Coordinates C) [IsLinearOrder C] [LawfulOrderLT C]
abbrev Full := ∀ s, D.Name s
abbrev Part (s : C) := ∀ a, a < s → D.Name a

def take (p : Full D) (s : C) : Part D s := fun a _ => p a
def trim {s : C} (q : Part D s) (a : C) (h : a < s) : Part D a :=
  fun b hb => q b (lt_trans hb h)

def supp (p : Full D) (a : C) : Prop := p a ≠ D.top a
def used {s : C} (q : Part D s) (a : C) : Prop := ∃ h : a < s, q a h ≠ D.top a

structure Legal {s : C} (q : Part D s) : Prop where
  easton : Easton D.reg (used D q)
  ok : ∀ a (h : a < s), D.ok a (trim D q a h) (q a h)

def Extends {s : C} (q p : Part D s) : Prop :=
  ∀ a (h : a < s), D.le a (trim D q a h) (q a h) (p a h)

structure Condition where
  val : Full D
  bounded : Bounded (supp D val)
  easton : Easton D.reg (supp D val)
  ok : ∀ s, D.ok s (take D val s) (val s)

def Stronger (q p : Condition D) : Prop :=
  ∀ s, D.le s (take D q.val s) (q.val s) (p.val s)

structure Laws : Prop where
  idle : ∀ s q x, ¬ D.live s → D.ok s q x → x = D.top s
  top : ∀ s q, Legal D q → D.ok s q (D.top s)
  refl : ∀ s q x, Legal D q → D.ok s q x → D.le s q x x
  trans : ∀ s q x y z, Legal D q → D.le s q x y → D.le s q y z → D.le s q x z
  mono_ok : ∀ s (p q : Part D s) x, Legal D p → Legal D q →
    Extends D q p → D.ok s p x → D.ok s q x
  mono_le : ∀ s (p q : Part D s) x y, Legal D p → Legal D q →
    Extends D q p → D.le s p x y → D.le s q x y

/-- Exactly the local directed-closure instance, in its name version.
Given an earlier condition q forcing directedness, use one name in the
factor. No simultaneous choice of a completed iteration condition. -/
def FactorClosure (I : Type u) : Prop :=
  ∀ s, D.live s → ∀ q, Legal D q → ∀ f : I → D.Name s,
    (∀ i, D.ok s q (f i)) →
    (∀ i j, ∃ k, D.le s q (f k) (f i) ∧ D.le s q (f k) (f j)) →
    ∃ x, D.ok s q x ∧ ∀ i, D.le s q x (f i)

theorem easton_mono {S T : C → Prop} (h : Easton D.reg T)
    (ht : ∀ a, S a → T a) : Easton D.reg S := by
  intro x hr hx
  obtain ⟨z,hz,u⟩ := h x hr hx
  exact ⟨z,hz,fun a ha => u a (ht a ha)⟩

theorem legal_take (p : Condition D) (s : C) : Legal D (take D p.val s) :=
  ⟨easton_mono D p.easton (by rintro a ⟨_,h⟩; exact h),fun a _ => p.ok a⟩

theorem stronger_take {q p : Condition D} (h : Stronger D q p) (s : C) :
    Extends D (take D q.val s) (take D p.val s) := fun a _ => h a

variable (F : Laws D)

include F in
theorem stronger_refl (p : Condition D) : Stronger D p p :=
  fun s => F.refl _ _ _ (legal_take D p s) (p.ok s)

include F in
theorem stronger_trans {p q r : Condition D} (h : Stronger D p q)
    (h' : Stronger D q r) : Stronger D p r := by
  intro s
  exact F.trans _ _ _ _ _ (legal_take D p s) (h s)
    (F.mono_le s _ _ _ _ (legal_take D q s) (legal_take D p s) (stronger_take D h s) (h' s))

variable {I : Type u} (p : I → Condition D)

def carrier (s : C) := ∃ i, supp D (p i).val s
def Directed : Prop := ∀ i j, ∃ k, Stronger D (p k) (p i) ∧ Stronger D (p k) (p j)

include F in
theorem live_on_carrier {s : C} (h : carrier D p s) : D.live s := by
  obtain ⟨i,hi⟩ := h
  exact Classical.byContradiction (fun no => hi (F.idle _ _ _ no ((p i).ok s)))

include F in
theorem support_union {k : C} (short : Small D.reg k I)
    (above : ∀ s, D.live s → k ≤ s) :
    Bounded (carrier D p) ∧ Easton D.reg (carrier D p) := by
  constructor
  · let b i := Classical.choose (p i).bounded
    obtain ⟨z,h⟩ := short.bounded b
    refine ⟨z,?_⟩
    rintro a ⟨i,hi⟩
    exact le_trans (Classical.choose_spec (p i).bounded _ hi) (h i)
  · intro x hr hx
    rcases le_total (a := x) (b := k) with h | h
    · obtain ⟨b,hb⟩ := hx
      exact ⟨b,hb,fun a ha hu =>
        (not_le_of_gt hu (le_trans h (above a (live_on_carrier D F p ha)))).elim⟩
    · rcases le_iff_lt_or_eq.mp h with hk | hk
      · have bd (i) := (p i).easton x hr hx
        let b i := Classical.choose (bd i)
        have bs i : b i < x ∧ ∀ a, supp D (p i).val a → a < x → a ≤ b i :=
          Classical.choose_spec (bd i)
        obtain ⟨z,hz,u⟩ := short.short x hr hk b (fun i => (bs i).1)
        refine ⟨z,hz,?_⟩
        rintro a ⟨i,hi⟩ hu
        exact le_trans ((bs i).2 a hi hu) (u i)
      · subst k
        obtain ⟨b,hb⟩ := hx
        exact ⟨b,hb,fun a ha hu =>
          (not_le_of_gt hu (above a (live_on_carrier D F p ha))).elim⟩

/-- The local inductive invariant. -/
structure Ready {s : C} (q : Part D s) : Prop where
  legal : Legal D q
  refines : ∀ i, Extends D q (take D (p i).val s)

def Works (s : C) (q : Part D s) (x : D.Name s) : Prop :=
  D.ok s q x ∧ (∀ i, D.le s q x ((p i).val s)) ∧ (¬ carrier D p s → x = D.top s)

variable (dir : Directed D p) (localClose : FactorClosure D I)

include F dir localClose in
theorem choose_factor (s : C) (q : Part D s) (h : Ready D p q) :
    ∃ x, Works D p s q x := by
  classical
  by_cases hit : carrier D p s
  · have good (i) := F.mono_ok s _ _ _ (legal_take D (p i) s) h.legal
      (h.refines i) ((p i).ok s)
    have directed (i j : I) : ∃ k, D.le s q ((p k).val s) ((p i).val s) ∧
                                  D.le s q ((p k).val s) ((p j).val s) := by
      obtain ⟨k,hki,hkj⟩ := dir i j
      exact ⟨k,F.mono_le s _ _ _ _ (legal_take D (p k) s) h.legal
        (h.refines k) (hki s),F.mono_le s _ _ _ _ (legal_take D (p k) s) h.legal
        (h.refines k) (hkj s)⟩
    obtain ⟨x,hx,lower⟩ := localClose s (live_on_carrier D F p hit) q h.legal
      (fun i => (p i).val s) good directed
    exact ⟨x,hx,lower,fun f => (f hit).elim⟩
  · have valid := F.top s q h.legal
    refine ⟨D.top s,valid,?_,fun _ => rfl⟩
    intro i
    have ht : (p i).val s = D.top s :=
      Classical.byContradiction (fun h' => hit ⟨i,h'⟩)
    rw [ht]
    exact F.refl _ _ _ h.legal valid

variable (R : Ranks C)

include F dir localClose R in
theorem directed_closed {k : C} (short : Small D.reg k I)
    (above : ∀ s, D.live s → k ≤ s) :
    ∃ q : Condition D, (∀ i, Stronger D q (p i)) ∧
      ∀ a, supp D q.val a → carrier D p a := by
  classical
  obtain ⟨bounded,easton⟩ := support_union D F p short above
  let pick (s : C) (q : Part D s) : D.Name s :=
    if h : Ready D p q then Classical.choose (choose_factor D F p dir localClose s q h)
    else D.top s
  let f : Full D := R.wf.fix (C := D.Name) pick
  have valid (s : C) : Works D p s (take D f s) (f s) := by
    induction s using R.wf.induction with
    | h s ih =>
      have good : Ready D p (take D f s) := by
        refine ⟨⟨easton_mono D easton ?_,fun a ha => (ih a ha).1⟩,
          fun i a ha => (ih a ha).2.1 i⟩
        rintro a ⟨ha,hne⟩
        exact Classical.byContradiction (fun no => hne ((ih a ha).2.2 no))
      have he : f s = pick s (take D f s) := WellFounded.fix_eq R.wf pick s
      rw [he]
      unfold pick
      rw [dite_eq_left good]
      exact Classical.choose_spec (choose_factor D F p dir localClose _ _ good)
  have sub : ∀ a, supp D f a → carrier D p a := fun a ha =>
    Classical.byContradiction (fun no => ha ((valid a).2.2 no))
  obtain ⟨z,hz⟩ := bounded
  exact ⟨⟨f,⟨z,fun a ha => hz _ (sub _ ha)⟩,easton_mono D easton sub,
    fun a => (valid a).1⟩,fun i s => (valid s).2.1 i,sub⟩

/- Apply the construction to the actual physical tail after any
outer stage. No condition on active sites *below* the cut is used. -/
include F dir localClose in
theorem after_outer (S : Suprema R) (L : Plan R) {s l : C}
    (ha : Active R S L s l)
    (tail : ∀ a, D.live a → s < a ∧ ∃ t, Active R S L a t)
    (short : Small D.reg (R.succ (stopAt R S l)) I) :
    ∃ q : Condition D, ∀ i, Stronger D q (p i) := by
  have high (a) (h : D.live a) : R.succ (stopAt R S l) ≤ a := by
    obtain ⟨hs,k,hk⟩ := tail a h
    exact R.least (disjoint R S L ha hk hs)
  obtain ⟨q,hq,_⟩ := directed_closed D F p dir localClose R short high
  exact ⟨q,hq⟩

include F dir localClose in
theorem after_bit (S : Suprema R) {l : C} (d : Bits R l) (i : Bit R l)
    (tail : ∀ a, D.live a → ∃ j, lex R l i j ∧ a = slot R S l j (d j))
    (short : Small D.reg (R.succ (pairEnd R S l i)) I) :
    ∃ q : Condition D, ∀ k, Stronger D q (p k) := by
  have high (a) (h : D.live a) : R.succ (pairEnd R S l i) ≤ a := by
    obtain ⟨j,hj,rfl⟩ := tail a h
    exact R.least (lt_of_le_of_lt (earlier_pair R S hj) (cut_slot R S l j _))
  obtain ⟨q,hq,_⟩ := directed_closed D F p dir localClose R short high
  exact ⟨q,hq⟩


/-! ### Closure implies density of simultaneous decisions

All families in this argument are indexed by U n. We pad proper
initial segments by the starting condition. Consequently it suffices
to supply local directed closure for that one family size; no uniform
enumeration of all shorter ordinals is needed. -/

universe v
variable {E : Type v} {n k : C}

structure Name (I : Type u) (E : Type v) where
  forces : Condition D → I → E → Prop
  dense : ∀ p i, ∃ q, Stronger D q p ∧ ∃ e, forces q i e
  down : ∀ p q, Stronger D q p → ∀ i e, forces p i e → forces q i e

def Decides (N : Name D I E) (q : Condition D) : Prop := ∀ i, ∃ e, N.forces q i e

abbrev Earlier (n : C) (a : R.U n) := ∀ i, R.before n i a → Condition D

def Lower (x : Condition D) {a : R.U n} (u : Earlier D R n a) (q : Condition D) : Prop :=
  Stronger D q x ∧ ∀ i h, Stronger D q (u i h)

def Descends (x : Condition D) {a : R.U n} (u : Earlier D R n a) : Prop :=
  (∀ i h, Stronger D (u i h) x) ∧
    ∀ i h j hj, R.before n i j → Stronger D (u j hj) (u i h)

noncomputable def pad (x : Condition D) {a : R.U n} (u : Earlier D R n a)
    (i : R.U n) : Condition D := by
  classical
  exact if h : R.before n i a then u i h else x

include F in
theorem padded_directed (x : Condition D) {a : R.U n} {u : Earlier D R n a}
    (h : Descends D R x u) : Directed D (pad D R x u) := by
  classical
  intro i j
  have h₁ (b : R.U n) : Stronger D (pad D R x u b) x := by
    unfold pad; split
    · exact h.1 _ _
    · exact stronger_refl D F _
  by_cases hi : R.before n i a
  · by_cases hj : R.before n j a
    · rcases R.triU n i j with he | he | he
      · refine ⟨j,?_,stronger_refl D F _⟩
        simp only [pad,dite_eq_left hi,dite_eq_left hj]
        exact h.2 i hi j hj he
      · subst j; exact ⟨i,stronger_refl D F _,stronger_refl D F _⟩
      · refine ⟨i,stronger_refl D F _,?_⟩
        simp only [pad,dite_eq_left hi,dite_eq_left hj]
        exact h.2 j hj i hi he
    · have eq : pad D R x u j = x := by simp only [pad,dite_eq_right hj]
      exact ⟨i,stronger_refl D F _,by rw [eq]; exact h₁ i⟩
  · have eq : pad D R x u i = x := by simp only [pad,dite_eq_right hi]
    exact ⟨j,by rw [eq]; exact h₁ j,stronger_refl D F _⟩

variable (small : Small D.reg k (R.U n)) (high : ∀ s, D.live s → k ≤ s)
  (factor : FactorClosure D (R.U n)) (N : Name D (R.U n) E)

include F small high factor in
theorem lower_initial (x : Condition D) {a : R.U n} (u : Earlier D R n a)
    (h : Descends D R x u) : ∃ q, Lower D R x u q := by
  classical
  have hd := padded_directed D F R x h
  obtain ⟨q,hq,_⟩ := directed_closed D F _ hd factor R small high
  have origin : pad D R x u a = x := by
    have not_self : ¬ R.before n a a := by
      have loop (b : R.U n) : ¬ R.before n b b := by
        induction b using (R.wfU n).induction with
        | h b ih => exact fun bad => ih b bad bad
      exact loop a
    simp only [pad,dite_eq_right not_self]
  refine ⟨q,by rw [← origin]; exact hq a,?_⟩
  intro i hi
  have hi' := hq i
  simpa only [pad,dite_eq_left hi] using hi'

include F small high factor in
theorem decide_all (x : Condition D) :
    ∃ q, Stronger D q x ∧ Decides D N q := by
  classical
  have step (a : R.U n) (u : Earlier D R n a) (h : Descends D R x u) :
      ∃ q, Lower D R x u q ∧ ∃ e, N.forces q a e := by
    obtain ⟨b,hb,lower⟩ := lower_initial D F R small high factor x u h
    obtain ⟨q,hq,he⟩ := N.dense b a
    exact ⟨q,⟨stronger_trans D F hq hb,
      fun i hi => stronger_trans D F hq (lower i hi)⟩,he⟩
  let select (a : R.U n) (u : Earlier D R n a) : Condition D :=
    if h : Descends D R x u then Classical.choose (step a u h) else x
  let f := (R.wfU n).fix (C := fun _ => Condition D) select
  have good (a : R.U n) :
      Lower D R x (a := a) (fun i _ => f i) (f a) ∧ ∃ e, N.forces (f a) a e := by
    induction a using (R.wfU n).induction with
    | h a ih =>
      have hd : Descends D R x (a := a) (fun i _ => f i) :=
        ⟨fun i hi => (ih i hi).1.1,fun i _ j hj hij => (ih j hj).1.2 i hij⟩
      have he : f a = select a (fun i _ => f i) := WellFounded.fix_eq _ select a
      rw [he]
      unfold select
      rw [dite_eq_left hd]
      exact Classical.choose_spec (step _ _ hd)
  have hd : Directed D f := by
    intro i j
    rcases R.triU n i j with h | h | h
    · exact ⟨j,(good j).1.2 _ h,stronger_refl D F _⟩
    · subst j; exact ⟨i,stronger_refl D F _,stronger_refl D F _⟩
    · exact ⟨i,stronger_refl D F _,(good i).1.2 _ h⟩
  obtain ⟨q,hq,_⟩ := directed_closed D F _ hd factor R small high
  let i := Classical.choice (R.inhabit n)
  refine ⟨q,stronger_trans D F (hq i) (good i).1.1,?_⟩
  intro j
  obtain ⟨e,he⟩ := (good j).2
  exact ⟨e,N.down _ _ (hq j) j e he⟩

/-- The ground forcing relation determines a partial value function at
each condition, padded by a default where undecided. Genericity is used
only for the ground set of conditions deciding the particular name. -/
structure Reading (I : Type u) (E : Type v) (old : (I → E) → Prop) (f : I → E) where
  name : Name D I E
  G : Condition D → Prop
  oldValues : ∀ q, ∃ g, old g ∧ ∀ i e, name.forces q i e → g i = e
  truth : ∀ q, G q → ∀ i e, name.forces q i e → f i = e
  meets : (∀ x, ∃ q, Stronger D q x ∧ Decides D name q) → ∃ q, G q ∧ Decides D name q

include F small high factor in
theorem no_new_sequences {old : (R.U n → E) → Prop} {f : R.U n → E}
    (Y : Reading D (R.U n) E old f) : old f := by
  obtain ⟨q,hq,hd⟩ := Y.meets (decide_all D F R small high factor Y.name)
  obtain ⟨g,hg,values⟩ := Y.oldValues q
  have eq : g = f := by
    funext i
    obtain ⟨e,he⟩ := hd i
    exact (values i e he).trans (Y.truth q hq i e he).symm
  rw [← eq]; exact hg


/-! ### Discharge the closed-factor inputs of the coding iteration

A segment is allowed to add arbitrary long subsets; we only require
that a subset can be read from a name and that old subsets persist.
Equality for short lengths is a conclusion, not a premise. -/

variable {W V : State R} {A : C → C → Prop}

structure Segment (X Y : State R) (sites : C → Prop) where
  factors : Coordinates C
  laws : Laws factors
  support : ∀ s, factors.live s → sites s
  regular : ∀ n, Small factors.reg (R.succ n) (R.U n)
  local_bound : ∀ n s, factors.live s → n < s →
    ∀ q, Legal factors q → ∀ f : R.U n → factors.Name s,
    (∀ i, factors.ok s q (f i)) →
    (∀ i j, ∃ a, factors.le s q (f a) (f i) ∧ factors.le s q (f a) (f j)) →
    ∃ x, factors.ok s q x ∧ ∀ i, factors.le s q x (f i)
  retain : ∀ n f, X.sets n f → Y.sets n f
  read : ∀ n f, Y.sets n f → Nonempty (Reading factors (R.U n) Prop (X.sets n) f)

theorem freeze {sites : C → Prop} (U : Segment R W V sites)
    (n : C) (h : ∀ s, sites s → n < s) : V.sets n = W.sets n := by
  have hn s hs := h s (U.support s hs)
  have hc : FactorClosure U.factors (R.U n) :=
    fun s hs => U.local_bound n s hs (hn s hs)
  funext f
  apply propext
  refine ⟨?_,U.retain _ _⟩
  intro hv
  obtain ⟨y⟩ := U.read _ _ hv
  exact no_new_sequences _ U.laws R (U.regular n) (fun s hs => R.least (hn s hs)) hc y

open NameCounts
variable (J : Coding R) (K : Scale R) (S : Suprema R) (L : Plan R)

/-- `Coded` with arbitrary cuts or final tails represented by factors
rather than an assumption of set equality. -/
structure Pieces (X Y : State R) (A : C → C → Prop) where
  atCut : C → State R
  size : C → C
  histories : Histories R A size
  ground : InGround R J histories X
  nice : ∀ a n, Nice R J X (atCut a) (size a) n
  trivial : ∀ a, (∀ s t, s < a → ¬ A s t) → atCut a = X
  interval : ∀ a b, a ≤ b →
    Segment R (atCut a) (atCut b) (fun s => a ≤ s ∧ s < b ∧ ∃ t, A s t)
  tail : ∀ a, Segment R (atCut a) Y (fun s => a ≤ s ∧ ∃ t, A s t)

def toCoded (T : Pieces R J W V A) : Coded R J W V A where
  atCut := T.atCut
  size := T.size
  histories := T.histories
  ground := T.ground
  nice := T.nice
  trivial := T.trivial
  closed := by
    intro a b n hab hn
    apply freeze R (T.interval a b hab) n
    rintro s ⟨ha,hb,t,h⟩
    exact hn s t ha hb h
  tail := by
    intro a n hn
    apply freeze R (T.tail a) n
    rintro s ⟨ha,t,h⟩
    exact hn s t ha h

structure Staging (T : Pieces R J W V (Live R S L)) : Prop where
  ordinary : ∀ l, Active R S L (beginAt R S l) l →
    (∀ n, beginAt R S l ≤ n → GCH R (T.atCut (beginAt R S l)) n) →
    (∃ d, Rows R (T.atCut (beginAt R S l)) l d) →
    ∃ d, Rows R (T.atCut (beginAt R S l)) l d ∧
      ∃ U : Pieces R J (T.atCut (beginAt R S l)) (T.atCut (R.succ (beginAt R S l)))
        (Slots R S l d), SlotNames R J S d (toCoded R J U)
  prep : ∀ a t, Active R S L a t → L.pick a = some t →
    Passes R S (T.atCut a) (T.atCut (R.succ a)) a t

include K in
theorem coding_from_factors (T : Pieces R J W V (Live R S L))
    (ground : ∀ n, GCH R W n) (E : Staging R J S L T) :
    B R V ∧ (∀ l, Correct R S V l) ∧
    (∀ l X, Accept R S V l X ↔ X = V.sets l) := by
  apply from_name_codes R J K S L (toCoded R J T) ground
  refine ⟨?_,E.prep⟩
  intro l ha h hr
  obtain ⟨d,hd,U,hU⟩ := E.ordinary l ha h hr
  exact ⟨d,hd,toCoded R J U,hU⟩

#print axioms support_union
#print axioms choose_factor
#print axioms directed_closed
#print axioms after_outer
#print axioms after_bit
#print axioms lower_initial
#print axioms decide_all
#print axioms no_new_sequences
#print axioms freeze
#print axioms coding_from_factors

end PS1CCodingIteration.Easton
