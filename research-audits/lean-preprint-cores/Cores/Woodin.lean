import Cores.Prediction
import Cores.Singular

/-!
# Dimopoulos Q5.4, Woodin-limit reading

The predicate Crisis is clause (3) of source Proposition 3.3.
Each world supplies its own powerset codes. All degrees in StrongTo,
CompactTo and SupTo are strictly below d. No assertion about degrees
above d is needed. Tagged agreement, including the singleton, is
required only for high enough strongness witnesses.
-/
namespace WSC
open Std
universe u

structure World (O : Type u) where
  Set : Type u
  empty : Set
  strong : O → O → Set → Prop
  compact : O → O → Prop
  superc : O → O → Prop
  inac : O → Prop
  gch : Prop

variable {O : Type u} [LE O] [LT O] [IsLinearOrder O] [LawfulOrderLT O]

def ToDegree (p : O → O → Prop) (k d : O) := ∀ l, k < l → l < d → p k l
def StrongTo (V : World O) (A : V.Set) (k d : O) := ToDegree (fun i l => V.strong i l A) k d
def SC (V : World O) (d k : O) := k < d ∧ ToDegree V.superc k d
def Woodin (V : World O) (d : O) := ∀ A, ∃ k, k < d ∧ StrongTo V A k d
def Crisis (V : World O) (d : O) :=
  ∀ A, ∃ k, k < d ∧ StrongTo V A k d ∧ ToDegree V.compact k d

def ClosedAt (f : O → O) (k : O) := ∀ a, a < k → f a < k

structure Agreement (S : O → Prop) (rank : O → O) (b k l d : O) where
  j : O → O
  imgS : O → Prop
  long : l < j k
  grows : ∀ a, k ≤ a → a < d → j k ≤ j a
  tag : b ≤ l → j b = b
  graph : ∀ a, a < k → rank a ≤ l → j (rank a) = rank a
  same : ∀ a, a ≤ l → S a → imgS a
  transfer : ∀ a s, a < k → s < d → First (fun x => a < x ∧ S x) s →
    First (fun x => a < x ∧ imgS x) (j s)

structure Coding (V : World O) (d : O) (rank : O → O) where
  tag : V.Set → O → V.Set
  rankBelow : ∀ a, a < d → rank a < d
  high : ∀ A b k, b < d → k < d → StrongTo V (tag A b) k d →
    StrongTo V A k d ∧ V.inac k ∧
    ∀ l, l < d → Nonempty (Agreement (SC V d) rank b k l d)

def Cut (V : World O) (d : O) (rank : O → O) (k : O) :=
  k < d ∧ V.inac k ∧ Above (SC V d) k ∧ ClosedAt rank k

theorem points {V : World O} {d : O} {rank : O → O}
    (wf : WellFounded (α := O) (· < ·)) (wd : Woodin V d)
    (cof : Above (SC V d) d) (C : Coding V d rank) (A : V.Set) {b} (hb : b < d) :
    ∃ k, b < k ∧ Cut V d rank k ∧ StrongTo V A k d := by
  obtain ⟨k,hk,s⟩ := wd (C.tag A b)
  obtain ⟨strong,hi,wit⟩ := C.high _ _ _ hb hk s
  have fixed (a) (ha : a < d)
      (eq : ∀ W : Agreement (SC V d) rank b k a d, W.j a = a) : a < k := by
    obtain ⟨W⟩ := wit a ha
    apply Classical.byContradiction
    intro hn
    have hle : k ≤ a := by
      rcases le_total (a := k) (b := a) with h|h
      · exact h
      · exact Classical.byContradiction (fun hn' => hn (lt_iff_le_and_not_ge.mpr ⟨h,hn'⟩))
    have hl := W.grows a hle ha
    rw [eq W] at hl
    exact not_lt_of_ge hl W.long
  refine ⟨k,fixed b hb (fun W => W.tag (le_refl _)),⟨hk,hi,?_,?_⟩,strong⟩
  · intro a ha
    obtain ⟨s,⟨gt,hs⟩,fst⟩ := least wf (fun s => a < s ∧ SC V d s) (by
      obtain ⟨s,gt,_,hs⟩ := cof a (lt_trans ha hk)
      exact ⟨s,gt,hs⟩)
    obtain ⟨W⟩ := wit s hs.1
    have min := W.transfer _ s ha hs.1 ⟨⟨gt,hs⟩,fst⟩
    have bound := min.2 s ⟨gt,W.same s (le_refl _) hs⟩
    refine ⟨s,gt,?_,hs⟩
    apply Classical.byContradiction
    intro hn
    have hle : k ≤ s := by
      rcases (le_total : k ≤ s ∨ s ≤ k) with h|h
      · exact h
      · exact Classical.byContradiction (fun hn' => hn (lt_iff_le_and_not_ge.mpr ⟨h,hn'⟩))
    exact not_lt_of_ge (le_trans (W.grows s hle hs.1) bound) W.long
  · intro a ha
    exact fixed _ (C.rankBelow a (lt_trans ha hk)) (fun W => W.graph a ha (le_refl _))

/-- Interface for the set-forcing preservation theorem 2.9.
The uniform clause "later" covers stages strictly above k.
The diagonal k itself must be justified for each iteration. -/
structure Iteration (V W : World O) (d : O) where
  rankOK : O → Prop
  trivial : O → Prop
  strategic : O → O → Prop
  vacuous : ∀ k, trivial k → strategic k k
  later : ∀ k a, V.inac k → k < a → a < d → strategic k a
  preserve : V.gch → Woodin V d → (∀ A, ∃ k, k < d ∧ StrongTo V A k d ∧
    rankOK k ∧ ∀ a, k ≤ a → a < d → strategic k a) → Woodin W d

omit [LE O] [IsLinearOrder O] [LawfulOrderLT O] in
theorem crisis_woodin {V : World O} {d} (h : Crisis V d) : Woodin V d := by
  intro A
  obtain ⟨k,hk,s,_⟩ := h A
  exact ⟨k,hk,s⟩

theorem save {V W : World O} {d} (I : Iteration V W d)
    (gch : V.gch) (wd : Woodin V d)
    (cut : ∀ A, ∃ k, k < d ∧ V.inac k ∧ StrongTo V A k d ∧ I.rankOK k ∧ I.trivial k) :
    Woodin W d := by
  apply I.preserve gch wd
  intro A
  obtain ⟨k,hk,hi,hA,hr,ht⟩ := cut A
  refine ⟨k,hk,hA,hr,fun a ha hd => ?_⟩
  by_cases eq : a ≤ k
  · rw [le_antisymm eq ha]
    exact I.vacuous k ht
  exact I.later k a hi (lt_iff_le_and_not_ge.mpr ⟨ha,eq⟩) hd

theorem prep_woodin {V W : World O} {d} {rank : O → O}
    (wf : WellFounded (α := O) (· < ·)) (I : Iteration V W d)
    (gch : V.gch) (wd : Woodin V d) (cof : Above (SC V d) d) (C : Coding V d rank)
    (rankOK : ∀ k, Cut V d rank k → I.rankOK k)
    (inactive : ∀ k, Above (SC V d) k → I.trivial k) :
    Woodin W d := by
  apply save I gch wd
  intro A
  obtain ⟨b,hb,_⟩ := wd A
  obtain ⟨k,_,c,s⟩ := points wf wd cof C A hb
  exact ⟨k,c.1,c.2.1,s,rankOK k c,inactive k c.2.2.1⟩

/-- The chosen strong point is the least one *for the given A*.
Composition rules out even Woodinness at that point. -/
theorem kill_woodin {W Z : World O} {d}
    (wf : WellFounded (α := O) (· < ·)) (I : Iteration W Z d)
    (gch : W.gch) (wd : Woodin W d)
    (inac : ∀ A k, k < d → StrongTo W A k d → W.inac k)
    (compose : ∀ A a k, a < k → k < d → StrongTo W A a k →
      StrongTo W A k d → StrongTo W A a d)
    (rankOK : ∀ k, k < d → W.inac k → I.rankOK k)
    (inactive : ∀ k, k < d → W.inac k → (¬Crisis W k) → I.trivial k) :
    Woodin Z d := by
  apply save I gch wd
  intro A
  obtain ⟨k,⟨hk,s⟩,low⟩ := least wf _ (wd A)
  have hi := inac A k hk s
  refine ⟨k,hk,hi,s,rankOK k hk hi,inactive k hk hi ?_⟩
  intro h
  obtain ⟨a,ha,sa⟩ := crisis_woodin h A
  exact not_lt_of_ge (low a ⟨lt_trans ha hk,compose A a k ha hk sa s⟩) ha

end WSC
