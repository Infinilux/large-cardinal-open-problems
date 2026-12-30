import MarkerCompactness
import CanonizationBridge

namespace Chromatic

def asMarker (x : Branch) : Marker := fun n => some (x n)

inductive RawTree (X : Type) : Nat → Type where
  | leaf (x : X) : RawTree X 0
  | node {d : Nat} (children : Nat → RawTree X d) : RawTree X (d+1)

inductive MarkedTree (X : Type) : Nat → Type where
  | leaf (x : X) : MarkedTree X 0
  | node {d : Nat} (p : Marker) (children : Nat → MarkedTree X d) : MarkedTree X (d+1)

def RawTree.eval {X : Type} {d : Nat} (T : RawTree X d) (x : Fin d → Nat) : X :=
  match T with
  | .leaf a => a
  | .node children => (children (x 0)).eval (fun i => x i.succ)

def RawTree.ofGrid {X : Type} (d : Nat) (g : (Fin d → Nat) → X) : RawTree X d :=
  match d with
  | 0 => .leaf (g Fin.elim0)
  | d+1 => .node (fun i => ofGrid d (fun x => g (Fin.cases i x)))

theorem RawTree.eval_ofGrid {X : Type} (d : Nat) (g : (Fin d → Nat) → X)
    (x : Fin d → Nat) : (RawTree.ofGrid d g).eval x = g x := by
  induction d with
  | zero =>
    have h : (Fin.elim0 : Fin 0 → Nat) = x := funext fun i => Fin.elim0 i
    exact congrArg g h
  | succ d ih =>
    simp only [RawTree.ofGrid,RawTree.eval,ih]
    apply congrArg g
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

def MarkedTree.root {X : Type} {d : Nat} (F : X → Branch) (T : MarkedTree X d) : Marker :=
  match T with
  | .leaf x => asMarker (F x)
  | .node p _ => p

def MarkedTree.erase {X : Type} {d : Nat} (T : MarkedTree X d) : RawTree X d :=
  match T with
  | .leaf x => .leaf x
  | .node _ children => .node (fun i => (children i).erase)

def MarkedTree.Good {X : Type} {d : Nat} (F : X → Branch) (T : MarkedTree X d) : Prop :=
  match T with
  | .leaf _ => True
  | .node p children =>
    (∀ i, (children i).Good F) ∧ Converges (fun n => (children n).root F) p

-- Pruning retains infinitely many children at every node, with the same height.
inductive RawPrunes {X : Type} : {d : Nat} → RawTree X d → RawTree X d → Prop where
  | leaf (x : X) : RawPrunes (.leaf x) (.leaf x)
  | node {d : Nat} {T U : Nat → RawTree X d} (f : Nat → Nat) (hf : Increasing f)
      (h : ∀ i, RawPrunes (T (f i)) (U i)) : RawPrunes (.node T) (.node U)

inductive MarkedPrunes {X : Type} : {d : Nat} → MarkedTree X d → MarkedTree X d → Prop where
  | leaf (x : X) : MarkedPrunes (.leaf x) (.leaf x)
  | node {d : Nat} {p : Marker} {T U : Nat → MarkedTree X d}
      (f : Nat → Nat) (hf : Increasing f)
      (h : ∀ i, MarkedPrunes (T (f i)) (U i)) :
      MarkedPrunes (.node p T) (.node p U)

theorem RawPrunes.refl {X : Type} {d : Nat} (T : RawTree X d) : RawPrunes T T := by
  induction T with
  | leaf x => exact .leaf x
  | node T ih => exact .node id (fun i j h => h) ih

theorem RawPrunes.trans {X : Type} {d : Nat} {T U V : RawTree X d}
    (h : RawPrunes T U) (h' : RawPrunes U V) : RawPrunes T V := by
  induction h with
  | leaf x => cases h'; exact .leaf x
  | node f hf h ih =>
    cases h' with
    | node g hg h' =>
      exact .node (fun i => f (g i)) (fun i j hij => hf _ _ (hg i j hij))
        (fun i => ih (g i) (h' i))

theorem MarkedPrunes.root_eq {X : Type} {d : Nat} {T U : MarkedTree X d}
    (F : X → Branch) (h : MarkedPrunes T U) : U.root F = T.root F := by
  cases h <;> rfl

theorem MarkedPrunes.erase_prunes {X : Type} {d : Nat} {T U : MarkedTree X d}
    (h : MarkedPrunes T U) : RawPrunes T.erase U.erase := by
  induction h with
  | leaf x => exact .leaf x
  | node f hf h ih => exact .node f hf ih

theorem MarkedPrunes.good {X : Type} {d : Nat} {T U : MarkedTree X d}
    {F : X → Branch} (h : MarkedPrunes T U) (hT : T.Good F) : U.Good F := by
  induction h with
  | leaf x => trivial
  | @node d p T U f hf h ih =>
    obtain ⟨hchildren,hconv⟩ := hT
    refine ⟨fun i => ih i (hchildren (f i)),fun k => ?_⟩
    have he : (fun n => (U n).root F k) = (fun n => (T (f n)).root F k) :=
      funext fun i => congrFun ((h i).root_eq F) k
    change CoordConverges (fun n => (U n).root F k) (p k)
    rw [he]
    exact coord_subseq (hconv k) hf

theorem marking_exists {X : Type} {d : Nat} (T : RawTree X d) (F : X → Branch) :
    ∃ U : MarkedTree X d, RawPrunes T U.erase ∧ U.Good F := by
  induction T with
  | leaf x => exact ⟨.leaf x, .leaf x, trivial⟩
  | node T ih =>
    let U := fun i => Classical.choose (ih i)
    have hU : ∀ i, RawPrunes (T i) (U i).erase ∧ (U i).Good F :=
      fun i => Classical.choose_spec (ih i)
    obtain ⟨p,f,hf,hconv⟩ := marker_compact (fun i => (U i).root F)
    exact ⟨.node p (fun i => U (f i)), .node f hf (fun i => (hU (f i)).1),
      fun i => (hU (f i)).2, hconv⟩

inductive Constraint where
  | eq (n : Nat)
  | above (n : Nat)
  | neq (n : Nat)

def Constraint.holds (c : Constraint) (o : Option Nat) : Prop :=
  match c with
  | .eq n => o = some n
  | .above n => Above o n
  | .neq n => o ≠ some n

abbrev Neighborhood := List (Nat × Constraint)

def Admits (N : Neighborhood) (p : Marker) : Prop :=
  ∀ c ∈ N, c.2.holds (p c.1)

theorem admits_eventually {s : Nat → Marker} {p : Marker} (h : Converges s p)
    {N : Neighborhood} (hp : Admits N p) :
    Eventually (fun i => Admits N (s i)) := by
  induction N with
  | nil => exact ⟨0,fun i _ c hc => False.elim (by simp at hc)⟩
  | cons c N ih =>
    have hc : c.2.holds (p c.1) := hp c (by simp)
    obtain ⟨M,hM⟩ := ih (fun d hd => hp d (by simp [hd]))
    have hcE : Eventually (fun i => c.2.holds (s i c.1)) := by
      rcases c with ⟨k,c⟩
      cases c with
      | eq n =>
        change p k = some n at hc
        have hh := h k
        rw [hc] at hh
        exact hh
      | above n =>
        change Above (p k) n at hc
        cases he : p k with
        | none =>
          have hh := h k
          rw [he] at hh
          exact hh n
        | some m =>
          have hh := h k
          rw [he] at hh
          obtain ⟨K,hK⟩ : Eventually (fun i => s i k = some m) := hh
          exact ⟨K,fun i hi => by
            change Above (s i k) n
            rw [hK i hi,← he]; exact hc⟩
      | neq n =>
        change p k ≠ some n at hc
        cases he : p k with
        | none =>
          have hh := h k
          rw [he] at hh
          obtain ⟨K,hK⟩ : Eventually (fun i => Above (s i k) n) := hh n
          exact ⟨K,fun i hi he => by
            have ht := hK i hi
            change Above (s i k) n at ht
            change s i k = some n at he
            rw [he] at ht
            exact Nat.lt_irrefl _ ht⟩
        | some m =>
          have hh := h k
          rw [he] at hh
          obtain ⟨K,hK⟩ : Eventually (fun i => s i k = some m) := hh
          exact ⟨K,fun i hi => by
            change s i k ≠ some n
            rw [hK i hi,← he]; exact hc⟩
    obtain ⟨K,hK⟩ := hcE
    refine ⟨max K M,fun i hi d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hK i (by omega)
    · exact hM i (by omega) d hd

-- All leaves of an entire full subgrid can be localized to a finite
-- neighborhood of the marker, and the original markers are preserved.
theorem localize {X : Type} {d : Nat} (F : X → Branch) (T : MarkedTree X d)
    (hT : T.Good F) (N : Neighborhood) (hN : Admits N (T.root F)) :
    ∃ U : MarkedTree X d, MarkedPrunes T U ∧
      ∀ x : Fin d → Nat, Admits N (asMarker (F (U.erase.eval x))) := by
  induction T with
  | leaf x => exact ⟨.leaf x,.leaf x,fun _ => hN⟩
  | @node d p T ih =>
    obtain ⟨hchildren,hconv⟩ := hT
    obtain ⟨K,hK⟩ := admits_eventually hconv hN
    have hex : ∀ i, ∃ U : MarkedTree X d, MarkedPrunes (T (K+i)) U ∧
      ∀ x : Fin d → Nat, Admits N (asMarker (F (U.erase.eval x))) :=
      fun i => ih (K+i) (hchildren _) (hK _ (by omega))
    let U := fun i => Classical.choose (hex i)
    have hU := fun i => Classical.choose_spec (hex i)
    exact ⟨.node p U,.node (fun i => K+i) (fun i j h => Nat.add_lt_add_left h K) (fun i => (hU i).1),
      fun x => (hU (x 0)).2 (fun i => x i.succ)⟩

-- Pruned leaves are genuine leaves of the original tree, with their
-- coordinate first difference unchanged.
theorem RawPrunes.embed {X : Type} {d : Nat} {T U : RawTree X d}
    (h : RawPrunes T U) :
    ∃ E : (Fin d → Nat) → (Fin d → Nat),
      (∀ x, T.eval (E x) = U.eval x) ∧
      ∀ x y i, FinFirstDiff x y i → FinFirstDiff (E x) (E y) i := by
  induction h with
  | leaf x => exact ⟨id,fun _ => rfl,fun _ _ _ h => h⟩
  | @node d T U f hf h ih =>
    let E := fun i => Classical.choose (ih i)
    have hE := fun i => Classical.choose_spec (ih i)
    let P : (Fin (d+1) → Nat) → Fin (d+1) → Nat := fun x =>
      Fin.cases (f (x 0)) (E (x 0) (fun i => x i.succ))
    refine ⟨P,fun x => ?_,fun x y i hi => ?_⟩
    · exact (hE (x 0)).1 (fun i => x i.succ)
    · revert hi
      refine Fin.cases ?_ (fun j => ?_) i
      · intro hi
        have hn : x 0 ≠ y 0 := hi.1
        refine ⟨?_,fun k hk => False.elim (Fin.not_lt_zero k hk)⟩
        change f (x 0) ≠ f (y 0)
        exact fun he => hn (by
          rcases Nat.lt_trichotomy (x 0) (y 0) with hh | hh | hh
          · have := hf _ _ hh; omega
          · exact hh
          · have := hf _ _ hh; omega)
      · intro hi
        have he : x 0 = y 0 := hi.2 0 (by rw [Fin.lt_def,Fin.val_zero,Fin.val_succ]; omega)
        have hdiff : FinFirstDiff (fun k => x k.succ) (fun k => y k.succ) j :=
          ⟨hi.1,fun k hk => hi.2 k.succ (Fin.succ_lt_succ_iff.mpr hk)⟩
        have h' := (hE (x 0)).2 _ _ j hdiff
        refine ⟨?_,fun k hk => ?_⟩
        · change E (x 0) (fun k => x k.succ) j ≠ E (y 0) (fun k => y k.succ) j
          rw [← he]; exact h'.1
        · revert hk
          refine Fin.cases ?_ (fun l => ?_) k
          · intro _; exact congrArg f he
          · intro hk
            change E (x 0) (fun k => x k.succ) l = E (y 0) (fun k => y k.succ) l
            rw [← he]
            exact h'.2 l (Fin.succ_lt_succ_iff.mp hk)

theorem pruned_grid {X : Type} {d : Nat} {T U : RawTree X d} (h : RawPrunes T U)
    (g : X → Branch) {r : Fin d → Nat}
    (hg : FinGrid r (fun x => g (T.eval x))) :
    FinGrid r (fun x => g (U.eval x)) := by
  obtain ⟨E,hE,hsep⟩ := h.embed
  intro x y i hi
  exact (by simpa only [hE] using hg (E x) (E y) i (hsep x y i hi))

#print axioms marking_exists
#print axioms localize
#print axioms pruned_grid
end Chromatic
