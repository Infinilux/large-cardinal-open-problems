import WhiskerLink
import Mathlib.Tactic.SplitIfs

namespace WhiskerMatching

inductive CoreWalk : Orig → Orig → Prop
  | refl (a : Orig) : CoreWalk a a
  | tail {a b c : Orig} : CoreWalk a b → coreAdj b c → CoreWalk a c

theorem CoreWalk.trans (p : CoreWalk a b) (q : CoreWalk b c) : CoreWalk a c := by
  induction q with
  | refl => exact p
  | tail _ h ih => exact .tail ih h

theorem CoreWalk.symm (p : CoreWalk a b) : CoreWalk b a := by
  induction p with
  | refl => exact .refl _
  | tail _ h ih => exact (CoreWalk.tail (.refl _) ((core.adj_comm _ _).mp h)).trans ih

private theorem walk_from_zero (a : Orig) : CoreWalk 0 a := by
  fin_cases a
  · exact .refl _
  · exact .tail (.refl _) (by decide)
  · exact .tail (.refl _) (by decide)
  · exact .tail (.refl _) (by decide)
  · exact .tail (b := 3) (.tail (.refl _) (by decide)) (by decide)
  · exact .tail (b := 3) (.tail (.refl _) (by decide)) (by decide)

theorem core_connected (a b : Orig) : CoreWalk a b :=
  (walk_from_zero a).symm.trans (walk_from_zero b)

def rank (v : Orig) : Nat :=
  match v.val with
  | 0 => 4 | 1 => 0 | 2 => 1 | 3 => 5 | 4 => 2 | _ => 3

/-- The later neighbors of each vertex in the order b,c,e,f,a,d form a clique. -/
theorem core_peo : ∀ u a b : Orig,
    coreAdj u a → coreAdj u b → a ≠ b → rank u ≤ rank a → rank u ≤ rank b → coreAdj a b := by
  decide

def next (i : Fin n) : Fin n :=
  if h : i.val+1 < n then ⟨i.val+1,h⟩ else ⟨0,by omega⟩

def prev (i : Fin n) : Fin n :=
  if i.val=0 then ⟨n-1,by have := i.isLt; omega⟩ else ⟨i.val-1,by have := i.isLt; omega⟩

theorem next_val (i : Fin n) : (next i).val = if i.val+1 < n then i.val+1 else 0 := by
  unfold next
  split <;> rfl

theorem prev_val (i : Fin n) : (prev i).val = if i.val=0 then n-1 else i.val-1 := by
  unfold prev
  split <;> rfl

theorem next_prev (i : Fin n) : next (prev i) = i := by
  apply Fin.ext
  simp only [next_val,prev_val]
  split_ifs <;> omega

theorem neighbors_distinct (i : Fin n) (hn : 4 ≤ n) : prev i ≠ next i := by
  intro h
  have h' := congrArg Fin.val h
  simp only [prev_val,next_val] at h'
  split_ifs at h' <;> omega

theorem next_ne_self (i : Fin n) (hn : 4 ≤ n) : next i ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  simp only [next_val] at h'
  split_ifs at h' <;> omega

theorem next_next_ne_prev (i : Fin n) (hn : 4 ≤ n) : next (next i) ≠ prev i := by
  intro h
  have h' := congrArg Fin.val h
  simp only [next_val,prev_val] at h'
  split_ifs at h' <;> omega

/-- A semantic chordality statement: every simple cycle of length ≥4
has an edge between two nonconsecutive vertices. -/
def ChordalCore : Prop :=
  ∀ n, 4 ≤ n → ∀ z : Fin n → Orig, Function.Injective z →
    (∀ i, coreAdj (z i) (z (next i))) →
    ∃ i j, i ≠ j ∧ next i ≠ j ∧ next j ≠ i ∧ coreAdj (z i) (z j)

theorem core_chordal : ChordalCore := by
  intro n hn z hz hc
  let R := (Finset.univ : Finset (Fin n)).image fun i => rank (z i)
  have hR : R.Nonempty := ⟨rank (z ⟨0,by omega⟩),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.min'_mem R hR)
  have hm (j : Fin n) : rank (z i) ≤ rank (z j) := by
    rw [hi]
    exact Finset.min'_le R _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have ha : coreAdj (z i) (z (prev i)) := by
    have hp := hc (prev i)
    rw [next_prev] at hp
    exact (core.adj_comm _ _).mp hp
  have hb := hc i
  have hd := neighbors_distinct i hn
  refine ⟨prev i,next i,hd,?_,next_next_ne_prev i hn,?_⟩
  · rw [next_prev]
    exact Ne.symm (next_ne_self i hn)
  · exact core_peo _ _ _ ha hb (fun h => hd (hz h)) (hm _) (hm _)

end WhiskerMatching
