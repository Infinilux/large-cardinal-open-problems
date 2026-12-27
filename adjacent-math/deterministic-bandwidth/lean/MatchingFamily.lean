import MatchingBounds

namespace DeterministicBandwidth

namespace Family

inductive State (q m : Nat) where
  | root : State q m
  | branch : Fin q → State q m
  | tail : Fin (m+1) → State q m

variable {q m : Nat}

def tailTop (m : Nat) : Fin (m+1) := ⟨m,by omega⟩
def tailZero (m : Nat) : Fin (m+1) := ⟨0,by omega⟩
def tailPred (i : Fin (m+1)) : Fin (m+1) := ⟨i.val-1,by have := i.isLt; omega⟩
def zeroLetter {q : Nat} (hq : 0 < q) : Fin q := ⟨0,hq⟩

inductive Edge : State q m → State q m → Prop where
  | first (a : Fin q) : Edge .root (.branch a)
  | second (a : Fin q) : Edge (.branch a) (.tail (tailTop m))
  | countdown {i : Fin (m+1)} : 0 < i.val → Edge (.tail i) (.tail (tailPred i))

def labelStep (a : Fin q) : State q m → Option (State q m)
  | .root => some (.branch a)
  | .branch b => if a = b then some (.tail (tailTop m)) else none
  | .tail i => if a.val = 0 ∧ 0 < i.val then some (.tail (tailPred i)) else none

theorem edge_iff_label (hq : 0 < q) {u v : State q m} :
    Edge u v ↔ ∃ a : Fin q, labelStep a u = some v := by
  constructor
  · intro he
    cases he with
    | first a => exact ⟨a,rfl⟩
    | second a => exact ⟨a,by simp [labelStep]⟩
    | countdown hi => exact ⟨zeroLetter hq,by simp [labelStep,zeroLetter,hi]⟩
  · rintro ⟨a,ha⟩
    cases u with
    | root => cases ha; exact .first _
    | branch b =>
      by_cases h : a = b
      · simp only [labelStep,ite_eq_left h,Option.some.injEq] at ha
        subst v
        exact .second _
      · simp [labelStep,h] at ha
    | tail i =>
      by_cases h : a.val = 0 ∧ 0 < i.val
      · simp only [labelStep,ite_eq_left h,Option.some.injEq] at ha
        subst v
        exact .countdown h.2
      · simp [labelStep,h] at ha

def depth : State q m → Nat
  | .root => 0
  | .branch _ => 1
  | .tail i => m+2-i.val

theorem edge_depth {u v : State q m} (he : Edge u v) : depth v = depth u+1 := by
  cases he with
  | first a => rfl
  | second a => simp [depth,tailTop]
  | @countdown i hi =>
    simp only [depth,tailPred]
    have h := i.isLt
    omega

theorem reach_depth {i : Nat} {v : State q m} (hr : Reach Edge .root i v) : depth v = i := by
  induction hr with
  | zero => rfl
  | succ _ he ih => rw [edge_depth he,ih]

private theorem tail_reachable (hq : 0 < q) (m : Nat) (j : Nat) (hj : j ≤ m) :
    Reach Edge (State.root : State q m) (j+2) (.tail ⟨m-j,by omega⟩) := by
  induction j with
  | zero =>
    exact .succ (.succ .zero (.first (zeroLetter hq))) (.second _)
  | succ j ih =>
    have H := ih (Nat.le_trans (Nat.le_succ _) hj)
    have he : Edge (State.tail (q := q) (m := m) ⟨m-j,by omega⟩)
        (.tail ⟨m-(j+1),by omega⟩) := by
      have hz : 0 < m-j := by omega
      have H := Edge.countdown (q := q) (m := m) (i := ⟨m-j,by omega⟩) hz
      have Hpos : tailPred (⟨m-j,by omega⟩ : Fin (m+1)) =
          (⟨m-(j+1),by omega⟩ : Fin (m+1)) := Fin.ext (by simp only [tailPred]; omega)
      rwa [Hpos] at H
    exact .succ H he

theorem exact_depth_reachable (hq : 0 < q) (v : State q m) :
    Reach Edge .root (depth v) v := by
  cases v with
  | root => exact .zero
  | branch a => exact .succ .zero (.first a)
  | tail i =>
    have hi := i.isLt
    have hl : m-i.val+2 = m+2-i.val := by omega
    have hv : (⟨m-(m-i.val),by omega⟩ : Fin (m+1)) = i := Fin.ext (show m-(m-i.val) = i.val by omega)
    have he := tail_reachable hq m (m-i.val) (by omega)
    simpa only [hl,hv,depth] using he

def branches (q m : Nat) : List (State q m) := (List.finRange q).map .branch
def tails (q m : Nat) : List (State q m) := (List.finRange (m+1)).map .tail
def enum (q m : Nat) : List (State q m) := .root :: branches q m ++ tails q m

private theorem branches_nodup (q m : Nat) : (branches q m).Nodup := by
  unfold branches
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange _)).imp
    (fun hne he => hne (State.branch.inj he))

private theorem tails_nodup (q m : Nat) : (tails q m).Nodup := by
  unfold tails
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange _)).imp
    (fun hne he => hne (State.tail.inj he))

private theorem enum_nodup (q m : Nat) : (enum q m).Nodup := by
  unfold enum
  refine List.nodup_cons.mpr ⟨?_,?_⟩
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨a,_,he⟩ := List.mem_map.mp h
      cases he
    · obtain ⟨a,_,he⟩ := List.mem_map.mp h
      cases he
  · refine List.nodup_append.mpr ⟨branches_nodup q m,tails_nodup q m,?_⟩
    intro x hx y hy he
    obtain ⟨a,_,ha⟩ := List.mem_map.mp hx
    obtain ⟨b,_,hb⟩ := List.mem_map.mp hy
    rw [← ha,← hb] at he
    cases he

private theorem mem_enum (u : State q m) : u ∈ enum q m := by
  unfold enum
  apply List.mem_cons.mpr
  cases u with
  | root => exact Or.inl rfl
  | branch a => exact Or.inr (List.mem_append.mpr (Or.inl
      (List.mem_map.mpr ⟨a,List.mem_finRange _,rfl⟩)))
  | tail i => exact Or.inr (List.mem_append.mpr (Or.inr
      (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)))

def graph (hq : 0 < q) (m : Nat) : DepthGraph (State q m) where
  vertices := enum q m
  nodup := enum_nodup q m
  complete := mem_enum
  adj := Edge
  start := .root
  D := m+2
  positive := by omega
  attainable := by
    refine ⟨.tail (tailZero m),?_⟩
    simpa [depth,tailZero] using exact_depth_reachable hq (.tail (tailZero m) : State q m)
  reachable := fun v => ⟨depth v,exact_depth_reachable hq v⟩
  bounded := by
    intro i v h
    rw [← reach_depth h]
    cases v <;> simp [depth] <;> omega

private theorem graph_layer_depth (hq : 0 < q) {i : Nat} {v : State q m} :
    v ∈ layer (graph hq m) .root i ↔ depth v = i := by
  rw [mem_layer]
  exact ⟨reach_depth,fun he => he ▸ exact_depth_reachable hq v⟩

private theorem same_card {l r : List V} (hl : l.Nodup) (hr : r.Nodup)
    (h : ∀ q, q ∈ l ↔ q ∈ r) : l.length = r.length :=
  Nat.le_antisymm (hl.length_le_of_subset (fun q hq => (h q).mp hq))
    (hr.length_le_of_subset (fun q hq => (h q).mpr hq))

theorem layer_zero (hq : 0 < q) (m : Nat) : h (graph hq m) 0 = 1 := by
  change (layer (graph hq m) .root 0).length = ([.root] : List (State q m)).length
  refine same_card (layer_nodup _ _ _) (by simp) ?_
  intro x
  rw [graph_layer_depth]
  cases x with
  | root => simp [depth]
  | branch a => simp [depth]
  | tail i =>
    have hi := i.isLt
    have hd : m+2-i.val ≠ 0 := by omega
    simp [depth,hd]

theorem layer_one (hq : 0 < q) (m : Nat) : h (graph hq m) 1 = q := by
  have hL : (branches q m).length = q := by simp [branches]
  change (layer (graph hq m) .root 1).length = q
  apply Eq.trans _ hL
  refine same_card (layer_nodup _ _ _) (branches_nodup _ _) ?_
  intro x
  rw [graph_layer_depth]
  cases x with
  | root => simp [depth,branches]
  | branch a => simp [depth,branches]
  | tail i =>
    have hi := i.isLt
    have hd : m+2-i.val ≠ 1 := by omega
    simp [depth,hd,branches]

theorem layer_tail (hq : 0 < q) (m : Nat) {j : Nat} (h1 : 2 ≤ j) (h2 : j ≤ m+2) :
    h (graph hq m) j = 1 := by
  let i : Fin (m+1) := ⟨m+2-j,by omega⟩
  change (layer (graph hq m) .root j).length = ([.tail i] : List (State q m)).length
  refine same_card (layer_nodup _ _ _) (by simp) ?_
  intro x
  rw [graph_layer_depth]
  cases x with
  | root =>
    have hj : j ≠ 0 := by omega
    simp [depth,hj,eq_comm]
  | branch a =>
    have hj : j ≠ 1 := by omega
    simp [depth,hj,eq_comm]
  | tail a =>
    simp only [depth,List.mem_singleton,State.tail.injEq]
    have ha := a.isLt
    constructor
    · intro he
      exact Fin.ext (show a.val = m+2-j by omega)
    · intro he
      subst a
      change m+2-(m+2-j) = j
      omega

theorem family_U (hq : 0 < q) (m : Nat) : U (graph hq m) = q := by
  apply Nat.le_antisymm
  · apply listMax_le
    intro n hn
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
    have hi' : i < m+2 := List.mem_range.mp hi
    by_cases h0 : i = 0
    · subst i
      rw [layer_zero,layer_one]
      omega
    · by_cases h1 : i = 1
      · subst i
        rw [layer_one,layer_tail hq m (by omega) (by omega)]
        omega
      · rw [layer_tail hq m (by omega) (by omega),layer_tail hq m (by omega) (by omega)]
        omega
  · have h : h (graph hq m) 0 + h (graph hq m) 1 - 1 ≤ U (graph hq m) :=
      le_listMax_of_mem (List.mem_map.mpr ⟨0,List.mem_range.mpr (by show 0 < m+2; omega),rfl⟩)
    rw [layer_zero,layer_one] at h
    omega

theorem family_d (hq : 0 < q) (m : Nat) : d (graph hq m) = q := by
  have hl := out_le_d (graph hq m) (State.root : State q m)
  change h (graph hq m) 1 ≤ _ at hl
  rw [layer_one] at hl
  have hu := d_le_U (graph hq m)
  rw [family_U] at hu
  omega

theorem family_matches (hq : 0 < q) (m : Nat) :
    U (graph hq m) = q ∧ B (graph hq m) = q ∧ d (graph hq m) = q := by
  have hu := family_U hq m
  have hd := family_d hq m
  have hb := (matching_iff _).mpr (hu.trans hd.symm)
  exact ⟨hu,hb.symm.trans hu,hd⟩

#print axioms family_matches
#print axioms edge_iff_label

end Family
end DeterministicBandwidth
