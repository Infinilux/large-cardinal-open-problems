import TorusDoubleGrowth

set_option autoImplicit false
namespace ParityOrientation.TorusCoordinates
open Insertion

private theorem ordered_base {q L : Nat} {r : Fin 3} {l : List Vertex} {hole : Nat}
    (hc : code hole = (L,r))
    (hp : l.Perm (residual q [0,hole]))
    (hn : l.Nodup) (hh : l.head? = some evenRoot)
    (hlegal : Legal (Adj q) evenPattern [] l) :
    OrderedHoles q (L,r) l := by
  refine ⟨⟨hn,?_⟩,hh,hlegal⟩
  intro x
  have h := hp.mem_iff (a := x)
  have h0 : code 0 = evenHole := rfl
  simpa [residual, List.mem_filter, mem_vertices, hc, h0] using h

private theorem assess_cut (a : Nat) (e t : List Vertex)
    (hA : t.all (fun v => v.1 != a) = true)
    (hB : e.all (fun v => v.1 != a+1) = true)
    (he : (List.finRange 3).all (fun r =>
      e.countP (fun v => side a v == some (false,r)) == 1) = true) :
    CutGood a e t := by
  refine ⟨?_,?_,?_⟩
  · rw [avoidColumns]
    exact fun v hv => by simpa using List.all_eq_true.mp hA v hv
  · rw [avoidColumns]
    exact fun v hv => by simpa using List.all_eq_true.mp hB v hv
  · rintro ⟨b,r⟩
    cases b
    · exact beq_iff_eq.mp (List.all_eq_true.mp he r (List.mem_finRange r))
    · apply List.countP_eq_zero.mpr
      intro v hv
      have hh : v.1 ≠ a+1 := by simpa using List.all_eq_true.mp hB v hv
      simp [side,hh]

private theorem odd12Different_ordered : OrderedHoles 3 (1,1) odd12Different :=
  ordered_base (by decide +kernel) odd12Different_perm (by decide +kernel) (by decide +kernel)
    (check_gives_legal (by decide +kernel))

private theorem odd14Different_ordered : OrderedHoles 5 (1,1) odd14Different :=
  ordered_base (by decide +kernel) odd14Different_perm (by decide +kernel) (by decide +kernel)
    (check_gives_legal (by decide +kernel))

private theorem odd32Same_ordered : OrderedHoles 5 (3,0) odd32Same :=
  ordered_base (by decide +kernel) odd32Same_perm (by decide +kernel) (by decide +kernel)
    (check_gives_legal (by decide +kernel))

private theorem odd32Different_ordered : OrderedHoles 5 (3,1) odd32Different :=
  ordered_base (by decide +kernel) odd32Different_perm (by decide +kernel) (by decide +kernel)
    (check_gives_legal (by decide +kernel))

private theorem odd34Same_ordered : OrderedHoles 7 (3,0) odd34Same :=
  ordered_base (by decide +kernel) odd34Same_perm (by decide +kernel) (by decide +kernel)
    (check_gives_legal (by decide +kernel))

private theorem odd34Same_nested : Nested 1 4 odd34Same := by
  refine ⟨(([1, 2, 11, 10, 12] : List Nat).map code),(([21, 31, 32, 22, 20, 41, 40, 42] : List Nat).map code),(([50, 61, 51, 52, 62, 60] : List Nat).map code),rfl,?_,?_⟩
  all_goals
    apply assess_cut
    all_goals decide +kernel

private theorem odd34Different_ordered : OrderedHoles 7 (3,1) odd34Different :=
  ordered_base (by decide +kernel) odd34Different_perm (by decide +kernel) (by decide +kernel)
    (check_gives_legal (by decide +kernel))

private theorem odd34Different_nested : Nested 1 4 odd34Different := by
  refine ⟨(([1, 2, 11, 10, 12] : List Nat).map code),(([20, 30, 32, 22, 21, 40, 41, 42] : List Nat).map code),(([50, 61, 51, 52, 62, 60] : List Nat).map code),rfl,?_,?_⟩
  all_goals
    apply assess_cut
    all_goals decide +kernel

def LeftReady (L R : Nat) (r : Fin 3) : Prop :=
  ∃ l, OrderedHoles (L+R) (L,r) l ∧ SplitAt 1 l

def RightReady (L R : Nat) (r : Fin 3) : Prop :=
  ∃ l, OrderedHoles (L+R) (L,r) l ∧ SplitAt (L+1) l

def BothReady (L R : Nat) (r : Fin 3) : Prop :=
  ∃ l, OrderedHoles (L+R) (L,r) l ∧ Nested 1 (L+1) l

theorem left_step {L R : Nat} {r : Fin 3} (hL : 3 ≤ L) (hR : 2 ≤ R)
    (h : LeftReady L R r) : LeftReady (L+2) R r := by
  obtain ⟨l,ho,e,t,rfl,ha,hb,he⟩ := h
  have hf := extend_ordered_holes (by omega) (by omega) ⟨ha,hb,he⟩ ho
  have hloc : relocate 1 (Sum.inl (L,r)) = (L+2,r) := by
    simp [relocate,show ¬L ≤ 1 by omega]
  rw [hloc,show L+R+2 = (L+2)+R by omega] at hf
  have ht := repeat_insertion ha hb he
  exact ⟨_,hf,_,_,extend_split _ _ _,ht.1,ht.2.1,ht.2.2⟩

theorem right_step {L R : Nat} {r : Fin 3} (hL : 1 ≤ L) (hR : 4 ≤ R)
    (h : RightReady L R r) : RightReady L (R+2) r := by
  obtain ⟨l,ho,e,t,rfl,ha,hb,he⟩ := h
  have hf := extend_ordered_holes (by omega) (by omega) ⟨ha,hb,he⟩ ho
  have hloc : relocate (L+1) (Sum.inl (L,r)) = (L,r) := by simp [relocate]
  rw [hloc,show L+R+2 = L+(R+2) by omega] at hf
  have ht := repeat_insertion ha hb he
  exact ⟨_,hf,_,_,extend_split _ _ _,ht.1,ht.2.1,ht.2.2⟩

theorem nested_right_step {L R : Nat} {r : Fin 3} (hL : 3 ≤ L) (hR : 4 ≤ R)
    (h : BothReady L R r) : BothReady L (R+2) r := by
  obtain ⟨l,ho,e,m,t,rfl,hleft,hright⟩ := h
  have hf := extend_ordered_holes (by omega) (by omega) hright ho
  have hloc : relocate (L+1) (Sum.inl (L,r)) = (L,r) := by simp [relocate]
  rw [hloc,show L+R+2 = L+(R+2) by omega] at hf
  exact ⟨_,hf,grow_nested (by omega) hleft hright⟩

theorem left_of_both {L R : Nat} {r : Fin 3} (h : BothReady L R r) :
    LeftReady L R r := by
  obtain ⟨l,ho,e,m,t,rfl,hleft,_⟩ := h
  exact ⟨_,ho,e,m++t,List.append_assoc _ _ _,hleft.1,hleft.2.1,hleft.2.2⟩

theorem leftReady_two {r : Fin 3} (hr : r = 0 ∨ r = 1) : LeftReady 3 2 r := by
  rcases hr with rfl|rfl
  · exact ⟨_,odd32Same_ordered,odd32Same_split1⟩
  · exact ⟨_,odd32Different_ordered,odd32Different_split1⟩

theorem rightReady_one (n : Nat) : RightReady 1 (4+2*n) 1 := by
  induction n with
  | zero => exact ⟨_,odd14Different_ordered,odd14Different_split2⟩
  | succ n ih =>
    have h := right_step (by omega) (by omega) ih
    rwa [show 4+2*n+2 = 4+2*(n+1) by omega] at h

theorem bothReady_three (n : Nat) {r : Fin 3} (hr : r = 0 ∨ r = 1) :
    BothReady 3 (4+2*n) r := by
  induction n with
  | zero =>
    rcases hr with rfl|rfl
    · exact ⟨_,odd34Same_ordered,odd34Same_nested⟩
    · exact ⟨_,odd34Different_ordered,odd34Different_nested⟩
  | succ n ih =>
    have h := nested_right_step (by omega) (by omega) ih
    rwa [show 4+2*n+2 = 4+2*(n+1) by omega] at h

theorem leftReady_all (n : Nat) {R : Nat} {r : Fin 3}
    (hR : 2 ≤ R) (heven : R%2 = 0) (hr : r = 0 ∨ r = 1) :
    LeftReady (3+2*n) R r := by
  induction n with
  | zero =>
    by_cases h : R=2
    · subst R
      exact leftReady_two hr
    · have he : R = 4+2*((R-4)/2) := by omega
      rw [he]
      exact left_of_both (bothReady_three _ hr)
  | succ n ih =>
    have h := left_step (by omega) hR ih
    rwa [show 3+2*n+2 = 3+2*(n+1) by omega] at h

/-- Both arc lengths are now quantified: the left arc is odd, the right
arc even, and the only excluded short adjacent pattern is row 0 at L=1. -/
theorem normalized_double_dual {L R : Nat} {r : Fin 3}
    (hL : L%2 = 1) (hR : R%2 = 0) (hR₀ : 2 ≤ R)
    (hr : r = 0 ∨ r = 1) (hnear : L=1 → r=1) :
    ∃ l, TwoHoleOrder (L+R) evenHole (L,r) l ∧ Dual (Adj (L+R)) l := by
  by_cases h : L=1
  · have hr := hnear h
    subst L
    subst r
    by_cases ht : R=2
    · subst R
      exact ⟨_,odd12Different_ordered.1,ordered_holes_dual odd12Different_ordered⟩
    · have he : R = 4+2*((R-4)/2) := by omega
      have hh : RightReady 1 R 1 := by rw [he]; exact rightReady_one _
      obtain ⟨l,ho,_⟩ := hh
      exact ⟨l,ho.1,ordered_holes_dual ho⟩
  · have he : L = 3+2*((L-3)/2) := by omega
    have hh : LeftReady L R r := by rw [he]; exact leftReady_all _ hR₀ hR hr
    obtain ⟨l,ho,_⟩ := hh
    exact ⟨l,ho.1,ordered_holes_dual ho⟩

#print axioms normalized_double_dual
end ParityOrientation.TorusCoordinates
