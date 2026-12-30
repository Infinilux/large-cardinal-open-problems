import Chains

namespace VertexDowker
open Lean.Grind

abbrev V4 := Fin 4

def cycleDistance (a b : V4) : Nat :=
  if a = b then 0 else if (a.val+2)%4 = b.val then 2 else 1

def cycleEdge (a b : V4) : Prop := cycleDistance a b = 1

theorem cycleDistance_symm : ∀ a b : V4, cycleDistance a b = cycleDistance b a := by decide

theorem cycleDistance_eq_zero : ∀ a b : V4, cycleDistance a b = 0 ↔ a = b := by decide

theorem cycleDistance_triangle : ∀ a b c : V4,
    cycleDistance a c ≤ cycleDistance a b + cycleDistance b c := by decide

theorem cycle_edges_exact : ∀ a b : V4, cycleEdge a b ↔
    ((a.val+1)%4 = b.val ∨ (b.val+1)%4 = a.val) := by unfold cycleEdge; decide

inductive WalkLength : V4 → V4 → Nat → Prop where
  | nil (a : V4) : WalkLength a a 0
  | step {a b c : V4} {n : Nat} : cycleEdge a b → WalkLength b c n → WalkLength a c (n+1)

theorem walk_lower {a b : V4} {n : Nat} (h : WalkLength a b n) :
    cycleDistance a b ≤ n := by
  induction h with
  | nil a => simp [cycleDistance]
  | @step a b c n hE hP ih =>
    have ht := cycleDistance_triangle a b c
    change cycleDistance a b = 1 at hE
    rw [hE] at ht
    omega

theorem cycle_connected_shortest (a b : V4) : WalkLength a b (cycleDistance a b) := by
  have h : ∀ a b : V4, a = b ∨ cycleEdge a b ∨
      (cycleDistance a b = 2 ∧ ∃ c, cycleEdge a c ∧ cycleEdge c b) := by unfold cycleEdge; decide
  rcases h a b with he | he | ⟨hd,c,hac,hcb⟩
  · subst b; rw [(cycleDistance_eq_zero a a).mpr rfl]; exact WalkLength.nil a
  · rw [show cycleDistance a b = 1 from he]; exact .step he (.nil b)
  · rw [hd]; exact .step hac (.step hcb (.nil b))

def DowkerEdge4 (r : Nat) (L : V4 → Prop) (a b : V4) : Prop :=
  L a ∧ L b ∧ ∃ w : V4, cycleDistance w a ≤ r ∧ cycleDistance w b ≤ r

def DowkerTriangle4 (r : Nat) (L : V4 → Prop) (a b c : V4) : Prop :=
  L a ∧ L b ∧ L c ∧ ∃ w : V4,
    cycleDistance w a ≤ r ∧ cycleDistance w b ≤ r ∧ cycleDistance w c ≤ r

def RipsEdge4 (r : Nat) (a b : V4) : Prop := cycleDistance a b ≤ r

def RipsTriangle4 (r : Nat) (a b c : V4) : Prop :=
  RipsEdge4 r a b ∧ RipsEdge4 r a c ∧ RipsEdge4 r b c

theorem triple_has_witness : ∀ a b c : V4, ∃ w : V4,
    cycleDistance w a ≤ 1 ∧ cycleDistance w b ≤ 1 ∧ cycleDistance w c ≤ 1 := by decide

theorem zero_radius_edge {L : V4 → Prop} {a b : V4}
    (h : DowkerEdge4 0 L a b) : a = b := by
  obtain ⟨_,_,w,hw,hw'⟩ := h
  exact ((cycleDistance_eq_zero w a).mp (by omega)).symm.trans
    ((cycleDistance_eq_zero w b).mp (by omega))

theorem loops_zero {V C : Type} [DecidableEq V] [IntModule C] {z : Chain V C}
    (h : ∀ e ∈ z, e.src = e.dst) : ∀ x y, eval z x y = 0 := by
  intro x y
  unfold eval
  rw [← sumBy_zero (C := C) z]
  apply sumBy_congr
  intro e he
  simp [edgeEval,h e he,AddCommGroup.sub_self]

-- All distinct real filtration scales of the integer-valued vertex
-- metric are represented by the natural threshold r.
theorem dowker_four_cycle_H1_zero {C : Type} [IntModule C] (r : Nat) (L : V4 → Prop) :
    H1Zero (C := C) (DowkerEdge4 r L) (DowkerTriangle4 r L) := by
  intro z hE hz
  by_cases hr : r = 0
  · subst r
    exact ⟨[],by simp [FacesIn],fun x y => loops_zero (fun e he => zero_radius_edge (hE e he)) x y⟩
  · cases z with
    | nil => exact ⟨[],by simp [FacesIn],fun _ _ => rfl⟩
    | cons e z =>
      have hp := (hE e (by simp)).1
      apply cone_bounds e.src hz
      intro w hw
      have h := hE w hw
      obtain ⟨a,ha,hb,hc⟩ := triple_has_witness e.src w.src w.dst
      exact ⟨hp,h.1,h.2.1,a,by omega,by omega,by omega⟩

theorem rips_one_triangle_degenerate : ∀ a b c : V4, RipsTriangle4 1 a b c →
    a = b ∨ b = c ∨ a = c := by unfold RipsTriangle4 RipsEdge4; decide

theorem degenerate_triangle_zero {V C : Type} [DecidableEq V] [IntModule C]
    (t : Triangle V C) (h : t.a = t.b ∨ t.b = t.c ∨ t.a = t.c) :
    ∀ x y, eval (triangleBoundary t) x y = 0 := by
  rcases t with ⟨a,b,c,k⟩
  rcases h with h | h | h <;> simp only at h
  · subst b
    intro x y
    simp only [eval,triangleBoundary,sumBy,edgeEval]
    grind
  · subst c
    intro x y
    simp only [eval,triangleBoundary,sumBy,edgeEval]
    grind
  · subst c
    intro x y
    simp only [eval,triangleBoundary,sumBy,edgeEval]
    grind

theorem rips_one_boundary_zero {C : Type} [IntModule C]
    {w : Faces V4 C} (hw : FacesIn (RipsTriangle4 1) w) :
    ∀ x y, eval (faceBoundary w) x y = 0 := by
  intro x y
  unfold eval faceBoundary
  rw [sumBy_flatMap,← sumBy_zero (C := C) w]
  exact sumBy_congr (fun t ht => degenerate_triangle_zero t
    (rips_one_triangle_degenerate t.a t.b t.c (hw t ht)) x y)

def C4chain {C : Type} (k : C) : Chain V4 C :=
  [⟨0,1,k⟩,⟨1,2,k⟩,⟨2,3,k⟩,⟨3,0,k⟩]

theorem C4cycle {C : Type} [IntModule C] (k : C) : Cycle (C4chain k) := by
  intro x
  have h : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide +revert
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [C4chain,boundary,sumBy,vertexEval] <;> grind

theorem C4edges {C : Type} (k : C) : EdgesIn (RipsEdge4 1) (C4chain k) := by
  intro e he
  simp only [C4chain,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [RipsEdge4,cycleDistance] <;> change (if ((3:Nat)+2)%4=0 then 2 else 1) ≤ 1 <;> rw [ite_eq_right (by decide : ¬ ((3:Nat)+2)%4=0)] <;> exact Nat.le_refl _

theorem rips_four_cycle_nonzero_H1 {C : Type} [IntModule C] {k : C} (hk : k ≠ 0) :
    ¬ H1Zero (C := C) (RipsEdge4 1) (RipsTriangle4 1) := by
  intro h
  obtain ⟨w,hw,hEq⟩ := h (C4chain k) (C4edges _) (C4cycle _)
  have h := hEq 0 1
  rw [rips_one_boundary_zero hw] at h
  simp [C4chain,eval,sumBy,edgeEval] at h
  grind

#print axioms cycle_connected_shortest
#print axioms dowker_four_cycle_H1_zero
#print axioms rips_four_cycle_nonzero_H1
end VertexDowker
