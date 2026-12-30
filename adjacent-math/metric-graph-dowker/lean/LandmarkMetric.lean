import LandmarkRealization
import FourCycle

namespace VertexDowker
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
variable {V : Type} [DecidableEq V]

def MetricRelation (G : MetricGraph V R) (scale : R) (W : V → Prop) (w l : V) : Prop :=
  W w ∧ G.dist l w ≤ scale

def CrossNear (G : MetricGraph V R) (delta : R) (L L' : V → Prop) : Prop :=
  ∀ v, L v → ∃ u, L' u ∧ G.dist u v ≤ delta

def Gap (G : MetricGraph V R) (scale delta : R) (W L L' : V → Prop) : Prop :=
  ∀ w u, W w → (L u ∨ L' u) → G.dist u w ≤ scale+delta → G.dist u w ≤ scale

def Net (G : MetricGraph V R) (eps : R) (L : V → Prop) : Prop :=
  (∀ v, ∃ u, L u ∧ G.dist u v ≤ eps) ∧
  (∀ u v, L u → L v → u ≠ v → eps < G.dist u v)

noncomputable def nearMap (G : MetricGraph V R) (delta : R) (L L' : V → Prop)
    (hNear : CrossNear G delta L L') (v : V) : V := by
  classical
  exact if h : L v then Classical.choose (hNear v h) else v

omit [DecidableEq V] in
theorem nearMap_spec (G : MetricGraph V R) (delta : R) (L L' : V → Prop)
    (hNear : CrossNear G delta L L') {v : V} (hv : L v) :
    L' (nearMap G delta L L' hNear v) ∧ G.dist (nearMap G delta L L' hNear v) v ≤ delta := by
  unfold nearMap
  rw [dite_eq_left hv]
  exact Classical.choose_spec (hNear v hv)

omit [DecidableEq V] in
theorem gap_witness_map (G : MetricGraph V R) {scale delta : R} {W L L' : V → Prop}
    (hNear : CrossNear G delta L L') (hGap : Gap G scale delta W L L') :
    WitnessMap L L' (MetricRelation G scale W) (MetricRelation G scale W)
      (nearMap G delta L L' hNear) := by
  intro w v hv hw
  obtain ⟨hu,hd⟩ := nearMap_spec G delta L L' hNear hv
  refine ⟨hu,hw.1,hGap w _ hw.1 (Or.inr hu) ?_⟩
  have ht := G.triangle (nearMap G delta L L' hNear v) v w
  have hb := hw.2
  grind

omit [DecidableEq V] in
theorem gap_symm {G : MetricGraph V R} {scale delta : R} {W L L' : V → Prop}
    (h : Gap G scale delta W L L') : Gap G scale delta W L' L :=
  fun w v hw hv hd => h w v hw hv.symm hd

-- Checkable fixed-scale gap criterion from the paper proof.
noncomputable def metric_gap_homotopy_equivalence (F : FiniteVertices V) (G : MetricGraph V R)
    {scale delta : R} {W L L' : V → Prop}
    (h1 : CrossNear G delta L L') (h2 : CrossNear G delta L' L)
    (hgap : Gap G scale delta W L L') :
    ControlledHomotopyEquiv (R := R) F L L' (MetricRelation G scale W) (MetricRelation G scale W) :=
  witness_homotopy_equivalence F _ _ (gap_witness_map G h1 hgap)
    (gap_witness_map G h2 (gap_symm hgap))

noncomputable def same_net_gap_equivalence (F : FiniteVertices V) (G : MetricGraph V R)
    {scale eps : R} {W L L' : V → Prop} (hL : Net G eps L) (hL' : Net G eps L')
    (hgap : Gap G scale eps W L L') :
    ControlledHomotopyEquiv (R := R) F L L' (MetricRelation G scale W) (MetricRelation G scale W) :=
  metric_gap_homotopy_equivalence F G (fun v _ => hL'.1 v) (fun v _ => hL.1 v) hgap

abbrev V6 := Fin 6

def cycle6Distance (a b : V6) : Nat :=
  min ((a.val+6-b.val)%6) ((b.val+6-a.val)%6)

def cycle6edge (a b : V6) : Prop := cycle6Distance a b = 1

def L6 (a : V6) : Prop := a = 0 ∨ a = 3
def L6' (a : V6) : Prop := a = 0 ∨ a = 2 ∨ a = 4

def NatNet6 (L : V6 → Prop) : Prop :=
  (∀ v, ∃ u, L u ∧ cycle6Distance u v ≤ 1) ∧
    (∀ u v, L u → L v → u ≠ v → 1 < cycle6Distance u v)

theorem net6_left : NatNet6 L6 := by unfold NatNet6 L6; decide
theorem net6_right : NatNet6 L6' := by unfold NatNet6 L6'; decide

theorem cycle6_triangle : ∀ a b c : V6,
    cycle6Distance a c ≤ cycle6Distance a b + cycle6Distance b c := by decide

def Witness6 (w v : V6) : Prop := cycle6Distance w v ≤ 1

def DowkerE6 (L : V6 → Prop) (a b : V6) : Prop :=
  L a ∧ L b ∧ ∃ w, Witness6 w a ∧ Witness6 w b
def DowkerT6 (L : V6 → Prop) (a b c : V6) : Prop :=
  L a ∧ L b ∧ L c ∧ ∃ w, Witness6 w a ∧ Witness6 w b ∧ Witness6 w c

theorem L6_discrete : ∀ a b : V6, DowkerE6 L6 a b → a = b := by
  unfold DowkerE6 L6 Witness6; decide

theorem L6'_pair : ∀ a b : V6, L6' a → L6' b → ∃ w, Witness6 w a ∧ Witness6 w b := by
  unfold L6' Witness6; decide

theorem L6'_triangle_degenerate : ∀ a b c : V6, DowkerT6 L6' a b c →
    a = b ∨ b = c ∨ a = c := by
  unfold DowkerT6 L6' Witness6; decide

theorem L6_H1_zero {C : Type} [IntModule C] :
    H1Zero (C := C) (DowkerE6 L6) (DowkerT6 L6) := by
  intro z hz _
  exact ⟨[],by simp [FacesIn],fun x y => loops_zero (fun e h => L6_discrete _ _ (hz e h)) x y⟩

def C6landmarkCycle {C : Type} (k : C) : Chain V6 C :=
  [⟨0,2,k⟩,⟨2,4,k⟩,⟨4,0,k⟩]

theorem L6'_cycle {C : Type} [IntModule C] (k : C) : Cycle (C6landmarkCycle k) := by
  intro x
  have h : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by decide +revert
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [C6landmarkCycle,boundary,sumBy,vertexEval] <;> grind

theorem L6'_edges {C : Type} (k : C) : EdgesIn (DowkerE6 L6') (C6landmarkCycle k) := by
  intro e he
  simp only [C6landmarkCycle,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · change DowkerE6 L6' 0 2; unfold DowkerE6 L6' Witness6; decide
  · change DowkerE6 L6' 2 4; unfold DowkerE6 L6' Witness6; decide
  · change DowkerE6 L6' 4 0; unfold DowkerE6 L6' Witness6; decide

theorem L6'_H1_nonzero {C : Type} [IntModule C] {k : C} (hk : k ≠ 0) :
    ¬ H1Zero (C := C) (DowkerE6 L6') (DowkerT6 L6') := by
  intro h
  obtain ⟨w,hw,hE⟩ := h _ (L6'_edges k) (L6'_cycle k)
  have hzero : eval (faceBoundary w) 0 2 = 0 := by
    unfold eval faceBoundary
    rw [sumBy_flatMap,← sumBy_zero (C := C) w]
    exact sumBy_congr (fun t ht => degenerate_triangle_zero t
      (L6'_triangle_degenerate _ _ _ (hw t ht)) 0 2)
  have hh := hE 0 2
  rw [hzero] at hh
  simp [C6landmarkCycle,eval,sumBy,edgeEval] at hh
  grind


inductive Walk6 : V6 → V6 → Nat → Prop where
  | nil (a : V6) : Walk6 a a 0
  | step {a b c : V6} {n : Nat} : cycle6edge a b → Walk6 b c n → Walk6 a c (n+1)

def reach6 (a b : V6) : Nat → Bool
  | 0 => decide (a = b)
  | n+1 => (List.finRange 6).any (fun c => decide (cycle6Distance a c = 1) && reach6 c b n)

theorem reach6_sound {a b : V6} {n : Nat} (h : reach6 a b n = true) : Walk6 a b n := by
  induction n generalizing a b with
  | zero =>
    simp [reach6] at h
    subst b; exact Walk6.nil a
  | succ n ih =>
    simp only [reach6,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨c,_,hc,hr⟩ := h
    exact .step hc (ih hr)

theorem cycle6_shortest (a b : V6) : Walk6 a b (cycle6Distance a b) := by
  have h : ∀ a b : V6, reach6 a b (cycle6Distance a b) = true := by decide
  exact reach6_sound (h a b)

theorem cycle6_walk_lower {a b : V6} {n : Nat} (h : Walk6 a b n) :
    cycle6Distance a b ≤ n := by
  induction h with
  | nil a =>
    have h : ∀ a : V6, cycle6Distance a a = 0 := by decide
    rw [h]
    exact Nat.le_refl _
  | @step a b c n hE hP ih =>
    have ht := cycle6_triangle a b c
    change cycle6Distance a b = 1 at hE
    rw [hE] at ht
    omega

#print axioms same_net_gap_equivalence
#print axioms cycle6_shortest
#print axioms L6_H1_zero
#print axioms L6'_H1_nonzero
end VertexDowker
