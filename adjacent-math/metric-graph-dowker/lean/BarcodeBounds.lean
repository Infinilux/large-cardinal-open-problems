import PersistenceBound
import FourCycle

namespace VertexDowker
open Lean.Grind Std

-- A positive-length interval in a barcode has a nonzero class surviving
-- from any scale in the interval to any later scale still in the interval.
-- These predicates record exactly that defining lifespan property.
noncomputable def scaleMax {R : Type} [LE R] (a b : R) : R := by
  classical
  exact if a ≤ b then b else a

structure Bar (R : Type) [Field R] [LE R] [LT R] where
  birth : R
  death : R
  nonneg : 0 ≤ birth
  positive : birth < death

def diagCost {R : Type} [Field R] [LE R] [LT R] (b : Bar R) : R := (b.death-b.birth)/2

variable {V C R : Type} [DecidableEq V] [IntModule C]
variable [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def RipsBar (G : MetricGraph V R) (b : Bar R) : Prop :=
  ∀ r, b.birth ≤ r → r < b.death →
    ∃ z : Chain V C, EdgesIn (RipsE G r) z ∧ Cycle z ∧ ¬ Bounds (RipsT G r) z

def DowkerBar (G : MetricGraph V R) (L : V → Prop) (b : Bar R) : Prop :=
  ∀ r s, b.birth ≤ r → r ≤ s → s < b.death →
    ∃ z : Chain V C, EdgesIn (DowkerE G r L) z ∧ Cycle z ∧ ¬ Bounds (DowkerT G s L) z

theorem rips_bar_death (G : MetricGraph V R) (B : CycleBasis G C) {b : Bar R}
    (h : RipsBar (C := C) G b) : b.death ≤ B.maxLength/2 := by
  apply Classical.byContradiction
  intro hn
  let r := scaleMax b.birth (B.maxLength/2)
  have hr1 : b.birth ≤ r := by
    dsimp [r]; rw [scaleMax]; split <;> grind
  have hr2 : B.maxLength/2 ≤ r := by
    dsimp [r]; rw [scaleMax]; split <;> grind
  have hr3 : r < b.death := by
    dsimp [r]; rw [scaleMax]; have := b.positive; split <;> grind
  obtain ⟨z,hE,hc,hnB⟩ := h r hr1 hr3
  exact hnB (rips_H1_zero G B r hr2 z hE hc)

theorem dowker_bar_death (G : MetricGraph V R) (B : CycleBasis G C)
    (vertices : List V) (hN : vertices.Nodup) (hAll : ∀ x, x ∈ vertices)
    {L : V → Prop} {eps : R} (P : Sample V G L eps) (heps : 0 ≤ eps)
    {b : Bar R} (h : DowkerBar (C := C) G L b) :
    b.death ≤ scaleMax b.birth (B.maxLength/2)+eps := by
  apply Classical.byContradiction
  intro hn
  let s := scaleMax b.birth (B.maxLength/2)+eps
  have h1 : b.birth+eps ≤ s := by
    dsimp [s]; rw [scaleMax]; split <;> grind
  have h2 : B.maxLength/2+eps ≤ s := by
    dsimp [s]; rw [scaleMax]; split <;> grind
  have h3 : b.birth ≤ s := by grind
  have h4 : s < b.death := by change ¬ b.death ≤ s at hn; grind
  obtain ⟨z,hE,hc,hnB⟩ := h b.birth s (IsPreorder.le_refl _) h3 h4
  exact hnB (dowker_zero_map G B vertices hN hAll P h1 h2 z hE hc)

-- Diagonal matching, i.e. matching every off-diagonal persistence point
-- to a diagonal copy, is an admissible bottleneck matching. Its cost for
-- each interval is exactly half the interval length.
def AllDiagonalAtMost (D E : List (Bar R)) (r : R) : Prop :=
  (∀ b ∈ D, diagCost b ≤ r) ∧ (∀ b ∈ E, diagCost b ≤ r)

theorem bottleneck_diagonal_bound (G : MetricGraph V R) (B : CycleBasis G C)
    (vertices : List V) (hN : vertices.Nodup) (hAll : ∀ x, x ∈ vertices)
    {L : V → Prop} {eps : R} (P : Sample V G L eps) (heps : 0 ≤ eps)
    (RD D : List (Bar R)) (hR : ∀ b ∈ RD, RipsBar (C := C) G b)
    (hD : ∀ b ∈ D, DowkerBar (C := C) G L b) :
    AllDiagonalAtMost RD D (B.maxLength/4+eps/2) := by
  constructor
  · intro b hb
    have h := rips_bar_death G B (hR b hb)
    have hn := b.nonneg
    unfold diagCost
    grind
  · intro b hb
    have h := dowker_bar_death G B vertices hN hAll P heps (hD b hb)
    have hn := b.nonneg
    have hM := B.nonneg
    unfold diagCost
    rw [scaleMax] at h
    split at h <;> grind

def DowkerBar4 (L : V4 → Prop) (birth death : Nat) : Prop :=
  birth < death ∧ ∀ r s, birth ≤ r → r ≤ s → s < death →
    ∃ z : Chain V4 C, EdgesIn (DowkerEdge4 r L) z ∧ Cycle z ∧
      ¬ Bounds (DowkerTriangle4 s L) z

-- No positive-length first interval at all, for any landmark choice.
-- Integer distances imply these are all distinct filtration complexes.
theorem four_cycle_no_first_bar (L : V4 → Prop) (birth death : Nat) :
    ¬ DowkerBar4 (C := C) L birth death := by
  rintro ⟨hb,h⟩
  obtain ⟨z,hE,hC,hn⟩ := h birth birth (Nat.le_refl _) (Nat.le_refl _) hb
  exact hn (dowker_four_cycle_H1_zero birth L z hE hC)


def cycleDistanceScale (R : Type) [Field R] (a b : V4) : R :=
  if a = b then 0 else if (a.val+2)%4 = b.val then 2 else 1

def DowkerEdgeScale (r : R) (L : V4 → Prop) (a b : V4) : Prop :=
  L a ∧ L b ∧ ∃ w, cycleDistanceScale R w a ≤ r ∧ cycleDistanceScale R w b ≤ r

def DowkerTriangleScale (r : R) (L : V4 → Prop) (a b c : V4) : Prop :=
  L a ∧ L b ∧ L c ∧ ∃ w,
    cycleDistanceScale R w a ≤ r ∧ cycleDistanceScale R w b ≤ r ∧ cycleDistanceScale R w c ≤ r

theorem distScale_le_one {a b : V4} (h : cycleDistance a b ≤ 1) :
    cycleDistanceScale R a b ≤ 1 := by
  by_cases he : a = b
  · simp [cycleDistanceScale,he]
    grind
  · by_cases hh : (a.val+2)%4 = b.val
    · simp [cycleDistance,he,hh] at h
    · simp [cycleDistanceScale,he,hh]

theorem dowker_four_cycle_all_scales (r : R) (L : V4 → Prop) :
    H1Zero (C := C) (DowkerEdgeScale r L) (DowkerTriangleScale r L) := by
  intro z hE hz
  by_cases hr : r < 1
  · have hloop : ∀ e ∈ z, e.src = e.dst := by
      intro e he
      obtain ⟨_,_,w,ha,hb⟩ := hE e he
      have heq : ∀ a, cycleDistanceScale R w a ≤ r → w = a := by
        intro a h
        apply Classical.byContradiction
        intro hh
        unfold cycleDistanceScale at h
        rw [ite_eq_right hh] at h
        split at h <;> grind
      exact (heq _ ha).symm.trans (heq _ hb)
    exact ⟨[],by simp [FacesIn],fun x y => loops_zero hloop x y⟩
  · cases z with
    | nil => exact ⟨[],by simp [FacesIn],fun _ _ => rfl⟩
    | cons e z =>
      have hp := (hE e (by simp)).1
      apply cone_bounds e.src hz
      intro w hw
      obtain ⟨a,ha,hb,hc⟩ := triple_has_witness e.src w.src w.dst
      have h1 := distScale_le_one (R := R) ha
      have h2 := distScale_le_one (R := R) hb
      have h3 := distScale_le_one (R := R) hc
      exact ⟨hp,(hE w hw).1,(hE w hw).2.1,a,by grind,by grind,by grind⟩

#print axioms dowker_four_cycle_all_scales
#print axioms four_cycle_no_first_bar
#print axioms bottleneck_diagonal_bound
end VertexDowker
