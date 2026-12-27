import KYTarskiAssignmentBook

namespace KYGroundModel.CriticalClosedBound

open GroundDischarge GroundHS CriticalSentenceParts UltrapowerSentence
  KaragilaYuan.InternalLos
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

/-- Internal closure under every length strictly below the supplied
ordinal θ. For θ=κ⁺ this is the source's closure bound. -/
def closedBelowAt {n} (θ N : Fin n) : Formula n :=
  boundedAll θ (countablyClosedAt 0 N.succ)

include M in
theorem realize_closedBelowAt {n} (θ N : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (closedBelowAt θ N) ρ ↔
      ∀ β : GroundType C, β.val∈(ρ θ).val → ∀ g : GroundType C,
        GraphFunction g.val β.val (ρ N).val → g.val∈(ρ N).val := by
  simp only [closedBelowAt,realize_boundedAll C,realize_countablyClosedAt C M]
  rfl

include M in
theorem countablyClosed_of_closedBelow {n} (ω θ N : Fin n) (ρ : Fin n → GroundType C)
    (hω : (ρ ω).val∈(ρ θ).val) (hθ : realize GroundMem (closedBelowAt θ N) ρ) :
    realize GroundMem (countablyClosedAt ω N) ρ :=
  (realize_countablyClosedAt C M ω N ρ).mpr
    ((realize_closedBelowAt C M θ N ρ).mp hθ (ρ ω) hω)

/-- Relative to the ordered-set size of a set κ, h is the Hartogs
ordinal if h is an ordinal, there is no injection h→κ, and every β<h
injects into κ. For an infinite cardinal κ this is κ⁺, in ZF. -/
def injectsAt {n} (x y : Fin n) : Formula n :=
  .ex (.and (arrowAt 0 x.succ y.succ) (oneToOneAt 0 x.succ y.succ))

def hartogsAt {n} (κ h : Fin n) : Formula n :=
  .and (ordinalAt h) (.and (.not (injectsAt h κ)) (boundedAll h (injectsAt 0 κ.succ)))

def AdmittedInjection (x y : GroundType C) : Prop :=
  ∃ f : GroundType C, GraphFunction f.val x.val y.val ∧
    ∀ a : GroundType C, a.val∈x.val → ∀ b : GroundType C, b.val∈x.val →
      ∀ z : GroundType C, z.val∈y.val →
      (ZFSet.pair a.val z.val∈f.val ∧ ZFSet.pair b.val z.val∈f.val) → a=b

include M in
theorem realize_injectsAt {n} (x y : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (injectsAt x y) ρ ↔ AdmittedInjection C (ρ x) (ρ y) := by
  simp only [injectsAt,AdmittedInjection,oneToOneAt,realize,realize_arrowAt C M,
    realize_boundedAll C,Axioms.realize_imp,realize_pairMemAt C M]
  rfl

include M in
theorem realize_hartogsAt {n} (κ h : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (hartogsAt κ h) ρ ↔ (ρ h).val.IsOrdinal ∧
      ¬ AdmittedInjection C (ρ h) (ρ κ) ∧
      ∀ β : GroundType C, β.val∈(ρ h).val → AdmittedInjection C β (ρ κ) := by
  simp only [hartogsAt,realize,realize_ordinalAt C,realize_injectsAt C M,realize_boundedAll C]
  rfl

end KYGroundModel.CriticalClosedBound
