import SeriesRing

namespace TangentCone
open Lean.Grind Std
variable {V R : Type} [Ring R]

theorem boundary_scale (F : List V) (r : R) (f : List V → R) :
    boundaryEval F (fun U => r*f U)=r*boundaryEval F f := by
  induction F generalizing f with
  | nil => simp [boundaryEval,Semiring.mul_zero]
  | cons a F ih =>
    simp only [boundaryEval,ih,Ring.sub_eq_add_neg]
    grind

namespace Generators
variable {e : Nat} (S : Generators e) {s d i : Nat}

def relativeAdd (a b : RelativeCycle s d i S R) : RelativeCycle s d i S R where
  val := fun F => a.val F+b.val F
  support := S.supported_add a.support b.support
  degree := by
    intro F hF; dsimp; rw [a.degree F hF,b.degree F hF]; grind
  closed := by
    intro F
    rw [S.coboundary_add a.support b.support]
    dsimp
    rw [a.closed F,b.closed F]; grind

def relativeScale (r : R) (a : RelativeCycle s d i S R) : RelativeCycle s d i S R where
  val := fun F => r*a.val F
  support := by intro F hF; dsimp; rw [a.support F hF,Semiring.mul_zero]
  degree := by intro F hF; dsimp; rw [a.degree F hF,Semiring.mul_zero]
  closed := by
    intro F
    by_cases hF : S.active s d F
    · rw [S.coboundary_at hF (by intro U hU; dsimp; rw [a.support U hU,Semiring.mul_zero]),
        boundary_scale,← S.coboundary_at hF a.support,a.closed F,Semiring.mul_zero]
    · exact S.coboundary_supported _ _ _ _ hF

theorem relativeExact_scale (r : R) {f : Cochain e R}
    (h : S.RelativeExact (s:=s) (d:=d) f) :
    S.RelativeExact (s:=s) (d:=d) (fun F => r*f F) := by
  obtain ⟨g,hg,he⟩ := h
  have hs : S.supported s d (fun F => r*g F) := by
    intro F hF; dsimp; rw [hg F hF,Semiring.mul_zero]
  refine ⟨_,hs,?_⟩
  funext F
  by_cases hF : S.active s d F
  · rw [S.coboundary_at hF hs,boundary_scale,← S.coboundary_at hF hg,he]
  · rw [S.coboundary_supported _ _ _ _ hF,← he,S.coboundary_supported _ _ _ _ hF]
    grind

theorem relativeAdd_respects (a b c t : RelativeCycle s d i S R)
    (h : S.relativeRel a c) (h' : S.relativeRel b t) :
    S.relativeRel (S.relativeAdd a b) (S.relativeAdd c t) := by
  unfold relativeRel at *
  have hh := S.relativeExact_add h h'
  have he : (fun F => a.val F-c.val F+(b.val F-t.val F))=
      (fun F => (S.relativeAdd a b).val F-(S.relativeAdd c t).val F) := by
    funext F; dsimp [relativeAdd]; grind
  rw [he] at hh
  exact hh

theorem relativeScale_respects (r : R) (a b : RelativeCycle s d i S R)
    (h : S.relativeRel a b) : S.relativeRel (S.relativeScale r a) (S.relativeScale r b) := by
  unfold relativeRel at *
  have hh := S.relativeExact_scale r h
  have he : (fun F => r*(a.val F-b.val F))=
      (fun F => (S.relativeScale r a).val F-(S.relativeScale r b).val F) := by
    funext F; dsimp [relativeScale]; grind
  rw [he] at hh
  exact hh

def ordinaryAdd (a b : OrdinaryCycle s d i S R) : OrdinaryCycle s d i S R where
  val :=
    ⟨fun F => a.val.base F+b.val.base F,fun F => a.val.cone F+b.val.cone F,
      fun F hF => by dsimp; rw [a.val.base_support F hF,b.val.base_support F hF]; grind,
      fun F hF => by dsimp; rw [a.val.cone_support F hF,b.val.cone_support F hF]; grind⟩
  base_degree := by intro F hF; dsimp; rw [a.base_degree F hF,b.base_degree F hF]; grind
  cone_degree := by intro F hF; dsimp; rw [a.cone_degree F hF,b.cone_degree F hF]; grind
  closed := by
    constructor
    · intro F hF
      change boundaryEval F (fun U => a.val.base U+b.val.base U)=0
      rw [boundaryEval_add,a.closed.1 F hF,b.closed.1 F hF]; grind
    · intro F hF
      change a.val.base F+b.val.base F-boundaryEval F (fun U => a.val.cone U+b.val.cone U)=0
      rw [boundaryEval_add]
      have h := a.closed.2 F hF
      have h' := b.closed.2 F hF
      grind

def ordinaryScale (r : R) (a : OrdinaryCycle s d i S R) : OrdinaryCycle s d i S R where
  val :=
    ⟨fun F => r*a.val.base F,fun F => r*a.val.cone F,
      fun F hF => by dsimp; rw [a.val.base_support F hF,Semiring.mul_zero],
      fun F hF => by dsimp; rw [a.val.cone_support F hF,Semiring.mul_zero]⟩
  base_degree := by intro F hF; dsimp; rw [a.base_degree F hF,Semiring.mul_zero]
  cone_degree := by intro F hF; dsimp; rw [a.cone_degree F hF,Semiring.mul_zero]
  closed := by
    constructor
    · intro F hF
      change boundaryEval F (fun U => r*a.val.base U)=0
      rw [boundary_scale,a.closed.1 F hF,Semiring.mul_zero]
    · intro F hF
      change r*a.val.base F-boundaryEval F (fun U => r*a.val.cone U)=0
      rw [boundary_scale]
      have h := a.closed.2 F hF
      grind

theorem relativeCycle_ext {a b : RelativeCycle s d i S R} (h : a.val=b.val) : a=b := by
  cases a; cases b; cases h; rfl

theorem project_add (a b : OrdinaryCycle s d i S R) :
    S.cycleProject (S.ordinaryAdd a b)=S.relativeAdd (S.cycleProject a) (S.cycleProject b) := by
  apply S.relativeCycle_ext
  funext F
  change S.deltaMask s d (fun U => a.val.base U+b.val.base U-
    boundaryEval U (fun W => a.val.cone W+b.val.cone W)) F =
    S.toRelative a.val F+S.toRelative b.val F
  unfold toRelative deltaMask
  split <;> rename_i hF
  · simp only [boundaryEval_add]; grind
  · grind

theorem project_scale (r : R) (a : OrdinaryCycle s d i S R) :
    S.cycleProject (S.ordinaryScale r a)=S.relativeScale r (S.cycleProject a) := by
  apply S.relativeCycle_ext
  funext F
  change S.deltaMask s d (fun U => r*a.val.base U-boundaryEval U (fun W => r*a.val.cone W)) F =
    r*S.toRelative a.val F
  unfold toRelative deltaMask
  split
  · dsimp; rw [boundary_scale]; grind
  · grind

def relativeHAdd (a b : RelativeH s d i S R) : RelativeH s d i S R :=
  Quotient.liftOn₂ a b (fun a b => Quotient.mk _ (S.relativeAdd a b))
    (fun a b c t h h' => Quotient.sound (S.relativeAdd_respects a b c t h h'))

def relativeHScale (r : R) : RelativeH s d i S R → RelativeH s d i S R :=
  Quotient.lift (fun a => Quotient.mk _ (S.relativeScale r a))
    (fun a b h => Quotient.sound (S.relativeScale_respects r a b h))

noncomputable def ordinaryHAdd (a b : OrdinaryH s d i S R) : OrdinaryH s d i S R :=
  Quotient.liftOn₂ a b (fun a b => Quotient.mk _ (S.ordinaryAdd a b)) (by
    intro a b c t h h'
    apply Quotient.sound
    apply (S.ordinaryRel_iff _ _).mpr
    rw [S.project_add,S.project_add]
    exact S.relativeAdd_respects _ _ _ _ ((S.ordinaryRel_iff _ _).mp h) ((S.ordinaryRel_iff _ _).mp h'))

noncomputable def ordinaryHScale (r : R) : OrdinaryH s d i S R → OrdinaryH s d i S R :=
  Quotient.lift (fun a => Quotient.mk _ (S.ordinaryScale r a)) (by
    intro a b h
    apply Quotient.sound
    apply (S.ordinaryRel_iff _ _).mpr
    rw [S.project_scale,S.project_scale]
    exact S.relativeScale_respects r _ _ ((S.ordinaryRel_iff _ _).mp h))

/-- The inverse cohomology comparison is linear for the actual quotient
addition and coefficient scaling, not only a bijection of sets. -/
theorem projectH_linear (r : R) (a b : OrdinaryH s d i S R) :
    S.projectH (S.ordinaryHAdd a b)=S.relativeHAdd (S.projectH a) (S.projectH b) ∧
    S.projectH (S.ordinaryHScale r a)=S.relativeHScale r (S.projectH a) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  constructor
  · change Quotient.mk _ (S.cycleProject (S.ordinaryAdd a b))=
      Quotient.mk _ (S.relativeAdd (S.cycleProject a) (S.cycleProject b))
    rw [S.project_add]
  · change Quotient.mk _ (S.cycleProject (S.ordinaryScale r a))=
      Quotient.mk _ (S.relativeScale r (S.cycleProject a))
    rw [S.project_scale]

#print axioms projectH_linear
end Generators
end TangentCone
