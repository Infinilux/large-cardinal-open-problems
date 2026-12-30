import Cores.TwoLifts

/-!
# Conditional composition of the Woodin-limit argument

The conclusion is the endpoint of Theorem 4.2. Q5.4 as printed in
arXiv:1710.05743v4 refers to 4.1. See the accompanying scope note.
-/
namespace WSC
open Std
universe u
variable {O : Type u} [LE O] [LT O] [IsLinearOrder O] [LawfulOrderLT O]

/-- The remaining two obligations at a singular limit prefix. -/
structure SingularStep (τ : O) (goal : Prop) where
  I : Type u
  r : O
  t : I → O
  below : ∀ i, t i < τ
  cof : ∀ a, a < τ → ∃ i, a < t i
  initial : ∀ a, a < τ → ∀ g, Into r g a → BoundedBelow r g a
  short : ∀ g : I → O, (∀ i, g i < r) → ∃ b, b < r ∧ ∀ i, g i < b
  names : Traces I O τ r
  /-- The other regulars and cardinal powers are covered by the
  chain condition, distributive tails, and ordinary nice name counts. -/
  finish : (∀ f, Into r f τ → BoundedBelow r f τ) →
    (∃ code : Sub O τ → {n : O // n < r}, ∀ A B, code A = code B → A = B) → goal

structure Arithmetic (W : World O) (d : O) where
  good : O → Prop
  stage : ∀ τ, τ ≤ d → (∀ a, a < τ → good a) → good τ ∨ Nonempty (SingularStep τ (good τ))
  final : good d → W.gch

variable {V W Z : World O} {d : O}

theorem arithmetic (wf : WellFounded (α := O) (· < ·)) (D : Arithmetic W d) :
    ∀ τ, τ ≤ d → D.good τ := by
  intro τ
  induction τ using wf.induction with
  | h τ ih =>
    intro h
    rcases D.stage τ h (fun a ha => ih a ha (le_trans (le_of_lt ha) h)) with ok|ex
    · exact ok
    obtain ⟨A⟩ := ex
    exact A.finish (successor_regular A.t A.below A.cof A.initial A.short) (trace_count A.names)

/-- The target is the *pair* (trivial forcing name, k⁺), not zero.
Its second component produces a nonreflecting set at k⁺⁺. -/
structure Barrier (R : Rule O (SC V d) d) (W : World O) (f : O → R.X) (k : O) where
  ρ : O
  low : ρ < k
  η : O
  large : k < η
  below : η < d
  reg : R.reg η
  pair : R.X
  small : R.small η pair
  nz : pair ≠ R.zero
  active : Prop
  append : R.predicts k f η pair → pair ≠ R.zero → active
  survives : Prop
  tail : active → survives
  nr : O → O → Prop
  /-- Elementarity with the fixed parameters b and ρ. -/
  reflect : survives → ∀ b, b < k → ∃ a σ, b < a ∧ a < σ ∧ σ < k ∧ nr ρ σ
  solovay : ∀ τ σ, ρ < τ → τ < σ → W.compact τ σ → ¬nr ρ σ
  limit : Crisis W k → Above (fun τ => ToDegree W.compact τ k) k

variable {R : Rule O (SC V d) d} {f : O → R.X} {k : O}

theorem isolated_not_wsc (F : Local R f) (hk : Isolated (SC V d) k)
    (B : Barrier R W f k) : ¬Crisis W k := by
  have pred := F.2.2.2 k B.η B.pair hk (le_of_lt B.large) B.below B.reg B.small
  have surv := B.tail (B.append pred B.nz)
  intro wsc
  obtain ⟨τ,hρ,ht,c⟩ := B.limit wsc B.ρ B.low
  obtain ⟨a,σ,h₁,h₂,hs,hn⟩ := B.reflect surv τ ht
  have lt := lt_trans h₁ h₂
  exact B.solovay τ σ hρ lt (c σ lt hs) hn

structure Preparation (R : Rule O (SC V d) d) (f : O → R.X) (W : World O) where
  iteration : Iteration V W d
  arith : Arithmetic W d
  coding : Coding V d (fun a => R.rank (f a))
  rankOK : ∀ k, Cut V d (fun a => R.rank (f a)) k → iteration.rankOK k
  trivial : ∀ k, Above (SC V d) k → iteration.trivial k
  barrier : ∀ k, Isolated (SC V d) k → Barrier R W f k
  /-- Q is the actual residual between k and η in a small presentation. -/
  quotient : O → O → R.X
  eligible : ∀ k η, Isolated (SC V d) k → k < η → Cut V d (fun a => R.rank (f a)) η →
    (∀ a, a < k → R.rank (f a) < k) → (∀ a, a ≤ d → arith.good a) →
    R.reg η ∧ R.small η (quotient k η)
  factor : ∀ k η, Isolated (SC V d) k → k < η → Cut V d (fun a => R.rank (f a)) η →
    R.predicts k f η (quotient k η) →
    ∃ L : Lift W k η, ∀ g, L.first.Lifts g → Nonempty (Directed (L.next g))
  project : ∀ k b η, k < b → b < η → W.superc k η → W.superc k b

theorem survive_first (wf : WellFounded (α := O) (· < ·)) (wd : Woodin V d)
    (cof : Above (SC V d) d) (F : Local R f) (P : Preparation R f W)
    (iso : Isolated (SC V d) k) : SC W d k := by
  refine ⟨iso.1.1,?_⟩
  intro b hb hbd
  obtain ⟨η,gt,cut,_⟩ := points wf wd cof P.coding V.empty hbd
  have hη := lt_trans hb gt
  obtain ⟨reg,small⟩ := P.eligible k η iso hη cut (F.2.2.1 k iso.1.1 iso.1) (arithmetic wf P.arith)
  have pred := F.2.2.2 k η _ iso (le_of_lt hη) cut.1 reg small
  obtain ⟨L,D⟩ := P.factor k η iso hη cut pred
  exact P.project k b η hb gt (first_lift L (fun g hg => Classical.choice (D g hg)))

structure Killing (W Z : World O) (d : O) where
  iteration : Iteration W Z d
  inac : ∀ A k, k < d → StrongTo W A k d → W.inac k
  compose : ∀ A a k, a < k → k < d → StrongTo W A a k →
    StrongTo W A k d → StrongTo W A a d
  rankOK : ∀ k, k < d → W.inac k → iteration.rankOK k
  trivial : ∀ k, k < d → W.inac k → (¬Crisis W k) → iteration.trivial k
  gap : Gap W Z d
  point : gap.approxCover
  clubs : Clubs W Z d
  factor : ∀ k η, k < η → SC W d k → SC W d η → (¬Crisis W k) → (¬Crisis W η) →
    ∃ L : Lift Z k η, ∀ g, L.first.Lifts g → Nonempty (Support (L.next g) η)
  project : ∀ k b η, k < b → b < η → Z.superc k η → Z.superc k b

theorem survive_second {T : O → Prop} (cof : Above T d)
    (ok : ∀ s, T s → SC W d s ∧ ¬Crisis W s) (K : Killing W Z d) (hk : T k) : SC Z d k := by
  obtain ⟨sk,nk⟩ := ok _ hk
  refine ⟨sk.1,?_⟩
  intro b hb hbd
  obtain ⟨η,gt,_,hη⟩ := cof b hbd
  obtain ⟨sη,nη⟩ := ok _ hη
  obtain ⟨L,D⟩ := K.factor k η (lt_trans hb gt) sk sη nk nη
  exact K.project k b η hb gt (second_lift L (fun g hg => Classical.choice (D g hg)))

/-- The image and forcing data are inputs. The unbounded family
surviving *both* steps is the same isolated subset of the ground S. -/
theorem woodin_limit (wf : WellFounded (α := O) (· < ·))
    (gch : V.gch) (wd : Woodin V d) (cof : Above (SC V d) d)
    (F : Local R f) (P : Preparation R f W) (K : Killing W Z d)
    (prop34 : Woodin Z d → Above (SC Z d) d → Crisis Z d) :
    Woodin Z d ∧ Above (SC Z d) d ∧ Crisis Z d ∧ (∀ α, α < d → ¬Crisis Z α) ∧
    ∀ k, Isolated (SC V d) k → SC W d k ∧ ¬Crisis W k ∧ SC Z d k := by
  have wt := prep_woodin wf P.iteration gch wd cof P.coding P.rankOK P.trivial
  have wg := P.arith.final (arithmetic wf P.arith d (le_refl _))
  have wz := kill_woodin wf K.iteration wg wt K.inac K.compose K.rankOK K.trivial
  have family := many_isolated wf cof
  have ok (k) (h : Isolated (SC V d) k) : SC W d k ∧ ¬Crisis W k :=
    ⟨survive_first wf wd cof F P h,isolated_not_wsc F h (P.barrier _ h)⟩
  have endSC (k) (h : Isolated (SC V d) k) := survive_second family ok K h
  have unb : Above (SC Z d) d := by
    intro b hb
    obtain ⟨k,hk,hd,hi⟩ := family b hb
    exact ⟨k,hk,hd,endSC k hi⟩
  exact ⟨wz,unb,prop34 wz unb,none_below K.gap K.point K.clubs,
    fun k h => ⟨(ok k h).1,(ok k h).2,endSC k h⟩⟩

end WSC

namespace WSC
open Std
universe u
variable {O : Type u} [LE O] [LT O] [IsLinearOrder O] [LawfulOrderLT O]
variable {V : World O} {d : O}

/-- Existence version. The two iteration interfaces must be produced
for the recursively chosen f. Neither liftability of the isolated
points nor the absence of new WSCs is an input to this theorem. -/
theorem reduction (R : Rule O (SC V d) d)
    (wf : WellFounded (α := O) (· < ·))
    (gch : V.gch) (wd : Woodin V d) (cof : Above (SC V d) d)
    (images : ∀ f, Rec R f → ∀ k η, Isolated (SC V d) k → k ≤ η → η < d → R.reg η →
      Nonempty (Projections R f k η))
    (constructions : ∀ f, Rec R f → ∃ W Z : World O,
      Nonempty (Preparation R f W) ∧ Nonempty (Killing W Z d) ∧
      (Woodin Z d → Above (SC Z d) d → Crisis Z d)) :
    ∃ f W Z, Local R f ∧ Nonempty (Preparation R f W) ∧ Nonempty (Killing W Z d) ∧
      Woodin Z d ∧ Above (SC Z d) d ∧ Crisis Z d ∧ (∀ α, α < d → ¬Crisis Z α) ∧
      ∀ k, Isolated (SC V d) k → SC W d k ∧ ¬Crisis W k ∧ SC Z d k := by
  obtain ⟨f,F⟩ := local_laver R wf images
  obtain ⟨W,Z,⟨P⟩,⟨K⟩,prop34⟩ := constructions f F.1
  exact ⟨f,W,Z,F,⟨P⟩,⟨K⟩,woodin_limit wf gch wd cof F P K prop34⟩

end WSC
