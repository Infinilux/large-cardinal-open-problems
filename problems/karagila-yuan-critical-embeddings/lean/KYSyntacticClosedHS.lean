import Mathlib.Tactic.FinCases
import KYSyntacticActualEastonFrame

set_option maxHeartbeats 950000
set_option Elab.async false

/-! A portable hereditary-symmetry guard by the least owned child-closed
name domain. The immediate-child inheritance is an actual theorem over
arbitrary first-order membership models, not a hypothesis about generic W. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundNameAction CanonicalDecoder GroundHS
open KYGroundModel.GroundOrbit (relabel realize_relabel)

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def childClosedAt {n : ℕ} (d Q : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (.mem 0 d.succ)
    (Axioms.all (Axioms.imp (childAt 1 0 Q.succ.succ) (.mem 0 d.succ.succ))))

theorem realize_childClosedAt_any {n : ℕ} (d Q : Fin n) (ρ : Fin n → A) :
    realize R (childClosedAt d Q) ρ ↔ ChildClosed R M (ρ Q) (ρ d) := by
  simp only [childClosedAt,Axioms.realize_all,Axioms.realize_imp,realize,realize_childAt_any R M,ChildClosed]
  rfl

def LocalNameOK (a Q groups indices incidence actions zero : A) : Prop :=
  realize R ((rootLabelledAt 0 1).and (uniformSymAt 0 1 2 3 4 5 6))
    (![a,Q,groups,indices,incidence,actions,zero] : Fin 7 → A)

def ClosedHS (a Q groups indices incidence actions zero : A) : Prop :=
  ∃ d, R a d ∧ ChildClosed R M Q d ∧
    ∀ b, R b d → LocalNameOK R b Q groups indices incidence actions zero

theorem closedHS_child {a b Q groups indices incidence actions zero : A}
    (ha : ClosedHS R M a Q groups indices incidence actions zero) (hb : child R M Q b a) :
    ClosedHS R M b Q groups indices incidence actions zero := by
  obtain ⟨d,had,hd,hOK⟩ := ha
  exact ⟨d,hd a had b hb,hd,hOK⟩

def reachIntersectionDef (Q a : A) : InternalZF.Def R
    (fun b => ∀ e, R a e → ChildClosed R M Q e → R b e) where
  n := 2
  formula := Axioms.all (Axioms.imp (.mem 3 0) (Axioms.imp (childClosedAt 0 2) (.mem 1 0)))
  env := ![Q,a]
  exact := fun b => by
    simp only [Axioms.realize_all,Axioms.realize_imp,realize,realize_childClosedAt_any R M]
    rfl

theorem exists_least_childClosed (Q a : A) :
    ∃ d, R a d ∧ ChildClosed R M Q d ∧ ∀ b,
      R b d ↔ ∀ e, R a e → ChildClosed R M Q e → R b e := by
  obtain ⟨B,hB,ha,_⟩ := childCover_of_ZF R M Q a a
  let D := reachIntersectionDef R M Q a
  let d := InternalZF.sep R M B D
  have mem (b : A) : R b d ↔ ∀ e, R a e → ChildClosed R M Q e → R b e :=
    (mem_sep R M B D b).trans ⟨And.right,fun h => ⟨h B ha hB,h⟩⟩
  exact ⟨d,(mem a).2 (fun _ h _ => h),fun b hb c hc =>
    (mem c).2 (fun e hE cl => cl b ((mem b).1 hb e hE cl) c hc),mem⟩

theorem closedHS_iff_every_internal_descendant (a Q groups indices incidence actions zero : A) :
    ClosedHS R M a Q groups indices incidence actions zero ↔
      ∀ b, (∀ e, R a e → ChildClosed R M Q e → R b e) →
        LocalNameOK R b Q groups indices incidence actions zero := by
  constructor
  · rintro ⟨d,ha,hD,ok⟩ b hb
    exact ok b (hb d ha hD)
  · intro H
    obtain ⟨d,ha,hd,mem⟩ := exists_least_childClosed R M Q a
    exact ⟨d,ha,hd,fun b hb => H b ((mem b).1 hb)⟩


#print axioms closedHS_iff_every_internal_descendant
end KaragilaYuan.SyntacticForcingModel.InternalAtomic
