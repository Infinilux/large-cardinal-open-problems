import Mathlib.Tactic.FinCases
import KYSyntacticAtomicFrame
import KYSyntacticInternalTransitiveBound
import KYUniformGroundHS
import KYGlobalUltrapowerSentence

set_option linter.style.haveILetI false

/-! The actual native symmetric forcing frame over any membership model
of ZF. Every rank table gets its child-closed domain from the source's
true ZF transitive-bound theorem, and the literal atomic tags are source
objects 0, 1 and 2. The HS guard is precisely the prior Easton guard. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic
open InternalLos InternalFoundation InternalZF
open KYGroundModel ZFSyntax GroundNameAction
open KYGroundModel.GlobalUltrapowerSentence (PhiKY)

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem childCover_of_ZF (Q : A) : ChildCover R M Q := by
  intro a b
  obtain ⟨d,ha,hb,tr⟩ := InternalOmega.exists_common_transitive_bound R M a b
  refine ⟨d,?_,ha,hb⟩
  intro a ha b e
  obtain ⟨p,q,hpa,hqp,hbq⟩ := child_path3 R M e
  exact tr hbq (tr hqp (tr hpa ha))

noncomputable def canonicalTags : Tags (A:=A) := by
  let z := InternalOmega.zero R M
  let o := InternalOmega.succ R M z
  let t := InternalOmega.succ R M o
  have hzo : R z o := (InternalOmega.mem_succ R M _ _).2 (.inl rfl)
  have hot : R o t := (InternalOmega.mem_succ R M _ _).2 (.inl rfl)
  have hzt : R z t := (InternalOmega.mem_succ R M _ _).2 (.inr hzo)
  exact ⟨z,o,t,fun e => InternalOmega.not_self R M o (e ▸ hzo),
    fun e => InternalOmega.not_self R M t (e ▸ hzt),
    fun e => InternalOmega.not_self R M t (e ▸ hot)⟩

/-- Packed inputs: the name, actual condition set, three recursion tags,
the exact group/index/incidence/action tables, and the internal empty set. -/
def nativeHSGuard : Formula 10 :=
  admittedHSAt 0 1 5 6 7 8 9

def nativeLanguage : CodeLanguage 9 := codeLanguage nativeHSGuard

noncomputable def nativeValues (Q groups indices incidence actions : A) : Fin 9 → A :=
  codeValues Q (canonicalTags R M) ![groups,indices,incidence,actions,InternalOmega.zero R M]

theorem native_code_laws (Q groups indices incidence actions : A) :
    CodeLaws R nativeLanguage (nativeValues R M Q groups indices incidence actions) :=
  code_laws R M nativeHSGuard Q (canonicalTags R M)
    ![groups,indices,incidence,actions,InternalOmega.zero R M] (childCover_of_ZF R M Q)

theorem native_condition_complete (Q groups indices incidence actions : A)
    (p : Cond R nativeLanguage (nativeValues R M Q groups indices incidence actions)) :
    R p.val Q := p.property

def nativeForcePhi (normal : Bool := false) : Formula 10 :=
  compile nativeLanguage (PhiKY normal) 0 Fin.elim0 Fin.succ

theorem native_forcePhi_exact (Q groups indices incidence actions : A)
    (p : Cond R nativeLanguage (nativeValues R M Q groups indices incidence actions))
    (normal : Bool) :
    let d := nativeValues R M Q groups indices incidence actions
    let laws := native_code_laws R M Q groups indices incidence actions
    realize R (nativeForcePhi normal) (extend p.val d) ↔
      @Force (Cond R nativeLanguage d) (HSCode R nativeLanguage d)
        (codePreorder R nativeLanguage d laws) (codeFrame R nativeLanguage d laws)
        0 (PhiKY normal) p Fin.elim0 :=
  compile_correct R nativeLanguage (nativeValues R M Q groups indices incidence actions)
    (native_code_laws R M Q groups indices incidence actions) (PhiKY normal) 0 Fin.elim0
      Fin.succ (extend p.val (nativeValues R M Q groups indices incidence actions))
      rfl p rfl Fin.elim0 (fun i => i.elim0)

#print axioms childCover_of_ZF
#print axioms native_code_laws
#print axioms native_forcePhi_exact
end KaragilaYuan.SyntacticForcingModel.InternalAtomic
