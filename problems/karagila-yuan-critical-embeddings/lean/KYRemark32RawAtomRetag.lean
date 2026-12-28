import KYSyntacticAtomicFrame
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
open InternalLos InternalZF
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 150000
noncomputable section
universe u
theorem raw_eq_retag {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {k : ℕ}
    (hs : Formula (k+5)) (Q : A) (Z : Tags (A:=A)) (src dst : Fin k → A)
    (p : Cond R (codeLanguage hs) (codeValues Q Z src))
    (a b : HSCode R (codeLanguage hs) (codeValues Q Z src))
    (j : Cond R (codeLanguage hs) (codeValues Q Z dst))
    (x y : HSCode R (codeLanguage hs) (codeValues Q Z dst))
    (hj : j.val = p.val) (hx : x.val = a.val) (hy : y.val = b.val) :
    EqAtom R (codeLanguage hs) (codeValues Q Z dst) j x y ↔
      EqAtom R (codeLanguage hs) (codeValues Q Z src) p a b := by
  rw [code_eq R M hs Q Z dst j x y, code_eq R M hs Q Z src p a b, hj, hx, hy]

theorem raw_mem_retag {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {k : ℕ}
    (hs : Formula (k+5)) (Q : A) (Z : Tags (A:=A)) (src dst : Fin k → A)
    (p : Cond R (codeLanguage hs) (codeValues Q Z src))
    (a b : HSCode R (codeLanguage hs) (codeValues Q Z src))
    (j : Cond R (codeLanguage hs) (codeValues Q Z dst))
    (x y : HSCode R (codeLanguage hs) (codeValues Q Z dst))
    (hj : j.val = p.val) (hx : x.val = a.val) (hy : y.val = b.val) :
    MemAtom R (codeLanguage hs) (codeValues Q Z dst) j x y ↔
      MemAtom R (codeLanguage hs) (codeValues Q Z src) p a b := by
  rw [code_mem R M hs Q Z dst j x y, code_mem R M hs Q Z src p a b, hj, hx, hy]

#print axioms raw_eq_retag
#print axioms raw_mem_retag
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
