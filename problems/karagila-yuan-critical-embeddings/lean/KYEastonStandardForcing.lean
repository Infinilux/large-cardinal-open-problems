import KYStandardGroundForcing
import KYGroundForcingDefinability
import KYGlobalUltrapowerSentence

set_option maxHeartbeats 650000
set_option Elab.async false

/-! The prior Easton ground vocabulary is literally the one in the compiled
concrete forcing: poset membership, coded extension, both ranked atom
queries, and the same hereditary symmetry/name-code query. -/
namespace KaragilaYuan.SyntacticForcingModel
open InternalLos
open KYGroundModel.GroundOrbit (relabel liftRename)
open KYGroundModel.GroundHS (pairMemAt)
open KYGroundModel.GroundAtomic (atomQuery)
open KYGroundModel.GroundNameAction (admittedHSAt)
open KYGroundModel.GlobalUltrapowerSentence (PhiKY)
open KYGroundModel

def eastonCodeLanguage : CodeLanguage 11 where
  condition := .mem 0 1
  below := pairMemAt 3 0 1
  hs := admittedHSAt 0 1 7 8 9 10 11
  eqForce := relabel (fun i : Fin 9 => i.castAdd 5) (atomQuery .equal)
  memForce := relabel (fun i : Fin 9 => i.castAdd 5) (atomQuery .member)

def toConcreteFormula {n : ℕ} : Formula n → KYForcingNames.FirstOrder.Formula n
  | .eq i j => .equal i j
  | .mem i j => .member i j
  | .and a b => .conj (toConcreteFormula a) (toConcreteFormula b)
  | .not a => .neg (toConcreteFormula a)
  | .ex a => .exists_ (toConcreteFormula a)

private theorem relabel_comp {n m r : ℕ} (f : Fin m → Fin r) (g : Fin n → Fin m)
    (φ : Formula n) :
    relabel f (relabel g φ) = relabel (f ∘ g) φ := by
  induction φ generalizing m r with
  | eq => rfl
  | mem => rfl
  | not φ ih => simp only [relabel,ih]
  | and φ ψ ih₁ ih₂ => simp only [relabel,ih₁,ih₂]
  | ex φ ih =>
    simp only [relabel,ih]
    congr 1
    apply congrArg (fun h => relabel h φ)
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

/-- The exact ordinary sentence asserting the empty condition forces the
project's pure positive-plus-negative Φ. We expose the formula, not an
assumption or result that it is forced. -/
def forcePhiGround (normal : Bool := false) : Formula 12 :=
  compile eastonCodeLanguage (PhiKY normal) 0 Fin.elim0 Fin.succ

theorem easton_atoms_literal {m : ℕ} (p a b : Fin m) (vars : Fin 11 → Fin m) :
    eqAt eastonCodeLanguage p a b vars = relabel (![p,a,b,vars 0,vars 1,vars 2,vars 3,vars 4,vars 5])
      (atomQuery .equal) ∧
    memAt eastonCodeLanguage p a b vars = relabel (![p,a,b,vars 0,vars 1,vars 2,vars 3,vars 4,vars 5])
      (atomQuery .member) := by
  have h : extend p (extend a (extend b vars)) ∘ (fun i : Fin 9 => i.castAdd 5) =
      (![p,a,b,vars 0,vars 1,vars 2,vars 3,vars 4,vars 5] : Fin 9 → Fin m) := by
    funext i
    fin_cases i <;> rfl
  simp only [eqAt,memAt,eastonCodeLanguage,relabel_comp,h,and_self]

theorem easton_guards_literal {m : ℕ} (p a b : Fin m) (vars : Fin 11 → Fin m) :
    condAt eastonCodeLanguage p vars = .mem p (vars 0) ∧
    orderAt eastonCodeLanguage p a vars = pairMemAt (vars 1) p a ∧
    hsAt eastonCodeLanguage b vars =
      admittedHSAt b (vars 0) (vars 6) (vars 7) (vars 8) (vars 9) (vars 10) := by
  exact ⟨rfl,rfl,rfl⟩

theorem easton_compile_literal {n m : ℕ} (φ : Formula n) (p : Fin m)
    (env : Fin n → Fin m) (vars : Fin 11 → Fin m) :
    compile eastonCodeLanguage φ p env vars =
      GroundForcing.compile (toConcreteFormula φ) p env vars := by
  induction φ generalizing m with
  | eq i j =>
    exact (easton_atoms_literal p (env i) (env j) vars).1
  | mem i j =>
    exact (easton_atoms_literal p (env i) (env j) vars).2
  | and φ ψ ih₁ ih₂ => simp only [compile,toConcreteFormula,GroundForcing.compile,ih₁,ih₂]
  | not φ ih =>
    simp only [compile,toConcreteFormula,GroundForcing.compile,ih,
      (easton_guards_literal _ 0 0 _).1, (easton_guards_literal _ _ 0 _).2.1]
    rfl
  | ex φ ih =>
    simp only [compile,toConcreteFormula,GroundForcing.compile,ih,
      (easton_guards_literal _ 0 0 _).1, (easton_guards_literal _ _ 0 _).2.1,
      (easton_guards_literal 0 0 _ _).2.2]
    rfl

theorem forcePhiGround_literal (normal : Bool) :
    forcePhiGround normal =
      GroundForcing.compile (toConcreteFormula (PhiKY normal)) 0 Fin.elim0 Fin.succ :=
  easton_compile_literal _ _ _ _

universe u
theorem forcePhiGround_correct {M : Type u} (R : M → M → Prop) (d : Fin 11 → M)
    (laws : CodeLaws R eastonCodeLanguage d) (p : Cond R eastonCodeLanguage d) (normal : Bool) :
    realize R (forcePhiGround normal) (extend p.val d) ↔
      @Force (Cond R eastonCodeLanguage d) (HSCode R eastonCodeLanguage d)
        (codePreorder R eastonCodeLanguage d laws) (codeFrame R eastonCodeLanguage d laws)
        0 (PhiKY normal) p Fin.elim0 :=
  compile_correct R eastonCodeLanguage d laws (PhiKY normal) 0 Fin.elim0
    Fin.succ (extend p.val d) rfl p rfl Fin.elim0 (fun i => i.elim0)

#print axioms easton_compile_literal
#print axioms forcePhiGround_correct
end KaragilaYuan.SyntacticForcingModel
