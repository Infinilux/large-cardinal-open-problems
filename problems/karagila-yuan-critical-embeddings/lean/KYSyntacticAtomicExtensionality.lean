import KYSyntacticAtomicFoundation
import KYStandardBasicAxioms

/-! Equality replacement through the fixed standard forcing compiler, and
Extensionality for the exact native name pool, not an assumed object law. -/
namespace KaragilaYuan.SyntacticForcingModel
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYForcingNames.Atomic (GenericOver)
open Set

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false

universe u v
variable {P : Type u} {H : Type v} [Preorder P] (B : Frame P H)

theorem force_respect_env {n : ℕ} (φ : Formula n) (p : P) {ρ σ : Fin n → H}
    (h : ∀ i, B.eqF p (ρ i) (σ i)) : Force B φ p ρ ↔ Force B φ p σ := by
  induction φ generalizing p with
  | eq i j =>
    exact ⟨fun he => B.eqTrans (B.eqTrans (B.eqSymm (h i)) he) (h j),
      fun he => B.eqTrans (B.eqTrans (h i) he) (B.eqSymm (h j))⟩
  | mem i j =>
    exact ⟨B.memRespect (h i) (h j), B.memRespect (B.eqSymm (h i)) (B.eqSymm (h j))⟩
  | and φ ψ hf hg => exact (hf p h).and (hg p h)
  | not ψ ih =>
    constructor <;> intro hs q hq hq' <;> apply hs q hq
    · exact (ih q (fun i => B.eqMono hq (h i))).2 hq'
    · exact (ih q (fun i => B.eqMono hq (h i))).1 hq'
  | ex ψ ih =>
    have ext (q) (hq : q ≤ p) (x : H) (i : Fin _) :
        B.eqF q (extend x ρ i) (extend x σ i) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact B.eqRefl q x
      · exact B.eqMono hq (h j)
    constructor <;> intro hs q hq <;> obtain ⟨r,hr,x,hrx⟩ := hs q hq
    · exact ⟨r,hr,x,(ih r (ext r (hr.trans hq) x)).1 hrx⟩
    · exact ⟨r,hr,x,(ih r (ext r (hr.trans hq) x)).2 hrx⟩

theorem force_respect_first {n : ℕ} (φ : Formula (n+1)) (p : P)
    (ρ : Fin n → H) {x y : H} (e : B.eqF p x y) :
    Force B φ p (extend x ρ) ↔ Force B φ p (extend y ρ) :=
  force_respect_env B φ p (fun i => Fin.cases e (fun j => B.eqRefl p (ρ j)) i)

end KaragilaYuan.SyntacticForcingModel

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic
set_option linter.style.haveILetI false
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax InternalFoundation
open KYForcingNames.Atomic (GenericOver)
open Set
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {k : ℕ} (hs : Formula (k+5)) (Q : A) (Z : Tags (A:=A)) (η : Fin k → A)
variable (cov : ChildCover R M Q)
local notation "S" => (codeLanguage hs)
local notation "V" => (codeValues Q Z η)
local notation "Laws" => (code_laws R M hs Q Z η cov)
local notation "P" => (Cond R S V)
local notation "H" => (HSCode R S V)
local notation "B" => (codeFrame R S V Laws)

theorem actual_generic_extensionality (closed : DescClosed R M hs Q Z η) (F : Set P)
    (hF : @GenericOver P (codePreorder R S V Laws) (@obligations P H (codePreorder R S V Laws) B) F) :
    letI := codePreorder R S V Laws
    realize (genericMem B F hF) Axioms.axExtensionality Axioms.emptyEnv := by
  letI := codePreorder R S V Laws
  let ee := code_eq R M hs Q Z η
  let mm := code_mem R M hs Q Z η
  let ll := code_below R hs Q Z η
  apply (Axioms.realize_axExtensionality _).2
  intro a b
  refine Quotient.inductionOn₂ a b (fun a b same => ?_)
  by_contra he
  have hNe : ¬ eventualEq B F a b := fun h => he ((classOf_eq B F hF a b).2 h)
  obtain ⟨p,hp,hapart⟩ := not_eq_decided B F hF hNe
  have hw : Force B (.ex apartMembers) p (twoNames a b) := by
    intro q hqp
    have hneq : ¬ Atom R M Q Z q.val a.val b.val Z.eq :=
      fun h => hapart q hqp ((ee q a b).2 h)
    obtain ⟨s,hs,hsq,x,hchild,h⟩ := atom_apart R M Q Z cov q.property hneq
    let s' : P := ⟨s,hs⟩
    let x' : H := ⟨x,hchild.elim (closed a x) (closed b x)⟩
    refine ⟨s',(ll s' q).2 hsq,x',?_⟩
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · apply force_disj_of_left B
      exact ⟨(mm s' x' a).2 h1,fun r hr h => h2 r.val r.property ((ll r s').1 hr) ((mm r x' b).1 h)⟩
    · apply force_disj_of_right B
      exact ⟨(mm s' x' b).2 h1,fun r hr h => h2 r.val r.property ((ll r s').1 hr) ((mm r x' a).1 h)⟩
  obtain ⟨x,hx⟩ := (truth B F hF (.ex apartMembers) (twoNames a b)).1 ⟨p,hp,hw⟩
  rcases (Axioms.realize_disj _ _ _ _).1 hx with h | h
  · exact h.2 ((same x).1 h.1)
  · exact h.2 ((same x).2 h.1)

theorem actual_force_extensionality [Countable A] (closed : DescClosed R M hs Q Z η) (p : P) :
    letI := codePreorder R S V Laws
    Force B Axioms.axExtensionality p Fin.elim0 := by
  letI := codePreorder R S V Laws
  letI : Countable P := Subtype.val_injective.countable
  letI : Countable H := Subtype.val_injective.countable
  apply (force_iff_all_generic_realize B (code_atomicRegular R M Q Z cov hs η)
    Axioms.axExtensionality p Fin.elim0).2
  intro F hF _
  have he : (classOf B F hF ∘ Fin.elim0) = (Axioms.emptyEnv : Fin 0 → GenericModel B F hF) :=
    Subsingleton.elim _ _
  rw [he]
  exact actual_generic_extensionality R M hs Q Z η cov closed F hF

theorem native_force_extensionality [Countable A] (Q groups indices incidence actions : A)
    (p : Cond R nativeLanguage (nativeValues R M Q groups indices incidence actions)) :
    let d := nativeValues R M Q groups indices incidence actions
    let laws := native_code_laws R M Q groups indices incidence actions
    letI := codePreorder R nativeLanguage d laws
    Force (codeFrame R nativeLanguage d laws) Axioms.axExtensionality p Fin.elim0 :=
  actual_force_extensionality R M nativeHSGuard Q (canonicalTags R M)
    ![groups,indices,incidence,actions,InternalOmega.zero R M] (childCover_of_ZF R M Q)
    (native_HSCode_child R M Q groups indices incidence actions) p

#print axioms native_force_extensionality
#print axioms KaragilaYuan.SyntacticForcingModel.force_respect_env
end KaragilaYuan.SyntacticForcingModel.InternalAtomic
