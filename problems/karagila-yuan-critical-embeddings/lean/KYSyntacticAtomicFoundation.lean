import KYSyntacticAtomSemantic
import KYSyntacticRankedReach

/-! Foundation in the exact arbitrary-model term quotient. The internal
candidate set is separated from an owned child-closed bound. The argument
never asks the external membership relation of the source to be well founded. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open InternalZF InternalTables InternalFoundation
open KYForcingNames.Atomic (GenericOver)
open Set
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 2200000
set_option linter.style.haveILetI false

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

def DescClosed : Prop :=
  ∀ a : H, ∀ x, child R M Q x a.val → realize R hs (extend x V)

private def maybeMember (q : P) (a : H) (x : A) : Prop :=
  realize R hs (extend x V) ∧ ∃ r : P, Extends R S V r q ∧
    realize R (CodeLanguage.memForce S) (extend r.val (extend x (extend a.val V)))

private def maybeMemberDef (q : P) (a : H) : Def R (maybeMember R hs Q Z η q a) where
  n := k+6
  formula :=
    let v (i : Fin (k+4)) : Fin (k+7) := i.succ.succ.succ
    let w (i : Fin (k+4)) : Fin (k+8) := (v i).succ
    (hsAt S 0 v).and (.ex ((condAt S 0 w).and ((orderAt S 0 2 w).and (memAt S 0 1 3 w))))
  env := extend q.val (extend a.val V)
  exact := fun x => by
    simp only [maybeMember,realize,realize_hsAt,realize_condAt,realize_orderAt,realize_memAt]
    refine Iff.rfl.and ?_
    change (∃ r : A, realize R (CodeLanguage.condition S) (extend r V) ∧
      realize R (CodeLanguage.below S) (extend r (extend q.val V)) ∧
      realize R (CodeLanguage.memForce S) (extend r (extend x (extend a.val V)))) ↔
      ∃ r : P, Extends R S V r q ∧
        realize R (CodeLanguage.memForce S) (extend r.val (extend x (extend a.val V)))
    exact ⟨fun ⟨r,hr,h₁,h₂⟩ => ⟨⟨r,hr⟩,h₁,h₂⟩,
      fun ⟨r,h₁,h₂⟩ => ⟨r.val,r.property,h₁,h₂⟩⟩

def minMemberBody : Formula 2 :=
  (Formula.mem 0 1).and (Axioms.all (Axioms.imp (.mem 0 1) (.not (.mem 0 2))))

def someMinMember : Formula 1 := .ex minMemberBody

theorem actual_force_someMinMember (closed : DescClosed R M hs Q Z η) (p : P) (a x : H)
    (hx : MemAtom R S V p x a) :
    letI := codePreorder R S V Laws
    Force B someMinMember p (fun _ => a) := by
  letI := codePreorder R S V Laws
  let ee := code_eq R M hs Q Z η
  let mm := code_mem R M hs Q Z η
  let ll := code_below R hs Q Z η
  let laws := Laws
  obtain ⟨d,hd,ha,_⟩ := cov a.val a.val
  intro q hqp
  let cand := sep R M d (maybeMemberDef R hs Q Z η q a)
  have read (y : A) : R y cand ↔ R y d ∧ maybeMember R hs Q Z η q a y := mem_sep R M _ _ _
  have hsub : sub R cand d := fun y hy => ((read y).1 hy).1
  have hMq : Atom R M Q Z q.val x.val a.val Z.mem := (mm q x a).1 (laws.memMono q p x a hqp hx)
  obtain ⟨s,hs',hsq,r,hr,y,hy,hsr,_⟩ := (atom_membership_unfold R M Q Z cov q.property).1 hMq
    q.val q.property (fun _ h => h)
  let s' : P := ⟨s,hs'⟩
  have hyChild : child R M Q y a.val := ⟨r,hr,hy⟩
  have hyH := closed a y hyChild
  let y' : H := ⟨y,hyH⟩
  have hyA : MemAtom R S V s' y' a :=
    (mm s' y' a).2 (edge_forces_mem R M Q Z cov hr hs' hsr hy)
  have hcand : R y cand := (read y).2 ⟨hd a.val ha y hyChild,hyH,s',(ll s' q).2 hsq,hyA⟩
  obtain ⟨b,hb,hmin⟩ := child_setWF R M Q d cand hsub ⟨y,hcand⟩
  obtain ⟨hbd,hbH,t,htq,htb⟩ := (read b).1 hb
  let b' : H := ⟨b,hbH⟩
  have noBoth (u : P) (hut : u≤t) (v : H)
      (hm₁ : MemAtom R S V u v b') (hm₂ : MemAtom R S V u v a) : False := by
    obtain ⟨s,hs',hsu,r,hr,y,hy,_,he⟩ := (atom_membership_unfold R M Q Z cov u.property).1
      ((mm u v b').1 hm₁) u.val u.property (fun _ h => h)
    let s' : P := ⟨s,hs'⟩
    have hchild : child R M Q y b := ⟨r,hr,hy⟩
    let y' : H := ⟨y,closed b' y hchild⟩
    have hEq : EqAtom R S V s' v y' := (ee s' v y').2 he
    have hM : MemAtom R S V s' y' a :=
      laws.memRespect s' v y' a a hEq (laws.eqRefl s' a)
        (laws.memMono s' u v a ((ll s' u).2 hsu) hm₂)
    have hys : R y cand :=
      (read y).2 ⟨hd b hbd y hchild,y'.property,s',laws.leTrans s' u q ((ll s' u).2 hsu) (laws.leTrans u t q hut htq),hM⟩
    exact hmin y hys hchild
  refine ⟨t,htq,b',htb,?_⟩
  change Force B (Axioms.all (Axioms.imp (.mem 0 1) (.not (.mem 0 2)))) t
    (extend b' (fun _ : Fin 1 => a))
  intro u hut hEx
  obtain ⟨v,hvu,c,hNot⟩ := hEx u le_rfl
  apply hNot v le_rfl
  intro w hwv hPair
  apply hPair.2 w le_rfl
  intro l hlw hlMem
  exact noBoth l (hlw.trans (hwv.trans (hvu.trans hut))) c
    (laws.memMono l w c b' hlw hPair.1) hlMem

theorem actual_generic_foundation (closed : DescClosed R M hs Q Z η) (F : Set P)
    (hF : @GenericOver P (codePreorder R S V Laws) (@obligations P H (codePreorder R S V Laws) B) F) :
    letI := codePreorder R S V Laws
    realize (genericMem B F hF) Axioms.axFoundation Axioms.emptyEnv := by
  letI := codePreorder R S V Laws
  apply (Axioms.realize_axFoundation _).2
  intro a
  refine Quotient.inductionOn a (fun a hne => ?_)
  obtain ⟨x,hx⟩ := hne
  revert hx
  refine Quotient.inductionOn x (fun x hx => ?_)
  have hx' : genericMem B F hF (classOf B F hF x) (classOf B F hF a) := hx
  obtain ⟨p,hp,h⟩ := (class_mem B F hF x a).1 hx'
  have hh := (truth B F hF someMinMember (fun _ : Fin 1 => a)).1
    ⟨p,hp,actual_force_someMinMember R M hs Q Z η cov closed p a x h⟩
  change ∃ b, genericMem B F hF b (classOf B F hF a) ∧
    realize (genericMem B F hF) (Axioms.all (Axioms.imp (.mem 0 1) (.not (.mem 0 2))))
      (extend b (fun _ : Fin 1 => classOf B F hF a)) at hh
  obtain ⟨b,hb,hr⟩ := hh
  exact ⟨b,hb,by
    simp only [Axioms.realize_all,Axioms.realize_imp,realize] at hr
    intro c hc
    exact hr c hc⟩

theorem actual_force_foundation [Countable A] (closed : DescClosed R M hs Q Z η) (p : P) :
    letI := codePreorder R S V Laws
    Force B Axioms.axFoundation p Fin.elim0 := by
  letI := codePreorder R S V Laws
  letI : Countable P := Subtype.val_injective.countable
  letI : Countable H := Subtype.val_injective.countable
  apply (force_iff_all_generic_realize B (code_atomicRegular R M Q Z cov hs η)
    Axioms.axFoundation p Fin.elim0).2
  intro F hF _
  have he : (classOf B F hF ∘ Fin.elim0) = (Axioms.emptyEnv : Fin 0 → GenericModel B F hF) :=
    Subsingleton.elim _ _
  rw [he]
  exact actual_generic_foundation R M hs Q Z η cov closed F hF

theorem native_force_foundation [Countable A] (Q groups indices incidence actions : A)
    (p : Cond R nativeLanguage (nativeValues R M Q groups indices incidence actions)) :
    let d := nativeValues R M Q groups indices incidence actions
    let laws := native_code_laws R M Q groups indices incidence actions
    letI := codePreorder R nativeLanguage d laws
    Force (codeFrame R nativeLanguage d laws) Axioms.axFoundation p Fin.elim0 :=
  actual_force_foundation R M nativeHSGuard Q (canonicalTags R M)
    ![groups,indices,incidence,actions,InternalOmega.zero R M] (childCover_of_ZF R M Q)
    (native_HSCode_child R M Q groups indices incidence actions) p

#print axioms actual_generic_foundation
#print axioms native_force_foundation
end KaragilaYuan.SyntacticForcingModel.InternalAtomic
