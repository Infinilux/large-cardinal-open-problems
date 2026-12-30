import KYPortableStageTail
import KYSyntacticLiteralEastonStagePacks
import KYPortableCohenFreshPool
import KYSyntacticLeastOwnedOrdinal

/-! The actual cofinal set of non-Mahlo inaccessible stages used by
the paper, from the unboundedness of inaccessible stages. A least
inaccessible above x has an internally owned club disjoint from
the inaccessibles: the final segment strictly above x. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
open InternalLos InternalZF
open KYGroundModel ZFSyntax GroundDischarge GroundHS GroundOrbit
open UltrapowerSentence (boundedAll boundedEx)
open CriticalSentenceParts (emptyAt)
open PriorEastonStages (unboundedInAt limitAt clubAt mahloAt inaccessibleAt activeAt regularAt cardAt)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 900000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)


theorem tail_gives_not_mahlo {ω a x S : A} (hS : ClosedUnbounded R S a)
    (exactS : ∀ y, R y S ↔ R y a ∧ R x y)
    (none : ∀ y, R y a → R x y → ¬ IsInaccessible R ω y) :
    ¬ realize R (mahloAt 1 0) (![a,ω] : Fin 2 → A) := by
  intro hm
  have c := (realize_club R 0 1 (![S,a,ω] : Fin 3 → A)).2 hS
  let pred : Formula 3 := Axioms.imp (clubAt 0 1) (boundedEx 0 (inaccessibleAt 3 0))
  have all : realize R (Axioms.all pred) (![a,ω] : Fin 2 → A) := hm.2
  have step := (Axioms.realize_all R pred _).1 all S
  have ht := (Axioms.realize_imp R (clubAt 0 1) (boundedEx 0 (inaccessibleAt 3 0)) _).1 step c
  obtain ⟨b,hb,hbi⟩ := (realize_model_boundedEx R _ _ _).1 ht
  obtain ⟨hbA,hxb⟩ := (exactS b).1 hb
  have hbi' : IsInaccessible R ω b := by
    let h : Fin 2 → Fin 4 := ![3,0]
    have hEq : relabel h (inaccessibleAt 0 1) = inaccessibleAt 3 0 := rfl
    change realize R (inaccessibleAt 3 0) (extend b ![S,a,ω]) at hbi
    rw [← hEq,realize_relabel] at hbi
    have he : (extend b ![S,a,ω] : Fin 4 → A) ∘ h = (![ω,b] : Fin 2 → A) := by
      funext i; fin_cases i <;> rfl
    rw [he] at hbi
    exact hbi
  exact none b hbA hxb hbi'

theorem exists_actual_cofinal_active {ω K : A} (hω : ω=InternalOmega.omega R M)
    (hK : CodedOrdinal R K)
    (unc : ∀ x, R x K → ∃ a, R a K ∧ R x a ∧ IsInaccessible R ω a) :
    ∃ D, (∀ a, R a D ↔ R a K ∧ realize R (activeAt 1 0) (![a,ω] : Fin 2 → A)) ∧
      Unbounded R D K := by
  let d : Def R (fun a => realize R (activeAt 1 0) (![a,ω] : Fin 2 → A)) :=
    ⟨1,activeAt 1 0,fun _ => ω,fun a => by
      have he : extend a (fun _ : Fin 1 => ω) = (![a,ω] : Fin 2 → A) := by
        funext i; fin_cases i <;> rfl
      exact Iff.of_eq (congrArg (realize R (activeAt 1 0)) he)⟩
  let D := sep R M K d
  have hD := mem_sep R M K d
  refine ⟨D,hD,?_⟩
  intro x hx
  let pred := fun a => R a K ∧ R x a ∧ IsInaccessible R ω a
  let code : Def R pred := by
    refine ⟨3,(Formula.mem 0 1).and ((Formula.mem 2 0).and (inaccessibleAt 3 0)),
      ![K,x,ω],?_⟩
    intro a
    change R a K ∧ R x a ∧ realize R (inaccessibleAt 3 0) ![a,K,x,ω] ↔ pred a
    let h : Fin 2 → Fin 4 := ![3,0]
    have hEq : relabel h (inaccessibleAt 0 1) = inaccessibleAt 3 0 := rfl
    rw [← hEq,realize_relabel]
    have he : (![a,K,x,ω] : Fin 4 → A) ∘ h = (![ω,a] : Fin 2 → A) := by
      funext i; fin_cases i <;> rfl
    rw [he]
    rfl
  obtain ⟨a,⟨ha,hmin⟩,_⟩ := unique_least_owned_ordinal R M code
    (fun a h => CodedOrdinal.member R M hK h.1) (unc x hx)
  obtain ⟨S,hS,exactS⟩ := tail_is_club R M hω ha.2.2 ha.2.1
  have na := tail_gives_not_mahlo R hS exactS (fun b hb hxb hbi =>
    hmin b hb ⟨hK.1 b a hb ha.1,hxb,hbi⟩)
  have hI : realize R (inaccessibleAt 1 0) (![a,ω] : Fin 2 → A) := by
    let swap : Fin 2 → Fin 2 := ![1,0]
    have syn : relabel swap (inaccessibleAt 0 1) = inaccessibleAt 1 0 := rfl
    rw [← syn,realize_relabel]
    have sem : (![a,ω] : Fin 2 → A) ∘ swap = (![ω,a] : Fin 2 → A) := by
      funext i; fin_cases i <;> rfl
    exact sem.symm ▸ ha.2.2
  have hActive : realize R (activeAt 1 0) (![a,ω] : Fin 2 → A) := ⟨hI,na⟩
  exact ⟨a,(hD a).2 ⟨ha.1,hActive⟩,ha.2.1,ha.1⟩

#print axioms exists_actual_cofinal_active
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
