import KYPortableOrdinaryPreparation
import KYSyntacticAtomicExtensionality
import KYPortableSlicePairs

/-! The specific native frame forces the basic ZF sentences witnessed by
its actual check and pairing names.  Reflection uses a generic meeting
all source-owned dense predicates through each condition. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF
open KYGroundModel ZFSyntax
open KYForcingNames.Atomic (GenericOver)
open PortableSlice (MeetSupports pairHS2 pairHS2_eval_members)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1300000
noncomputable section

universe u
variable {A : Type u} [Countable A] (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I Inc Act top : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "Laws" => native_code_laws R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d Laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws
local instance : Fact (CodeLaws R nativeLanguage d) := ⟨Laws⟩

theorem native_force_of_all_ground_meeting {n : ℕ} (φ : Formula n) (p : P₀) (ρ : Fin n → A₀)
    (all : ∀ (F : Set P₀) (hF : GenericOver (obligations B₀) F), p∈F →
      (∀ E : A, (∀ r : P₀, ∃ s≤r, R s.val E) → ∃ s∈F, R s.val E) →
      realize (genericMem B₀ F hF) φ (classOf B₀ F hF ∘ ρ)) :
    Force B₀ φ p ρ := by
  apply force_regular B₀ (code_atomicRegular R M Q (canonicalTags R M)
    (childCover_of_ZF R M Q) nativeHSGuard ![G,I,Inc,Act,z₀]) φ p ρ
  intro q hqp
  by_contra! hb
  obtain ⟨F,hq,hF,meet⟩ := exists_native_generic_meeting R M Q G I Inc Act q
  obtain ⟨r,hr,ha⟩ := (truth B₀ F hF φ ρ).2 (all F hF (hF.up hq hqp) meet)
  obtain ⟨s,_,hsq,hsr⟩ := hF.directed hq hr
  exact hb s hsq (force_mono B₀ φ ρ hsr ha)

theorem native_force_empty_infinity
    (ht : R top Q) (htop : ∀ p, R p Q → le R p top)
    (i : A) (hi : R i I) (fixed : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
    (p : P₀) :
    Force B₀ Axioms.axEmpty p Axioms.emptyEnv ∧
    Force B₀ PowerNames.Pure.axInfinity p Axioms.emptyEnv := by
  have actual (F : Set P₀) (hF : GenericOver (obligations B₀) F)
      (meet : ∀ E : A, (∀ r : P₀, ∃ s≤r, R s.val E) → ∃ s∈F, R s.val E) :
      realize (genericMem B₀ F hF) Axioms.axEmpty Axioms.emptyEnv ∧
      realize (genericMem B₀ F hF) PowerNames.Pure.axInfinity Axioms.emptyEnv := by
    let S := genericMem B₀ F hF
    let e := literalCheck_endExtension R M Q G I Inc Act top ht htop i hi fixed F hF meet
    have empty : ∀ v, ¬ S v (e.map z₀) := fun v hv => by
      obtain ⟨x,hx,_⟩ := e.lift_member z₀ v hv
      exact InternalOmega.not_mem_zero R M x hx
    refine ⟨(Axioms.realize_axEmpty S).2 ⟨e.map z₀,empty⟩,
      (PowerNames.Pure.realize_axInfinity S).2 ?_⟩
    let Ω := InternalOmega.omega R M
    have ho := InternalOmega.omega_inductive R M
    refine ⟨e.map Ω,⟨e.map z₀,(e.mem_iff _ _).2 ho.1,empty⟩,?_⟩
    intro x hx
    obtain ⟨x₀,hx₀,rfl⟩ := e.lift_member Ω x hx
    refine ⟨e.map (InternalOmega.succ R M x₀),(e.mem_iff _ _).2 (ho.2 x₀ hx₀),?_⟩
    intro v
    constructor
    · intro hv
      obtain ⟨w,hw,rfl⟩ := e.lift_member _ _ hv
      rcases (InternalOmega.mem_succ R M x₀ w).1 hw with h | h
      · exact .inl (congrArg e.map h)
      · exact .inr ((e.mem_iff _ _).2 h)
    · rintro (rfl | hv)
      · exact (e.mem_iff _ _).2 ((InternalOmega.mem_succ R M x₀ x₀).2 (.inl rfl))
      · obtain ⟨w,hw,rfl⟩ := e.lift_member _ _ hv
        exact (e.mem_iff _ _).2 ((InternalOmega.mem_succ R M x₀ w).2 (.inr hw))
  have env (F : Set P₀) (hF : GenericOver (obligations B₀) F) :
      classOf B₀ F hF ∘ (Axioms.emptyEnv : Fin 0 → A₀) = Axioms.emptyEnv := Subsingleton.elim _ _
  exact ⟨native_force_of_all_ground_meeting R M Q G I Inc Act Axioms.axEmpty p _
      (fun F hF _ meet => env F hF ▸ (actual F hF meet).1),
    native_force_of_all_ground_meeting R M Q G I Inc Act PowerNames.Pure.axInfinity p _
      (fun F hF _ meet => env F hF ▸ (actual F hF meet).2)⟩

theorem native_force_pairing
    (ht : R top Q) (htop : ∀ p, R p Q → le R p top)
    (fixed : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
    (supports : MeetSupports R M G I Inc) (p : P₀) :
    Force B₀ Axioms.axPairing p Axioms.emptyEnv := by
  apply native_force_of_all_ground_meeting R M Q G I Inc Act Axioms.axPairing p _
  intro F hF _ meet
  have hEnv : classOf B₀ F hF ∘ (Axioms.emptyEnv : Fin 0 → A₀) = Axioms.emptyEnv :=
    Subsingleton.elim _ _
  rw [hEnv]
  apply (Axioms.realize_axPairing _).2
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro x y
  exact ⟨classOf B₀ F hF (pairHS2 R M Q G I Inc Act top ht fixed supports x y),
    fun z => pairHS2_eval_members R M Q G I Inc Act top ht fixed supports htop F hF meet x y z⟩

#print axioms native_force_of_all_ground_meeting
#print axioms native_force_empty_infinity
#print axioms native_force_pairing
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
