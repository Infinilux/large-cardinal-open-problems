import KYSyntacticNativeUnion

/-! Assembly of all seven fixed ZF axioms and both complete standard
schemas in the same arbitrary countable native symmetric quotient.
The premises specify actual source ordinal rank bounds and literal
condition group/support data, not any axioms of the quotient. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
open InternalLos InternalZF KYGroundModel ZFSyntax
open KYForcingNames.Atomic (GenericOver)
open Set
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
noncomputable section

universe u
variable {A : Type u} [Countable A] (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I C Act top : A)
local notation "zero" => (InternalOmega.zero R M)
local notation "cTags" => (canonicalTags R M)
local notation "η" => (![G,I,C,Act,zero])
local notation "cov" => (childCover_of_ZF R M Q)
local notation "V" => (nativeValues R M Q G I C Act)
local notation "Laws" => (native_code_laws R M Q G I C Act)
local notation "P" => (Cond R nativeLanguage V)
local notation "H" => (HSCode R nativeLanguage V)
local notation "B" => (codeFrame R nativeLanguage V Laws)
local instance : Preorder P := codePreorder R nativeLanguage V Laws

theorem native_force_universal_closure {n : ℕ} (φ : Formula n) (p : P)
    (h : ∀ ρ : Fin n → H, Force B φ p ρ) : Force B (allClose n φ) p Fin.elim0 := by
  letI : Countable P := Subtype.val_injective.countable
  letI : Countable H := Subtype.val_injective.countable
  apply (force_iff_all_generic_realize B (code_atomicRegular R M Q cTags cov nativeHSGuard η)
    (allClose n φ) p Fin.elim0).2
  intro F hF hp
  have e : classOf B F hF ∘ (Fin.elim0 : Fin 0 → H) = Axioms.emptyEnv := Subsingleton.elim _ _
  rw [e]
  apply (realize_allClose (genericMem B F hF) φ).2
  intro σ
  have repr (i : Fin n) : ∃ x : H, classOf B F hF x = σ i := Quotient.exists_rep (σ i)
  choose ρ hρ using repr
  have eq : classOf B F hF ∘ ρ = σ := funext hρ
  exact eq ▸ (truth B F hF φ ρ).1 ⟨p,hp,h ρ⟩

theorem native_forces_ZF {rank : Formula 2} (RB : RankBounds R rank)
    (actions : NativeConditionActions R M Q G I C Act)
    (OAct : OrbitAction R M Q G I C Act top) (Id : IdentityConditionAction R M Q G Act)
    (p : P) {φ : Formula 0} (proof : IsZFAxiom φ) : Force B φ p Fin.elim0 := by
  obtain ⟨i,hi⟩ := OAct.supportsNonempty
  have EI := PortableCheck.native_force_empty_infinity R M Q G I C Act top OAct.topCondition
    OAct.topLargest i hi OAct.topFixed p
  cases proof with
  | extensionality => exact native_force_extensionality R M Q G I C Act p
  | foundation => exact native_force_foundation R M Q G I C Act p
  | empty => exact EI.1
  | pairing =>
    exact PortableCheck.native_force_pairing R M Q G I C Act top OAct.topCondition
      OAct.topLargest OAct.topFixed actions.directed.refineTwo p
  | union => exact native_force_union R M Q G I C Act actions p
  | power => exact native_force_power R M Q G I C Act top actions OAct p
  | infinity => exact EI.2
  | separation ψ =>
    exact native_force_universal_closure R M Q G I C Act
      (axSeparation ψ) p (native_force_separation R M Q G I C Act actions ψ p)
  | replacement ψ =>
    exact native_force_universal_closure R M Q G I C Act
      (axReplacement ψ) p (native_force_replacement R M Q G I C Act top RB actions OAct Id ψ p)

/-- Every generic through p yields the exact native ZF model once the
actual ground and condition-action prerequisites are present. -/
theorem native_generic_model_ZF {rank : Formula 2} (RB : RankBounds R rank)
    (actions : NativeConditionActions R M Q G I C Act)
    (OAct : OrbitAction R M Q G I C Act top) (Id : IdentityConditionAction R M Q G Act)
    (p : P) (F : Set P) (hF : GenericOver (obligations B) F) (hp : p∈F) :
    WModelOfZF (genericMem B F hF) := by
  intro φ h
  have e : classOf B F hF ∘ (Fin.elim0 : Fin 0 → H) = Axioms.emptyEnv := Subsingleton.elim _ _
  exact e ▸ (truth B F hF φ Fin.elim0).1 ⟨p,hp,native_forces_ZF R M Q G I C Act top RB actions OAct Id p h⟩

theorem exists_native_generic_model_ZF {rank : Formula 2} (RB : RankBounds R rank)
    (actions : NativeConditionActions R M Q G I C Act)
    (OAct : OrbitAction R M Q G I C Act top) (Id : IdentityConditionAction R M Q G Act)
    (p : P) :
    ∃ (F : Set P) (hF : GenericOver (obligations B) F), p∈F ∧ WModelOfZF (genericMem B F hF) ∧
      ∀ E : A, (∀ q : P, ∃ s≤q, R s.val E) → ∃ s∈F, R s.val E := by
  obtain ⟨F,hp,hF,meet⟩ := PortableCheck.exists_native_generic_meeting R M Q G I C Act p
  exact ⟨F,hF,hp,native_generic_model_ZF R M Q G I C Act top RB actions OAct Id p F hF hp,meet⟩

#print axioms native_forces_ZF
#print axioms exists_native_generic_model_ZF
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
