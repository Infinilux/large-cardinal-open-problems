import KYPortableTrivialCollapseFrame
import KYRemark32OrdinaryEndCarrier

/-! The symmetric term quotient is an end submodel of the ordinary
proper-name quotient of the same generic. The atom table never depends
on the hereditary-name guard. Endness uses the surviving direct children
of an actual symmetric name. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
open InternalLos InternalZF PortableMove
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 300000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I Inc Act : A)
local notation "z₀" => InternalOmega.zero R M
local notation "G₁" => PortableTrivial.unitGroup R M
local notation "I₁" => PortableTrivial.unitIndex R M
local notation "C₁" => PortableTrivial.unitIncidence R M
local notation "A₁" => PortableTrivial.identityAction R M Q
local notation "v" => nativeValues R M Q G I Inc Act
local notation "w" => (nativeValues R M Q G₁ I₁ C₁ A₁)
local notation "P₀" => Cond R nativeLanguage v
local notation "P₁" => Cond R nativeLanguage w
private def retagSubtype {T : Type u} {s t : T → Prop}
    (f : ∀ x, s x → t x) (g : ∀ x, t x → s x) :
    {x // s x} ≃ {x // t x} where
  toFun x := ⟨x.val, f x.val x.property⟩
  invFun x := ⟨x.val, g x.val x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem retagSubtype_val {T : Type u} {s t : T → Prop}
    (f : ∀ x, s x → t x) (g : ∀ x, t x → s x)
    (p : {x // s x}) : (retagSubtype f g p).val = p.val :=
  Eq.refl p.val

private theorem retagSubtype_symm_val {T : Type u} {s t : T → Prop}
    (f : ∀ x, s x → t x) (g : ∀ x, t x → s x)
    (p : {x // t x}) : ((retagSubtype f g).symm p).val = p.val :=
  Eq.refl p.val

private theorem retagSubtype_order {T : Type u} {s t : T → Prop}
    (f : ∀ x, s x → t x) (g : ∀ x, t x → s x)
    (rel : T → T → Prop) (le₀ : {x // s x} → {x // s x} → Prop)
    (le₁ : {x // t x} → {x // t x} → Prop)
    (h₀ : ∀ p q, le₀ p q ↔ rel p.val q.val)
    (h₁ : ∀ p q, le₁ p q ↔ rel p.val q.val)
    (p q : {x // s x}) :
    le₁ (retagSubtype f g p) (retagSubtype f g q) ↔ le₀ p q :=
  (h₁ (retagSubtype f g p) (retagSubtype f g q)).trans (h₀ p q).symm

private def pullbackFilter {T U : Type u} (e : T ≃ U) (F : Set T) : Set U :=
  {p | e.symm p ∈ F}

private theorem retagSubtype_meets {T : Type u} {s t : T → Prop}
    (f : ∀ x, s x → t x) (g : ∀ x, t x → s x)
    (le₀ : {x // s x} → {x // s x} → Prop)
    (le₁ : {x // t x} → {x // t x} → Prop)
    (horder : ∀ p q, le₁ (retagSubtype f g p) (retagSubtype f g q) ↔ le₀ p q)
    (rel : T → T → Prop) (F : Set {x // s x})
    (meet : ∀ E, (∀ p, ∃ q, le₀ q p ∧ rel q.val E) → ∃ q∈F, rel q.val E) :
    ∀ E, (∀ p, ∃ q, le₁ q p ∧ rel q.val E) →
      ∃ q∈pullbackFilter (retagSubtype f g) F, rel q.val E := by
  let e := retagSubtype f g
  intro E hE
  obtain ⟨r,hr,he⟩ := meet E (fun p => by
    obtain ⟨q,hq,h⟩ := hE (e p)
    have order : le₁ (e (e.symm q)) (e p) := by simpa only [Equiv.apply_symm_apply] using hq
    exact ⟨e.symm q,(horder _ _).1 order,h⟩)
  exact ⟨e r,by change e.symm (e r) ∈ F; simpa only [Equiv.symm_apply_apply] using hr,he⟩

def ordinaryConditionEquiv : P₀ ≃ P₁ :=
  retagSubtype
    (fun x h => native_condition_complete R M Q G I Inc Act ⟨x,h⟩)
    (fun x h => native_condition_complete R M Q G₁ I₁ C₁ A₁ ⟨x,h⟩)

theorem ordinaryConditionEquiv_val (p : P₀) :
    ((ordinaryConditionEquiv R M Q G I Inc Act) p).val = p.val :=
  @retagSubtype_val A
    (fun x => realize R nativeLanguage.condition (extend x v))
    (fun x => realize R nativeLanguage.condition (extend x w))
    (fun x h => native_condition_complete R M Q G I Inc Act ⟨x,h⟩)
    (fun x h => native_condition_complete R M Q G₁ I₁ C₁ A₁ ⟨x,h⟩) p

theorem ordinaryConditionEquiv_symm_val (p : P₁) :
    ((ordinaryConditionEquiv R M Q G I Inc Act).symm p).val = p.val :=
  @retagSubtype_symm_val A
    (fun x => realize R nativeLanguage.condition (extend x v))
    (fun x => realize R nativeLanguage.condition (extend x w))
    (fun x h => native_condition_complete R M Q G I Inc Act ⟨x,h⟩)
    (fun x h => native_condition_complete R M Q G₁ I₁ C₁ A₁ ⟨x,h⟩) p

theorem ordinaryConditionEquiv_order (p q : P₀) :
    Extends R nativeLanguage w (ordinaryConditionEquiv R M Q G I Inc Act p)
      (ordinaryConditionEquiv R M Q G I Inc Act q) ↔ Extends R nativeLanguage v p q :=
  retagSubtype_order _ _ (le R) (Extends R nativeLanguage v) (Extends R nativeLanguage w)
    (code_below R nativeHSGuard Q (canonicalTags R M) ![G,I,Inc,Act,z₀])
    (code_below R nativeHSGuard Q (canonicalTags R M) ![G₁,I₁,C₁,A₁,z₀]) p q

def ordinaryFilter (F : Set P₀) : Set P₁ :=
  pullbackFilter (ordinaryConditionEquiv R M Q G I Inc Act) F

theorem ordinaryFilter_meet {F : Set P₀}
    (meet : ∀ E : A, (∀ p : P₀, ∃ q, Extends R nativeLanguage v q p ∧ R q.val E) →
      ∃ q∈F, R q.val E) :
    ∀ E : A, (∀ p : P₁, ∃ q, Extends R nativeLanguage w q p ∧ R q.val E) →
      ∃ q∈ordinaryFilter R M Q G I Inc Act F, R q.val E :=
  retagSubtype_meets
    (fun x h => native_condition_complete R M Q G I Inc Act ⟨x,h⟩)
    (fun x h => native_condition_complete R M Q G₁ I₁ C₁ A₁ ⟨x,h⟩)
    (Extends R nativeLanguage v) (Extends R nativeLanguage w)
    (ordinaryConditionEquiv_order R M Q G I Inc Act) R F meet

#print axioms ordinaryFilter_meet
#print axioms ordinaryConditionEquiv_order
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
