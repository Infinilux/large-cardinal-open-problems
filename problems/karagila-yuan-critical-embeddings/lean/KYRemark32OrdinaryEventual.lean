import KYRemark32OrdinaryEndAtoms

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
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 330000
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
local notation "H₀" => HSCode R nativeLanguage v
local notation "H₁" => HSCode R nativeLanguage w
local notation "ls" => native_code_laws R M Q G I Inc Act
local notation "lt" => (native_code_laws R M Q G₁ I₁ C₁ A₁)
local notation "B₀" => codeFrame R nativeLanguage v ls
local notation "B₁" => codeFrame R nativeLanguage w lt
local instance : Preorder P₀ := codePreorder R nativeLanguage v ls
local instance : Preorder P₁ := codePreorder R nativeLanguage w lt

local notation "emb" => ordinaryConditionEquiv R M Q G I Inc Act
local notation "nm" => ordinaryName R M Q G I Inc Act

private theorem transport_witness {P T : Type u} (e : P ≃ T)
    (F : Set P) (S : P → Prop) (U : T → Prop)
    (h : ∀ p, U (e p) ↔ S p) :
    (∃ t : T, e.symm t ∈ F ∧ U t) ↔ ∃ p∈F, S p := by
  constructor
  · rintro ⟨t,ht,hu⟩
    apply Exists.intro (e.symm t)
    refine ⟨ht,(h (e.symm t)).1 ?_⟩
    rwa [Equiv.apply_symm_apply]
  · rintro ⟨p,hp,hs⟩
    refine ⟨e p,?_,(h p).2 hs⟩
    rwa [Equiv.symm_apply_apply]

theorem ordinary_eventualEq (F : Set P₀) (a b : H₀) :
    eventualEq B₁ (ordinaryFilter R M Q G I Inc Act F) (nm a) (nm b) ↔ eventualEq B₀ F a b :=
  transport_witness emb F (fun p => EqAtom R nativeLanguage v p a b)
    (fun p => EqAtom R nativeLanguage w p (nm a) (nm b))
    (fun p => ordinary_eqAtom R M Q G I Inc Act p a b)

theorem ordinary_eventualMem (F : Set P₀) (a b : H₀) :
    eventualMem B₁ (ordinaryFilter R M Q G I Inc Act F) (nm a) (nm b) ↔ eventualMem B₀ F a b :=
  transport_witness emb F (fun p => MemAtom R nativeLanguage v p a b)
    (fun p => MemAtom R nativeLanguage w p (nm a) (nm b))
    (fun p => ordinary_memAtom R M Q G I Inc Act p a b)

#print axioms ordinary_eventualEq
#print axioms ordinary_eventualMem
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
