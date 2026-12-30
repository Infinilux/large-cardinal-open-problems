import KYRemark32OrdinaryEndConditions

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
set_option maxHeartbeats 240000
noncomputable section
universe u
private theorem map_filter_shape {P T : Type u} [Preorder P] [Preorder T]
    (e : P ≃ T) (h : ∀ a b, e a ≤ e b ↔ a ≤ b)
    {D : Set (Set P)} {F : Set P} (f : GenericOver D F) :
    let J : Set T := {q | e.symm q ∈ F}
    J.Nonempty ∧
      (∀ {p q : T}, p∈J → p≤q → q∈J) ∧
      (∀ {p q : T}, p∈J → q∈J → ∃ r∈J, r≤p ∧ r≤q) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · obtain ⟨p,hp⟩ := f.nonempty
    exact ⟨e p,by change e.symm (e p) ∈ F; rwa [Equiv.symm_apply_apply]⟩
  · intro p q hp hpq
    refine f.up hp ((h _ _).1 ?_)
    simpa only [Equiv.apply_symm_apply] using hpq
  · intro p q hp hq
    obtain ⟨r,hr,hrp,hrq⟩ := f.directed hp hq
    refine ⟨e r,?_,?_,?_⟩
    · change e.symm (e r) ∈ F
      rwa [Equiv.symm_apply_apply]
    · simpa only [Equiv.apply_symm_apply] using (h r (e.symm p)).2 hrp
    · simpa only [Equiv.apply_symm_apply] using (h r (e.symm q)).2 hrq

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

theorem ordinaryFilter_generic {F : Set P₀} (gF : GenericOver (obligations B₀) F)
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E) :
    GenericOver (obligations B₁) (ordinaryFilter R M Q G I Inc Act F) := by
  let e : P₀ ≃ P₁ := ordinaryConditionEquiv R M Q G I Inc Act
  have o : ∀ a b : P₀, e a ≤ e b ↔ a ≤ b :=
    ordinaryConditionEquiv_order R M Q G I Inc Act
  have ⟨ne,up,dir⟩ := @map_filter_shape P₀ P₁
    (codePreorder R nativeLanguage v ls) (codePreorder R nativeLanguage w lt) e o _ F gF
  exact PortableTrivial.supplied_ordinary_generic R M Q _ ne (@up) (@dir)
    (ordinaryFilter_meet R M Q G I Inc Act meet)

#print axioms ordinaryFilter_generic
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
