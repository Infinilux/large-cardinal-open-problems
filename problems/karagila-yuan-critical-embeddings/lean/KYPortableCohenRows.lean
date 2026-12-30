import KYPortableCohenNoChoiceNative

set_option Elab.async false
set_option maxHeartbeats 3000000

/-! Assemble the actual §4 local lemma into the exact finite transfer
clause consumed by the original negative argument. The indices are
the full internals of the same model, not externally chosen values. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer
open PortableCheck PortableMove
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q C D top G I Inc Act one zero Ω i₀ : A)
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)
variable (S : FamilyActions R M Q C D top G I Inc Act one Ω i₀)
local notation "ck" => literalCheck R M Q G I Inc Act top S.topCondition i₀ S.seedIn S.topFixed
local notation "fam" => literalGlobalFamily R M Q C D top G I Inc Act one Ω i₀ S
local notation "localFam" => literalLocalFamily R M Q C D top G I Inc Act one Ω i₀ S

theorem literalGlobalFamily_allRows
    (hΩ : Ω=InternalOmega.omega R M)
    (H : LiteralGroupLaws R M Q G I Inc Act)
    (pool : ∀ a L (hL : Edge R C a L), SwapPool R M Q C D top G I Inc Act one zero Ω i₀ S a L hL)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (W : WModelOfZF (genericMem B₀ F hF)) :
    Functional (genericMem B₀ F hF) (classOf B₀ F hF (fam)) ∧
      AllRows (genericMem B₀ F hF) (classOf B₀ F hF (ck D)) (classOf B₀ F hF (fam))
        (InternalOmega.omega (genericMem B₀ F hF) W) := by
  let V := genericMem B₀ F hF
  let val := classOf B₀ F hF
  have gRead := literalGlobalFamily_eval_edge R M Q C D top G I Inc Act one Ω i₀ S F hF meet W
  have lRead := fun a L hL => literalLocalFamily_eval_edge R M Q C D top G I Inc Act one Ω i₀ S a L hL F hF meet W
  have inj := literalCheck_eval_injective R M Q G I Inc Act top S.topCondition S.topLargest
    i₀ S.seedIn S.topFixed F hF
  have cover := literalCheck_eval_members R M Q G I Inc Act top S.topCondition S.topLargest
    i₀ S.seedIn S.topFixed F hF meet
  have omegaEq : val (ck Ω)=InternalOmega.omega V W :=
    (congrArg (fun a => val (ck a)) hΩ).trans
      (omega_agrees_of_exact_members R M V W (fun a => val (ck a)) cover)
  constructor
  · intro x y z hy hz
    obtain ⟨a,L,hL,hx,ey⟩ := (gRead x y).mp hy
    obtain ⟨a',L',hL',hx',ez⟩ := (gRead x z).mp hz
    have ea := inj (hx.symm.trans hx')
    subst a'
    have eqL := S.cutoff.functional a L L' hL hL'
    subst L'
    exact ey.trans ez.symm
  · intro x hx
    obtain ⟨a,ha,hx⟩ := (cover D x).mp hx
    obtain ⟨L,hL⟩ := S.cutoff.total a ha
    refine ⟨val (localFam a L hL),(gRead x _).mpr ⟨a,L,hL,hx,rfl⟩,?_,?_,?_⟩
    · intro n v hv
      obtain ⟨n',hn',_⟩ := (lRead a L hL n v).mp hv
      have h : V n (val (ck Ω)) := (cover Ω n).mpr ⟨n'.val,n'.property,hn'⟩
      exact omegaEq ▸ h
    · intro n b c hb hc'
      obtain ⟨n₁,hn₁,hb₁⟩ := (lRead a L hL n b).mp hb
      obtain ⟨n₂,hn₂,hc₂⟩ := (lRead a L hL n c).mp hc'
      have eq : n₁=n₂ := Subtype.ext (inj (hn₁.symm.trans hn₂))
      exact hb₁.trans (eq.symm ▸ hc₂).symm
    · exact literalLocalFamily_noChoice R M Q C D top G I Inc Act one zero Ω i₀ S a L hL
        (pool a L hL) H F hF meet W

#print axioms literalGlobalFamily_allRows
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen
