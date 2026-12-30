import KYPortableCohenSelectorFamily
import KYPortableSelectorOrbitNegative

set_option Elab.async false
set_option maxHeartbeats 4200000

/-! Exact §4/§5 integration: for the literal C and literal selectors,
the native orbit obstruction consumes the whole internal ω. The
remaining assumptions are on the actual source forcing system,
source stage bounds, and the candidate ultrapower chart itself. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GlobalUltrapowerSentence
open PortableCheck PortableMove
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q C D top G I Inc Act one zero Ω i₀ κ : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)
variable (Csys : FamilyActions R M Q C D top G I Inc Act one Ω i₀)
local notation "ck" => literalCheck R M Q G I Inc Act top Csys.topCondition i₀ Csys.seedIn Csys.topFixed
local notation "fam" => literalGlobalFamily R M Q C D top G I Inc Act one Ω i₀ Csys

abbrev SData (n : A) := Σ i : A, SelectorActions R M Q C D top G I Inc Act n zero one i

theorem exact_selector_formula (n i x : A) (sys : SelectorActions R M Q C D top G I Inc Act n zero one i) :
    realize R (selectorNameAt 2 3 4 5 1 6 7 0) (![x,n,Q,C,D,top,zero,one] : Fin 8 → A) ↔
      x=(literalSelector R M Q C D top G I Inc Act n zero one i sys).val := by
  refine (realize_selectorNameAt R M 2 3 4 5 1 6 7 0
    (![x,n,Q,C,D,top,zero,one] : Fin 8 → A)).trans ?_
  have real := literalSelector_exact R M Q C D top G I Inc Act n zero one i sys
  exact ⟨fun h => ext R M _ _ (fun w => (h w).trans (real w).symm),fun e => e.symm ▸ real⟩

theorem native_no_successorClosed_literalCohen
    (hΩ : Ω=InternalOmega.omega R M) (Ssys : ∀ n : {n : A // R n Ω}, SData R M Q C D top G I Inc Act one zero n.val)
    (system : OrbitAction R M Q G I Inc Act top)
    (H : LiteralGroupLaws R M Q G I Inc Act)
    (pool : ∀ a L (hL : Edge R C a L), SwapPool R M Q C D top G I Inc Act one zero Ω i₀ Csys a L hL)
    (dPool : ∀ a L, Edge R C a L → DifferentBlockPool R M Q one zero Ω a L)
    (id : A) (hid : R id G) (fixId : ∀ p, R p Q → CondMove R M Act id p p)
    (bounded : ∀ (n : {n : A // R n Ω}) g (hg : R g G), ∃ γ, R γ κ ∧
      ∀ a L (hL : Edge R C a L), R γ a ∨ γ=a →
        ((Ssys n).2.rows a L hL).column id hid ⟨zero,(Ssys n).2.zeroIn a L hL⟩ =
        ((Ssys n).2.rows a L hL).column g hg ⟨zero,(Ssys n).2.zeroIn a L hL⟩)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (W : WModelOfZF (genericMem B₀ F hF))
    (hκ : NativeOrdinal (genericMem B₀ F hF) (classOf B₀ F hF (ck κ)))
    (hωκ : R Ω κ)
    (hSub : FiniteRowTransfer.Subset R D κ) (hCo : Cofinal R D κ)
    (K U : GenericModel B₀ F hF)
    (e : GenericModel B₀ F hF → Subtype (Range (genericMem B₀ F hF) K U))
    (hN : Transitive (genericMem B₀ F hF) (Range (genericMem B₀ F hF) K U))
    (hPres : Preserves (genericMem B₀ F hF) (On (genericMem B₀ F hF)) e)
    (hDiag : DiagonalAgreement (genericMem B₀ F hF) e K U)
    (hCrit : realize (genericMem B₀ F hF) (criticalAt 0 1 2)
      (![classOf B₀ F hF (ck κ),K,U,InternalOmega.omega (genericMem B₀ F hF) W] :
        Fin 4 → GenericModel B₀ F hF)) :
    ¬ realize (genericMem B₀ F hF) (successorClosedAt 0 1 2 3)
      (![classOf B₀ F hF (ck κ),K,U,InternalOmega.omega (genericMem B₀ F hF) W] :
        Fin 4 → GenericModel B₀ F hF) := by
  let V := genericMem B₀ F hF
  let val := classOf B₀ F hF
  let ω := InternalOmega.omega V W
  let base (n : {n : A // R n Ω}) : A₀ :=
    literalSelector R M Q C D top G I Inc Act n.val zero one (Ssys n).1 (Ssys n).2
  let asIndex : {n : A // R n Ω} ≃ {n : A // R n (InternalOmega.omega R M)} :=
    Equiv.subtypeEquiv (Equiv.refl A) (fun n => Iff.of_eq (congrArg (R n) hΩ))
  obtain ⟨indices',readIndex⟩ := literalCheck_omega_index R M Q G I Inc Act top
    Csys.topCondition Csys.topLargest i₀ Csys.seedIn Csys.topFixed F hF meet W
  let indices := asIndex.trans indices'
  have hIndex (n : {n : A // R n Ω}) : (indices n).val=val (ck n.val) :=
    readIndex (asIndex n)
  have cover := literalCheck_eval_members R M Q G I Inc Act top Csys.topCondition Csys.topLargest
    i₀ Csys.seedIn Csys.topFixed F hF meet
  have omegaEq : val (ck Ω)=ω :=
    (congrArg (fun a => val (ck a)) hΩ).trans (omega_agrees_of_exact_members R M V W (fun a => val (ck a)) cover)
  have hSub' : FiniteRowTransfer.Subset V (val (ck D)) (val (ck κ)) := by
    intro a ha
    obtain ⟨b,hb,e⟩ := (cover D a).mp ha
    exact (cover κ a).mpr ⟨b,hSub b hb,e⟩
  have hCo' : Cofinal V (val (ck D)) (val (ck κ)) := by
    intro a ha
    obtain ⟨b,hb,e⟩ := (cover κ a).mp ha
    obtain ⟨x,hx,hLe⟩ := hCo b hb
    refine ⟨val (ck x),(cover D _).mpr ⟨x,hx,rfl⟩,?_⟩
    exact hLe.elim (fun h => .inl ((cover x a).mpr ⟨b,h,e⟩)) (fun h => .inr (e.trans (congrArg (fun y => val (ck y)) h)))
  have hωκ' : V ω (val (ck κ)) := omegaEq ▸ (cover κ _).mpr ⟨Ω,hωκ,rfl⟩
  have rows := literalGlobalFamily_allRows R M Q C D top G I Inc Act one zero Ω i₀ Csys
    hΩ H pool F hF meet W
  have disjoint := literalGlobalFamily_disjointBlocks R M Q C D top G I Inc Act one zero Ω i₀ Csys
    dPool F hF meet W
  apply native_no_successorClosed_from_selector_codes R M Q G I Inc Act Ω top
    (selectorNameAt 2 3 4 5 1 6 7 0) ![Q,C,D,top,zero,one] system id hid fixId base
    (fun n hn a => exact_selector_formula R M Q C D top G I Inc Act one zero n (Ssys ⟨n,hn⟩).1 a (Ssys ⟨n,hn⟩).2)
    F hF meet W (val (ck D)) (val (fam)) (val (ck κ)) ω K U indices ?_
    rows.1 rows.2 disjoint hκ hωκ' hSub' hCo' e hN hPres hDiag hCrit
  intro n g y hg hMove
  let i := (Ssys n).1
  let S := (Ssys n).2
  change Moves R M Q Act g z₀ (literalSelector R M Q C D top G I Inc Act n.val zero one i S).val y.val at hMove
  refine ⟨movedSelector_functional R M Q C D top G I Inc Act n.val zero one i S g hg (H.unique g hg)
      y hMove F hF meet W,?_,?_⟩
  · rw [hIndex n]
    exact movedSelector_selects_global R M Q C D top G I Inc Act one zero Ω i₀ Csys n.val i S
      g hg (H.unique g hg) n.property y hMove F hF meet W
  · obtain ⟨γ,hγκ,hBound⟩ := bounded n g hg
    let baseName := literalSelector R M Q C D top G I Inc Act n.val zero one i S
    have hBase := identity_moves R M Q Act id z₀ baseName.val fixId
    have hTail := movedSelector_tail R M Q C D top G I Inc Act n.val zero one i S id g hid hg
      (H.unique id hid) (H.unique g hg) baseName y hBase hMove F hF meet W γ hBound
    have eD := literalCheck_agrees R M Q C D top G I Inc Act one zero Ω i₀ Csys n.val i S D
    have eγ := literalCheck_agrees R M Q C D top G I Inc Act one zero Ω i₀ Csys n.val i S γ
    refine ⟨val (ck γ),(cover κ _).mpr ⟨γ,hγκ,rfl⟩,?_⟩
    simpa only [eD,eγ] using hTail

#print axioms native_no_successorClosed_literalCohen
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen
