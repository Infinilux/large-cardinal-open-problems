import KYPortableOrbitFamily

set_option Elab.async false
set_option maxHeartbeats 1750000

/-! One native syntactic-model negative splice for Q4.2. The exact
`successorClosedAt` clause is refuted in the same model built by the
ordinary internally dense generic. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove

open InternalLos
open KYGroundModel ZFSyntax
open FiniteRowTransfer
open GlobalUltrapowerSentence (criticalAt successorClosedAt)
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I Inc Act Ω top : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)

theorem native_no_successorClosed_from_selector_codes {n : ℕ}
    (selectorCode : Formula (n+2)) (ρ : Fin n → A)
    (system : OrbitAction R M Q G I Inc Act top)
    (one : A) (hOne : R one G) (hId : ∀ p, R p Q → CondMove R M Act one p p)
    (base : {i : A // R i Ω} → A₀)
    (hs : ∀ i (hi : R i Ω) a, realize R selectorCode (extend a (extend i ρ)) ↔ a=(base ⟨i,hi⟩).val)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (MW : ZFSyntax.WModelOfZF (genericMem B₀ F hF))
    (a c κ ω K U : (GenericModel B₀ F hF))
    (indices : {i : A // R i Ω} ≃ Index (genericMem B₀ F hF) ω)
    (hBranch : ∀ i g (y : A₀), R g G → Moves R M Q Act g z₀ (base i).val y.val →
      Functional (genericMem B₀ F hF) (classOf B₀ F hF (y)) ∧ Selector (genericMem B₀ F hF) a c (classOf B₀ F hF (y)) (indices i).val ∧
      ∃ b, (genericMem B₀ F hF) b κ ∧ Tail (genericMem B₀ F hF) (classOf B₀ F hF (base i)) (classOf B₀ F hF (y)) a b)
    (hc : Functional (genericMem B₀ F hF) c) (hRows : AllRows (genericMem B₀ F hF) a c ω) (hDisj : DisjointBlocks (genericMem B₀ F hF) a c)
    (hκ : NativeOrdinal (genericMem B₀ F hF) κ) (hωκ : (genericMem B₀ F hF) ω κ)
    (hSub : FiniteRowTransfer.Subset (genericMem B₀ F hF) a κ) (hCo : Cofinal (genericMem B₀ F hF) a κ)
    (e : (GenericModel B₀ F hF) → Subtype (Range (genericMem B₀ F hF) K U))
    (hN : Transitive (genericMem B₀ F hF) (Range (genericMem B₀ F hF) K U)) (hPres : Preserves (genericMem B₀ F hF) (On (genericMem B₀ F hF)) e)
    (hDiag : DiagonalAgreement (genericMem B₀ F hF) e K U)
    (hCrit : realize (genericMem B₀ F hF) (criticalAt 0 1 2) (![κ,K,U,ω] : Fin 4 → (GenericModel B₀ F hF))) :
    ¬ realize (genericMem B₀ F hF) (successorClosedAt 0 1 2 3) (![κ,K,U,ω] : Fin 4 → (GenericModel B₀ F hF)) := by
  obtain ⟨S,hOrbit⟩ := selectorOrbit_family R M Q G I Inc Act Ω top selectorCode ρ
    system one hOne hId base hs F hF meet a c κ ω indices hBranch
  let f (i : Index (genericMem B₀ F hF) ω) := (classOf B₀ F hF (base (indices.symm i)))
  have hFInfo (i : Index (genericMem B₀ F hF) ω) : Functional (genericMem B₀ F hF) (f i) ∧ Selector (genericMem B₀ F hF) a c (f i) i.val := by
    let j := indices.symm i
    have h := hBranch j one (base j) hOne (identity_moves R M Q Act one z₀ (base j).val hId)
    refine ⟨h.1,?_⟩
    simpa only [j,Equiv.apply_symm_apply] using h.2.1
  have crit : LiteralCritical (genericMem B₀ F hF) (Range (genericMem B₀ F hF) K U) e κ :=
    literalCritical_of_realize (genericMem B₀ F hF) e 0 1 2 (![κ,K,U,ω] : Fin 4 → (GenericModel B₀ F hF)) hDiag hCrit
  exact not_literal_successorClosed_of_admitted_family 0 1 2 3 (![κ,K,U,ω] : Fin 4 → (GenericModel B₀ F hF))
    MW hN hPres hDiag crit hκ hωκ hSub hCo (fun i => (hFInfo i).1) hc
    (fun i => (hFInfo i).2) hRows hDisj hOrbit

#print axioms native_no_successorClosed_from_selector_codes
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
