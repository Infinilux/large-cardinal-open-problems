import KYPortableCohenNoChoice
import KYSyntacticNativeHSAction

set_option Elab.async false
set_option maxHeartbeats 2550000

/-! Discharge the finite claim-symmetry interface with the same
arbitrary-model atomic forcing frame. Only literal condition action
and support conjugation, not formula-level symmetry, are inputs. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer
open PortableMove
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q C D top G I Inc Act one zero Ω i₀ : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)

structure LiteralGroupLaws : Prop where
  iso : ∀ g, R g G → ConditionIso R M Q Act g
  inv : ∀ g, R g G → ∃ h, R h G ∧ ConditionInverse R M Q Act g h
  unique : ∀ g, R g G → CondUnique R M Q Act g
  conjugates : ∀ g, R g G → ConjugatesSupports R M Q G I Inc Act g

theorem native_claim_covariance (H : LiteralGroupLaws R M Q G I Inc Act) :
    ClaimCovariance R M Q G I Inc Act := by
  intro g hg p q hp f n x y hf hn hx h
  obtain ⟨inv,hi,hInverse⟩ := H.inv g hg
  have J := native_acts_on_codes R M Q G I Inc Act g inv (H.iso g hg) hInverse
    (H.unique g hg) (H.unique inv hi) (H.conjugates g hg) (H.conjugates inv hi)
  have E := actual_force_equivariant R M nativeHSGuard Q (canonicalTags R M)
    ![G,I,Inc,Act,z₀] (childCover_of_ZF R M Q) Act g z₀ (H.iso g hg) J
    valueClaimAt p q hp (![f,n,x]) (![f,n,y]) (fun k => by fin_cases k <;> first | exact hf | exact hn | exact hx)
  exact E.mp h

variable (S : FamilyActions R M Q C D top G I Inc Act one Ω i₀)

theorem literalLocalFamily_noChoice (a L : A) (hL : Edge R C a L)
    (pool : SwapPool R M Q C D top G I Inc Act one zero Ω i₀ S a L hL)
    (H : LiteralGroupLaws R M Q G I Inc Act)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (W : WModelOfZF (genericMem B₀ F hF)) :
    ¬ ∃ f, Choice (genericMem B₀ F hF)
      (classOf B₀ F hF (literalLocalFamily R M Q C D top G I Inc Act one Ω i₀ S a L hL)) f :=
  literalLocalFamily_noChoice_from_covariance R M Q C D top G I Inc Act one zero Ω i₀ S a L hL
    pool (native_claim_covariance R M Q G I Inc Act H) F hF meet W

#print axioms literalLocalFamily_noChoice
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen
