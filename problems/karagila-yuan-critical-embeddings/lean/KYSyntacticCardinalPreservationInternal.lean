import KYSyntacticInternalOrderType
import KYSyntacticCardinalPreservation

/-! Discharge the owned ordinal-type input in the exact portable
no-new-square cardinal preservation theorem. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 700000

universe u v
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem exists_ownedOrderType_internal {d rel : A}
    (hw : SetWF R d (ordEdge R M rel)) (hl : OrderLinear R M d rel) :
    Nonempty (OwnedOrderType R M d rel) := by
  obtain ⟨b,F,f,ht,hi,hinj,honto,hgraph,hdom,horder⟩ := internal_orderType_functional R M hw hl
  exact ⟨⟨b,F,f,ht,hi,hinj,honto,hgraph,hdom,horder⟩⟩

variable {B : Type v} (S : B → B → Prop) (e : EndExtension R S) (N : WModelOfZF S)

theorem EndExtension.ground_bijection_of_noNewSquare_internal
    {d a : A} {F : B} (k : B → B)
    (hNoNew : NoNewSubsetsAt R S e (product R M d d))
    (haTrans : ∀ x y, R x y → R y a → R x a)
    (haWF : SetWF S (e.map a) S)
    (haLinear : ∀ x y, S x (e.map a) → S y (e.map a) →
      x = y ∨ S x y ∨ S y x)
    (hkInto : ∀ x, S x (e.map d) → S (k x) (e.map a))
    (hkInj : ∀ x y, S x (e.map d) → S y (e.map d) → k x = k y → x = y)
    (hkOnto : ∀ y, S y (e.map a) → ∃ x, S x (e.map d) ∧ k x = y)
    (hkF : ∀ x y, S x (e.map d) → (S (pair S N x y) F ↔ y = k x)) :
    ∃ f : A, ∃ g : A → A,
      (∀ x, R x d → R (g x) a) ∧
      (∀ x y, R x d → R y d → g x = g y → x = y) ∧
      (∀ y, R y a → ∃ x, R x d ∧ g x = y) ∧
      (∀ x y, R x d → (R (pair R M x y) f ↔ y = g x)) ∧
      (∀ x y, R (pair R M x y) f → R x d) := by
  exact EndExtension.ground_bijection_of_noNewSquare R S e M N k hNoNew haTrans haWF haLinear
    hkInto hkInj hkOnto hkF (fun _ _ hWF hLinear => exists_ownedOrderType_internal R M hWF hLinear)

/-! The corresponding initial-ordinal preservation endpoint. -/
theorem EndExtension.no_smaller_bijection_of_noNewSubsets_internal
    {a κ : A} (hκ : NoNewSubsetsAt R S e κ)
    (haTrans : ∀ x y, R x y → R y a → R x a)
    (haWF : SetWF S (e.map a) S)
    (haLinear : ∀ x y, S x (e.map a) → S y (e.map a) →
      x = y ∨ S x y ∨ S y x)
    (hSmall : ∀ d, R d a → ∃ (c : A) (g : A → A),
      (∀ x, R x (product R M d d) → R (g x) κ) ∧
      (∀ x y, R x (product R M d d) → R y κ →
        (R (pair R M x y) c ↔ y = g x)) ∧
      (∀ x y, R x (product R M d d) → R y (product R M d d) →
        g x = g y → x = y))
    (hCard : ∀ d, R d a → ¬ ∃ (F : A) (k : A → A),
      (∀ x, R x d → R (k x) a) ∧
      (∀ x y, R x d → R y d → k x = k y → x = y) ∧
      (∀ y, R y a → ∃ x, R x d ∧ k x = y) ∧
      (∀ x y, R x d → (R (pair R M x y) F ↔ y = k x)) ∧
      (∀ x y, R (pair R M x y) F → R x d)) :
    ∀ d, S d (e.map a) → ¬ ∃ (F : B) (k : B → B),
      (∀ x, S x d → S (k x) (e.map a)) ∧
      (∀ x y, S x d → S y d → k x = k y → x = y) ∧
      (∀ y, S y (e.map a) → ∃ x, S x d ∧ k x = y) ∧
      (∀ x y, S x d → (S (pair S N x y) F ↔ y = k x)) := by
  exact EndExtension.no_smaller_bijection_of_noNewSubsets R S e M N hκ haTrans haWF haLinear
    hSmall (fun _ _ _ _ hWF hLinear => exists_ownedOrderType_internal R M hWF hLinear) hCard

#print axioms EndExtension.no_smaller_bijection_of_noNewSubsets_internal
#print axioms exists_ownedOrderType_internal
#print axioms EndExtension.ground_bijection_of_noNewSquare_internal
end KaragilaYuan.SyntacticForcingModel.InternalZF
