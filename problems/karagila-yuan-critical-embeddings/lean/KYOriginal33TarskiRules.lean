import KYTarskiCertificate
import KYOriginal33FiniteSyntax

/-! Tarski recurrence is evaluated in the actual membership relation of
arbitrary ZF models, not a transitive model of standard actual sets. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open InternalLos InternalSeed KYGroundModel ZFSyntax GroundHS
open TarskiCertificate (tarski atomRule notRule andRule exRule tripleAt)
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def Triple (F a b c : A) : Prop := R (pair R M a (pair R M b c)) F

theorem realize_native_tripleAt {n : ℕ} (r a b c : Fin n) (ρ : Fin n → A) :
    realize R (tripleAt r a b c) ρ ↔ Triple R M (ρ r) (ρ a) (ρ b) (ρ c) := by
  simp only [tripleAt,realize,realize_pairAt_any R M,realize_pairMemAt_any R M]
  change (∃ x : A, x = pair R M (ρ b) (ρ c) ∧
    R (pair R M (ρ a) x) (ρ r)) ↔ R (pair R M (ρ a) (pair R M (ρ b) (ρ c))) (ρ r)
  exact ⟨fun ⟨x,hx,hm⟩ => hx ▸ hm,fun h => ⟨_,rfl,h⟩⟩

structure Rules (S : Fin 10 → A) : Prop where
  eqRule : ∀ f i j r : A, Triple R M (S 5) f i j → R r (S 1) →
    (Edge R M (S 4) f r ↔ ∃ a b : A,
      Triple R M (S 2) r i a ∧ Triple R M (S 2) r j b ∧ a=b)
  memRule : ∀ f i j r : A, Triple R M (S 6) f i j → R r (S 1) →
    (Edge R M (S 4) f r ↔ ∃ a b : A,
      Triple R M (S 2) r i a ∧ Triple R M (S 2) r j b ∧ R a b)
  notRule : ∀ f a r : A, Edge R M (S 7) f a → R r (S 1) →
    (Edge R M (S 4) f r ↔ ¬ Edge R M (S 4) a r)
  andRule : ∀ f a b r : A, Triple R M (S 8) f a b → R r (S 1) →
    (Edge R M (S 4) f r ↔ Edge R M (S 4) a r ∧ Edge R M (S 4) b r)
  exRule : ∀ f a r : A, Edge R M (S 9) f a → R r (S 1) →
    (Edge R M (S 4) f r ↔ ∃ x t : A, R x (S 0) ∧ R t (S 1) ∧
      Triple R M (S 3) r x t ∧ Edge R M (S 4) a t)


/-- Exact semantics of the one formula: these are the full Tarski
equations under the actual membership interpretation of the ground. -/
theorem realize_tarski (S : Fin 10 → A) :
    realize R tarski S ↔ Rules R M S := by
  simp only [tarski,atomRule,notRule,andRule,exRule,ite_true,ite_false,Bool.false_eq_true,
    realize,Axioms.realize_all,Axioms.realize_imp,Axioms.realize_equiv,
    realize_native_tripleAt R M,realize_pairMemAt_any R M]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
    exact ⟨fun f i j r h hr => h₁ f i j r ⟨h,hr⟩,
      fun f i j r h hr => h₂ f i j r ⟨h,hr⟩,
      fun f a r h hr => h₃ f a r ⟨h,hr⟩,
      fun f a b r h hr => h₄ f a b r ⟨h,hr⟩,
      fun f a r h hr => h₅ f a r ⟨h,hr⟩⟩
  · intro h
    exact ⟨fun f i j r h' => h.eqRule f i j r h'.1 h'.2,
      fun f i j r h' => h.memRule f i j r h'.1 h'.2,
      fun f a r h' => h.notRule f a r h'.1 h'.2,
      fun f a b r h' => h.andRule f a b r h'.1 h'.2,
      fun f a r h' => h.exRule f a r h'.1 h'.2⟩



end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
