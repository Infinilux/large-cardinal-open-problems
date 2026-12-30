import Std

/-! Abelian Nielsen–Schreier, §6. The unique pullback witness works
also for coordinate-dependent nonzero moduli. No simultaneous choices of
lifts are needed. The underlying maps/finite-support modules are inputs. -/
namespace AbelianPureKernel
universe u v
variable {F : Type u} {I : Type v}
variable (q : F → I → Int) (eligible : (I → Int) → Prop) (m : I → Int)

def Congruence (x : F) : Prop :=
  ∃ v, eligible v ∧ ∀ i, q x i = m i * v i

def Pullback := {p : F × (I → Int) //
  eligible p.2 ∧ ∀ i, q p.1 i = m i * p.2 i}

theorem diagonal_injective (hm : ∀ i, m i ≠ 0) {v w : I → Int}
    (h : ∀ i, m i * v i = m i * w i) : v = w := by
  funext i
  have hz : m i * (v i - w i) = 0 := by rw [Int.mul_sub, h i, Int.sub_self]
  rcases Int.mul_eq_zero.mp hz with bad | eq
  · exact False.elim (hm i bad)
  · omega

theorem projection_unique (hm : ∀ i, m i ≠ 0)
    (p r : Pullback q eligible m) (h : p.val.1 = r.val.1) : p = r := by
  apply Subtype.ext
  apply Prod.ext h
  apply diagonal_injective m hm
  intro i
  rw [← p.property.2 i, ← r.property.2 i, h]

theorem projection_existsUnique (hm : ∀ i, m i ≠ 0) (x : F) :
    Congruence q eligible m x ↔
      ∃ p : Pullback q eligible m, p.val.1 = x ∧
        ∀ r : Pullback q eligible m, r.val.1 = x → r = p := by
  constructor
  · rintro ⟨v,hv,he⟩
    exact ⟨⟨(x,v),hv,he⟩,rfl,fun r hr => projection_unique q eligible m hm r _ hr⟩
  · rintro ⟨p,h,_⟩
    exact ⟨p.val.2,p.property.1,fun i => h ▸ p.property.2 i⟩

theorem pure_pointwise
    (scale : Int → F → F) (qscale : ∀ k x i, q (scale k x) i = k * q x i)
    (k : Int) (hk : k ≠ 0) (x : F) (v : I → Int)
    (h : ∀ i, q (scale k x) i = m i * (k * v i)) :
    ∀ i, q x i = m i * v i := by
  intro i
  have h₁ := h i
  rw [qscale, ← Int.mul_assoc, Int.mul_comm (m i) k, Int.mul_assoc] at h₁
  have h₂ : k * (q x i - m i * v i) = 0 := by rw [Int.mul_sub,h₁,Int.sub_self]
  rcases Int.mul_eq_zero.mp h₂ with bad | eq
  · exact False.elim (hk bad)
  · omega

end AbelianPureKernel
#print axioms AbelianPureKernel.projection_existsUnique
#print axioms AbelianPureKernel.pure_pointwise
