import KYPortableNameMove
import KYFiniteOrbitEvaluation

set_option Elab.async false
set_option maxHeartbeats 1400000

/-! Close the actual orbit-set root under a group element, using the
portable meaning of moveQueryAt and the given action on conditions. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove

open InternalLos InternalZF InternalTables InternalFoundation
open KYGroundModel ZFSyntax GroundNameAction GroundHS
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def CondTriangle (Q Act g h k : A) : Prop :=
  ∀ p q r, R p Q → R q Q → R r Q →
    CondMove R M Act g p q → CondMove R M Act k p r → CondMove R M Act h q r

def TriangleAt (D Q Act g h k z a : A) : Prop :=
  ∀ b, R b D → ∀ c, R c D →
    Moves R M Q Act g z a b → Moves R M Q Act k z a c → Moves R M Q Act h z b c

private def triangleFormula {n : ℕ} (D Q Act g h k z a : Fin n) : Formula n :=
  let s (i : Fin n) := i.succ.succ
  Axioms.all (Axioms.imp (.mem 0 D.succ)
    (Axioms.all (Axioms.imp (.mem 0 (s D)) (Axioms.imp
      ((moveQueryAt (s a) 1 (s Q) (s Act) (s g) (s z)).and
       (moveQueryAt (s a) 0 (s Q) (s Act) (s k) (s z)))
      (moveQueryAt 1 0 (s Q) (s Act) (s h) (s z))))))

private theorem realize_triangle {n} (D Q Act g h k z a : Fin n) (ρ : Fin n → A) :
    realize R (triangleFormula D Q Act g h k z a) ρ ↔
      TriangleAt R M (ρ D) (ρ Q) (ρ Act) (ρ g) (ρ h) (ρ k) (ρ z) (ρ a) := by
  simp only [triangleFormula,TriangleAt,Axioms.realize_all,Axioms.realize_imp,realize,
    realize_moveQuery R M,and_imp]
  rfl

theorem moves_triangle_bounded (D Q Act g h k z : A)
    (hD : ChildClosed R M Q D) (hTriangle : CondTriangle R M Q Act g h k) :
    ∀ a, R a D → TriangleAt R M D Q Act g h k z a := by
  apply inductionOn_def R M (child_setWF R M Q D)
    (show InternalZF.Def R (fun a => ¬ TriangleAt R M D Q Act g h k z a) from
      ⟨7,.not (triangleFormula 1 2 3 4 5 6 7 0),![D,Q,Act,g,h,k,z],fun a =>
        not_congr (realize_triangle R M 1 2 3 4 5 6 7 0 (extend a ![D,Q,Act,g,h,k,z]))⟩)
  intro a ha ih b hb c hc hab hac
  have ab := (moves_iff_steps R M Q Act g z a b).mp hab
  have ac := (moves_iff_steps R M Q Act k z a c).mp hac
  apply (moves_iff_steps R M Q Act h z b c).mpr
  constructor
  · intro p₁ b₁ hp₁ hb₁
    obtain ⟨p,a₁,hp,ha₁,hg,hA₁⟩ := ab.2 p₁ b₁ hp₁ hb₁
    obtain ⟨q₁,c₁,hq₁,hc₁,hk,hC₁⟩ := ac.1 p a₁ hp ha₁
    have h1 : child R M Q a₁ a := ⟨p,hp,ha₁⟩
    exact ⟨q₁,c₁,hq₁,hc₁,hTriangle p p₁ q₁ hp hp₁ hq₁ hg hk,
      ih a₁ (hD a ha a₁ h1) h1 b₁ (hD b hb b₁ ⟨p₁,hp₁,hb₁⟩)
        c₁ (hD c hc c₁ ⟨q₁,hq₁,hc₁⟩) hA₁ hC₁⟩
  · intro q₁ c₁ hq₁ hc₁
    obtain ⟨p,a₁,hp,ha₁,hk,hC₁⟩ := ac.2 q₁ c₁ hq₁ hc₁
    obtain ⟨p₁,b₁,hp₁,hb₁,hg,hA₁⟩ := ab.1 p a₁ hp ha₁
    have h1 : child R M Q a₁ a := ⟨p,hp,ha₁⟩
    exact ⟨p₁,b₁,hp₁,hb₁,hTriangle p p₁ q₁ hp hp₁ hq₁ hg hk,
      ih a₁ (hD a ha a₁ h1) h1 b₁ (hD b hb b₁ ⟨p₁,hp₁,hb₁⟩)
        c₁ (hD c hc c₁ ⟨q₁,hq₁,hc₁⟩) hA₁ hC₁⟩

theorem moves_triangle {Q Act g h k z a b c : A}
    (hTriangle : CondTriangle R M Q Act g h k)
    (hab : Moves R M Q Act g z a b) (hac : Moves R M Q Act k z a c) :
    Moves R M Q Act h z b c := by
  obtain ⟨D,hD,ha,hb,hc⟩ := childCover_triple R M (childCover_of_ZF R M Q) a b c
  exact moves_triangle_bounded R M D Q Act g h k z hD hTriangle a ha b hb c hc hab hac

/-- The internal family of all translations is invariant once the
literal ground group acts on conditions and the actual selector
translations are total. The matching of the child names is proved
from their move codes, not supplied as an independent orbit premise. -/
theorem orbitRoot_moves_of_multiplication {n : ℕ} {φ : Formula (n+3)} {ρ : Fin n → A}
    {Q G Ω top x Act h z : A} (hx : OrbitRoot R M φ ρ G Ω top x) (ht : R top Q)
    (htop : CondMove R M Act h top top)
    (base : {i : A // R i Ω} → A)
    (translate : ∀ i (hi : R i Ω) g, R g G → ∀ y,
      realize R φ (extend y (extend g (extend i ρ))) → Moves R M Q Act g z (base ⟨i,hi⟩) y)
    (total : ∀ i, R i Ω → ∀ g, R g G → ∃ y, realize R φ (extend y (extend g (extend i ρ))))
    (forward : ∀ g, R g G → ∃ k, R k G ∧ CondTriangle R M Q Act g h k)
    (backward : ∀ k, R k G → ∃ g, R g G ∧ CondTriangle R M Q Act g h k) :
    Moves R M Q Act h z x x := by
  apply orbitRoot_moves_self R M hx ht htop
  · rintro y ⟨i,g,hi,hg,hy⟩
    obtain ⟨k,hk,hTriangle⟩ := forward g hg
    obtain ⟨y',hy'⟩ := total i hi k hk
    exact ⟨y',⟨i,k,hi,hk,hy'⟩,moves_triangle R M hTriangle
      (translate i hi g hg y hy) (translate i hi k hk y' hy')⟩
  · rintro y' ⟨i,k,hi,hk,hy'⟩
    obtain ⟨g,hg,hTriangle⟩ := backward k hk
    obtain ⟨y,hy⟩ := total i hi g hg
    exact ⟨y,⟨i,g,hi,hg,hy⟩,moves_triangle R M hTriangle
      (translate i hi g hg y hy) (translate i hi k hk y' hy')⟩

#print axioms moves_triangle
#print axioms orbitRoot_moves_of_multiplication
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
