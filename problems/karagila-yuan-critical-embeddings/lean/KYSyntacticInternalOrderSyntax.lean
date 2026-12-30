import KYSyntacticInternalZF
import KYUltrapowerSentence

/-! Finite, model-native formulas for predecessor intervals and order
isomorphisms. Membership of the ambient Lean carrier need not be well founded. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF

open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.CriticalSentenceParts (arrowAt)
open KYGroundModel.UltrapowerSentence (boundedAll boundedEx)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1100000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def ordEdge (f x y : A) : Prop := R (pair R M x y) f

def InternalTransitive (a : A) : Prop :=
  ∀ x y, R x y → R y a → R x a

def transitiveCodeAt {n} (a : Fin n) : Formula n :=
  Axioms.all (Axioms.all (Axioms.imp ((Formula.mem 1 0).and (.mem 0 a.succ.succ))
    (.mem 1 a.succ.succ)))

theorem realize_transitiveCodeAt {n} (a : Fin n) (ρ : Fin n → A) :
    realize R (transitiveCodeAt a) ρ ↔ InternalTransitive R (ρ a) := by
  simp only [transitiveCodeAt,InternalTransitive,realize,Axioms.realize_all,Axioms.realize_imp]
  exact ⟨fun h x y hxy hy => h x y ⟨hxy,hy⟩,fun h x y t => h x y t.1 t.2⟩

structure InternalOrderIso (d rel ord g : A) : Prop where
  target_transitive : InternalTransitive R ord
  total : ∀ x, R x d → ∃ y, R y ord ∧ ordEdge R M g x y
  entries : ∀ p, R p g → ∃ x y, R x d ∧ R y ord ∧ p=pair R M x y
  single : ∀ x y z, ordEdge R M g x y → ordEdge R M g x z → y=z
  onto : ∀ y, R y ord → ∃ x, R x d ∧ ordEdge R M g x y
  order : ∀ x y a b, ordEdge R M g x a → ordEdge R M g y b →
    (R a b ↔ ordEdge R M rel x y)

theorem InternalOrderIso.edge_read {d rel ord g x y : A} (h : InternalOrderIso R M d rel ord g)
    (he : ordEdge R M g x y) : R x d ∧ R y ord := by
  obtain ⟨a,b,ha,hb,hp⟩ := h.entries _ he
  obtain ⟨rfl,rfl⟩ := pair_inj R M hp
  exact ⟨ha,hb⟩

def internalOrderAt {n} (rel g : Fin n) : Formula n :=
  Axioms.all (Axioms.all (Axioms.all (Axioms.all (Axioms.imp
    ((pairMemAt g.succ.succ.succ.succ 3 1).and (pairMemAt g.succ.succ.succ.succ 2 0))
    (Axioms.equiv (.mem 1 0) (pairMemAt rel.succ.succ.succ.succ 3 2))))))

def internalIsoAt {n} (d rel ord g : Fin n) : Formula n :=
  (transitiveCodeAt ord).and ((arrowAt g d ord).and
    ((boundedAll ord (boundedEx d.succ (pairMemAt g.succ.succ 0 1))).and
    (internalOrderAt rel g)))

theorem realize_model_boundedAll {n} (a : Fin n) (φ : Formula (n+1)) (ρ : Fin n → A) :
    realize R (boundedAll a φ) ρ ↔ ∀ x, R x (ρ a) → realize R φ (extend x ρ) := by
  simp only [boundedAll,Axioms.realize_all,Axioms.realize_imp,realize]
  rfl

theorem realize_model_boundedEx {n} (a : Fin n) (φ : Formula (n+1)) (ρ : Fin n → A) :
    realize R (boundedEx a φ) ρ ↔ ∃ x, R x (ρ a) ∧ realize R φ (extend x ρ) := by
  simp only [boundedEx,realize]
  rfl

theorem realize_internalIsoAt {n} (d rel b g : Fin n) (ρ : Fin n → A) :
    realize R (internalIsoAt d rel b g) ρ ↔
      InternalOrderIso R M (ρ d) (ρ rel) (ρ b) (ρ g) := by
  simp only [internalIsoAt,internalOrderAt,arrowAt,realize_transitiveCodeAt R,
    realize_model_boundedAll R,realize_model_boundedEx R,Axioms.realize_all,Axioms.realize_imp,
    Axioms.realize_equiv,realize,realize_pairAt_any R M,realize_pairMemAt_any R M]
  constructor
  · rintro ⟨ht,⟨htot,hent,hs⟩,hon,hor⟩
    exact ⟨ht,htot,hent,fun x y z e₁ e₂ => hs x y z ⟨e₁,e₂⟩,hon,
      fun x y a b e₁ e₂ => hor x y a b ⟨e₁,e₂⟩⟩
  · intro h
    exact ⟨h.target_transitive,⟨h.total,h.entries,fun x y z t => h.single x y z t.1 t.2⟩,h.onto,
      fun x y a b t => h.order x y a b t.1 t.2⟩

def PredecessorSet (d rel x q : A) : Prop :=
  ∀ z, R z q ↔ R z d ∧ ordEdge R M rel z x

def predecessorAt {n} (d rel x q : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 q.succ) ((Formula.mem 0 d.succ).and
    (pairMemAt rel.succ 0 x.succ)))

theorem realize_predecessorAt {n} (d rel x q : Fin n) (ρ : Fin n → A) :
    realize R (predecessorAt d rel x q) ρ ↔ PredecessorSet R M (ρ d) (ρ rel) (ρ x) (ρ q) := by
  simp only [predecessorAt,PredecessorSet,ordEdge,realize,Axioms.realize_all,Axioms.realize_equiv,
    realize_pairMemAt_any R M]
  rfl

theorem exists_predecessorSet (d rel x : A) : ∃ q, PredecessorSet R M d rel x q := by
  exact sepExists R M d
    ⟨2,pairMemAt 1 0 2,![rel,x],by
      intro z
      exact realize_pairMemAt_any R M 1 0 2 (extend z ![rel,x])⟩

theorem predecessor_unique {d rel x p q : A} (hp : PredecessorSet R M d rel x p)
    (hq : PredecessorSet R M d rel x q) : p=q :=
  ext R M p q (fun z => (hp z).trans (hq z).symm)

def LocalType (d rel x b : A) : Prop :=
  ∃ q g : A, PredecessorSet R M d rel x q ∧ InternalOrderIso R M q rel b g

def localTypeAt {n} (d rel x b : Fin n) : Formula n :=
  .ex (.ex ((predecessorAt d.succ.succ rel.succ.succ x.succ.succ 1).and
    (internalIsoAt 1 rel.succ.succ b.succ.succ 0)))

theorem realize_localTypeAt {n} (d rel x b : Fin n) (ρ : Fin n → A) :
    realize R (localTypeAt d rel x b) ρ ↔ LocalType R M (ρ d) (ρ rel) (ρ x) (ρ b) := by
  simp only [localTypeAt,realize,realize_predecessorAt R M,realize_internalIsoAt R M,LocalType]
  rfl

#print axioms realize_internalIsoAt
#print axioms exists_predecessorSet
#print axioms realize_localTypeAt
end KaragilaYuan.SyntacticForcingModel.InternalZF
