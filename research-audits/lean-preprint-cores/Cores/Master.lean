import Cores.Woodin

/-!
# Master at a club-shooting coordinate

The index type I ranges over those members of the directed image
family whose support contains this coordinate. Closure is expressed
using positive limit points only. The dense domination assumption
is needed even at coordinates outside the pointwise image.
-/
namespace WSC
open Std
universe u
variable {I O : Type u} [LE O] [LT O] [IsLinearOrder O] [LawfulOrderLT O]

theorem from_not_lt {a b : O} (h : ¬a < b) : b ≤ a := by
  rcases (le_total : b ≤ a ∨ a ≤ b) with g|g
  · exact g
  · exact Classical.byContradiction (fun e => h (lt_iff_le_and_not_ge.mpr ⟨g,e⟩))

def EndExt (B A : O → Prop) (m : O) := ∀ x, x ≤ m → (B x ↔ A x)

def Legal (sing : O → Prop) (α : O) (A : O → Prop) (m : O) :=
  m < α ∧ A m ∧ (∀ x, A x → x ≤ m ∧ sing x) ∧
    ∀ a, (∃ b, b < a) → Above A a → A a

structure Coordinate (I O : Type u) [LE O] [LT O] (l α : O) where
  card : O → Prop
  sing : O → Prop
  cf : O → O
  A : I → O → Prop
  top : I → O
  legal : ∀ i, Legal sing α (A i) (top i)
  directed : ∀ i j, ∃ k, EndExt (A k) (A i) (top i) ∧ EndExt (A k) (A j) (top j)
  high : ∃ i, l < top i
  sup : O
  below : sup < α
  upper : ∀ i, top i ≤ sup
  cofinal : ∀ b, b < sup → ∃ i, b < top i
  isCard : ∀ x, sing x → card x
  limitCard : ∀ s, (∀ b, b < s → ∃ c, b < c ∧ c < s ∧ card c) → card s
  smallCof : ∀ s (g : I → O), (∀ i, g i < s) → (∀ b, b < s → ∃ i, b < g i) → cf s ≤ l
  singular : ∀ x, card x → cf x < x → sing x

variable {l α : O} (C : Coordinate I O l α)

theorem sup_legal : C.sing C.sup := by
  by_cases h : ∃ i, C.top i = C.sup
  · obtain ⟨i,hi⟩ := h
    rw [←hi]
    exact ((C.legal i).2.2.1 _ (C.legal i).2.1).2
  have lt (i) : C.top i < C.sup := lt_iff_le_and_not_ge.mpr
    ⟨C.upper i,fun e => h ⟨i,le_antisymm (C.upper i) e⟩⟩
  obtain ⟨i,hi⟩ := C.high
  have small := C.smallCof _ _ lt C.cofinal
  refine C.singular _ (C.limitCard _ ?_) (lt_of_le_of_lt small (lt_trans hi (lt i)))
  intro b hb
  obtain ⟨j,hj⟩ := C.cofinal b hb
  exact ⟨_,hj,lt j,C.isCard _ (((C.legal j).2.2.1 _ (C.legal j).2.1).2)⟩

def Joined (x : O) := x = C.sup ∨ ∃ i, C.A i x

omit [LawfulOrderLT O] in
theorem join_extends (i) : EndExt (Joined C) (C.A i) (C.top i) := by
  intro x hx
  constructor
  · rintro (rfl|⟨j,hj⟩)
    · exact (le_antisymm (C.upper i) hx) ▸ (C.legal i).2.1
    obtain ⟨k,hi,h⟩ := C.directed i j
    exact (hi x hx).mp ((h x ((C.legal j).2.2.1 x hj).1).mpr hj)
  · exact fun hi => Or.inr ⟨i,hi⟩

theorem coordinate_master :
    Legal C.sing α (Joined C) C.sup ∧ ∀ i, EndExt (Joined C) (C.A i) (C.top i) := by
  have below (x) (hx : Joined C x) : x ≤ C.sup ∧ C.sing x := by
    rcases hx with rfl|⟨i,hi⟩
    · exact ⟨le_refl _,sup_legal C⟩
    obtain ⟨le,sing⟩ := (C.legal i).2.2.1 x hi
    exact ⟨le_trans le (C.upper i),sing⟩
  refine ⟨⟨C.below,Or.inl rfl,below,?_⟩,join_extends C⟩
  intro a pos limit
  have le : a ≤ C.sup := by
    apply from_not_lt
    intro h
    obtain ⟨x,hx,_,mem⟩ := limit _ h
    exact not_lt_of_ge (below x mem).1 hx
  by_cases eq : C.sup ≤ a
  · exact Or.inl (le_antisymm le eq)
  obtain ⟨i,hi⟩ := C.cofinal a (lt_iff_le_and_not_ge.mpr ⟨le,eq⟩)
  refine Or.inr ⟨i,(C.legal i).2.2.2 a pos ?_⟩
  intro b hb
  obtain ⟨x,hx,hxa,h⟩ := limit b hb
  exact ⟨x,hx,hxa,(join_extends C i x (le_of_lt (lt_trans hxa hi))).mp h⟩

end WSC
