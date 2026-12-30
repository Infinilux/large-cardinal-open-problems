import Mitchell.Cuts
import Mitchell.Cantor

/-! # Simultaneous, mutually incomparable copies of countable orders -/
namespace Mitchell
open Slots
universe u v

namespace Fibre
variable {B : Type v} (c : B → Branch) (r : B → Nat → Nat → Prop)

def order (s t : B × Nat) : Prop := s.1 = t.1 ∧ r s.1 s.2 t.2

theorem strict (hr : ∀ b, Strict (r b)) : Strict (order r) where
  irrefl s h := (hr s.1).irrefl s.2 h.2
  trans := by
    rintro ⟨b,i⟩ ⟨d,k⟩ ⟨f,m⟩ ⟨e,h⟩ ⟨e',h'⟩
    change b = d at e
    change d = f at e'
    subst d f
    exact ⟨rfl,(hr b).trans h h'⟩

/-- Even tests ask if there is a weak successor with a specified index.
Odd tests fix one bit of the component label. -/
def test (n : Nat) (s : B × Nat) : Prop :=
  (∃ i, (s.2 = i ∨ r s.1 s.2 i) ∧ n = 2*i) ∨
  (∃ k, n = 2*(2*k + Branch.bit (c s.1 k))+1)

def data (hc : Function.Injective c) (hr : ∀ b, Strict (r b)) : Cuts (order r) where
  color := Prod.snd
  apart := by
    rintro ⟨b,i⟩ ⟨d,k⟩ ⟨_,h⟩ e
    change i = k at e
    subst k
    exact (hr b).irrefl i h
  test := test c r
  down := by
    rintro n ⟨b,i⟩ ⟨d,k⟩ ⟨e,h⟩ ht
    change b = d at e
    subst d
    rcases ht with ⟨l,hl,hn⟩|⟨m,hm⟩
    · change k = l ∨ r b k l at hl
      have hil : r b i l := hl.elim (fun e => e ▸ h) ((hr b).trans h)
      exact .inl ⟨l,.inr hil,hn⟩
    · exact .inr ⟨m,hm⟩
  split := by
    rintro ⟨b,i⟩ ⟨d,k⟩ hne hn
    by_cases e : b = d
    · subst d
      refine ⟨2*k,.inl ⟨k,.inl rfl,rfl⟩,?_⟩
      rintro (⟨l,hl,eq⟩|⟨m,hm⟩)
      · have e : l = k := by omega
        subst l
        change i = k ∨ r b i k at hl
        exact hl.elim (fun h => hne (by rw [h])) (fun h => hn ⟨rfl,h⟩)
      · omega
    · have ne : c b ≠ c d := fun h => e (hc h)
      obtain ⟨l,hl⟩ : ∃ l, c b l ≠ c d l := Classical.byContradiction fun h =>
        ne (funext fun l => Classical.byContradiction fun a => h ⟨l,a⟩)
      refine ⟨2*(2*l + Branch.bit (c d l))+1,.inr ⟨l,rfl⟩,?_⟩
      rintro (⟨_,_,he⟩|⟨k,hk⟩)
      · omega
      · change 2*(2*l + Branch.bit (c d l))+1 = 2*(2*k + Branch.bit (c b k))+1 at hk
        have hi : 2*l + Branch.bit (c d l) = 2*k + Branch.bit (c b k) := by omega
        have bits (a : Bool) : Branch.bit a ≤ 1 := by cases a <;> decide
        have he : l = k := by have := bits (c d l); have := bits (c b k); omega
        subst k
        apply hl
        cases hx : c b l <;> cases hy : c d l <;> first | rfl | simp [hx, hy, Branch.bit] at hi

end Fibre

variable {lam : V.{u}}

/-- A whole family indexed by binary sequences can be realized at once.
The critical point depends exactly on the natural-number coordinate.
There are no comparisons between different components. -/
theorem simultaneous {B : Type v} (E₀ : RankExtender lam)
    (c : B → Branch) (hc : Function.Injective c)
    (r : B → Nat → Nat → Prop) (hr : ∀ b, Strict (r b)) :
    ∃ E : B × Nat → RankExtender lam, Function.Injective (fun s => (E s).code) ∧
      (∀ s t, (E s).crit = (E t).crit ↔ s.2 = t.2) ∧
      ∀ s t, (E s).Mitchell (E t) ↔ s.1 = t.1 ∧ r s.1 s.2 t.2 :=
  from_separating_downsets E₀ (Fibre.strict r hr) (Fibre.data c r hc hr)

structure OrderCode where
  rel : Nat → Nat → Prop
  strict : Strict rel

noncomputable def OrderCode.bits (b : OrderCode) : Branch :=
  open Classical in fun k => decide (∃ n m, k = cell n m ∧ b.rel n m)

theorem OrderCode.bit_iff (b : OrderCode) (n m : Nat) :
    b.bits (cell n m) = true ↔ b.rel n m := by
  classical
  unfold bits
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨i,k,e,h⟩
    obtain ⟨rfl,rfl⟩ := cell_inj e
    exact h
  · exact fun h => ⟨n,m,rfl,h⟩

theorem OrderCode.bits_inj : Function.Injective OrderCode.bits := by
  rintro ⟨r,hr⟩ ⟨s,hs⟩ h
  have e : r = s := by
    funext n m
    apply propext
    exact ((bit_iff ⟨r,hr⟩ n m).symm.trans (by rw [h])).trans (bit_iff ⟨s,hs⟩ n m)
  subst s
  rfl

/-- A single induced family containing a component for every strict
partial order on the naturals, with distinct codes on all vertices. -/
theorem all_orders_at_once (E₀ : RankExtender lam) :
    ∃ E : OrderCode × Nat → RankExtender lam, Function.Injective (fun s => (E s).code) ∧
      (∀ s t, (E s).crit = (E t).crit ↔ s.2 = t.2) ∧
      ∀ s t, (E s).Mitchell (E t) ↔ s.1 = t.1 ∧ s.1.rel s.2 t.2 :=
  simultaneous E₀ OrderCode.bits OrderCode.bits_inj OrderCode.rel OrderCode.strict

end Mitchell
