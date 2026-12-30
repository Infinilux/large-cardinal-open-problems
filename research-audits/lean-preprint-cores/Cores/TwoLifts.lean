import Cores.Descent
import Cores.Master

/-!
# Two uses of the isolated supercompact lift

Each invocation has two diagonalizations and a transfer along the
ground tail. The first residual master is obtained by directed closure.
In the killing iteration one must check end-extension coordinatewise.
-/
namespace WSC
open Std
universe u

/-- Predicates of the current target. Here small means size ≤ η.
The antichain count in ready is *external*, at most η⁺.
The internal game has length <η⁺. -/
structure Step where
  P : Type u
  G : Type u
  le : P → P → Prop
  mem : P → G → Prop
  gen : G → Prop
  image : P → Prop
  closed : Prop
  game : Prop
  count : Prop
  diag : closed → game → count → ∀ p, ∃ g, gen g ∧ mem p g
  up : ∀ g p q, gen g → mem p g → le p q → mem q g

def Step.Ready (D : Step) := D.closed ∧ D.game ∧ D.count
def Step.Master (D : Step) := ∃ p, ∀ q, D.image q → D.le p q
def Step.Lifts (D : Step) (g : D.G) := D.gen g ∧ ∀ q, D.image q → D.mem q g

theorem Step.lift {D : Step} (ok : D.Ready) (m : D.Master) : ∃ g, D.Lifts g := by
  obtain ⟨p,hp⟩ := m
  obtain ⟨g,hg,h⟩ := D.diag ok.1 ok.2.1 ok.2.2 p
  exact ⟨g,hg,fun q hq => D.up g p q hg h (hp q hq)⟩

variable {O : Type u}

structure Lift (W : World O) (k η : O) where
  first : Step.{u}
  good : first.Ready
  top : first.Master
  next : first.G → Step.{u}
  ready : ∀ g, first.Lifts g → (next g).Ready
  width : (g : first.G) → (next g).G → Prop
  narrow : ∀ g h, first.Lifts g → (next g).Lifts h → width g h
  distributive : Prop
  tail : distributive
  full : (g : first.G) → (next g).G → Prop
  transfer : ∀ g h, first.Lifts g → (next g).Lifts h → width g h → distributive → full g h
  /-- Full lift with the old η-seed, hence a normal fine measure. -/
  seed : ∀ g h, full g h → W.superc k η

variable {W : World O} {k η : O}

theorem double_lift (L : Lift W k η)
    (master : ∀ g, L.first.Lifts g → (L.next g).Master) : W.superc k η := by
  obtain ⟨g,hg⟩ := Step.lift L.good L.top
  obtain ⟨h,hh⟩ := Step.lift (L.ready g hg) (master g hg)
  exact L.seed g h (L.transfer g h hg hh (L.narrow g h hg hh) L.tail)

structure Directed (D : Step.{u}) where
  inM : (D.P → Prop) → Prop
  small : (D.P → Prop) → Prop
  old : inM D.image
  size : small D.image
  dir : ∀ p q, D.image p → D.image q → ∃ r, D.image r ∧ D.le r p ∧ D.le r q
  bound : ∀ A, inM A → small A →
    (∀ p q, A p → A q → ∃ r, A r ∧ D.le r p ∧ D.le r q) → ∃ p, ∀ q, A q → D.le p q

theorem first_lift (L : Lift W k η)
    (data : ∀ g, L.first.Lifts g → Directed (L.next g)) : W.superc k η := by
  apply double_lift L
  intro g hg
  let D := data g hg
  exact D.bound _ D.old D.size D.dir

variable [LT O] [LE O] [IsLinearOrder O] [LawfulOrderLT O]

structure Support (D : Step.{u}) (η : O) where
  Coord : Type u
  idx : Coord → Type u
  stage : Coord → O
  config : ∀ i, Coordinate (idx i) O η (stage i)
  /-- Easton union of the supports and recursion through names.
  The local conditions must be supplied, not merely a bound on maxima. -/
  assemble : (∀ i, ∃ B m, Legal (config i).sing (stage i) B m ∧
    ∀ j, EndExt B ((config i).A j) ((config i).top j)) → D.Master

theorem second_lift (L : Lift W k η)
    (data : ∀ g, L.first.Lifts g → Support (L.next g) η) : W.superc k η := by
  apply double_lift L
  intro g hg
  let D := data g hg
  exact D.assemble (fun i => ⟨_,_,coordinate_master (D.config i)⟩)

end WSC
