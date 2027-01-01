import OrdinalAnnouncement
import Mathlib.SetTheory.Cardinal.Arithmetic

set_option warningAsError true

/-! # 无限序数秩的双主体 S5 模型达到世界数下界 -/
namespace OrdinalAnnouncement
open Ordinal Cardinal
universe u
variable {γ : Ordinal.{u}}

def path : {a : Ordinal.{u}}→Tree γ a→List (Set.Iio γ)
  | a,.root h => [⟨a,h⟩]
  | a,.child t h => ⟨a,h.trans (rank_lt ⟨_,t⟩)⟩ :: path t

theorem path_ne {a : Ordinal.{u}} (t : Tree γ a) : path t≠[] := by cases t <;> simp [path]

noncomputable def read_path : List (Set.Iio γ) → Option (Node γ)
  | [] => none
  | [a] => some ⟨a.val,.root a.property⟩
  | a::b::l =>
    match read_path (b::l) with
    | none => none
    | some x => if h : a.val<x.1 then some ⟨a.val,.child x.2 h⟩ else none

theorem read_write {a : Ordinal.{u}} (t : Tree γ a) :
    read_path (path t) = some (⟨a,t⟩ : Node γ) := by
  induction t with
  | root h => rfl
  | child t h ih =>
    rw [path]
    cases e : path t with
    | nil => exact (path_ne t e).elim
    | cons b l => rw [e] at ih; simp [read_path,ih,h]

theorem path_inj : Function.Injective (fun x : Node γ => path x.2) := by
  intro x y h
  have e := congrArg read_path h
  rcases x with ⟨a,t⟩; rcases y with ⟨b,s⟩
  exact Option.some.inj ((read_write t).symm.trans (e.trans (read_write s)))

theorem iio_infinite_card (h : omega0≤γ) : ℵ₀≤#(Set.Iio γ) := by
  have e : ℵ₀≤γ.card := le_of_not_gt (fun k => (not_lt_of_ge h) (card_lt_aleph0.mp k))
  rw [cardinalMk_Iio]
  simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{u+1,u}.mpr e

theorem node_card (h : omega0≤γ) : #(Node γ) = #(Set.Iio γ) := by
  have e := iio_infinite_card h
  let := Cardinal.infinite_iff.mpr e
  apply le_antisymm
  · rw [← Cardinal.mk_list_eq_mk (Set.Iio γ)]
    exact Cardinal.mk_le_of_injective path_inj
  · exact Cardinal.mk_le_of_injective
      (f:=fun a : Set.Iio γ => (⟨a.val,.root a.property⟩ : Node γ))
      (fun a b h => Subtype.ext (congrArg Sigma.fst h))

def anchor_code : Anchor→Fin 4
  | .r => 0
  | .s => 1
  | .t => 2
  | .u => 3

theorem anchor_inj : Function.Injective anchor_code := by
  intro a b h; cases a <;> cases b <;> first | rfl | contradiction

/-- 无限下降树森林加四个永久点，世界数仍恰好等于目标序数的基数。 -/
theorem world_card (h : omega0≤γ) : #(World γ) = Cardinal.lift.{u+1} γ.card := by
  unfold World
  rw [Cardinal.mk_sum,Cardinal.lift_id'.{0,u+1},node_card h]
  have e := iio_infinite_card h
  have f : #Anchor≤4 := (Cardinal.mk_le_of_injective anchor_inj).trans (by simp)
  have g := Cardinal.lift_le.{u+1,0}.mpr (f.trans (Cardinal.natCast_le_aleph0 (n:=4)))
  rw [Cardinal.lift_aleph0] at g
  rw [Cardinal.add_eq_left e (g.trans e),cardinalMk_Iio]

/-- 原纸稿无限秩达界：具体双主体初始 S5 模型的首稳阶段与世界数同时精确。 -/
theorem infinite_rank_sharp (h : omega0≤γ) (e : {a : Ordinal.{u} // a<γ}→Bool) (ε : Bool) :
    (∀ i,Equivalence (rel (γ:=γ) i)) ∧ #(World γ)=Cardinal.lift.{u+1} γ.card ∧
      ∀ α,stable rel (valu e ε) ann α ↔ γ≤α :=
  ⟨s5,world_card h,exact_rank e ε⟩

end OrdinalAnnouncement
