import Mitchell.Bounded
import Mitchell.Ladder

/-! # Definability of the rank language in pure set theory -/
namespace Mitchell
open V
universe u

def Quaternary (R : V.{u} → V.{u} → V.{u} → V.{u} → Prop) : Prop :=
  ∀ {n} {a x y z : Env.{u} n → V.{u}}, Var a → Var x → Var y → Var z →
    BD (fun v => R (a v) (x v) (y v) (z v))

/-- Bounded formulas used to interpret projections and evaluation. -/
def NoPair (D z : V) := ¬ ∃ x, x ∈ᵥ D ∧ ∃ y, y ∈ᵥ D ∧ op x y = z
def LeftAt (D z x : V) := (∃ y, y ∈ᵥ D ∧ op x y = z) ∨ (NoPair D z ∧ z = x)
def RightAt (D z y : V) := (∃ x, x ∈ᵥ D ∧ op x y = z) ∨ (NoPair D z ∧ z = y)
def UniqueAt (D g x y : V) := ∀ t, t ∈ᵥ D → (op x t ∈ᵥ g ↔ t = y)
def EvalAt (D g x y : V) :=
  UniqueAt D g x y ∨ ((¬ ∃ v, v ∈ᵥ D ∧ UniqueAt D g x v) ∧ x = y)

theorem bd_edge : Ternary.{u} (fun x y z => op x y ∈ᵥ z) := by
  intro n x y z hx hy hz
  have h : BD (fun v => ∃ a, a ∈ᵥ z v ∧ op (x v) (y v) = a) := by
    apply BD.some hz
    exact bd_op hx.old hy.old .new
  exact h.congr (by intro v; simp)

theorem bd_noPair : Binary.{u} NoPair := by
  intro n D z hd hz
  unfold NoPair
  apply BD.neg
  apply BD.some hd
  apply BD.some hd.old
  exact bd_op Var.new.old .new hz.old.old

theorem bd_left : Ternary.{u} LeftAt := by
  intro n D z x hd hz hx
  unfold LeftAt
  apply BD.or
  · apply BD.some hd
    exact bd_op hx.old .new hz.old
  · exact (bd_noPair hd hz).and (BD.eq hz hx)

theorem bd_right : Ternary.{u} RightAt := by
  intro n D z y hd hz hy
  unfold RightAt
  apply BD.or
  · apply BD.some hd
    exact bd_op .new hy.old hz.old
  · exact (bd_noPair hd hz).and (BD.eq hz hy)

theorem bd_unique : Quaternary.{u} UniqueAt := by
  intro n D g x y hd hg hx hy
  unfold UniqueAt
  apply BD.all hd
  exact (bd_edge hx.old .new hg.old).iff (BD.eq .new hy.old)

theorem bd_eval : Quaternary.{u} EvalAt := by
  intro n D g x y hd hg hx hy
  unfold EvalAt
  apply BD.or (bd_unique hd hg hx hy)
  apply BD.and
  · apply BD.neg
    apply BD.some hd
    exact bd_unique hd.old hg.old hx.old .new
  · exact BD.eq hx hy

namespace Ladder
variable (A : Ladder.{u})

theorem op_eq (x y z : A.Carrier) :
    op (A.inc x) (A.inc y) = A.inc z ↔ ⟪x, y⟫ = z := by
  rw [← A.pair_inc]
  exact ⟨fun h => A.inc_inj h, fun h => congrArg _ h⟩

theorem code_not_pair (z : A.Carrier) :
    NoPair A.D (A.inc z) ↔ ¬ ∃ p : A.Carrier × A.Carrier, A.pair p.1 p.2 = z := by
  unfold NoPair
  apply not_congr
  constructor
  · rintro ⟨x,hx,y,hy,e⟩
    obtain ⟨a,rfl⟩ := A.exists_inc hx
    obtain ⟨b,rfl⟩ := A.exists_inc hy
    exact ⟨(a,b), (A.op_eq a b z).mp e⟩
  · rintro ⟨⟨a,b⟩,e⟩
    exact ⟨_, A.inside a, _, A.inside b, (A.op_eq _ _ _).mpr e⟩

theorem code_left (z x : A.Carrier) :
    LeftAt A.D (A.inc z) (A.inc x) ↔ π₁ z = x := by
  unfold LeftAt
  rw [code_not_pair]
  change _ ↔ (A.split z).1 = x
  constructor
  · rintro (⟨y,hy,e⟩|⟨h,e⟩)
    · obtain ⟨b,rfl⟩ := A.exists_inc hy
      rw [← A.inc_inj ((A.pair_inc x b).trans e), split_pair]
    · rw [split, dite_eq_right h]
      exact A.inc_inj e
  · intro e
    rw [split] at e
    split at e
    · rename_i h
      exact .inl ⟨_, A.inside h.choose.2, (A.op_eq _ _ _).mpr (by rw [← e]; exact h.choose_spec)⟩
    · rename_i h
      exact .inr ⟨h, congrArg A.inc e⟩

theorem code_right (z y : A.Carrier) :
    RightAt A.D (A.inc z) (A.inc y) ↔ π₂ z = y := by
  unfold RightAt
  rw [code_not_pair]
  change _ ↔ (A.split z).2 = y
  constructor
  · rintro (⟨x,hx,e⟩|⟨h,e⟩)
    · obtain ⟨a,rfl⟩ := A.exists_inc hx
      rw [← A.inc_inj ((A.pair_inc a y).trans e), split_pair]
    · rw [split, dite_eq_right h]
      exact A.inc_inj e
  · intro e
    rw [split] at e
    split at e
    · rename_i h
      exact .inl ⟨_, A.inside h.choose.1, (A.op_eq _ _ _).mpr (by rw [← e]; exact h.choose_spec)⟩
    · rename_i h
      exact .inr ⟨h, congrArg A.inc e⟩

theorem code_unique (g x y : A.Carrier) :
    UniqueAt A.D (A.inc g) (A.inc x) (A.inc y) ↔ A.unique g x y := by
  constructor
  · intro h z
    rw [pair_inc]
    exact (h _ (A.inside z)).trans ⟨fun e => A.inc_inj e, congrArg _⟩
  · intro h z hz
    obtain ⟨t,rfl⟩ := A.exists_inc hz
    rw [← pair_inc, h]
    exact ⟨congrArg _, fun e => A.inc_inj e⟩

theorem code_eval (g x y : A.Carrier) :
    EvalAt A.D (A.inc g) (A.inc x) (A.inc y) ↔ g •ᵣ x = y := by
  have e : (∃ v, v ∈ᵥ A.D ∧ UniqueAt A.D (A.inc g) (A.inc x) v) ↔
      ∃ t, A.unique g x t := by
    constructor
    · rintro ⟨v,hv,he⟩
      obtain ⟨t,rfl⟩ := A.exists_inc hv
      exact ⟨t, (A.code_unique _ _ _).mp he⟩
    · rintro ⟨t,ht⟩
      exact ⟨_, A.inside t, (A.code_unique _ _ _).mpr ht⟩
  unfold EvalAt
  rw [code_unique, e]
  change _ ↔ A.eval g x = y
  constructor
  · rintro (h|⟨h,he⟩)
    · exact A.eval_unique h
    · rw [eval, dite_eq_right h]
      exact A.inc_inj he
  · intro h
    rw [eval] at h
    split at h
    · rename_i hu
      exact .inl (h ▸ hu.choose_spec)
    · rename_i hu
      exact .inr ⟨hu, congrArg _ h⟩

end Ladder
end Mitchell
