import KY.Names

/-! Local no-choice. We use rows of partial binary functions and only
the forcing laws required at a single coordinate. -/
namespace KY
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ A V C : M.Domain}

abbrev Bits (D : Type u) := D → D → D → D → Option Bool

namespace Bits
variable {D : Type u}

def Extends (q p : Bits D) : Prop :=
  ∀ a n x d b, p a n x d = some b → q a n x d = some b

def Compatible (p q : Bits D) : Prop :=
  ∀ a n x d b c, p a n x d = some b → q a n x d = some c → b = c

def Blank (p : Bits D) (a n z : D) : Prop := ∀ d, p a n z d = none

noncomputable def swap (p : Bits D) (a n x z : D) : Bits D := by
  classical
  exact fun i m y d => if i = a ∧ m = n then
    if y = x then p i m z d else if y = z then p i m x d else p i m y d
    else p i m y d

theorem compatibleSwap {p : Bits D} {a n z} (x) (fresh : p.Blank a n z) :
    p.Compatible (p.swap a n x z) := by
  intro i m y d b c hp hq
  unfold swap at hq
  split at hq
  · rename_i loc
    obtain ⟨rfl,rfl⟩ := loc
    split at hq
    · rw [fresh d] at hq
      contradiction
    · split at hq
      · rename_i eq
        rw [eq,fresh d] at hp
        contradiction
      · exact Option.some.inj (hp.symm.trans hq)
  · exact Option.some.inj (hp.symm.trans hq)

def join (p q : Bits D) : Bits D := fun a n x d => (p a n x d).or (q a n x d)

theorem joinLeft (p q : Bits D) : (p.join q).Extends p := by
  intro a n x d b hb
  unfold join
  rw [hb]
  rfl

theorem joinRight {p q : Bits D} (h : p.Compatible q) : (p.join q).Extends q := by
  intro a n x d b hb
  unfold join
  cases hp : p a n x d with
  | none => exact hb
  | some v => exact congrArg some (h a n x d v b hp hb)
end Bits

namespace Action
variable (s : Action M ω κ A)

/-- Inputs from a forcing interpretation. The last three laws are the
atomic truth, equivariance and consistency laws, not a no-choice hypothesis.
Here forces includes the assertion that the name is a function.
A bit position is (coordinate, block, row, bit). -/
structure Cohen (Z : M.Models ZF) (V C : M.Domain) where
  legal : Bits M.Domain → Prop
  valid : M.Domain → M.Domain → Prop
  real : M.Domain → M.Domain → M.Domain → M.Domain
  forces : Bits M.Domain → s.Name → M.Domain → M.Domain → M.Domain → Prop
  index : M.Domain → M.Domain
  base : M.Domain → s.Name
  family : Fn0_d A V C
  blocks : ∀ a B, Rd_entry_d a B C → Fn0_d ω V B
  rows : ∀ a B n b, Rd_entry_d a B C → Rd_entry_d n b B →
    ∀ y, M.mem y b ↔ ∃ x, valid a x ∧ real a n x = y
  column : ∀ n, M.mem n ω → ∀ p,
    Fn0_d A V (s.val (s.act p (base n))) ∧ ∀ a, M.mem a A →
      valid a (s.perm p a n (index a)) ∧
      Rd_entry_d a (real a n (s.perm p a n (index a))) (s.val (s.act p (base n)))
  support : ∀ w : M.Domain, ∃ t m, s.val t = w ∧ M.mem m ω ∧ s.Fixed m t
  fresh : ∀ q, legal q → ∀ a, M.mem a A → ∀ n, M.mem n ω →
    ∀ x, valid a x → ∃ z, valid a z ∧ x ≠ z ∧ q.Blank a n z
  join : ∀ p q, legal p → legal q → p.Compatible q → legal (p.join q)
  stronger : ∀ p q, legal q → q.Extends p → ∀ t a n x, forces p t a n x → forces q t a n x
  truth : ∀ t a n x, M.mem a A → M.mem n ω → valid a x →
    M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) (s.val t) →
    Rd_entry_d n (real a n x) (s.val t) → ∃ q, legal q ∧ forces q t a n x
  symmetry : ∀ q t a n x z, legal q → M.mem a A → M.mem n ω → valid a x → valid a z →
    forces q t a n x → ∃ p, s.H n p ∧ legal (q.swap a n x z) ∧
      forces (q.swap a n x z) (s.act p t) a n z
  consistent : ∀ q t a n x z, legal q →
    forces q t a n x → forces q t a n z → x = z

variable {Z : M.Models ZF} (c : s.Cohen Z V C)
include c

theorem excludesRow {w : M.Domain} (wf : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) w)
    {a} (ha : M.mem a A) :
    ∃ m, M.mem m ω ∧ ∀ x, c.valid a x → ¬ Rd_entry_d m (c.real a m x) w := by
  obtain ⟨t,m,rfl,hm,fix⟩ := c.support w
  refine ⟨m,hm,fun x vx hx => ?_⟩
  obtain ⟨q,hq,force⟩ := c.truth t a m x ha hm vx wf hx
  obtain ⟨z,vz,ne,fresh⟩ := c.fresh q hq a ha m hm x vx
  obtain ⟨p,hp,ok,force'⟩ := c.symmetry q t a m x z hq ha hm vx vz force
  rw [fix p hp] at force'
  have compat := Bits.compatibleSwap x fresh
  have joint := c.join q _ hq ok compat
  exact ne (c.consistent _ t a m x z joint
    (c.stronger q _ joint (Bits.joinLeft _ _) _ _ _ _ force)
    (c.stronger _ _ joint (Bits.joinRight compat) _ _ _ _ force'))

theorem noChoice (w : M.Domain) : Bans A V C ω w := by
  intro a ha B _ ab pick
  obtain ⟨n,hn,bad⟩ := s.excludesRow c (fn0_function_l (ZF.modelsKP Z) pick.1).1 ha
  obtain ⟨b,_,nb,y,_,ny,yb⟩ := pick.2 n hn
  obtain ⟨x,vx,rfl⟩ := (c.rows a B n b ab nb y).mp yb
  exact bad x vx ny

end Action
end KY
