/-
Heisenberg group over a field: center, centralizers, commutator.

Source: `problems/pseudo-nilpotent-groups/paper/HeisenbergFieldClassification.md`,
§1 (uniform first-order field interpretation), first paragraph.

Formalized here, for a field `F` and the coordinate group `H(F)` with law
`(a,b,c)(a',b',c') = (a+a', b+b', c+c'+a*b')`:
* `H(F)` is a group (`Heisenberg.group`);
* the commutator in the paper's convention `[g,h] = g⁻¹h⁻¹gh` is the central
  element `(0,0, a*b' - a'*b)` (`comm_eq`);
* the center is exactly `{(0,0,c) : c ∈ F}` (`center_eq`);
* with `u = (1,0,0)`, `v = (0,1,0)`, the centralizer of `u` is the `a`-axis
  with arbitrary central coordinate, and the centralizer of `v` is the
  `b`-axis with arbitrary central coordinate (`centralizer_u_eq`,
  `centralizer_v_eq`); in particular `[u,v] = (0,0,1)` (`comm_u_v`).

Not formalized: the first-order interpretation of the field in the center,
and everything after §1 — the pseudo-finitely-generated / pseudo-polycyclic /
pseudo-Chernikov / pseudo-soluble-minimax classification (§2–§3), the
abelian-invariant obstruction (§4), the logical complexity result (§5), and
the finite-center-quotient reduction (§6).
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Ring

variable {F : Type*} [Field F]

/-- Coordinates `(a, b, c)` of the Heisenberg group `H(F)`. -/
structure Heisenberg (F : Type*) where
  a : F
  b : F
  c : F
deriving DecidableEq

namespace Heisenberg

@[ext]
theorem ext {g h : Heisenberg F} (ha : g.a = h.a) (hb : g.b = h.b) (hc : g.c = h.c) :
    g = h := by
  cases g; cases h; simp_all

instance : One (Heisenberg F) := ⟨⟨0, 0, 0⟩⟩

instance : Mul (Heisenberg F) :=
  ⟨fun g h => ⟨g.a + h.a, g.b + h.b, g.c + h.c + g.a * h.b⟩⟩

instance : Inv (Heisenberg F) :=
  ⟨fun g => ⟨-g.a, -g.b, g.a * g.b - g.c⟩⟩

@[simp] theorem one_a : (1 : Heisenberg F).a = 0 := rfl
@[simp] theorem one_b : (1 : Heisenberg F).b = 0 := rfl
@[simp] theorem one_c : (1 : Heisenberg F).c = 0 := rfl

@[simp] theorem mul_a (g h : Heisenberg F) : (g * h).a = g.a + h.a := rfl
@[simp] theorem mul_b (g h : Heisenberg F) : (g * h).b = g.b + h.b := rfl
@[simp] theorem mul_c (g h : Heisenberg F) : (g * h).c = g.c + h.c + g.a * h.b := rfl

@[simp] theorem inv_a (g : Heisenberg F) : g⁻¹.a = -g.a := rfl
@[simp] theorem inv_b (g : Heisenberg F) : g⁻¹.b = -g.b := rfl
@[simp] theorem inv_c (g : Heisenberg F) : g⁻¹.c = g.a * g.b - g.c := rfl

instance group : Group (Heisenberg F) where
  mul_assoc g h k := by ext <;> simp <;> ring
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by ext <;> simp <;> ring

/-- The element `u = (1, 0, 0)` of the paper. -/
def u : Heisenberg F := ⟨1, 0, 0⟩

/-- The element `v = (0, 1, 0)` of the paper. -/
def v : Heisenberg F := ⟨0, 1, 0⟩

/-- The commutator in the paper's convention `[g,h] = g⁻¹h⁻¹gh`. -/
def comm (g h : Heisenberg F) : Heisenberg F := g⁻¹ * h⁻¹ * g * h

/-- The commutator is central with central coordinate `a*b' - a'*b`. -/
theorem comm_eq (g h : Heisenberg F) :
    comm g h = ⟨0, 0, g.a * h.b - h.a * g.b⟩ := by
  ext <;> simp [comm] <;> ring

/-- In particular `[u,v] = (0,0,1)`, the multiplicative unit of the
interpreted field. -/
theorem comm_u_v : comm (u : Heisenberg F) v = ⟨0, 0, 1⟩ := by
  rw [comm_eq]; ext <;> simp [u, v]

/-- Two elements commute iff `a*b' = a'*b`. -/
theorem mul_eq_mul_iff (g h : Heisenberg F) :
    g * h = h * g ↔ g.a * h.b = h.a * g.b := by
  constructor
  · intro hgh
    have := congrArg Heisenberg.c hgh
    simp at this
    rw [add_comm g.c h.c, add_assoc, add_assoc] at this
    exact add_left_cancel (add_left_cancel this)
  · intro hab
    ext
    · simp [add_comm]
    · simp [add_comm]
    · simp only [mul_c]
      rw [hab]; ring

/-- Membership in the center: exactly the elements `(0,0,c)`. -/
theorem mem_center_iff (g : Heisenberg F) :
    (∀ h : Heisenberg F, h * g = g * h) ↔ g.a = 0 ∧ g.b = 0 := by
  constructor
  · intro hg
    constructor
    · have h := (mul_eq_mul_iff g v).mp (by rw [← hg v])
      simp [v] at h
      exact h
    · have h := (mul_eq_mul_iff g u).mp (by rw [← hg u])
      simp [u] at h
      exact h.symm
  · rintro ⟨ha, hb⟩ h
    rw [mul_eq_mul_iff]
    simp [ha, hb]

/-- The center is `{(0,0,c) : c ∈ F}`. -/
theorem center_eq :
    {g : Heisenberg F | ∀ h, h * g = g * h} =
      {g | g.a = 0 ∧ g.b = 0} := by
  ext g
  simp only [Set.mem_setOf_eq]
  exact mem_center_iff g

/-- The centralizer of `u = (1,0,0)` is the `a`-axis with arbitrary central
coordinate: exactly the elements with `b = 0`. -/
theorem centralizer_u_eq :
    {g : Heisenberg F | g * u = u * g} = {g | g.b = 0} := by
  ext g
  simp only [Set.mem_setOf_eq]
  rw [mul_eq_mul_iff]
  simp [u, eq_comm]

/-- The centralizer of `v = (0,1,0)` is the `b`-axis with arbitrary central
coordinate: exactly the elements with `a = 0`. -/
theorem centralizer_v_eq :
    {g : Heisenberg F | g * v = v * g} = {g | g.a = 0} := by
  ext g
  simp only [Set.mem_setOf_eq]
  rw [mul_eq_mul_iff]
  simp [v, eq_comm]

end Heisenberg
