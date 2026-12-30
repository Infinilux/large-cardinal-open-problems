import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! A concrete infinite permutation representation of the two-generator
relation in the paper. This replaces the use of Britton's lemma:
translate the integer coordinate, and match its two- and three-step
orbits by their explicit natural-number index. The finite-model
obstruction is then the order-of-element argument from §1. -/
namespace GarciaRegular

abbrev Ω := ℤ × ℤ

def aPerm : Equiv.Perm Ω where
  toFun p := (p.1+1,p.2)
  invFun p := (p.1-1,p.2)
  left_inv p := by simp
  right_inv p := by simp

def tMap (p : Ω) : Ω :=
  let i := 2*p.2 + (p.1 % 2)
  (3*(p.1 / 2) + (i % 3),i/3)

def tInv (p : Ω) : Ω :=
  let i := 3*p.2 + (p.1 % 3)
  (2*(p.1 / 3) + (i % 2),i/2)

lemma t_left (p : Ω) : tInv (tMap p) = p := by
  rcases p with ⟨z,n⟩
  simp only [tInv,tMap,Prod.mk.injEq]
  constructor <;> omega

lemma t_right (p : Ω) : tMap (tInv p) = p := by
  rcases p with ⟨z,n⟩
  simp only [tMap,tInv,Prod.mk.injEq]
  constructor <;> omega

def tPerm : Equiv.Perm Ω where
  toFun := tMap
  invFun := tInv
  left_inv := t_left
  right_inv := t_right

lemma a_pow_apply (m : ℕ) (p : Ω) : (aPerm ^ m) p = (p.1 + m,p.2) := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Equiv.Perm.mul_apply,ih]
    simp [aPerm,Nat.cast_succ,add_comm,add_left_comm]

lemma t_relation : tPerm * aPerm^2 * tPerm⁻¹ = aPerm^3 := by
  apply Equiv.ext
  intro p
  have h (q : Ω) : tPerm ((aPerm^2) q) = (aPerm^3) (tPerm q) := by
    rcases q with ⟨z,n⟩
    rw [a_pow_apply,a_pow_apply]
    simp only [tPerm,Equiv.coe_fn_mk,tMap,Prod.mk.injEq]
    constructor <;> omega
  simpa [Equiv.Perm.mul_apply] using h (tPerm⁻¹ p)

lemma t_noncommute : aPerm * (tPerm * aPerm * tPerm⁻¹) ≠
    (tPerm * aPerm * tPerm⁻¹) * aPerm := by
  intro h
  have hv := congrArg (fun π : Equiv.Perm Ω => π (0,0)) h
  have h1 : (aPerm * (tPerm * aPerm * tPerm⁻¹)) (0,0) = (2,0) := by decide
  have h2 : ((tPerm * aPerm * tPerm⁻¹) * aPerm) (0,0) = (3,0) := by decide
  rw [h1,h2] at hv
  exact (by decide : ((2,0) : Ω) ≠ (3,0)) hv

abbrev G := Subgroup.closure ({aPerm,tPerm} : Set (Equiv.Perm Ω))

def a : G := ⟨aPerm,Subgroup.subset_closure (by simp)⟩
def t : G := ⟨tPerm,Subgroup.subset_closure (by simp)⟩

lemma group_relation : t * a ^ 2 * t⁻¹ = a ^ 3 := by
  apply Subtype.ext
  exact t_relation

lemma group_noncommute : a * (t * a * t⁻¹) ≠ (t * a * t⁻¹) * a := by
  intro h
  exact t_noncommute (congrArg Subtype.val h)

instance groupInfinite : Infinite G := by
  apply Infinite.of_injective (fun n : ℕ => a^n)
  intro m n h
  have hp := congrArg (fun g : G => (g : Equiv.Perm Ω) (0,0)) h
  change (aPerm^m) (0,0) = (aPerm^n) (0,0) at hp
  rw [a_pow_apply,a_pow_apply] at hp
  have he := congrArg Prod.fst hp
  simp only [zero_add] at he
  exact_mod_cast he

/-- The relation t a² t⁻¹=a³ in any finite group forces a to
commute with t a t⁻¹. -/
theorem finite_obstruction {H : Type*} [Group H] [Finite H] (a t : H)
    (h : t * a^2 * t⁻¹ = a^3) : a * (t * a * t⁻¹) = (t * a * t⁻¹) * a := by
  let b := t * a * t⁻¹
  have hb2 : b^2 = a^3 := by
    calc
      b^2 = t * a^2 * t⁻¹ := by dsimp [b]; rw [pow_two,pow_two]; group
      _ = _ := h
  have conj : SemiconjBy t a b := by
    change t*a=b*t
    dsimp [b]; group
  have ho : orderOf a = orderOf b := conj.orderOf_eq t
  have ord := congrArg orderOf hb2
  rw [orderOf_pow,orderOf_pow,←ho] at ord
  let m := orderOf a
  have hm : 0 < m := orderOf_pos_iff.mpr (isOfFinOrder_of_finite a)
  change m / m.gcd 2 = m / m.gcd 3 at ord
  have hp2 := Nat.gcd_pos_of_pos_right m (by decide : 0<2)
  have hp3 := Nat.gcd_pos_of_pos_right m (by decide : 0<3)
  have hu2 := Nat.le_of_dvd (by decide : 0<2) (Nat.gcd_dvd_right m 2)
  have hu3 := Nat.le_of_dvd (by decide : 0<3) (Nat.gcd_dvd_right m 3)
  have hc2 : m.gcd 2 = 1 ∨ m.gcd 2 = 2 := by omega
  have hc3 : m.gcd 3 = 1 ∨ m.gcd 3 = 3 := by
    have hd := Nat.gcd_dvd_right m 3
    rcases (show m.gcd 3 = 1 ∨ m.gcd 3 = 2 ∨ m.gcd 3 = 3 by omega) with h|h|h
    · exact Or.inl h
    · rw [h] at hd
      norm_num at hd
    · exact Or.inr h
  have mul2 := Nat.div_mul_cancel (Nat.gcd_dvd_left m 2)
  have mul3 := Nat.div_mul_cancel (Nat.gcd_dvd_left m 3)
  have g2 : m.gcd 2 = 1 := by
    rcases hc2 with h|h
    · exact h
    · rcases hc3 with h'|h'
      · rw [h] at ord mul2
        rw [h'] at ord mul3
        omega
      · rw [h] at ord mul2
        rw [h'] at ord mul3
        omega
  have odd : m%2=1 := by
    by_contra he
    have even : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have gg := Nat.dvd_gcd even (dvd_refl 2)
    rw [g2] at gg
    norm_num at gg
  have exp : 2*(m/2+1)=m+1 := by omega
  have hbpow : b^m=1 := by
    change b^(orderOf a)=1
    rw [ho,pow_orderOf_eq_one]
  have repr : b = (a^3)^(m/2+1) := by
    rw [←hb2,←pow_mul,exp,pow_succ,hbpow,one_mul]
  change a*b=b*a
  rw [repr,←pow_mul,←pow_succ',←pow_succ]

#print axioms group_relation
#print axioms group_noncommute
#print axioms finite_obstruction
end GarciaRegular
