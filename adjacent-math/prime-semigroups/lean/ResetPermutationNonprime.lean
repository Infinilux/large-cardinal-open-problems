/- McKenzie–McNulty–Taylor, Bergman Q5.2；
TwoUnaryNonPrimeness.md §2，一个全局复位与一个置换。 -/
module
public import AffineNonprime
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open Function
namespace Tu
universe u
variable {A : Type u}

/-- 原代数的置换和复位（复位符号 i 可任选）。 -/
@[expose] public def tu_reset_perm (i : Fin 2) (c : A) (σ : Equiv.Perm A) : Ops A :=
  fun j x => if j = i then c else σ x

/-- 真正的有限单循环：由一点可迭代到任意点且该点周期，
其最小周期即载体基数。 -/
private theorem tu_full_period {V : Type u} [Finite V] (f : V → V) (x : V)
    (hp : x ∈ periodicPts f) (h : ∀ y, ∃ n, f^[n] x = y) :
    IsPeriodicPt f (Nat.card V) x := by
  let F : Fin (minimalPeriod f x) → V := fun n => f^[n.val] x
  have hi : Injective F := by
    intro m n e
    apply Fin.ext
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod m.isLt n.isLt).mp e
  have hs : Surjective F := by
    intro y
    obtain ⟨n,hn⟩ := h y
    exact ⟨⟨n % minimalPeriod f x, Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts hp)⟩,
      (iterate_mod_minimalPeriod_eq (n := n)).trans hn⟩
  have hc := Nat.card_eq_of_bijective F ⟨hi,hs⟩
  rw [Nat.card_fin] at hc
  rw [← hc]
  exact isPeriodicPt_minimalPeriod f x

private theorem tu_shift_iterate {L : ℕ} [NeZero L] (n : ℕ) (z : ULift.{u} (ZMod L)) :
    (fun x => x + 1)^[n] z = z+(n : ULift.{u} (ZMod L)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',ih,Nat.cast_succ,add_assoc]

/-- 一个平移循环若含有原代数作为直因子，两因子都由任意一点走遍。
其周期分别为 n,m；若 n∣m 且 m<L，这与原循环长度 L 矛盾。 -/
private theorem tu_shift_no_factor [Finite A] (p : Ops A) (i : Fin 2)
    {L m : ℕ} [NeZero L] (hm : 0 < m) (hmL : m < L)
    (hc : L = Nat.card A*m) (hd : Nat.card A ∣ m)
    (X : Ops (ULift.{u} (ZMod L))) (hX : ∀ z, X i z = z+1) : ¬ tu_factor p X := by
  rintro ⟨W,hW,hN,w,⟨e⟩⟩
  let Z := ULift.{u} (ZMod L)
  let : Finite W := hW
  have hcard : Nat.card Z = L := by rw [Nat.card_ulift,Nat.card_zmod]
  let b := e.equiv (0:Z)
  have hn : 0 < Nat.card A := by
    by_contra! h
    have hh : L = 0 := by rw [hc,show Nat.card A = 0 by omega,zero_mul]
    exact NeZero.ne L hh
  have hWc : Nat.card W = m := by
    have he := Nat.card_congr e.equiv
    change Nat.card Z = Nat.card (A × W) at he
    rw [hcard,Nat.card_prod,hc] at he
    exact Nat.eq_of_mul_eq_mul_left hn he.symm
  have hshift (k : ℕ) : (X i)^[k] (0:Z) = (k:Z) := by
    rw [show X i = fun z => z + 1 from funext hX,tu_shift_iterate,zero_add]
  have hreach (z : Z) : ∃ k, (X i)^[k] (0:Z) = z := by
    refine ⟨z.down.val,?_⟩
    rw [hshift]
    exact ULift.ext (ZMod.natCast_zmod_val z.down)
  have hZ : IsPeriodicPt (X i) L (0:Z) := by
    change (X i)^[L] (0:Z) = 0
    rw [hshift]
    apply ULift.down_injective
    change (L:ZMod L) = 0
    exact (ZMod.natCast_eq_zero_iff L L).mpr dvd_rfl
  have hsem : Semiconj e.equiv (X i) (tu_prod p w i) := e.op i
  have h₁ : Semiconj (fun z => (e.equiv z).1) (X i) (p i) :=
    fun z => congrArg Prod.fst (hsem z)
  have h₂ : Semiconj (fun z => (e.equiv z).2) (X i) (w i) :=
    fun z => congrArg Prod.snd (hsem z)
  have hP : IsPeriodicPt (p i) (Nat.card A) b.1 := by
    apply tu_full_period _ _ (mk_mem_periodicPts (NeZero.pos L) (hZ.map h₁))
    intro y
    obtain ⟨k,hk⟩ := hreach (e.equiv.symm (y,b.2))
    refine ⟨k,?_⟩
    rw [← h₁.iterate_right k (0:Z),hk]
    exact congrArg Prod.fst (e.equiv.apply_symm_apply _)
  have hQ : IsPeriodicPt (w i) m b.2 := by
    rw [← hWc]
    apply tu_full_period _ _ (mk_mem_periodicPts (NeZero.pos L) (hZ.map h₂))
    intro y
    obtain ⟨k,hk⟩ := hreach (e.equiv.symm (b.1,y))
    refine ⟨k,?_⟩
    rw [← h₂.iterate_right k (0:Z),hk]
    exact congrArg Prod.snd (e.equiv.apply_symm_apply _)
  obtain ⟨k,hk⟩ := hd
  have hp : IsPeriodicPt (p i) m b.1 := hk ▸ hP.mul_const k
  have he : (X i)^[m] (0:Z) = 0 := e.equiv.injective (Prod.ext
    ((h₁.iterate_right m (0:Z)).trans hp)
    ((h₂.iterate_right m (0:Z)).trans hQ))
  rw [hshift] at he
  have hh : (m:ZMod L) = 0 := congrArg ULift.down he
  exact (not_le_of_gt hmL) (Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff m L).mp hh))

/-- σ^L=1 时，置换 σ 的循环作用沿 ZMod L 延拓；
这是纸稿用来统一各个周期长度的真实群同态。 -/
private theorem tu_rotation (σ : Equiv.Perm A) (L : ℕ) (h : σ^L = 1) :
    ∃ R : ULift.{u} (ZMod L) → Equiv.Perm A,
      R 0 = 1 ∧ ∀ z, R (z+1) = σ*R z := by
  let f : ℤ →+ Additive (Equiv.Perm A) := {
    toFun := fun k => Additive.ofMul (σ^k)
    map_zero' := by rfl
    map_add' := fun x y => by exact zpow_add σ x y }
  have hf : f L = 0 := by
    change σ ^ (L:ℤ) = 1
    simpa using h
  let ρ := ZMod.lift L ⟨f,hf⟩
  let R : ULift.{u} (ZMod L) → Equiv.Perm A := fun z => (ρ z.down).toMul
  have h1 : ρ (1 : ZMod L) = Additive.ofMul σ := by
    rw [show (1:ZMod L) = ((1:ℤ):ZMod L) by simp,ZMod.lift_coe]
    change Additive.ofMul (σ ^ (1:ℤ)) = _
    rw [zpow_one]
  refine ⟨R,?_,?_⟩
  · exact ρ.map_zero
  · intro z
    change (ρ (z.down+1)).toMul = _
    rw [add_comm,map_add,h1]
    rfl

/-- 对任意非平凡有限载体，一个全局复位和一个置换不能组成素代数。 -/
public theorem tu_reset_perm_nonprime [Finite A] [Nontrivial A] (i : Fin 2) (c : A)
    (σ : Equiv.Perm A) : ¬ tu_prime (tu_reset_perm i c σ) := by
  classical
  let n := Nat.card A
  let m := n*orderOf σ
  let L := n*m
  have hn : 1 < n := Finite.one_lt_card
  have hm : 0 < m := Nat.mul_pos (lt_trans zero_lt_one hn) (orderOf_pos σ)
  have hL : 0 < L := Nat.mul_pos (lt_trans zero_lt_one hn) hm
  have hmL : m < L := by simpa [L] using Nat.mul_lt_mul_of_pos_right hn hm
  let : NeZero L := ⟨hL.ne'⟩
  let Z := ULift.{u} (ZMod L)
  let D := ULift.{u} (Fin m)
  let d₀ : D := ULift.up ⟨0,hm⟩
  have hZ : Nat.card Z = L := by rw [Nat.card_ulift,Nat.card_zmod]
  have hD : Nat.card D = m := by rw [Nat.card_ulift,Nat.card_fin]
  have hσ : σ^L = 1 := by
    rw [show L = orderOf σ*(n*n) by dsimp [L,m]; ring,pow_mul,pow_orderOf_eq_one,one_pow]
  obtain ⟨R,hR,hs⟩ := tu_rotation σ L hσ
  have hCard : Nat.card (A × D) = Nat.card Z := by rw [Nat.card_prod,hD,hZ]
  obtain ⟨e₀⟩ := Finite.card_eq.mp hCard
  let E : A × D ≃ Z := e₀.trans (Equiv.swap (e₀ (c,d₀)) 0)
  have hE : E (c,d₀) = 0 := Equiv.swap_apply_left _ _
  let P := tu_reset_perm i c σ
  let X : Ops Z := fun k z => if k = i then 0 else z+1
  let W : Ops (D × Z) := fun k z => if k = i then (d₀,0) else (z.1,z.2+1)
  -- σ 的动作随时钟坐标解扭；第一坐标再加时钟值，恢复 X×X 的同时平移。
  let e : A × (D × Z) ≃ Z × Z := {
    toFun := fun (a,d,z) => (E ((R z).symm a,d)+z,z)
    invFun := fun (x,y) => (R y (E.symm (x-y)).1,(E.symm (x-y)).2,y)
    left_inv := by rintro ⟨a,d,z⟩; simp
    right_inv := by rintro ⟨x,y⟩; simp }
  let f : Iso (tu_prod P W) (tu_prod X X) := {
    equiv := e
    op := fun k t => by
      rcases t with ⟨a,d,z⟩
      by_cases hk : k = i
      · simp [P,tu_reset_perm,tu_prod,W,X,e,hk,hR]
        exact hE
      · have ht : (R (z+1)).symm (σ a) = (R z).symm a := by
          rw [hs]
          apply (σ*R z).injective
          rw [Equiv.apply_symm_apply]
          change σ a = σ (R z ((R z).symm a))
          rw [Equiv.apply_symm_apply]
        simp [P,tu_reset_perm,tu_prod,W,X,e,hk,ht,add_assoc] }
  obtain ⟨j,hj⟩ := exists_ne i
  have hx := tu_shift_no_factor P j hm hmL (rfl : L = Nat.card A*m)
    (show Nat.card A ∣ m from ⟨orderOf σ,rfl⟩) X (fun z => by simp [X,hj])
  intro hp
  exact (hp Z Z inferInstance inferInstance ⟨0⟩ ⟨0⟩ X X
    ⟨_,inferInstance,⟨(d₀,0)⟩,W,⟨tu_symm f⟩⟩).elim hx hx

/-- 任意两个实际运算中，一个全局复位、另一个双射的精确结论。 -/
public theorem tu_one_reset_nonprime [Finite A] [Nontrivial A] (a : Ops A)
    (i j : Fin 2) (hij : i ≠ j) (c : A) (hc : ∀ x, a i x = c)
    (hbij : Bijective (a j)) : ¬ tu_prime a := by
  let σ : Equiv.Perm A := Equiv.ofBijective (a j) hbij
  have hall (k : Fin 2) : k = i ∨ k = j := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  have he : a = tu_reset_perm i c σ := by
    funext k x
    rcases hall k with rfl|rfl
    · simpa [tu_reset_perm] using hc x
    · exact (ite_eq_right hij.symm).symm
  rw [he]
  exact tu_reset_perm_nonprime i c σ

/-- §1 的恒等退化情形：若两运算均为恒等，取素数 ℓ∣n，
两因子的循环数为 n/ℓ、1，而其乘积可分解为 n 个 ℓ 循环。 -/
public theorem tu_identity_nonprime [Finite A] [Nontrivial A] :
    ¬ tu_prime (fun (_ : Fin 2) (x : A) => x) := by
  classical
  let n := Nat.card A
  have hn : 1 < n := Finite.one_lt_card
  obtain ⟨ℓ,hℓ,k,hk⟩ := Nat.exists_prime_and_dvd (ne_of_gt hn)
  have hkpos : 0 < k := by
    by_contra! hh
    rw [show k = 0 by omega,mul_zero] at hk
    omega
  let : Fact ℓ.Prime := ⟨hℓ⟩
  let D := ULift.{u} (Fin k)
  let Z := ULift.{u} (ZMod ℓ)
  let P : Ops A := fun _ x => x
  let X : Ops (D × Z) := fun i x => if i = 0 then (x.1,x.2+1) else x
  let Y : Ops Z := fun i z => if i = 0 then z+1 else z
  have hZ : Nat.card Z = ℓ := by rw [Nat.card_ulift,Nat.card_zmod]
  have hD : Nat.card D = k := by rw [Nat.card_ulift,Nat.card_fin]
  have hX : Nat.card (D × Z) = n := by rw [Nat.card_prod,hD,hZ,mul_comm,hk]
  obtain ⟨E⟩ := (Finite.card_eq (α := D × Z) (β := A)).mp hX
  -- 两个循环同步移动，其差不变；以 D×Z 的基数 n 将差坐标化为 P。
  let e : (D × Z) × Z ≃ A × Z := {
    toFun := fun ((d,z),t) => (E (d,z-t),t)
    invFun := fun (a,t) => (((E.symm a).1,(E.symm a).2+t),t)
    left_inv := by rintro ⟨⟨d,z⟩,t⟩; simp
    right_inv := by rintro ⟨a,t⟩; simp }
  let f : Iso (tu_prod X Y) (tu_prod P Y) := {
    equiv := e
    op := fun i x => by
      rcases x with ⟨⟨d,z⟩,t⟩
      by_cases hi : i = 0 <;> simp [tu_prod,P,X,Y,e,hi,add_sub_add_right_eq_sub] }
  -- 同等大小且有恒等代数为直因子，则余因子单点，两个运算均恒等。
  have excluder {B : Type u} (b : Ops B) (h : Nat.card B ≤ n)
      (hb : ∃ z : B, b 0 z ≠ z) : ¬ tu_factor P b := by
    rintro ⟨T,hT,hN,w,⟨g⟩⟩
    have hc := Nat.card_congr g.equiv
    rw [Nat.card_prod] at hc
    have hle : n*Nat.card T ≤ n*1 := by
      change Nat.card A*Nat.card T ≤ Nat.card A*1
      rw [← hc,mul_one]
      exact h
    let : Finite T := hT
    let : Nonempty T := hN
    have hTcard : Nat.card T = 1 := by
      apply le_antisymm (Nat.le_of_mul_le_mul_left hle (by omega : 0 < n))
      exact Nat.card_pos
    have hsub := (Nat.card_eq_one_iff_unique.mp hTcard).1
    obtain ⟨z,hz⟩ := hb
    apply hz
    apply g.equiv.injective
    exact (g.op 0 z).trans (Prod.ext rfl (hsub.elim _ _))
  let d : D := ULift.up ⟨0,hkpos⟩
  have h1 : ∀ z : Z, z+1 ≠ z := fun z h => one_ne_zero ((add_left_cancel (show z+1=z+0 from h.trans (add_zero z).symm)))
  have hx := excluder X hX.le ⟨(d,0),fun h => h1 0 (congrArg Prod.snd h)⟩
  have hy := excluder Y (hZ.symm ▸ Nat.le_of_dvd (by omega : 0 < n) ⟨k,hk⟩) ⟨0,h1 0⟩
  intro h
  exact (h (D × Z) Z inferInstance inferInstance ⟨(d,0)⟩ ⟨0⟩ X Y
    ⟨Z,inferInstance,⟨0⟩,Y,⟨f⟩⟩).elim hx hy

end Tu
