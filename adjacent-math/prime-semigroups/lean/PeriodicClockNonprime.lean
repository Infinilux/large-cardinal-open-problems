/- McKenzie–McNulty–Taylor, Bergman Q5.2；
TwoUnaryNonPrimeness.md §4 的素数周期点计数障碍。 -/
module
public import AffineNonprime
public import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.QuotientGroup

open Function Set
namespace Tu

universe u
variable {A B C : Type u}

/-- 直积同构保持每个运算的指定周期点数，而且周期点集合本身为直积。 -/
private theorem tu_period_card {a : Ops A} {b : Ops B} {c : Ops C}
    (e : Iso a (tu_prod b c)) (i : Fin 2) (n : ℕ) :
    Nat.card (ptsOfPeriod (a i) n) =
      Nat.card (ptsOfPeriod (b i) n)*Nat.card (ptsOfPeriod (c i) n) := by
  have h : Semiconj e.equiv (a i) (tu_prod b c i) := e.op i
  have f := e.equiv.subtypeEquiv (p := fun x => x ∈ ptsOfPeriod (a i) n)
    (q := fun x => x ∈ ptsOfPeriod (tu_prod b c i) n) (fun x => by
      change (a i)^[n] x = x ↔ (tu_prod b c i)^[n] (e.equiv x) = e.equiv x
      rw [← h.iterate_right n x,e.equiv.injective.eq_iff])
  have h₁ : Semiconj Prod.fst (tu_prod b c i) (b i) := fun _ => rfl
  have h₂ : Semiconj Prod.snd (tu_prod b c i) (c i) := fun _ => rfl
  let g : ptsOfPeriod (tu_prod b c i) n ≃ ptsOfPeriod (b i) n × ptsOfPeriod (c i) n := {
    toFun := fun t => (⟨t.val.1,by
      exact ((h₁.iterate_right n t.val).symm.trans (congrArg Prod.fst t.property))⟩,
      ⟨t.val.2,by exact ((h₂.iterate_right n t.val).symm.trans (congrArg Prod.snd t.property))⟩)
    invFun := fun t => ⟨(t.1,t.2),by
      apply Prod.ext
      · exact (h₁.iterate_right n _).trans t.1.property
      · exact (h₂.iterate_right n _).trans t.2.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact (Nat.card_congr (f.trans g)).trans (Nat.card_prod _ _)

private theorem tu_period_one (f : A → A) : ptsOfPeriod f 1 = fixedPoints f := by
  ext x; simp [ptsOfPeriod,IsPeriodicPt,fixedPoints,IsFixedPt]

/-- 限制到 ℓ 周期点后，原运算的 ℓ 次迭代为恒等。
复用 Mathlib 素数阶置换周期计数定理，得到 ℓ 周期点数同余固定点数。 -/
private theorem tu_prime_period_mod [Finite A] (f : A → A) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    Nat.card (ptsOfPeriod f ℓ) ≡ Nat.card (fixedPoints f) [MOD ℓ] := by
  classical
  let T := ptsOfPeriod f ℓ
  let g : T → T := fun t => ⟨f t.val,by
    change f^[ℓ] (f t.val) = f t.val
    rw [← iterate_succ_apply,iterate_succ_apply',t.property]⟩
  have hsem : Semiconj Subtype.val g f := fun _ => rfl
  have hg : g^[ℓ^1] = id := by
    rw [pow_one]
    funext t
    exact Subtype.ext ((hsem.iterate_right ℓ t).trans t.property)
  let : Fact ℓ.Prime := ⟨hℓ⟩
  let := Fintype.ofFinite T
  have h : Nat.card T ≡ Nat.card (fixedPoints g) [MOD ℓ] := by
    simpa only [Nat.card_eq_fintype_card] using (Equiv.Perm.card_fixedPoints_modEq hg)
  let e : fixedPoints g ≃ fixedPoints f := {
    toFun := fun x => ⟨x.val.val,congrArg Subtype.val x.property⟩
    invFun := fun x => ⟨⟨x.val,x.property.iterate ℓ⟩,Subtype.ext x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rwa [Nat.card_congr e] at h

section Counts

variable {G : Type u} [Group G] (a : Ops A) (s : Fin 2 → G) (i : Fin 2)

/-- 时钟扭曲迭代直接计算：原运算迭代 n 次，指标乘生成元逆元的 n 次幂。 -/
private theorem tu_twist_iterate (n : ℕ) (f : G → A) (t : G) :
    (tu_twist a s i)^[n] f t = (a i)^[n] (f (((s i)⁻¹)^n*t)) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    change a i ((tu_twist a s i)^[n] f ((s i)⁻¹*t)) =
      a i ((a i)^[n] (f (((s i)⁻¹)^(n+1)*t)))
    rw [ih,pow_succ,mul_assoc]

private theorem tu_period_coords {ℓ : ℕ} (hℓ : 0 < ℓ) (hpow : (s i)^ℓ = 1)
    (hper : periodicPts (a i) ⊆ fixedPoints (a i)) (f : ptsOfPeriod (tu_twist a s i) ℓ)
    (t : G) : f.val t ∈ fixedPoints (a i) := by
  apply hper
  apply mk_mem_periodicPts hℓ
  change (a i)^[ℓ] (f.val t) = f.val t
  have h := congrFun f.property t
  rw [tu_twist_iterate a s i,inv_pow,hpow,inv_one,one_mul] at h
  exact h

/-- 当原周期点皆固定时，时钟的 ℓ 周期点正是全部固定点元组，
实际基数为 r^ℓ（群基数为 ℓ）。 -/
public theorem tu_clock_period_count [Finite A] [Finite G] {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hg : Nat.card G = ℓ) (hpow : (s i)^ℓ = 1)
    (hper : periodicPts (a i) ⊆ fixedPoints (a i)) :
    Nat.card (ptsOfPeriod (tu_twist a s i) ℓ) = Nat.card (fixedPoints (a i))^ℓ := by
  let e : ptsOfPeriod (tu_twist a s i) ℓ ≃ (G → fixedPoints (a i)) := {
    toFun := fun f t => ⟨f.val t,tu_period_coords a s i hℓ hpow hper f t⟩
    invFun := fun f => ⟨fun t => (f t:A),by
      funext t
      rw [tu_twist_iterate a s i,inv_pow,hpow,inv_one,one_mul]
      exact (f t).property.iterate ℓ⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_fun,hg]

/-- 若群由该生成元生成，固定时钟元组必为常值，
所以固定时钟元组与原固定点一一对应。 -/
public theorem tu_clock_single_fixed_count {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hpow : (s i)^ℓ = 1) (hgen : Subgroup.zpowers (s i) = ⊤)
    (hper : periodicPts (a i) ⊆ fixedPoints (a i)) :
    Nat.card (fixedPoints (tu_twist a s i)) = Nat.card (fixedPoints (a i)) := by
  have hcoord (f : fixedPoints (tu_twist a s i)) (t : G) :
      f.val t ∈ fixedPoints (a i) :=
    tu_period_coords a s i hℓ hpow hper ⟨f.val,f.property.iterate ℓ⟩ t
  have hconst (f : fixedPoints (tu_twist a s i)) : ∀ t, f.val t = f.val 1 := by
    let H : Subgroup G := {
      carrier := {g | ∀ t, f.val (g*t) = f.val t}
      one_mem' := by intro t; simp
      mul_mem' := fun {g h} hg hh t => by rw [mul_assoc,hg (h*t),hh t]
      inv_mem' := fun {g} hg t => by
        have h := hg (g⁻¹*t)
        simpa [← mul_assoc] using h.symm }
    have hh (t : G) : f.val (s i*t) = f.val t := by
      have h := congrFun f.property (s i*t)
      change a i (f.val ((s i)⁻¹*(s i*t))) = f.val (s i*t) at h
      rw [← mul_assoc,inv_mul_cancel,one_mul,hcoord f t] at h
      exact h.symm
    have hH : Subgroup.zpowers (s i) ≤ H := Subgroup.zpowers_le.mpr hh
    rw [hgen] at hH
    intro t
    have ht : t ∈ H := hH (Subgroup.mem_top _)
    simpa using ht 1
  let e : fixedPoints (tu_twist a s i) ≃ fixedPoints (a i) := {
    toFun := fun f => ⟨f.val 1,hcoord f 1⟩
    invFun := fun c => ⟨fun _ => c.val,funext fun t => c.property⟩
    left_inv := fun f => Subtype.ext (funext fun t => (hconst f t).symm)
    right_inv := fun _ => rfl }
  exact Nat.card_congr e

end Counts

/-- 素数时钟障碍：若一个运算只有固定的周期点且至少有两个固定点，
并且某运算非双射，则该有限两一元代数不是素代数。 -/
public theorem tu_periodic_nonprime [Finite A] (a : Ops A) (i j : Fin 2)
    (hn : ¬ Bijective (a j)) (hper : periodicPts (a i) ⊆ fixedPoints (a i))
    (hr : 1 < Nat.card (fixedPoints (a i))) : ¬ tu_prime a := by
  classical
  let : Nonempty A := Nonempty.map Subtype.val (Nat.card_pos_iff.mp (lt_trans zero_lt_one hr)).1
  let r := Nat.card (fixedPoints (a i))
  obtain ⟨ℓ,hℓ,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hr)
  let : Fact ℓ.Prime := ⟨hℓ⟩
  let G := Multiplicative (ULift.{u} (ZMod ℓ))
  let g : G := Multiplicative.ofAdd (ULift.up 1)
  let s : Fin 2 → G := fun k => if k = i then g else 1
  have hG : Nat.card G = ℓ := by
    change Nat.card (ULift.{u} (ZMod ℓ)) = ℓ
    rw [Nat.card_ulift,Nat.card_zmod]
  have hg : g ≠ 1 := by
    intro e
    have h : (1 : ZMod ℓ) = 0 := congrArg (fun t : G => t.toAdd.down) e
    exact one_ne_zero h
  have hp : (s i)^ℓ = 1 := by
    have h : g^Nat.card G = 1 := pow_card_eq_one'
    rw [hG] at h
    simpa [s] using h
  have hgen : Subgroup.zpowers (s i) = ⊤ := by
    rw [show s i = g from ite_eq_left rfl]
    exact zpowers_eq_top_of_prime_card hG hg
  let X := tu_twist a s
  let Y := tu_regular s
  have hXℓ : Nat.card (ptsOfPeriod (X i) ℓ) = r^ℓ :=
    tu_clock_period_count a s i hℓ.pos hG hp hper
  have hX₁ : Nat.card (fixedPoints (X i)) = r :=
    tu_clock_single_fixed_count a s i hℓ.pos hp hgen hper
  have hx : ¬ tu_factor a X := by
    rintro ⟨W,hW,hNW,w,⟨e⟩⟩
    have h1 := tu_period_card e i 1
    rw [tu_period_one,tu_period_one,tu_period_one,hX₁] at h1
    have h1' : Nat.card (fixedPoints (w i)) = 1 :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) (by simpa [r] using h1.symm)
    have h₂ := tu_period_card e i ℓ
    have ha : ptsOfPeriod (a i) ℓ = fixedPoints (a i) := by
      ext x
      exact ⟨fun h => hper (mk_mem_periodicPts hℓ.pos h),fun h => h.iterate ℓ⟩
    rw [hXℓ,ha] at h₂
    have hrp : r^ℓ = r*r^(ℓ-1) := by
      rw [← pow_succ',Nat.sub_add_cancel hℓ.one_lt.le]
    change r^ℓ = r*Nat.card (ptsOfPeriod (w i) ℓ) at h₂
    rw [hrp] at h₂
    have h₂' : Nat.card (ptsOfPeriod (w i) ℓ) = r^(ℓ-1) :=
      Nat.eq_of_mul_eq_mul_left (lt_trans zero_lt_one hr) h₂.symm
    let : Finite W := hW
    have hm := tu_prime_period_mod (w i) hℓ
    rw [h1',h₂'] at hm
    have hz : r^(ℓ-1) ≡ 0 [MOD ℓ] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_trans hd (dvd_pow_self _ (Nat.sub_ne_zero_of_lt hℓ.one_lt)))
    exact hℓ.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (hm.symm.trans hz))
  intro h
  exact (h (G → A) G inferInstance inferInstance inferInstance ⟨1⟩ X Y
    (tu_twist_product_factor a s)).elim hx (tu_regular_not_factor a s j hn)

end Tu
