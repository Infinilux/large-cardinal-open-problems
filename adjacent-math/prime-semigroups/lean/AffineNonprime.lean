/- McKenzie–McNulty–Taylor, Bergman Question 5.2；
TwoUnaryNonPrimeness.md §§4–5，仿射、二元及有限群时钟障碍。 -/
module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Function
namespace Tu

universe u
/-- 两个一元运算，无额外等式公理。 -/
public abbrev Ops (V : Type u) := Fin 2 → V → V

@[expose] public def tu_prod {A B : Type u} (a : Ops A) (b : Ops B) : Ops (A × B) :=
  fun i x => (a i x.1,b i x.2)

public structure Iso {A B : Type u} (a : Ops A) (b : Ops B) where
  equiv : A ≃ B
  op : ∀ i x, equiv (a i x) = b i (equiv x)

private def tu_symm {A B : Type u} {a : Ops A} {b : Ops B} (e : Iso a b) : Iso b a where
  equiv := e.equiv.symm
  op i x := by
    apply e.equiv.injective
    rw [e.equiv.apply_symm_apply,e.op,e.equiv.apply_symm_apply]

private def tu_trans {A B C : Type u} {a : Ops A} {b : Ops B} {c : Ops C}
    (e : Iso a b) (f : Iso b c) : Iso a c where
  equiv := e.equiv.trans f.equiv
  op i x := by simp only [Equiv.trans_apply,e.op,f.op]

private def tu_prod_iso {A B C D : Type u} {a : Ops A} {b : Ops B} {c : Ops C} {d : Ops D}
    (e : Iso a b) (f : Iso c d) : Iso (tu_prod a c) (tu_prod b d) where
  equiv := Equiv.prodCongr e.equiv f.equiv
  op i x := by simp [tu_prod,e.op,f.op]

/-- 真实直因子：存在有限非空代数 W 及两个运算均保持的直积同构。 -/
@[expose] public def tu_factor {P X : Type u} (p : Ops P) (x : Ops X) : Prop :=
  ∃ (W : Type u) (_ : Finite W) (_ : Nonempty W) (w : Ops W), Nonempty (Iso x (tu_prod p w))

/-- 原题的素性针对所有有限非空代数的直积。 -/
@[expose] public def tu_prime {P : Type u} (p : Ops P) : Prop :=
  ∀ (X Y : Type u) (_ : Finite X) (_ : Finite Y) (_ : Nonempty X) (_ : Nonempty Y)
    (x : Ops X) (y : Ops Y), tu_factor p (tu_prod x y) → tu_factor p x ∨ tu_factor p y

private theorem tu_factor_congr {P Q X : Type u} {p : Ops P} {q : Ops Q} (e : Iso p q) (x : Ops X) :
    tu_factor p x ↔ tu_factor q x := by
  have forward {A B : Type u} {a : Ops A} {b : Ops B} (g : Iso a b) (h : tu_factor a x) :
      tu_factor b x := by
    obtain ⟨W,hf,hn,w,⟨f⟩⟩ := h
    exact ⟨W,hf,hn,w,⟨tu_trans f (tu_prod_iso g ⟨Equiv.refl W,fun _ _ => rfl⟩)⟩⟩
  exact ⟨forward e,forward (tu_symm e)⟩

private theorem tu_prime_congr {P Q : Type u} {p : Ops P} {q : Ops Q} (e : Iso p q) :
    tu_prime p ↔ tu_prime q := by
  constructor
  · intro hp X Y hX hY hNX hNY x y h
    have hh := hp X Y hX hY hNX hNY x y ((tu_factor_congr e _).mpr h)
    exact hh.imp (tu_factor_congr e _).mp (tu_factor_congr e _).mp
  · intro hq X Y hX hY hNX hNY x y h
    have hh := hq X Y hX hY hNX hNY x y ((tu_factor_congr e _).mp h)
    exact hh.imp (tu_factor_congr e _).mpr (tu_factor_congr e _).mpr

/-- 两个运算的共同不动点。 -/
@[expose] public def tu_fixed {V : Type u} (p : Ops V) : Prop :=
  ∃ v, ∀ i, p i v = v

private theorem tu_fixed_iso {A B : Type u} {a : Ops A} {b : Ops B} (e : Iso a b) :
    tu_fixed a ↔ tu_fixed b := by
  have ff {X Y : Type u} {x : Ops X} {y : Ops Y} (g : Iso x y) :
      tu_fixed x → tu_fixed y := by
    rintro ⟨z,hz⟩
    exact ⟨g.equiv z,fun i => (g.op i z).symm.trans (congrArg g.equiv (hz i))⟩
  exact ⟨ff e,ff (tu_symm e)⟩

private theorem tu_fixed_prod {A B : Type u} (a : Ops A) (b : Ops B) :
    tu_fixed (tu_prod a b) ↔ tu_fixed a ∧ tu_fixed b := by
  constructor
  · rintro ⟨⟨x,y⟩,h⟩
    exact ⟨⟨x,fun i => congrArg Prod.fst (h i)⟩,⟨y,fun i => congrArg Prod.snd (h i)⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    exact ⟨(x,y),fun i => Prod.ext (hx i) (hy i)⟩

/-- 同等大小的非空载体若有直因子关系，二者的共同不动点性质必相同。 -/
private theorem tu_same_card_fixed {A B : Type u} [Finite A] [Nonempty A]
    (a : Ops A) (b : Ops B) (hc : Nat.card B = Nat.card A) (h : tu_factor a b) :
    tu_fixed a ↔ tu_fixed b := by
  obtain ⟨W,hf,hn,w,⟨e⟩⟩ := h
  have he := Nat.card_congr e.equiv
  rw [Nat.card_prod,hc] at he
  have hW : Nat.card W = 1 := by
    have hp : 0 < Nat.card A := Nat.card_pos
    have hh : Nat.card A*Nat.card W = Nat.card A*1 := by simpa using he.symm
    exact Nat.eq_of_mul_eq_mul_left hp hh
  obtain ⟨hw,hnw⟩ := Nat.card_eq_one_iff_unique.mp hW
  obtain ⟨t⟩ := hnw
  have hfW : tu_fixed w := ⟨t,fun _ => hw.elim _ _⟩
  rw [tu_fixed_iso e,tu_fixed_prod,and_iff_left hfW]

variable {V : Type u} [AddCommGroup V]

@[expose] public def tu_affine (L : Fin 2 → V →+ V) (d : Fin 2 → V) : Ops V :=
  fun i v => L i v+d i

/-- 选两个仿射常数，使新代数恰与原代数的共同不动点性质相反。
共同固定点常数至多 |V| 种，而全部常数对有 |V|² 种。 -/
private theorem tu_opposite [Finite V] [Nontrivial V]
    (L : Fin 2 → V →+ V) (d : Fin 2 → V) :
    ∃ e : Fin 2 → V, tu_fixed (tu_affine L e) ↔ ¬ tu_fixed (tu_affine L d) := by
  by_cases hp : tu_fixed (tu_affine L d)
  · let f : V → Fin 2 → V := fun v i => v-L i v
    have hs : ¬ Surjective f := by
      intro h
      have hc := Nat.card_le_card_of_surjective f h
      rw [Nat.card_fun,Nat.card_fin] at hc
      have hv : 1 < Nat.card V := Finite.one_lt_card
      nlinarith
    obtain ⟨e,he⟩ : ∃ e : Fin 2 → V, ∀ v, f v ≠ e := by simpa [Surjective] using hs
    refine ⟨e,?_⟩
    constructor
    · rintro ⟨v,hv⟩
      exact (he v (funext fun i => by
        have h := hv i
        change L i v + e i = v at h
        change v-L i v = e i
        calc
          v-L i v = (L i v+e i)-L i v := congrArg (fun t => t-L i v) h.symm
          _ = e i := by abel)).elim
    · exact fun hn => (hn hp).elim
  · exact ⟨fun _ => 0,⟨fun _ => hp,fun _ => ⟨0,fun i => by simp [tu_affine]⟩⟩⟩

/-- 任意有限非平凡阿贝尔群上的两个仿射一元运算，所得代数都不是素代数。 -/
public theorem tu_affine_nonprime [Finite V] [Nontrivial V]
    (L : Fin 2 → V →+ V) (d : Fin 2 → V) :
    ¬ tu_prime (tu_affine L d) := by
  let P := tu_affine L d
  obtain ⟨e,he⟩ := tu_opposite L d
  let X := tu_affine L e
  let U := tu_affine L (fun i => d i-e i)
  let q : Option V → V := fun b => b.getD 0
  let Y : Ops (Option V) := fun i b => some (U i (q b))
  have hq (i : Fin 2) (b : Option V) : q (Y i b) = U i (q b) := rfl
  -- y 是新添的点 none；旧点按照 U 运算。q 将新点映到 0。
  let g : Iso (tu_prod X Y) (tu_prod P Y) := {
    equiv := {
      toFun := fun t => (t.1+q t.2,t.2)
      invFun := fun t => (t.1-q t.2,t.2)
      left_inv := fun t => by simp
      right_inv := fun t => by simp }
    op := fun i t => by
      change (X i t.1+q (Y i t.2),Y i t.2) = (P i (t.1+q t.2),Y i t.2)
      apply Prod.ext
      · change X i t.1+q (Y i t.2) = P i (t.1+q t.2)
        rw [hq]
        dsimp [X,P,U,tu_affine]
        rw [map_add]; abel
      · rfl }
  have hprod : tu_factor P (tu_prod X Y) :=
    ⟨Option V,inferInstance,⟨none⟩,Y,⟨g⟩⟩
  have hx : ¬ tu_factor P X := by
    intro h
    have hh := tu_same_card_fixed P X rfl h
    by_cases hp : tu_fixed P
    · exact (he.mp (hh.mp hp)) hp
    · exact hp (hh.mpr (he.mpr hp))
  have hy : ¬ tu_factor P Y := by
    rintro ⟨W,hw,hn,w,⟨f⟩⟩
    have hh := Nat.card_congr f.equiv
    rw [Finite.card_option,Nat.card_prod] at hh
    have hd : Nat.card V ∣ Nat.card V+1 := ⟨Nat.card W,hh⟩
    have h1 : Nat.card V ∣ 1 := by
      have h := Nat.dvd_sub hd (dvd_refl (Nat.card V))
      simpa using h
    exact (ne_of_gt (Finite.one_lt_card : 1 < Nat.card V)) (Nat.dvd_one.mp h1)
  intro hp
  exact (hp V (Option V) inferInstance inferInstance ⟨0⟩ ⟨none⟩ X Y hprod).elim hx hy

/-- 原稿的全部二元排除：用实际同构将任意二元载体移到 Z/2Z。 -/
public theorem tu_two_nonprime {A : Type u} [Finite A] (hA : Nat.card A = 2) (p : Ops A) :
    ¬ tu_prime p := by
  let e₀ : A ≃ ZMod 2 := (Finite.equivFinOfCardEq hA).trans (ZMod.finEquiv 2).toEquiv
  let p₀ : Ops (ZMod 2) := fun i x => e₀ (p i (e₀.symm x))
  let e : A ≃ ULift.{u} (ZMod 2) := e₀.trans Equiv.ulift.symm
  let L' : Fin 2 → ULift.{u} (ZMod 2) →+ ULift.{u} (ZMod 2) :=
    fun i => AddMonoidHom.mulLeft (ULift.up ((p₀ i 1)-(p₀ i 0)))
  let d' : Fin 2 → ULift.{u} (ZMod 2) := fun i => ULift.up (p₀ i 0)
  have ha (i : Fin 2) (x : ZMod 2) :
      p₀ i x = ((p₀ i 1)-(p₀ i 0))*x + p₀ i 0 := by
    have h : x = 0 ∨ x = 1 := by
      let t : Fin 2 := x
      have ht : t.val = 0 ∨ t.val = 1 := by omega
      exact ht.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
    rcases h with rfl|rfl <;> simp
  let g : Iso p (tu_affine L' d') := {
    equiv := e
    op := fun i x => by
      apply ULift.down_injective
      change e₀ (p i x) = (p₀ i 1-p₀ i 0)*e₀ x+p₀ i 0
      rw [← ha]
      simp [p₀] }
  intro hp
  exact tu_affine_nonprime L' d' ((tu_prime_congr g).mp hp)

section GeneralClock
variable {A G : Type u} [Group G] (p : Ops A)

/-- 任意有限群时钟的扭曲幂与正则平移因子。 -/
@[expose] public def tu_twist (s : Fin 2 → G) : Ops (G → A) :=
  fun i f g => p i (f ((s i)⁻¹*g))

@[expose] public def tu_regular (s : Fin 2 → G) : Ops G :=
  fun i g => s i*g

/-- 纸稿的有限群时钟去扭：随第二坐标重排函数指标，
在直积中恢复逐坐标的原运算副本，因而原代数确为直因子。 -/
public theorem tu_twist_product_factor [Finite A] [Nonempty A] [Finite G] (s : Fin 2 → G) :
    tu_factor p (tu_prod (tu_twist p s) (tu_regular s)) := by
  classical
  let U : Ops (G → A) := fun i f t => p i (f t)
  let W : Ops ({t : G // t ≠ 1} → A) := fun i f t => p i (f t)
  let e : Iso (tu_prod (tu_twist p s) (tu_regular s)) (tu_prod U (tu_regular s)) := {
    equiv := {
      toFun := fun (f,b) => (fun t => f (b*t),b)
      invFun := fun (f,b) => (fun t => f (b⁻¹*t),b)
      left_inv := fun (f,b) => by simp
      right_inv := fun (f,b) => by simp }
    op := fun i (f,b) => by
      apply Prod.ext
      · funext t
        change p i (f ((s i)⁻¹*((s i*b)*t))) = p i (f (b*t))
        simp [mul_assoc]
      · rfl }
  let sp : Iso U (tu_prod p W) :=
    ⟨Equiv.funSplitAt (1:G) A,fun _ _ => rfl⟩
  let r : Iso (tu_prod U (tu_regular s)) (tu_prod (tu_prod p W) (tu_regular s)) :=
    tu_prod_iso sp ⟨Equiv.refl G,fun _ _ => rfl⟩
  let a : Iso (tu_prod (tu_prod p W) (tu_regular s)) (tu_prod p (tu_prod W (tu_regular s))) :=
    ⟨Equiv.prodAssoc _ _ _,fun _ _ => rfl⟩
  exact ⟨_,inferInstance,inferInstance,tu_prod W (tu_regular s),⟨tu_trans (tu_trans e r) a⟩⟩

/-- 第二因子全为置换，不能含有非置换原代数作为直因子。 -/
public theorem tu_regular_not_factor [Finite A] (s : Fin 2 → G) (i : Fin 2)
    (hn : ¬ Bijective (p i)) : ¬ tu_factor p (tu_regular s) := by
  rintro ⟨W,hW,hN,w,⟨e⟩⟩
  apply hn
  have hs : Surjective (p i) := by
    intro a
    obtain ⟨b⟩ := hN
    let t := e.equiv.symm (a,b)
    let z := (s i)⁻¹*t
    have hz : tu_regular s i z = t := by simp [tu_regular,z,← mul_assoc]
    have he := congrArg Prod.fst (e.op i z)
    rw [hz,show e.equiv t = (a,b) from e.equiv.apply_symm_apply _] at he
    exact ⟨(e.equiv z).1,he.symm⟩
  exact ⟨Finite.injective_iff_surjective.mpr hs,hs⟩

end GeneralClock

section Clock

variable {A : Type u} (p : Ops A) [Finite A]

/-- 最大可逆子代数：所有两个运算均为置换的子代数的并。 -/
@[expose] public def tu_core : Set A :=
  {a | ∃ S : Set A, a ∈ S ∧
    ∀ i, Set.MapsTo (p i) S S ∧ Set.SurjOn (p i) S S}

omit [Finite A] in
public theorem tu_core_map (i : Fin 2) : Set.MapsTo (p i) (tu_core p) (tu_core p) := by
  rintro a ⟨S,ha,hS⟩
  exact ⟨S,(hS i).1 ha,hS⟩

omit [Finite A] in
public theorem tu_core_surj (i : Fin 2) : Set.SurjOn (p i) (tu_core p) (tu_core p) := by
  rintro a ⟨S,ha,hS⟩
  obtain ⟨b,hb,h⟩ := (hS i).2 ha
  exact ⟨b,⟨S,hb,hS⟩,h⟩

/-- 核心上的实际置换由原运算限制得到。 -/
@[expose] public noncomputable def tu_core_perm (i : Fin 2) : Equiv.Perm (tu_core p) := by
  let f : tu_core p → tu_core p := fun a => ⟨p i a,tu_core_map p i a.property⟩
  have hf : Surjective f := by
    intro a
    obtain ⟨b,hb,h⟩ := tu_core_surj p i a.property
    exact ⟨⟨b,hb⟩,Subtype.ext h⟩
  exact Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hf,hf⟩

/-- 由两个真实核心置换生成的有限群，以及其两个指定生成元。 -/
@[expose] public noncomputable def tu_clock_group : Subgroup (Equiv.Perm (tu_core p)) :=
  Subgroup.closure (Set.range (tu_core_perm p))

@[expose] public noncomputable def tu_gen (i : Fin 2) : tu_clock_group p :=
  ⟨tu_core_perm p i,Subgroup.subset_closure ⟨i,rfl⟩⟩

private theorem tu_core_perm_apply (i : Fin 2) (a : tu_core p) :
    ((tu_core_perm p i a : tu_core p) : A) = p i a := rfl

@[expose] public noncomputable def tu_clock_x : Ops (tu_clock_group p → A) :=
  tu_twist p (tu_gen p)

@[expose] public noncomputable def tu_clock_y : Ops (tu_clock_group p) :=
  tu_regular (tu_gen p)

/-- 共同不动点作为真实子类型，便于精确计算数量。 -/
@[expose] public def tu_fixed_set {V : Type u} (v : Ops V) : Set V := {x | ∀ i, v i x = x}

private theorem tu_fixed_card_dvd {V W : Type u} [Finite V] (v : Ops V) (w : Ops W)
    (h : tu_factor v w) : Nat.card (tu_fixed_set v) ∣ Nat.card (tu_fixed_set w) := by
  obtain ⟨T,hT,hN,t,⟨e⟩⟩ := h
  let f : tu_fixed_set w ≃ tu_fixed_set v × tu_fixed_set t := {
    toFun := fun a => (⟨(e.equiv a).1,fun i => by
      have h := congrArg Prod.fst (e.op i a)
      rw [a.property i] at h
      exact h.symm⟩, ⟨(e.equiv a).2,fun i => by
      have h := congrArg Prod.snd (e.op i a)
      rw [a.property i] at h
      exact h.symm⟩)
    invFun := fun a => ⟨e.equiv.symm (a.1,a.2),fun i => by
      apply e.equiv.injective
      rw [e.op,e.equiv.apply_symm_apply]
      exact Prod.ext (a.1.property i) (a.2.property i)⟩
    left_inv := fun a => Subtype.ext (e.equiv.symm_apply_apply _)
    right_inv := fun a => by
      apply Prod.ext <;> apply Subtype.ext
      · exact congrArg Prod.fst (e.equiv.apply_symm_apply ((a.1:V),(a.2:T)))
      · exact congrArg Prod.snd (e.equiv.apply_symm_apply ((a.1:V),(a.2:T))) }
  exact ⟨Nat.card (tu_fixed_set t),(Nat.card_congr f).trans (Nat.card_prod _ _)⟩

/-- 固定的时钟元组 f 等价于 G 到原代数的同态；
其像处于核心，并且由 f(1) 唯一决定。 -/
private theorem tu_clock_equivariance (f : tu_fixed_set (tu_clock_x p)) :
    ∃ F : tu_clock_group p → tu_core p, (∀ t, (F t : A) = f.val t) ∧
      ∀ t : tu_clock_group p, F t = t.val (F 1) := by
  have h (i : Fin 2) (t : tu_clock_group p) : f.val (tu_gen p i*t) = p i (f.val t) := by
    have h := congrFun (f.property i) (tu_gen p i*t)
    change p i (f.val ((tu_gen p i)⁻¹*(tu_gen p i*t))) = f.val (tu_gen p i*t) at h
    simpa [← mul_assoc] using h.symm
  have hc (t : tu_clock_group p) : f.val t ∈ tu_core p := by
    refine ⟨Set.range f.val,⟨t,rfl⟩,fun i => ⟨?_,?_⟩⟩
    · rintro _ ⟨s,rfl⟩
      exact ⟨tu_gen p i*s,h i s⟩
    · rintro _ ⟨s,rfl⟩
      refine ⟨f.val ((tu_gen p i)⁻¹*s),⟨_,rfl⟩,?_⟩
      rw [← h,← mul_assoc,mul_inv_cancel,one_mul]
  let F : tu_clock_group p → tu_core p := fun t => ⟨f.val t,hc t⟩
  have he (g : Equiv.Perm (tu_core p)) (hg : g ∈ tu_clock_group p) :
      ∀ t : tu_clock_group p, F (⟨g,hg⟩*t) = g (F t) := by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨i,rfl⟩ := hg
      intro t
      apply Subtype.ext
      exact h i t
    | one =>
      intro t
      change F (1*t) = F t
      rw [one_mul]
    | mul a b ha hb ea eb =>
      intro t
      change F ((⟨a,ha⟩ : tu_clock_group p)*⟨b,hb⟩*t) = a (b (F t))
      rw [mul_assoc,ea,eb]
    | inv a ha ea =>
      intro t
      apply a.injective
      have hh := ea ((⟨a,ha⟩ : tu_clock_group p)⁻¹*t)
      rw [← mul_assoc,mul_inv_cancel,one_mul] at hh
      change a (F ((⟨a,ha⟩ : tu_clock_group p)⁻¹*t)) = a (a⁻¹ (F t))
      simpa using hh.symm
  exact ⟨F,fun _ => rfl,fun t => by simpa using he t.val t.property 1⟩

public theorem tu_clock_fixed_card :
    Nat.card (tu_fixed_set (tu_clock_x p)) = Nat.card (tu_core p) := by
  -- 从核心点 c 构造轨道函数 t ↦ t(c)，它是固定时钟元组。
  let g : tu_core p → tu_fixed_set (tu_clock_x p) := fun c =>
    ⟨fun t => t.val c,fun i => funext fun t => by
      change p i (((tu_gen p i)⁻¹*t).val c) = (t.val c : A)
      rw [← tu_core_perm_apply p i]
      change ((tu_gen p i).val (((tu_gen p i)⁻¹*t).val c) : A) = _
      rw [← Equiv.Perm.mul_apply]
      have h : tu_gen p i*((tu_gen p i)⁻¹*t) = t := by simp [← mul_assoc]
      exact congrArg (fun g : tu_clock_group p => (g.val c : A)) h⟩
  have hi : Injective g := by
    intro c d h
    have he := congrArg (fun f : tu_fixed_set (tu_clock_x p) => f.val 1) h
    exact Subtype.ext he
  have hs : Surjective g := by
    intro f
    obtain ⟨F,hF,h⟩ := tu_clock_equivariance p f
    refine ⟨F 1,Subtype.ext (funext fun t => ?_)⟩
    exact (congrArg Subtype.val (h t).symm).trans (hF t)
  exact (Nat.card_eq_of_bijective g ⟨hi,hs⟩).symm

/-- 原稿 §4 的可逆核心障碍：若某运算不是置换，且共同不动点数
不能整除核心大小，则原代数不是素代数。包含无共同不动点而核心非空的情形。 -/
public theorem tu_clock_nonprime [Nonempty A] (i : Fin 2) (hn : ¬ Bijective (p i))
    (hd : ¬ Nat.card (tu_fixed_set p) ∣ Nat.card (tu_core p)) : ¬ tu_prime p := by
  let G := tu_clock_group p
  have hx : ¬ tu_factor p (tu_clock_x p) := by
    intro h
    have hh := tu_fixed_card_dvd p _ h
    rw [tu_clock_fixed_card] at hh
    exact hd hh
  have hy := tu_regular_not_factor p (tu_gen p) i hn
  intro hp
  exact (hp (G → A) G inferInstance inferInstance inferInstance ⟨1⟩
    (tu_clock_x p) (tu_clock_y p) (tu_twist_product_factor p (tu_gen p))).elim hx hy

end Clock

end Tu
