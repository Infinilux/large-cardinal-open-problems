/- McKenzie–McNulty–Taylor, Bergman Q5.2；
TwoUnaryNonPrimeness.md §3，两个全局常值运算。 -/
module
public import AffineNonprime
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.NormNum

open Function
namespace Tu
universe u
variable {A : Type u} [Finite A] [Nontrivial A]

private theorem tu_extra_not_factor (p : Ops A) (x : Ops (Option A)) :
    ¬ tu_factor p x := by
  rintro ⟨W,_,_,w,⟨e⟩⟩
  have hc := Nat.card_congr e.equiv
  rw [Finite.card_option,Nat.card_prod] at hc
  have h : Nat.card A ∣ Nat.card A+1 := ⟨_,hc⟩
  have h' : Nat.card A ∣ 1 := by simpa using Nat.dvd_sub h (dvd_refl (Nat.card A))
  exact (ne_of_gt (Finite.one_lt_card : 1 < Nat.card A)) (Nat.dvd_one.mp h')

omit [Nontrivial A] in
/-- 两常值不同的情形：把直积内第二个常值点交换到所需的第一坐标。 -/
public theorem tu_distinct_constants_nonprime (c d : A) (hcd : c ≠ d) :
    ¬ tu_prime (fun i (_ : A) => if i = 0 then c else d) := by
  let : Nontrivial A := ⟨c,d,hcd⟩
  classical
  let P : Ops A := fun i _ => if i = 0 then c else d
  let X : Ops A := fun _ _ => c
  let Y : Ops (Option A) := fun i _ => if i = 0 then some c else none
  let W : Ops (Option A) := fun _ _ => some c
  let e : A × Option A ≃ A × Option A := Equiv.swap (c,none) (d,some c)
  have hfix : e (c,some c) = (c,some c) := by
    apply Equiv.swap_apply_of_ne_of_ne <;> simp [hcd]
  have hswap : e (c,none) = (d,some c) := Equiv.swap_apply_left _ _
  let f : Iso (tu_prod X Y) (tu_prod P W) := {
    equiv := e
    op := fun i t => by
      by_cases hi : i = 0
      · simpa [tu_prod,X,Y,P,W,hi] using hfix
      · simpa [tu_prod,X,Y,P,W,hi] using hswap }
  have hx : ¬ tu_factor P X := by
    rintro ⟨T,hT,hN,w,⟨g⟩⟩
    have e₀ := congrArg Prod.fst (g.op 0 c)
    have e₁ := congrArg Prod.fst (g.op 1 c)
    change (g.equiv c).1 = c at e₀
    change (g.equiv c).1 = d at e₁
    exact hcd (e₀.symm.trans e₁)
  intro hp
  exact (hp A (Option A) inferInstance inferInstance ⟨c⟩ ⟨none⟩ X Y
    ⟨Option A,inferInstance,⟨none⟩,W,⟨f⟩⟩).elim hx (tu_extra_not_factor P Y)

/-- 两常值相等时，构造两个大小同为 n 的纤维；两像点都属于根纤维。
若它含 n 点复位代数为因子，根纤维就不得不容纳两个不相交的 n 点块。 -/
public theorem tu_equal_constants_nonprime (c : A) :
    ¬ tu_prime (fun _ (_ : A) => c) := by
  classical
  obtain ⟨d,hd⟩ := exists_ne c
  let P : Ops A := fun _ _ => c
  let X : Ops (Option A) := fun _ _ => none
  let Y : Ops (Bool × A) := fun _ z => (false,if z.1 then d else c)
  let r : Bool × A := (false,c)
  let t : Bool × A := (false,d)
  let W : Ops (Option A × Bool) := fun _ z => (if z.2 then some c else none,false)
  let τ : A × Option A ≃ A × Option A := Equiv.swap (d,none) (c,some c)
  have hfix : τ (c,none) = (c,none) := by
    apply Equiv.swap_apply_of_ne_of_ne <;> simp [hd.symm]
  have hswap : τ (d,none) = (c,some c) := Equiv.swap_apply_left _ _
  -- 重排三个坐标，并在每个原纤维内交换两点，保证两像点分属不同块。
  let e : Option A × (Bool × A) ≃ A × (Option A × Bool) := {
    toFun := fun x => ((τ (x.2.2,x.1)).1,((τ (x.2.2,x.1)).2,x.2.1))
    invFun := fun x => ((τ.symm (x.1,x.2.1)).2,(x.2.2,(τ.symm (x.1,x.2.1)).1))
    left_inv := by rintro ⟨x,b,v⟩; simp
    right_inv := by rintro ⟨v,x,b⟩; simp }
  let f : Iso (tu_prod X Y) (tu_prod P W) := {
    equiv := e
    op := fun i x => by
      rcases x with ⟨z,b,v⟩
      cases b <;> simp [tu_prod,X,Y,P,W,e,hfix,hswap] }
  have hy : ¬ tu_factor P Y := by
    rintro ⟨T,hT,hN,w,⟨g⟩⟩
    have er : (g.equiv r).1 = c := congrArg Prod.fst (g.op 0 r)
    have et : (g.equiv t).1 = c := congrArg Prod.fst (g.op 0 (true,c))
    let u := (g.equiv r).2
    let v := (g.equiv t).2
    have huv : u ≠ v := by
      intro h
      have he : g.equiv r = g.equiv t := Prod.ext (er.trans et.symm) h
      exact hd (congrArg Prod.snd (g.equiv.injective he).symm)
    have hu : w 0 u = u := (congrArg Prod.snd (g.op 0 r)).symm
    have hv : w 0 v = u := (congrArg Prod.snd (g.op 0 t)).symm
    let E : Bool × A → Bool × A := fun z =>
      g.equiv.symm (z.2,if z.1 then v else u)
    have hE : Injective E := by
      intro x y h
      have he := g.equiv.symm.injective h
      apply Prod.ext
      · have hh := congrArg Prod.snd he
        cases hx : x.1 <;> cases hy : y.1 <;> simp [hx,hy,huv,huv.symm] at hh ⊢
      · exact congrArg Prod.fst he
    have hroot (z : Bool × A) : (E z).1 = false := by
      have hh := g.op 0 (E z)
      have he : g.equiv (E z) = (z.2,if z.1 then v else u) :=
        g.equiv.apply_symm_apply _
      rw [he] at hh
      have hw : w 0 (if z.1 then v else u) = u := by cases z.1 <;> simp [hu,hv]
      have hz : g.equiv (Y 0 (E z)) = g.equiv r :=
        hh.trans (Prod.ext er.symm (hw.trans rfl))
      have h := congrArg Prod.snd (g.equiv.injective hz)
      change (if (E z).1 then d else c) = c at h
      cases hB : (E z).1 <;> simp_all
    have hinj : Injective (fun z : Bool × A => (E z).2) := by
      intro x y h
      exact hE (Prod.ext ((hroot x).trans (hroot y).symm) h)
    have hc := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_prod] at hc
    have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
    rw [hb] at hc
    have hn : 1 < Nat.card A := Finite.one_lt_card
    omega
  intro hp
  exact (hp (Option A) (Bool × A) inferInstance inferInstance ⟨none⟩ ⟨r⟩ X Y
    ⟨Option A × Bool,inferInstance,⟨(none,false)⟩,W,⟨f⟩⟩).elim
    (tu_extra_not_factor P X) hy

/-- 任意两个全局常值运算的非平凡有限代数均非素。 -/
public theorem tu_constants_nonprime (c : Fin 2 → A) :
    ¬ tu_prime (fun i (_ : A) => c i) := by
  have he : ∀ i : Fin 2, c i = (if i = 0 then c 0 else c 1) := by intro i; fin_cases i <;> rfl
  have h : (fun i (_ : A) => c i) = (fun i _ => if i = 0 then c 0 else c 1) := by
    funext i x; exact he i
  rw [h]
  by_cases hcd : c 0 = c 1
  · simpa [← hcd] using tu_equal_constants_nonprime (c 0)
  · exact tu_distinct_constants_nonprime _ _ hcd

end Tu
