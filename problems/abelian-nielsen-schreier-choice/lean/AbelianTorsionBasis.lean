import AbelianChoice

/-! 第 7 节：从实际自由基，在任意无挠阿贝尔群的商上构造标准代表，
不输入余数映射、商类阶数函数或选代表函数。 -/
namespace AbelianTorsionBasis
open AbelianChoice Lean.Grind
set_option autoImplicit false
universe u v
variable {F : Type u} {B : Type v} [IntModule F]

/-- 标准系数到原群的单射；像就是所给自由子群。 -/
structure BasisMap (B : Type v) (F : Type u) [IntModule F] where
  e : Vec B → F
  inj : Function.Injective e
  sub : ∀ a b, e (a.sub b) = e a - e b
  mul : ∀ (n : Int) a, e (a.scale n) = n • e a

variable (E : BasisMap B F)

def ns_coset : Setoid F where
  r x y := ∃ a, x - y = E.e a
  iseqv := {
    refl x := by
      let z : Vec B := ⟨fun _ => 0, ⟨[],fun _ h => (h rfl).elim⟩⟩
      exact ⟨z.sub z, by rw [E.sub,AddCommGroup.sub_self,AddCommGroup.sub_self]⟩
    symm := by
      rintro x y ⟨a,ha⟩
      refine ⟨(a.scale 0).sub a,?_⟩
      rw [E.sub,E.mul,IntModule.zero_zsmul,← ha]
      grind
    trans := by
      rintro x y z ⟨a,ha⟩ ⟨b,hb⟩
      refine ⟨a.sub ((b.scale 0).sub b),?_⟩
      rw [E.sub,E.sub,E.mul,IntModule.zero_zsmul,← ha,← hb]
      grind }

abbrev NS_quot := Quotient (ns_coset E)

def ns_ann (q : NS_quot E) (n : Nat) : Prop :=
  ∃ x a, Quotient.mk (ns_coset E) x = q ∧ (n : Int) • x = E.e a

/-- 余数直接对见证 n•x 的自由基系数计算，不先构造全局选择函数。 -/
def ns_canonical (q : NS_quot E) (n : Nat) (z : F) : Prop :=
  Quotient.mk (ns_coset E) z = q ∧
    ∃ x a, Quotient.mk (ns_coset E) x = q ∧
      (n : Int) • x = E.e a ∧ (n : Int) • z = E.e (a.rem n)

private theorem ns_lift {q : NS_quot E} {n : Nat} (h : ns_ann E q n) :
    ∃ z, ns_canonical E q n z := by
  obtain ⟨x,a,hx,ha⟩ := h
  let z := x - E.e (a.div n)
  refine ⟨z,(Quotient.sound ?_).trans hx,x,a,hx,ha,?_⟩
  · refine ⟨((a.div n).scale 0).sub (a.div n),?_⟩
    rw [E.sub,E.mul,IntModule.zero_zsmul]
    dsimp [z]
    grind
  · have he := congrArg E.e (sub_rem (n : Int) a)
    rw [E.sub,E.mul,← ha] at he
    have h₁ := AddCommGroup.sub_eq_iff.mp he
    dsimp [z]
    rw [IntModule.zsmul_sub]
    grind

private theorem ns_unique (tf : ∀ n : Nat, 0 < n → Function.Injective
    (fun x : F => (n : Int) • x)) {q : NS_quot E} {n : Nat} (hn : 0 < n)
    {z w : F} (hz : ns_canonical E q n z) (hw : ns_canonical E q n w) : z = w := by
  obtain ⟨_,x,a,hx,ha,hz⟩ := hz
  obtain ⟨_,y,b,hy,hb,hw⟩ := hw
  have hr : (ns_coset E).r x y := Quotient.exact (hx.trans hy.symm)
  obtain ⟨c,hc⟩ := hr
  have he : a.sub b = c.scale n := E.inj (by
    rw [E.sub,E.mul,← ha,← hb,← IntModule.zsmul_sub,hc])
  exact tf n hn (hz.trans ((congrArg E.e (same_rem he)).trans hw.symm))

-- 放大湮灭指数时，坐标余数与分子同比放大，故给出同一个代表。
private theorem ns_canonical_scale {q : NS_quot E} {n k : Nat} (hk : 0 < k)
    {z : F} (h : ns_canonical E q n z) : ns_canonical E q (k * n) z := by
  obtain ⟨hq,x,a,hx,ha,hz⟩ := h
  refine ⟨hq,x,a.scale k,hx,?_,?_⟩
  · rw [Int.natCast_mul,IntModule.mul_zsmul,ha,E.mul]
  · have he : (a.scale k).rem ((k * n : Nat) : Int) = (a.rem n).scale k := by
      ext j
      change ((k : Int) * a.coeff j) % ((k * n : Nat) : Int) =
        (k : Int) * (a.coeff j % (n : Int))
      rw [Int.natCast_mul,Int.mul_emod_mul_of_pos _ _ (by omega)]
    rw [he,E.mul,Int.natCast_mul,IntModule.mul_zsmul,hz]

/-- 实际商的扭结部分有唯一确定的代表图。两个正湮灭指数在其乘积处
给出同一个代表，因此无需寻找最小指数，也不必判定一个商类是否扭结。 -/
theorem ns_torsion_transversal
    (tf : ∀ n : Nat, 0 < n → Function.Injective (fun x : F => (n : Int) • x)) :
    ∃ g : NS_quot E → F → Prop,
      (∀ q, (∃ n, 0 < n ∧ ns_ann E q n) → ∃ z, g q z) ∧
      (∀ q z, g q z → Quotient.mk (ns_coset E) z = q) ∧
      (∀ q z w, g q z → g q w → z = w) ∧
      g (Quotient.mk (ns_coset E) 0) 0 := by
  refine ⟨fun q z => ∃ n, 0 < n ∧ ns_canonical E q n z,?_,?_,?_,?_⟩
  · rintro q ⟨n,hn,ha⟩
    obtain ⟨z,hz⟩ := ns_lift E ha
    exact ⟨z,n,hn,hz⟩
  · rintro q z ⟨_,_,hz⟩
    exact hz.1
  · rintro q z w ⟨n,hn,hz⟩ ⟨m,hm,hw⟩
    exact ns_unique E tf (Nat.mul_pos hm hn) (ns_canonical_scale E hm hz)
      (Nat.mul_comm n m ▸ ns_canonical_scale E hn hw)
  · let a : Vec B := ⟨fun _ => 0, ⟨[],fun _ h => (h rfl).elim⟩⟩
    let c := a.scale 0
    have hc : E.e c = 0 := by rw [E.mul,IntModule.zero_zsmul]
    have h₁ : (1 : Int) • (0 : F) = E.e c := by rw [IntModule.zsmul_zero,hc]
    have h₂ : (1 : Int) • (0 : F) = E.e (c.rem 1) := by
      have he : c.rem 1 = c := by
        ext i
        simp [Vec.rem,c,Vec.scale]
      rw [he,h₁]
    exact ⟨1,by decide,rfl,0,c,rfl,h₁,h₂⟩

end AbelianTorsionBasis
