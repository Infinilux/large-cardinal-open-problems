import Mathlib.Logic.Relation
import Mathlib.Data.Fin.Basic

/-! Extensional well-founded orders and actual constructive ordinal supremum.
No linearity, excluded middle, or choice is required. -/
namespace BrouwerComparison

structure COrd where
  Carrier : Type
  lt : Carrier → Carrier → Prop
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  wf : WellFounded lt
  ext : ∀ x y, (∀ z, lt z x ↔ lt z y) → x = y

instance : CoeSort COrd Type := ⟨COrd.Carrier⟩

theorem COrd.irrefl (A : COrd) (x : A) : ¬ A.lt x x := by
  induction x using A.wf.induction with
  | h x ih => exact fun h => ih x h h

structure Sim (A B : COrd) where
  toFun : A → B
  mono : ∀ {x y}, A.lt x y → B.lt (toFun x) (toFun y)
  initial : ∀ x z, B.lt z (toFun x) → ∃ y, A.lt y x ∧ toFun y = z

instance {A B : COrd} : CoeFun (Sim A B) (fun _ => A → B) := ⟨Sim.toFun⟩

theorem Sim.injective {A B : COrd} (f : Sim A B) : Function.Injective f := by
  intro x
  induction x using A.wf.induction with
  | h x ih =>
    intro y he
    apply A.ext x y
    intro z
    constructor
    · intro hz
      have hm := f.mono hz
      rw [he] at hm
      obtain ⟨w,hw,heq⟩ := f.initial y (f z) hm
      have hz' := ih z hz heq.symm
      exact hz' ▸ hw
    · intro hz
      have hm := f.mono hz
      rw [← he] at hm
      obtain ⟨w,hw,heq⟩ := f.initial x (f z) hm
      have hw' := ih w hw heq
      exact hw' ▸ hw

theorem Sim.reflect {A B : COrd} (f : Sim A B) {x y : A} (h : B.lt (f x) (f y)) : A.lt x y := by
  obtain ⟨z,hz,he⟩ := f.initial y (f x) h
  have hzx := f.injective he
  exact hzx ▸ hz

theorem Sim.eq_point {A B : COrd} (f g : Sim A B) (x : A) : f x = g x := by
  induction x using A.wf.induction with
  | h x ih =>
    apply B.ext
    intro z
    constructor
    · intro hz
      obtain ⟨y,hy,he⟩ := f.initial x z hz
      rw [← he, ih y hy]
      exact g.mono hy
    · intro hz
      obtain ⟨y,hy,he⟩ := g.initial x z hz
      rw [← he, ← ih y hy]
      exact f.mono hy

def Sim.id (A : COrd) : Sim A A :=
  ⟨fun x => x, fun h => h, fun _ z h => ⟨z,h,rfl⟩⟩

def Sim.comp {A B C : COrd} (g : Sim B C) (f : Sim A B) : Sim A C where
  toFun x := g (f x)
  mono h := g.mono (f.mono h)
  initial x z hz := by
    obtain ⟨y,hy,hey⟩ := g.initial (f x) z hz
    obtain ⟨w,hw,hew⟩ := f.initial x y hy
    exact ⟨w,hw,by rw [hew,hey]⟩

def emptyOrd : COrd where
  Carrier := Empty
  lt x _ := nomatch x
  trans := fun {x} => nomatch x
  wf := ⟨fun x => nomatch x⟩
  ext x := nomatch x

abbrev natOrd : COrd where
  Carrier := Nat
  lt := Nat.lt
  trans := Nat.lt_trans
  wf := Nat.lt_wfRel.wf
  ext x y h := by
    rcases Nat.lt_trichotomy x y with hxy | he | hyx
    · exact False.elim (Nat.lt_irrefl x ((h x).mpr hxy))
    · exact he
    · exact False.elim (Nat.lt_irrefl y ((h y).mp hyx))

abbrev finOrd (n : ℕ) : COrd where
  Carrier := Fin n
  lt x y := x.val < y.val
  trans := Nat.lt_trans
  wf := InvImage.wf Fin.val Nat.lt_wfRel.wf
  ext x y h := by
    apply Fin.ext
    rcases Nat.lt_trichotomy x.val y.val with hxy | he | hyx
    · exact False.elim (Nat.lt_irrefl x.val ((h x).mpr hxy))
    · exact he
    · exact False.elim (Nat.lt_irrefl y.val ((h y).mp hyx))

def succLt (A : COrd) : (A ⊕ Unit) → (A ⊕ Unit) → Prop
| .inl x, .inl y => A.lt x y
| .inl _, .inr _ => True
| .inr _, _ => False

def succOrd (A : COrd) : COrd where
  Carrier := A ⊕ Unit
  lt := succLt A
  trans := by
    intro x y z h g
    cases x <;> cases y <;> cases z <;> simp_all [succLt]
    exact A.trans h g
  wf := by
    have H (x : A) : Acc (succLt A) (.inl x) := by
      induction x using A.wf.induction with
      | h x ih =>
        constructor
        intro y hy
        cases y with
        | inl y => exact ih y hy
        | inr y => exact False.elim hy
    constructor
    intro z
    cases z with
    | inl x => exact H x
    | inr u =>
      constructor
      intro y hy
      cases y with
      | inl y => exact H y
      | inr y => exact False.elim hy
  ext := by
    intro x y he
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (A.ext x y (fun z => he (.inl z)))
      | inr y => exact False.elim (A.irrefl x ((he (.inl x)).mpr True.intro))
    | inr x =>
      cases y with
      | inl y => exact False.elim (A.irrefl y ((he (.inl y)).mp True.intro))
      | inr y => cases x; cases y; rfl

def succTop (A : COrd) : succOrd A := .inr ()

def succIn (A : COrd) : Sim A (succOrd A) where
  toFun := Sum.inl
  mono h := h
  initial x z h := by
    cases z with
    | inl y => exact ⟨y,h,rfl⟩
    | inr y => exact False.elim h


def succSim {A B : COrd} (f : Sim A B) (hs : Function.Surjective f) :
    Sim (succOrd A) (succOrd B) where
  toFun := Sum.map f id
  mono := by
    intro x y h
    cases x <;> cases y <;> simp_all [succOrd, succLt, Sum.map]
    exact f.mono h
  initial x z h := by
    cases x with
    | inl x =>
      cases z with
      | inl z =>
        obtain ⟨y,hy,he⟩ := f.initial x z h
        exact ⟨.inl y,hy,congrArg Sum.inl he⟩
      | inr z => exact False.elim h
    | inr x =>
      cases z with
      | inl z =>
        obtain ⟨y,hy⟩ := hs z
        exact ⟨.inl y,True.intro,congrArg Sum.inl hy⟩
      | inr z => exact False.elim h

theorem succSim_surj {A B : COrd} (f : Sim A B) (hs : Function.Surjective f) :
    Function.Surjective (succSim f hs) := by
  intro z
  cases z with
  | inl z => obtain ⟨x,hx⟩ := hs z; exact ⟨.inl x,congrArg Sum.inl hx⟩
  | inr z => exact ⟨.inr z,rfl⟩

/-- Disjoint sum of all family members, prior to the extensional collapse. -/
def Raw (I : Type) (A : I → COrd) := Sigma fun i => (A i).Carrier

def rawLt {I : Type} (A : I → COrd) (x y : Raw I A) : Prop :=
  ∃ h : x.1 = y.1, (A y.1).lt (h ▸ x.2) y.2

theorem rawLt_trans {I : Type} {A : I → COrd} {x y z : Raw I A}
    (h : rawLt A x y) (g : rawLt A y z) : rawLt A x z := by
  rcases x with ⟨i,x⟩; rcases y with ⟨j,y⟩; rcases z with ⟨k,z⟩
  rcases h with ⟨hij,h⟩; rcases g with ⟨hjk,g⟩
  cases hij; cases hjk
  exact ⟨rfl,(A i).trans h g⟩

theorem rawLt_wf {I : Type} (A : I → COrd) : WellFounded (rawLt A) := by
  constructor
  rintro ⟨i,x⟩
  induction x using (A i).wf.induction with
  | h x ih =>
    constructor
    rintro ⟨j,y⟩ ⟨hji,hy⟩
    cases hji
    exact ih y hy

/-- Back-and-forth equality of predecessor segments, by well-founded recursion.
This defines equality of ordinal ranks without selecting any witnesses. -/
def sameRank {I : Type} (A : I → COrd) : Raw I A → Raw I A → Prop :=
  (rawLt_wf A).fix (C := fun _ => Raw I A → Prop)
    (fun x rec y =>
      (∀ x', ∀ hx : rawLt A x' x, ∃ y', rawLt A y' y ∧ rec x' hx y') ∧
      (∀ y', rawLt A y' y → ∃ x', ∃ hx : rawLt A x' x, rec x' hx y'))

theorem sameRank_unfold {I : Type} (A : I → COrd) (x y : Raw I A) :
    sameRank A x y ↔
      (∀ x', rawLt A x' x → ∃ y', rawLt A y' y ∧ sameRank A x' y') ∧
      (∀ y', rawLt A y' y → ∃ x', rawLt A x' x ∧ sameRank A x' y') := by
  conv_lhs => unfold sameRank; rw [WellFounded.fix_eq]
  constructor
  · intro h
    exact ⟨fun x hx => h.1 x hx, fun y hy => by
      obtain ⟨x,hx,he⟩ := h.2 y hy
      exact ⟨x,hx,he⟩⟩
  · intro h
    exact ⟨fun x hx => h.1 x hx, fun y hy => by
      obtain ⟨x,hx,he⟩ := h.2 y hy
      exact ⟨x,hx,he⟩⟩

theorem sameRank_refl {I : Type} (A : I → COrd) (x : Raw I A) : sameRank A x x := by
  induction x using (rawLt_wf A).induction with
  | h x ih =>
    exact (sameRank_unfold A x x).mpr ⟨fun y hy => ⟨y,hy,ih y hy⟩,
      fun y hy => ⟨y,hy,ih y hy⟩⟩

theorem sameRank_symm {I : Type} (A : I → COrd) (x y : Raw I A)
    (h : sameRank A x y) : sameRank A y x := by
  induction x using (rawLt_wf A).induction generalizing y with
  | h x ih =>
    have q := (sameRank_unfold A x y).mp h
    apply (sameRank_unfold A y x).mpr
    exact ⟨fun v hv => by obtain ⟨u,hu,huv⟩ := q.2 v hv; exact ⟨u,hu,ih u hu v huv⟩,
      fun u hu => by obtain ⟨v,hv,huv⟩ := q.1 u hu; exact ⟨v,hv,ih u hu v huv⟩⟩

theorem sameRank_trans {I : Type} (A : I → COrd) (x y z : Raw I A)
    (h : sameRank A x y) (g : sameRank A y z) : sameRank A x z := by
  induction x using (rawLt_wf A).induction generalizing y z with
  | h x ih =>
    have q := (sameRank_unfold A x y).mp h
    have r := (sameRank_unfold A y z).mp g
    apply (sameRank_unfold A x z).mpr
    constructor
    · intro u hu
      obtain ⟨v,hv,huv⟩ := q.1 u hu
      obtain ⟨w,hw,hvw⟩ := r.1 v hv
      exact ⟨w,hw,ih u hu v w huv hvw⟩
    · intro w hw
      obtain ⟨v,hv,hvw⟩ := r.2 w hw
      obtain ⟨u,hu,huv⟩ := q.2 v hv
      exact ⟨u,hu,ih u hu v w huv hvw⟩

def rankSetoid {I : Type} (A : I → COrd) : Setoid (Raw I A) where
  r := sameRank A
  iseqv := ⟨sameRank_refl A, fun h => sameRank_symm A _ _ h, fun h g => sameRank_trans A _ _ _ h g⟩

def rankLt {I : Type} (A : I → COrd) (x y : Raw I A) : Prop :=
  ∃ z, rawLt A z y ∧ sameRank A x z

theorem rankLt_congr {I : Type} (A : I → COrd) (x x' y y' : Raw I A)
    (hx : sameRank A x x') (hy : sameRank A y y') :
    rankLt A x y ↔ rankLt A x' y' := by
  constructor
  · rintro ⟨z,hz,hxz⟩
    obtain ⟨w,hw,hzw⟩ := ((sameRank_unfold A y y').mp hy).1 z hz
    exact ⟨w,hw,sameRank_trans A _ _ _ (sameRank_symm A _ _ hx)
      (sameRank_trans A _ _ _ hxz hzw)⟩
  · rintro ⟨w,hw,hxw⟩
    obtain ⟨z,hz,hzw⟩ := ((sameRank_unfold A y y').mp hy).2 w hw
    exact ⟨z,hz,sameRank_trans A _ _ _ hx
      (sameRank_trans A _ _ _ hxw (sameRank_symm A _ _ hzw))⟩

def quotientLt {I : Type} (A : I → COrd) :
    Quotient (rankSetoid A) → Quotient (rankSetoid A) → Prop :=
  Quotient.lift₂ (rankLt A) (fun x y x' y' hx hy =>
    propext (rankLt_congr A x x' y y' hx hy))

theorem quotientLt_mk {I : Type} (A : I → COrd) (x y : Raw I A) :
    quotientLt A (Quotient.mk _ x) (Quotient.mk _ y) ↔ rankLt A x y := Iff.rfl

theorem quotientLt_trans {I : Type} (A : I → COrd) {x y z : Quotient (rankSetoid A)}
    (h : quotientLt A x y) (g : quotientLt A y z) : quotientLt A x z := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  induction z using Quotient.inductionOn
  obtain ⟨v,hv,hxv⟩ := h
  obtain ⟨w,hw,hyw⟩ := g
  obtain ⟨u,hu,hvu⟩ := ((sameRank_unfold A _ _).mp hyw).1 v hv
  exact ⟨u,rawLt_trans hu hw,sameRank_trans A _ _ _ hxv hvu⟩

theorem quotientLt_wf {I : Type} (A : I → COrd) : WellFounded (quotientLt A) := by
  constructor
  intro x
  induction x using Quotient.inductionOn with
  | h x =>
    induction x using (rawLt_wf A).induction with
    | h x ih =>
      constructor
      intro y hy
      induction y using Quotient.inductionOn with
      | h y =>
        obtain ⟨z,hz,hez⟩ := hy
        have he : Quotient.mk (rankSetoid A) y = Quotient.mk _ z := Quotient.sound hez
        rw [he]
        exact ih z hz

theorem quotientLt_ext {I : Type} (A : I → COrd) (x y : Quotient (rankSetoid A))
    (h : ∀ z, quotientLt A z x ↔ quotientLt A z y) : x = y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  apply Quotient.sound
  apply (sameRank_unfold A _ _).mpr
  constructor
  · intro u hu
    have hh := (h (Quotient.mk _ u)).mp (show rankLt A u _ from ⟨u,hu,sameRank_refl A u⟩)
    exact hh
  · intro v hv
    obtain ⟨u,hu,hvu⟩ := (h (Quotient.mk _ v)).mpr
      (show rankLt A v _ from ⟨v,hv,sameRank_refl A v⟩)
    exact ⟨u,hu,sameRank_symm A _ _ hvu⟩

/-- Actual supremum of constructive ordinals: quotient by equality of predecessor ranks. -/
def supOrd {I : Type} (A : I → COrd) : COrd where
  Carrier := Quotient (rankSetoid A)
  lt := quotientLt A
  trans := quotientLt_trans A
  wf := quotientLt_wf A
  ext := quotientLt_ext A

def supIn {I : Type} (A : I → COrd) (i : I) : Sim (A i) (supOrd A) where
  toFun x := Quotient.mk _ ⟨i,x⟩
  mono := by
    intro x y h
    exact ⟨⟨i,x⟩,⟨rfl,h⟩,sameRank_refl A _⟩
  initial x z h := by
    induction z using Quotient.inductionOn with
    | h z =>
      obtain ⟨⟨j,y⟩,⟨hji,hy⟩,he⟩ := h
      cases hji
      exact ⟨y,hy,Quotient.sound (sameRank_symm A _ _ he)⟩

theorem sup_joint {I : Type} (A : I → COrd) (x : supOrd A) :
    ∃ i y, supIn A i y = x := by
  induction x using Quotient.inductionOn with
  | h x => rcases x with ⟨i,y⟩; exact ⟨i,y,rfl⟩

end BrouwerComparison
