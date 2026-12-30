import Polarization

namespace Frechet
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def Dyadic (x : R) : Prop := ∃ (k : Nat) (n : Int),x=n • halfMesh (1:R) k

theorem dyadic_finer (k l : Nat) (h : k≤l) (n : Int) :
    ∃ z : Int,n • halfMesh (1:R) k=z • halfMesh 1 l := by
  induction l with
  | zero =>
    have he : k=0 := by omega
    subst k
    exact ⟨n,rfl⟩
  | succ l ih =>
    by_cases hl : k≤l
    · obtain ⟨z,hz⟩ := ih hl
      refine ⟨z+z,?_⟩
      rw [hz,← halfMesh_double 1 l,IntModule.zsmul_add,IntModule.add_zsmul]
    · have he : k=l+1 := by omega
      subst k
      exact ⟨n,rfl⟩

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem dyadic_zero : Dyadic (0:R) := ⟨0,0,(IntModule.zero_zsmul _).symm⟩

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem dyadic_neg {a : R} (h : Dyadic a) : Dyadic (-a) := by
  obtain ⟨k,n,rfl⟩ := h
  exact ⟨k,-n,(IntModule.neg_zsmul _ _).symm⟩

theorem dyadic_add {a b : R} (ha : Dyadic a) (hb : Dyadic b) : Dyadic (a+b) := by
  obtain ⟨k,n,rfl⟩ := ha
  obtain ⟨l,m,rfl⟩ := hb
  obtain ⟨n',hn⟩ := dyadic_finer (R := R) k (max k l) (Nat.le_max_left _ _) n
  obtain ⟨m',hm⟩ := dyadic_finer (R := R) l (max k l) (Nat.le_max_right _ _) m
  exact ⟨max k l,n'+m',by rw [hn,hm,IntModule.add_zsmul]⟩

theorem dyadic_sub {a b : R} (ha : Dyadic a) (hb : Dyadic b) : Dyadic (a-b) := by
  have he : a-b=a+(-b) := by grind
  rw [he]
  exact dyadic_add ha (dyadic_neg hb)

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem dyadic_zsmul (n : Int) {a : R} (ha : Dyadic a) : Dyadic (n • a) := by
  obtain ⟨k,m,rfl⟩ := ha
  exact ⟨k,n*m,(IntModule.mul_zsmul _ _ _).symm⟩

/-- Actual quotient by the additive subgroup Z[1/2]. -/
def dyadicSetoid (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] :
    Setoid R where
  r := fun a b => Dyadic (a-b)
  iseqv := {
    refl := by
      intro a
      have he : a-a=0 := by grind
      rw [he]; exact dyadic_zero
    symm := by
      intro a b h
      have he : b-a=-(a-b) := by grind
      rw [he]; exact dyadic_neg h
    trans := by
      intro a b c h k
      have he : a-c=(a-b)+(b-c) := by grind
      rw [he]; exact dyadic_add h k }

def DyadicQuotient (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] :=
  Quotient (dyadicSetoid R)

def dq (a : R) : DyadicQuotient R := Quotient.mk _ a

theorem dq_sound {a b : R} (h : Dyadic (a-b)) : dq a=dq b := Quotient.sound h

def dqAdd (x y : DyadicQuotient R) : DyadicQuotient R :=
  Quotient.liftOn₂ x y (fun a b => dq (a+b)) (by
    intro a b c d ha hb
    apply dq_sound
    have he : (a+b)-(c+d)=(a-c)+(b-d) := by grind
    rw [he]; exact dyadic_add ha hb)

def dqNeg (x : DyadicQuotient R) : DyadicQuotient R :=
  Quotient.liftOn x (fun a => dq (-a)) (by
    intro a b ha
    apply dq_sound
    have he : (-a)-(-b)=-(a-b) := by grind
    rw [he]; exact dyadic_neg ha)

def dqSub (x y : DyadicQuotient R) : DyadicQuotient R := dqAdd x (dqNeg y)

def dqInt (n : Int) (x : DyadicQuotient R) : DyadicQuotient R :=
  Quotient.liftOn x (fun a => dq (n • a)) (by
    intro a b ha
    apply dq_sound
    rw [← IntModule.zsmul_sub]
    exact dyadic_zsmul n ha)

instance : IntModule (DyadicQuotient R) where
  zero := dq (0:R)
  add := dqAdd
  neg := dqNeg
  sub := dqSub
  nsmul := ⟨fun n x => dqInt (n:Int) x⟩
  zsmul := ⟨dqInt⟩
  add_zero := by
    intro a
    induction a using Quotient.inductionOn with
    | h a =>
      change dq (a+0)=dq a
      have h : a+0=a := by grind
      rw [h]
  add_comm := by
    intro a b
    induction a,b using Quotient.inductionOn₂ with
    | h a b =>
      change dq (a+b)=dq (b+a)
      have h : a+b=b+a := by grind
      rw [h]
  add_assoc := by
    intro a b c
    induction a,b,c using Quotient.inductionOn₃ with
    | h a b c =>
      change dq (a+b+c)=dq (a+(b+c))
      have h : a+b+c=a+(b+c) := by grind
      rw [h]
  neg_add_cancel := by
    intro a
    induction a using Quotient.inductionOn with
    | h a =>
      change dq (-a+a)=dq 0
      have h : -a+a=0 := by grind
      rw [h]
  sub_eq_add_neg := by intros; rfl
  zero_zsmul := by
    intro a
    induction a using Quotient.inductionOn with
    | h a =>
      change dq ((0:Int) • a)=dq 0
      rw [IntModule.zero_zsmul]
  one_zsmul := by
    intro a
    induction a using Quotient.inductionOn with
    | h a =>
      change dq ((1:Int) • a)=dq a
      rw [IntModule.one_zsmul]
  add_zsmul := by
    intro n m a
    induction a using Quotient.inductionOn with
    | h a =>
      change dq ((n+m) • a)=dq (n • a+m • a)
      rw [IntModule.add_zsmul]
  zsmul_natCast_eq_nsmul := by intros; rfl

theorem dq_add (a b : R) : dq (a+b)=dq a+dq b := rfl

theorem dq_surj (c : DyadicQuotient R) : ∃ x,dq x=c := Quotient.exists_rep c

theorem dq_kernel (y : R) : dq y=0 ↔ Dyadic y := by
  change dq y=dq (0:R) ↔ Dyadic y
  constructor
  · intro h
    have hh : Dyadic (y-0) := Quotient.exact h
    have he : y-0=y := by grind
    rwa [he] at hh
  · intro h
    apply dq_sound
    have he : y-0=y := by grind
    rwa [he]

variable [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)]

/-- First original subquestion: actual global generalized polynomial and
continuous remainder on the interval. The quotient and continuous coset
extensions are constructed internally. Real completeness and the
continuous/geometrically decaying modulus are explicit standard analytic
properties (the paper's epsilon h^s modulus is an instance). -/
theorem global_decomposition
    (ha : Archimedean (R := R)) (hc : SequentialComplete (R := R))
    (I : OpenInterval R) (m : Nat) (hm : 2≤m)
    (f ω : R → R) (hf : PureBound I ω f m)
    (E ρ : R) (hE : 0≤E) (hp : 0<ρ) (hl : ρ<1)
    (hω : ∀ k,0≤ω (halfMesh (1:R) (k+1)) ∧ ω (halfMesh (1:R) (k+1))≤E*powerBound ρ k)
    (h0 : ω 0=0) (hw : ∀ h,0≤h → continuousAt ω h)
    (x0 : R) (hx0 : I.contains x0) :
    ∃ P r : R → R, (∀ x,I.contains x → f x=P x+r x) ∧
      (∀ x,I.contains x → continuousAt r x) ∧
      (∀ x h,pureDiff m h P x=0) ∧
      (∀ hs : List R,hs.length=m → ∀ x,mixed hs P x=0) ∧ PureBound I ω r m := by
  obtain ⟨p,r,he,hcont,hp0,hb⟩ :=
    full_local_decomposition ha hc (dq (R := R)) dq_add dq_surj dq_kernel I m hm f ω hf E ρ hE hp hl hω h0 hw
  obtain ⟨P,hP,hzero⟩ := global_extension ha I m (by omega) p hp0 x0 hx0
  exact ⟨P,r,fun x hx => by rw [hP x hx]; exact he x,hcont,hzero,
    fun hs hl x => pure_to_mixed m P (fun h y => hzero y h) hs hl x,hb⟩

#print axioms dq_kernel
#print axioms global_decomposition
end Frechet
