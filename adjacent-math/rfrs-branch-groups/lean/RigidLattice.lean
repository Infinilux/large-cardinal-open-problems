import Std

namespace RigidQuotient

/-- Section exponents of the three generators. -/
structure Z3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def Z3.zero : Z3 := ⟨0,0,0⟩
def Z3.add (a b : Z3) : Z3 := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def Z3.neg (a : Z3) : Z3 := ⟨-a.x,-a.y,-a.z⟩
def Z3.scale (n : Int) (a : Z3) : Z3 := ⟨n*a.x,n*a.y,n*a.z⟩

structure Blocks where
  x : Z3
  y : Z3
  z : Z3
  deriving DecidableEq, Repr

def Blocks.zero : Blocks := ⟨Z3.zero,Z3.zero,Z3.zero⟩
def Blocks.add (a b : Blocks) : Blocks := ⟨a.x.add b.x,a.y.add b.y,a.z.add b.z⟩
def Blocks.neg (a : Blocks) : Blocks := ⟨a.x.neg,a.y.neg,a.z.neg⟩
def Blocks.scale (n : Int) (a : Blocks) : Blocks := ⟨a.x.scale n,a.y.scale n,a.z.scale n⟩
def Blocks.rot (a : Blocks) : Blocks := ⟨a.z,a.x,a.y⟩

/-- Coefficients of the seven Schreier vectors: triples alpha, gamma
and the coefficient beta of the cube of the cycling generator. -/
structure Coeff where
  a0 : Int
  a1 : Int
  a2 : Int
  c0 : Int
  c1 : Int
  c2 : Int
  b : Int
  deriving DecidableEq, Repr

def Coeff.zero : Coeff := ⟨0,0,0,0,0,0,0⟩
def Coeff.add (a b : Coeff) : Coeff :=
  ⟨a.a0+b.a0,a.a1+b.a1,a.a2+b.a2,a.c0+b.c0,a.c1+b.c1,a.c2+b.c2,a.b+b.b⟩
def Coeff.neg (a : Coeff) : Coeff :=
  ⟨-a.a0,-a.a1,-a.a2,-a.c0,-a.c1,-a.c2,-a.b⟩
def Coeff.sub (a b : Coeff) : Coeff := a.add b.neg
def Coeff.scale (n : Int) (a : Coeff) : Coeff :=
  ⟨n*a.a0,n*a.a1,n*a.a2,n*a.c0,n*a.c1,n*a.c2,n*a.b⟩

def matrix (a : Coeff) : Blocks :=
  ⟨⟨a.a0+a.c0,a.a2+a.b,a.c1+a.b⟩,
   ⟨a.a1+a.c1,a.a0+a.b,a.c2+a.b⟩,
   ⟨a.a2+a.c2,a.a1+a.b,a.c0+a.b⟩⟩

theorem matrix_add (a b : Coeff) : matrix (a.add b)=(matrix a).add (matrix b) := by
  cases a; cases b; simp [matrix,Coeff.add,Blocks.add,Z3.add]; congr 2 <;> omega

theorem matrix_neg (a : Coeff) : matrix a.neg=(matrix a).neg := by
  cases a; simp [matrix,Coeff.neg,Blocks.neg,Z3.neg]; congr 2 <;> omega

theorem matrix_injective {a b : Coeff} (h : matrix a=matrix b) : a=b := by
  cases a; cases b
  simp [matrix] at h
  simp only [Coeff.mk.injEq]
  omega

def Lattice (b : Blocks) : Prop := ∃ a,matrix a=b

theorem lattice_zero : Lattice Blocks.zero := ⟨Coeff.zero,rfl⟩
theorem lattice_add {a b : Blocks} (ha : Lattice a) (hb : Lattice b) : Lattice (a.add b) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  exact ⟨x.add y,matrix_add x y⟩

theorem lattice_neg {a : Blocks} (ha : Lattice a) : Lattice a.neg := by
  obtain ⟨x,rfl⟩ := ha
  exact ⟨x.neg,matrix_neg x⟩

/-- Each axis intersection of the section lattice has exactly one
primitive coefficient generator, with image 2(-1,1,1). -/
def g0 : Coeff := ⟨-1,-1,1,-1,1,-1,1⟩
def g1 : Coeff := ⟨1,-1,-1,-1,-1,1,1⟩
def g2 : Coeff := ⟨-1,1,-1,1,-1,-1,1⟩

def Axis0 (x : Blocks) : Prop := x.y=Z3.zero ∧ x.z=Z3.zero
def Axis1 (x : Blocks) : Prop := x.x=Z3.zero ∧ x.z=Z3.zero
def Axis2 (x : Blocks) : Prop := x.x=Z3.zero ∧ x.y=Z3.zero

theorem axis0_iff (a : Coeff) : Axis0 (matrix a) ↔ a=Coeff.scale a.b g0 := by
  cases a
  simp [Axis0,matrix,Z3.zero,Coeff.scale,g0]
  omega

theorem axis1_iff (a : Coeff) : Axis1 (matrix a) ↔ a=Coeff.scale a.b g1 := by
  cases a
  simp [Axis1,matrix,Z3.zero,Coeff.scale,g1]
  omega

theorem axis2_iff (a : Coeff) : Axis2 (matrix a) ↔ a=Coeff.scale a.b g2 := by
  cases a
  simp [Axis2,matrix,Z3.zero,Coeff.scale,g2]
  omega

def combination (p q r : Int) : Coeff :=
  (Coeff.scale p g0).add ((Coeff.scale q g1).add (Coeff.scale r g2))

def AxisSpan (a : Coeff) : Prop := ∃ p q r,a=combination p q r

def AxisSum (b : Blocks) : Prop :=
  ∃ x y z,Lattice x ∧ Axis0 x ∧ Lattice y ∧ Axis1 y ∧ Lattice z ∧ Axis2 z ∧
    b=x.add (y.add z)

theorem axisSum_iff (a : Coeff) : AxisSum (matrix a) ↔ AxisSpan a := by
  constructor
  · rintro ⟨_,_,_,⟨x,rfl⟩,hx,⟨y,rfl⟩,hy,⟨z,rfl⟩,hz,he⟩
    have h := matrix_injective (he.trans ((matrix_add x (y.add z)).trans
      (congrArg ((matrix x).add) (matrix_add y z))).symm)
    exact ⟨x.b,y.b,z.b,by
      unfold combination
      rw [← (axis0_iff x).mp hx,← (axis1_iff y).mp hy,← (axis2_iff z).mp hz]
      exact h⟩
  · rintro ⟨p,q,r,rfl⟩
    let x := Coeff.scale p g0
    let y := Coeff.scale q g1
    let z := Coeff.scale r g2
    refine ⟨matrix x,matrix y,matrix z,⟨x,rfl⟩,?_,⟨y,rfl⟩,?_,⟨z,rfl⟩,?_,?_⟩
    · simp [x,Axis0,matrix,Coeff.scale,g0,Z3.zero]; omega
    · simp [y,Axis1,matrix,Coeff.scale,g1,Z3.zero]; omega
    · simp [z,Axis2,matrix,Coeff.scale,g2,Z3.zero]; omega
    · change matrix (x.add (y.add z))=_
      rw [matrix_add,matrix_add]

/-- Explicit Smith normal form invariants. The beta coordinate is
eliminated by g0. The two remaining primitive vectors give parity
relations and four unconstrained integer coordinates. -/
structure QuotData where
  u : Int
  v : Int
  w : Int
  t : Int
  p : Int
  q : Int
  deriving DecidableEq, Repr

def QuotData.valid (a : QuotData) : Prop := 0≤a.p ∧ a.p<2 ∧ 0≤a.q ∧ a.q<2

def QuotData.add (a b : QuotData) : QuotData :=
  ⟨a.u+b.u,a.v+b.v,a.w+b.w,a.t+b.t,(a.p+b.p)%2,(a.q+b.q)%2⟩
def QuotData.zero : QuotData := ⟨0,0,0,0,0,0⟩

def invariants (a : Coeff) : QuotData :=
  ⟨a.a0+a.a1+a.a2+a.b,
   a.c0-a.a1,
   a.c1+a.a0+a.a1+a.b,
   a.c2-a.a0,
   (a.a0+a.b)%2,(a.a1+a.b)%2⟩

theorem invariants_valid (a : Coeff) : (invariants a).valid := by
  simp [invariants,QuotData.valid]; omega

theorem invariants_add (a b : Coeff) :
    invariants (a.add b)=(invariants a).add (invariants b) := by
  cases a; cases b
  simp [invariants,Coeff.add,QuotData.add]
  congr 1 <;> omega

theorem invariants_kernel (a : Coeff) : invariants a=QuotData.zero ↔ AxisSpan a := by
  cases a with
  | mk a0 a1 a2 c0 c1 c2 b =>
    constructor
    · intro h
      simp [invariants,QuotData.zero] at h
      let q := (a0+b)/2
      let r := (a1+b)/2
      refine ⟨b-q-r,q,r,?_⟩
      simp [combination,Coeff.add,Coeff.scale,g0,g1,g2,q,r]
      omega
    · rintro ⟨p,q,r,h⟩
      simp [combination,Coeff.add,Coeff.scale,g0,g1,g2] at h
      simp [invariants,QuotData.zero]; omega

theorem same_invariants_iff (a b : Coeff) :
    invariants a=invariants b ↔ AxisSpan (a.sub b) := by
  rw [← invariants_kernel]
  cases a; cases b
  simp [invariants,Coeff.sub,Coeff.add,Coeff.neg,QuotData.zero]
  omega

def lift (a : QuotData) : Coeff :=
  ⟨a.p,a.q,a.u-a.p-a.q,a.v+a.q,a.w-a.p-a.q,a.t+a.p,0⟩

theorem lift_invariants (a : QuotData) (h : a.valid) : invariants (lift a)=a := by
  cases a
  simp [QuotData.valid] at h
  simp [invariants,lift]
  omega

def coeffSetoid : Setoid Coeff where
  r a b := invariants a=invariants b
  iseqv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩

abbrev RigidLatticeQuotient := Quotient coeffSetoid
abbrev NormalForm := {a : QuotData // a.valid}

def quotientMap : RigidLatticeQuotient → NormalForm :=
  Quotient.lift (fun a => ⟨invariants a,invariants_valid a⟩) (fun _ _ h => Subtype.ext h)

def inverseMap (a : NormalForm) : RigidLatticeQuotient :=
  Quotient.mk _ (lift a.val)

theorem quotient_inverse :
    (∀ a,quotientMap (inverseMap a)=a) ∧
    (∀ a,inverseMap (quotientMap a)=a) := by
  constructor
  · intro a
    apply Subtype.ext
    exact lift_invariants _ a.property
  · intro a
    induction a using Quotient.ind with
    | _ a => exact Quotient.sound (lift_invariants _ (invariants_valid a))

def quotientAdd (a b : RigidLatticeQuotient) : RigidLatticeQuotient :=
  Quotient.liftOn₂ a b (fun a b => Quotient.mk _ (a.add b)) (by
    intro a b c d h h'
    apply Quotient.sound
    change invariants (a.add b)=invariants (c.add d)
    rw [invariants_add,invariants_add]
    change invariants a=invariants c at h
    change invariants b=invariants d at h'
    rw [h,h'])

theorem quotient_add (a b : RigidLatticeQuotient) :
    (quotientMap (quotientAdd a b)).val=(quotientMap a).val.add (quotientMap b).val := by
  exact Quotient.inductionOn₂ a b invariants_add

/-- Infinitely many distinct cosets already arise from a single free
integer coordinate of the exact normal form. -/
def infiniteCosets (n : Nat) : RigidLatticeQuotient :=
  inverseMap ⟨⟨n,0,0,0,0,0⟩,by simp [QuotData.valid]⟩

theorem infiniteCosets_injective {m n : Nat} (h : infiniteCosets m=infiniteCosets n) : m=n := by
  have he := congrArg quotientMap h
  unfold infiniteCosets at he
  rw [quotient_inverse.1,quotient_inverse.1] at he
  have hh := congrArg (fun (a : NormalForm) => a.val.u) he
  exact Int.ofNat.inj hh

#print axioms matrix_injective
#print axioms axisSum_iff
#print axioms invariants_kernel
#print axioms quotient_inverse
#print axioms quotient_add
#print axioms infiniteCosets_injective
end RigidQuotient
