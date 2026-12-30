import Std

namespace Granular

-- The proof uses only the additive group of the coefficient ring.
-- These are the usual abelian-group identities; no field axiom is used.
class Coeff (K : Type) extends Add K, Neg K, Zero K where
  assoc : ∀ a b c : K, a+b+c=a+(b+c)
  comm : ∀ a b : K, a+b=b+a
  zeroAdd : ∀ a : K, 0+a=a
  addNeg : ∀ a : K, a+(-a)=0
  negNeg : ∀ a : K, -(-a)=a
  negZero : -(0:K)=0
  negAdd : ∀ a b : K, -(a+b)=-a+-b

namespace Coeff

variable {K : Type} [Coeff K]

instance : Std.Associative (fun a b : K => a+b) := ⟨Coeff.assoc⟩
instance : Std.Commutative (fun a b : K => a+b) := ⟨Coeff.comm⟩

theorem add_zero (a : K) : a+0=a := (Coeff.comm a 0).trans (Coeff.zeroAdd a)

def minus (a b : K) : K := a+-b

theorem minus_zero (a : K) : minus a 0=a := by rw [minus,Coeff.negZero,add_zero]
theorem minus_self (a : K) : minus a a=0 := Coeff.addNeg a
theorem zero_minus (a : K) : minus 0 a=-a := Coeff.zeroAdd _
theorem minus_minus_cancel (a b : K) : minus a (minus a b)=b := by
  unfold minus
  rw [Coeff.negAdd,Coeff.negNeg,←Coeff.assoc,Coeff.addNeg,Coeff.zeroAdd]

theorem minus_double (a b c x y z : K) :
    minus (minus (minus a b) (minus c x)) (minus y z) =
      minus (minus (minus a c) y) (minus (minus b x) z) := by
  unfold minus
  simp only [Coeff.negAdd,Coeff.negNeg]
  ac_rfl

theorem minus_interchange (a b c d : K) :
    minus (minus a b) (minus c d)=minus (minus a c) (minus b d) := by
  unfold minus
  simp only [Coeff.negAdd,Coeff.negNeg]
  ac_rfl

instance : Coeff Int where
  assoc := Int.add_assoc
  comm := Int.add_comm
  zeroAdd := Int.zero_add
  addNeg := by intro a; omega
  negNeg := Int.neg_neg
  negZero := rfl
  negAdd := fun _ _ => Int.neg_add
  toAdd := inferInstance
  toNeg := inferInstance
  toZero := inferInstance

end Coeff

abbrev ModuleVec (K X : Type) := X → K

def vzero {K X : Type} [Coeff K] : ModuleVec K X := fun _ => 0

def vsub {K X : Type} [Coeff K] (x y : ModuleVec K X) : ModuleVec K X :=
  fun i => Coeff.minus (x i) (y i)

def vadd {K X : Type} [Coeff K] (x y : ModuleVec K X) : ModuleVec K X :=
  fun i => x i+y i

structure MapLin (K X Y : Type) [Coeff K] where
  toFun : ModuleVec K X → ModuleVec K Y
  mapZero : toFun vzero=vzero
  mapSub : ∀ x y, toFun (vsub x y)=vsub (toFun x) (toFun y)

instance {K X Y : Type} [Coeff K] : CoeFun (MapLin K X Y) (fun _ => ModuleVec K X → ModuleVec K Y) :=
  ⟨MapLin.toFun⟩

structure Diff (K X : Type) [Coeff K] where
  d : MapLin K X X
  square : ∀ x, d (d x)=vzero

structure ContractPair (K X : Type) [Coeff K] (D : Diff K X) where
  h : MapLin K X X
  hSquare : ∀ x, h (h x)=vzero
  hdh : ∀ x, h (D.d (h x))=h x

namespace ContractPair

variable {K X : Type} [Coeff K] {D : Diff K X} (C : ContractPair K X D)

def proj (x : ModuleVec K X) : ModuleVec K X := vsub (vsub x (D.d (C.h x))) (C.h (D.d x))

theorem proj_map_sub (x y : ModuleVec K X) :
    C.proj (vsub x y)=vsub (C.proj x) (C.proj y) := by
  simp only [proj,C.h.mapSub,D.d.mapSub]
  funext i
  exact Coeff.minus_double _ _ _ _ _ _

theorem proj_zero : C.proj vzero=vzero := by
  rw [proj,C.h.mapZero,D.d.mapZero,C.h.mapZero]
  funext i
  exact (Coeff.minus_zero _).trans (Coeff.minus_zero _)

theorem commute (x : ModuleVec K X) : D.d (C.proj x)=C.proj (D.d x) := by
  simp only [proj,D.d.mapSub,D.square,C.h.mapZero]
  funext i
  simp only [vsub,vzero,Coeff.minus_zero]

theorem h_proj (x : ModuleVec K X) : C.h (C.proj x)=vzero := by
  simp only [proj,C.h.mapSub,C.hdh,C.hSquare]
  funext i
  simp only [vsub,vzero,Coeff.minus_self]

def Reduced (x : ModuleVec K X) : Prop := C.h x=vzero ∧ C.h (D.d x)=vzero

theorem proj_reduced (x : ModuleVec K X) : C.Reduced (C.proj x) := by
  exact ⟨C.h_proj x,by rw [C.commute,C.h_proj]⟩

theorem proj_fixed {x : ModuleVec K X} (hx : C.Reduced x) : C.proj x=x := by
  rw [proj,hx.1,hx.2,D.d.mapZero]
  funext i
  simp only [vsub,vzero,Coeff.minus_zero]

theorem reduced_closed {x : ModuleVec K X} (hx : C.Reduced x) : C.Reduced (D.d x) :=
  ⟨hx.2,by rw [D.square,C.h.mapZero]⟩

def Cycle (_C : ContractPair K X D) (x : ModuleVec K X) : Prop := D.d x=vzero

def SameClass (_C : ContractPair K X D) (x y : ModuleVec K X) : Prop :=
  ∃ z, vsub x y=D.d z

theorem proj_cycle {x : ModuleVec K X} (hx : C.Cycle x) : C.Cycle (C.proj x) := by
  unfold Cycle at *
  rw [C.commute,hx,C.proj_zero]

theorem cycle_representative {x : ModuleVec K X} (hx : C.Cycle x) : C.SameClass x (C.proj x) := by
  refine ⟨C.h x,?_⟩
  unfold Cycle at hx
  rw [proj,hx,C.h.mapZero]
  funext i
  simp only [vsub,vzero,Coeff.minus_zero,Coeff.minus_minus_cancel]

theorem every_class_reduced {x : ModuleVec K X} (hx : C.Cycle x) :
    ∃ y, C.Reduced y ∧ C.Cycle y ∧ C.SameClass x y :=
  ⟨C.proj x,C.proj_reduced x,C.proj_cycle hx,C.cycle_representative hx⟩

theorem reduced_boundary_iff {x y : ModuleVec K X} (hx : C.Reduced x) (hy : C.Reduced y) :
    C.SameClass x y ↔ ∃ z, C.Reduced z ∧ vsub x y=D.d z := by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨C.proj z,C.proj_reduced z,?_⟩
    have he := congrArg C.proj hz
    rw [C.proj_map_sub,C.proj_fixed hx,C.proj_fixed hy,←C.commute] at he
    exact he
  · rintro ⟨z,_,hz⟩; exact ⟨z,hz⟩

#print axioms every_class_reduced
#print axioms reduced_boundary_iff

end ContractPair
end Granular
