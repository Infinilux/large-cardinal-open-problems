import Std

namespace BranchTorsion

/-- Actual permutations of the faithful action space, with inverse. -/
structure Perm (X : Type) where
  f : X → X
  inv : X → X
  left : ∀ x,inv (f x)=x
  right : ∀ x,f (inv x)=x

namespace Perm
variable {X : Type}

def one : Perm X := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
def mul (a b : Perm X) : Perm X :=
  ⟨fun x => a.f (b.f x),fun x => b.inv (a.inv x),
    fun x => by rw [a.left,b.left],fun x => by rw [b.right,a.right]⟩
def inverse (a : Perm X) : Perm X := ⟨a.inv,a.f,a.right,a.left⟩

theorem ext {a b : Perm X} (h : ∀ x,a.f x=b.f x) : a=b := by
  have hi : a.inv=b.inv := by
    funext x
    have hh := h (b.inv x)
    rw [b.right] at hh
    have he := congrArg a.inv hh
    rw [a.left] at he
    exact he.symm
  have hf := funext h
  cases a; cases b; cases hf; cases hi; rfl

@[simp] theorem mul_apply (a b : Perm X) (x : X) : (a.mul b).f x=a.f (b.f x) := rfl
@[simp] theorem one_apply (x : X) : (one : Perm X).f x=x := rfl
@[simp] theorem inv_apply (a : Perm X) (x : X) : a.inverse.f x=a.inv x := rfl
@[simp] theorem mul_assoc (a b c : Perm X) : (a.mul b).mul c=a.mul (b.mul c) := ext fun _ => rfl
@[simp] theorem one_mul (a : Perm X) : one.mul a=a := ext fun _ => rfl
@[simp] theorem mul_one (a : Perm X) : a.mul one=a := ext fun _ => rfl
@[simp] theorem mul_inv (a : Perm X) : a.mul a.inverse=one := ext a.right
@[simp] theorem inv_mul (a : Perm X) : a.inverse.mul a=one := ext a.left
@[simp] theorem inv_inv (a : Perm X) : a.inverse.inverse=a := ext fun _ => rfl
@[simp] theorem inv_one : (one : Perm X).inverse=one := ext fun _ => rfl

theorem mul_inv_order (a b : Perm X) : (a.mul b).inverse=b.inverse.mul a.inverse := ext fun _ => rfl

def pow (a : Perm X) : Nat → Perm X
  | 0 => one
  | n+1 => (pow a n).mul a

theorem pow_add (a : Perm X) (m n : Nat) : a.pow (m+n)=(a.pow m).mul (a.pow n) := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp [pow,ih]

theorem pow_comm (a : Perm X) (n : Nat) : (a.pow n).mul a=a.mul (a.pow n) := by
  have h := pow_add a n 1
  have h' := pow_add a 1 n
  rw [Nat.add_comm] at h'
  simpa [pow] using h.symm.trans h'

def product : List (Perm X) → Perm X
  | [] => one
  | a::l => a.mul (product l)

theorem product_append (l m : List (Perm X)) : product (l++m)=(product l).mul (product m) := by
  induction l with
  | nil => simp [product]
  | cons a l ih => simp [product,ih]

theorem product_inverse (l : List (Perm X)) :
    product (l.reverse.map inverse)=(product l).inverse := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.reverse_cons,List.map_append,product_append,List.map_cons,List.map_nil,product,Perm.mul_one,ih,mul_inv_order]

end Perm

/-- A subgroup of a faithful permutation group (closure is stated
explicitly, not assumed for rigid stabilizers). -/
structure Subgroup (X : Type) where
  mem : Perm X → Prop
  one_mem : mem Perm.one
  mul_mem : ∀ {a b},mem a → mem b → mem (a.mul b)
  inv_mem : ∀ {a},mem a → mem a.inverse

namespace Subgroup
variable {X : Type} (G : Subgroup X)

theorem pow_mem {g : Perm X} (hg : G.mem g) (n : Nat) : G.mem (g.pow n) := by
  induction n with
  | zero => exact G.one_mem
  | succ n ih => exact G.mul_mem ih hg

theorem product_mem {l : List (Perm X)} (h : ∀ a∈l,G.mem a) : G.mem (Perm.product l) := by
  induction l with
  | nil => exact G.one_mem
  | cons a l ih =>
    exact G.mul_mem (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

end Subgroup

section Support
variable {X V : Type} (region : X → Option V)

def Rigid (v : V) (a : Perm X) : Prop := ∀ x,region x≠some v → a.f x=x

def Outside (v : V) (a : Perm X) : Prop := ∀ x,region x=some v → a.f x=x

theorem rigid_one (v : V) : Rigid region v Perm.one := fun _ _ => rfl
theorem outside_one (v : V) : Outside region v Perm.one := fun _ _ => rfl

theorem rigid_mul {v : V} {a b : Perm X} (ha : Rigid region v a) (hb : Rigid region v b) :
    Rigid region v (a.mul b) := by
  intro x hx; rw [Perm.mul_apply,hb x hx,ha x hx]

theorem outside_mul {v : V} {a b : Perm X} (ha : Outside region v a) (hb : Outside region v b) :
    Outside region v (a.mul b) := by
  intro x hx; rw [Perm.mul_apply,hb x hx,ha x hx]

theorem rigid_inverse {v : V} {a : Perm X} (ha : Rigid region v a) :
    Rigid region v a.inverse := by
  intro x hx
  have h := a.left x
  rw [ha x hx] at h
  exact h

theorem rigid_preserves {v : V} {a : Perm X} (ha : Rigid region v a) {x : X}
    (hx : region x=some v) : region (a.f x)=some v := by
  classical
  by_cases h : region (a.f x)=some v
  · exact h
  · have he := (rigid_inverse region ha) (a.f x) h
    change a.inv (a.f x)=a.f x at he
    rw [a.left] at he
    exact False.elim (h (he ▸ hx))

theorem outside_preserves {v : V} {a : Perm X} (ha : Outside region v a) {x : X}
    (hx : region x≠some v) : region (a.f x)≠some v := by
  intro h
  have he := ha (a.f x) h
  have hh := congrArg a.inv he
  rw [a.left,a.left] at hh
  exact hx (hh.symm ▸ h)

theorem disjoint_commute {v : V} {a b : Perm X} (ha : Rigid region v a)
    (hb : Outside region v b) : a.mul b=b.mul a := by
  classical
  apply Perm.ext
  intro x
  by_cases hx : region x=some v
  · simp only [Perm.mul_apply,hb x hx,hb (a.f x) (rigid_preserves region ha hx)]
  · simp only [Perm.mul_apply,ha x hx,ha (b.f x) (outside_preserves region hb hx)]

theorem distinct_outside {v w : V} {a : Perm X} (ha : Rigid region w a) (h : v≠w) :
    Outside region v a := by
  intro x hx
  apply ha
  rw [hx]
  exact fun he => h (Option.some.inj he)

/-- A permutation preserving the tree level sends each subtree
region to the one specified by its induced level permutation. -/
def Equivariant (g : Perm X) (s : Perm V) : Prop :=
  ∀ x,region (g.f x)=(region x).map s.f

theorem equiv_inverse {g : Perm X} {s : Perm V} (h : Equivariant region g s) :
    Equivariant region g.inverse s.inverse := by
  intro x
  have hh := h (g.inv x)
  rw [g.right] at hh
  have he := congrArg (Option.map s.inv) hh
  change region (g.inv x)=Option.map s.inv (region x)
  cases hr : region (g.inv x) with
  | none => rw [hr] at he; exact he.symm
  | some v =>
    rw [hr] at he
    simpa [Option.map, s.left] using he.symm

/-- Conjugation by a level-preserving permutation transports support. -/
theorem conjugate_rigid {g y : Perm X} {s : Perm V} {v : V}
    (hg : Equivariant region g s) (hy : Rigid region v y) :
    Rigid region (s.f v) (g.mul (y.mul g.inverse)) := by
  intro x hx
  have h : region (g.inverse.f x)≠some v := by
    intro he
    have hh := hg (g.inverse.f x)
    rw [Perm.inv_apply,g.right] at hh
    rw [Perm.inv_apply] at he
    rw [he] at hh
    exact hx hh
  change region (g.inv x)≠some v at h
  change g.f (y.f (g.inv x))=x
  rw [hy _ h,g.right]

theorem moved_rigid_ne {g y : Perm X} {s : Perm V} {v : V}
    (hg : Equivariant region g s) (hy : Rigid region v y) (hyne : y≠Perm.one)
    (hm : s.f v≠v) :
    g.mul (y.mul g.inverse)≠y := by
  intro h
  have hh := conjugate_rigid region hg hy
  rw [h] at hh
  apply hyne
  apply Perm.ext
  intro x
  classical
  by_cases hx : region x=some v
  · exact hh x (fun he => hm (Option.some.inj (he.symm.trans hx)))
  · exact hy x hx

end Support
end BranchTorsion
