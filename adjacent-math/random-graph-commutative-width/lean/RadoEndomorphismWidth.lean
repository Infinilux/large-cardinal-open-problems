import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.DeriveCountable
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-! Elliott–Levine, arXiv:2605.14862v1, Q5.2.
A countable random graph with two disjoint induced reservoirs is
constructed directly as a recursive graph on finite syntax trees.
This avoids assuming an embedding of a reservoir as a separate axiom.
-/
namespace RadoEndomorphismWidth
open Set

/-- Auxiliary finite-list syntax shares the same countable vertex type.
The vertices a and b are the two reservoirs; the e vertices realize
finite extension requirements. nil and cons vertices have no edges
except those requested by an extension vertex. -/
inductive V where
 | a : V → V
 | b : V → V → V
 | nil
 | cons : V → V → V
 | e : V → ℕ → V
deriving DecidableEq, Countable

open V

def neighbors : V → List V
  | cons x xs => x :: neighbors xs
  | _ => []

def encode : List V → V
  | [] => nil
  | x::xs => cons x (encode xs)

@[simp] theorem neighbors_encode (l : List V) : neighbors (encode l) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [encode,neighbors,ih]

theorem neighbor_size {x l : V} (h : x ∈ neighbors l) : sizeOf x < sizeOf l := by
  induction l with
  | cons a b iha ihb =>
    simp only [neighbors,List.mem_cons] at h
    rcases h with rfl | h
    · simp; omega
    · have := ihb h
      simp
      omega
  | a | b | nil | e => simp [neighbors] at h

def adj : V → V → Prop
  | a x,a y => adj x y
  | b x y,b u v => adj x u ∧ adj y v
  | e l n,e k m => e k m ∈ neighbors l ∨ e l n ∈ neighbors k
  | e l _,v => v ∈ neighbors l
  | u,e k _ => u ∈ neighbors k
  | _,_ => False

theorem symm_adj (x y : V) : adj x y ↔ adj y x := by
  cases x <;> cases y <;> simp only [adj]
  · exact symm_adj _ _
  · exact and_congr (symm_adj _ _) (symm_adj _ _)
  · exact or_comm
termination_by sizeOf x + sizeOf y
decreasing_by all_goals simp_wf; omega

theorem no_loop (x : V) : ¬ adj x x := by
  induction x with
  | a x ih => exact ih
  | b x y ihx ihy => exact fun h => ihx h.1
  | nil => simp [adj]
  | cons => simp [adj]
  | e l n ih =>
    simp only [adj,or_self]
    intro h
    have hh := neighbor_size h
    simp at hh
    omega

def graph : SimpleGraph V where
  Adj := adj
  symm := ⟨fun x y h => (symm_adj x y).mp h⟩
  loopless := ⟨no_loop⟩

def a_hom : graph →g graph :=
  ⟨a,fun h => h⟩

instance : Infinite V :=
  Infinite.of_injective (f := fun n : ℕ => e nil n) (by intro x y h; cases h; rfl)

def number : V → ℕ
  | e _ n => n
  | _ => 0

theorem extension_property (U W : Finset V) (hd : Disjoint U W) :
    ∃ v : V, v ∉ U ∧ v ∉ W ∧
      (∀ x ∈ U, graph.Adj v x) ∧ ∀ x ∈ W, ¬ graph.Adj v x := by
  let bad : Finset V := U ∪ W ∪ W.biUnion (fun x => (neighbors (match x with | e l _ => l | _ => nil)).toFinset)
  let n := bad.sup number + 1
  let v := e (encode U.toList) n
  have hv : v ∉ bad := by
    intro h
    have hh := Finset.le_sup (f := number) h
    change n ≤ bad.sup number at hh
    omega
  have hU : v ∉ U := fun h => hv (by simp [bad,h])
  have hW : v ∉ W := fun h => hv (by simp [bad,h])
  refine ⟨v,hU,hW,?_,?_⟩
  · intro x hx
    change adj v x
    cases x <;> simp [v,adj,neighbors_encode,hx]
  · intro x hx
    have hxU : x ∉ U := fun h => Finset.disjoint_left.mp hd h hx
    change ¬ adj v x
    cases x <;> simp [v,adj,neighbors_encode,hxU]
    intro hh
    apply hv
    simp only [bad,Finset.mem_union,Finset.mem_biUnion,List.mem_toFinset]
    exact Or.inr ⟨_,hx,hh⟩

mutual
def extend (u : V → V) (v : V → V → V) : V → V
  | a x => u x
  | b x y => v x y
  | nil => nil
  | cons _ _ => nil
  | e l _ => e (extendCode u v l) 0
def extendCode (u : V → V) (v : V → V → V) : V → V
  | cons x xs => cons (extend u v x) (extendCode u v xs)
  | _ => nil
end

theorem extend_mem {u : V → V} {v : V → V → V} {x l : V}
    (h : x ∈ neighbors l) : extend u v x ∈ neighbors (extendCode u v l) := by
  induction l with
  | cons a b iha ihb =>
    simp only [neighbors,List.mem_cons] at h
    simp only [extendCode,neighbors,List.mem_cons]
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (ihb h)
  | a | b | nil | e => simp [neighbors] at h

theorem adj_of_neighbor {x l : V} (n : ℕ) (h : x ∈ neighbors l) :
    adj (e l n) x := by
  cases x <;> simp only [adj] <;> first | exact h | exact Or.inl h

theorem extend_preserves (u : V → V) (v : V → V → V)
    (hu : ∀ x y, adj x y → adj (u x) (u y))
    (hv : ∀ x y z w, adj x z → adj y w → adj (v x y) (v z w)) :
    ∀ x y, adj x y → adj (extend u v x) (extend u v y) := by
  intro x y h
  cases x <;> cases y <;> simp only [adj] at h
  all_goals first
    | exact hu _ _ h
    | exact hv _ _ _ _ h.1 h.2
    | exact adj_of_neighbor 0 (extend_mem h)
    | exact (symm_adj _ _).mp (adj_of_neighbor 0 (extend_mem h))
    | exact h.imp extend_mem extend_mem

abbrev End := graph →g graph

instance : Monoid End where
  one := ⟨fun x => x,fun h => h⟩
  mul := fun f g => f.comp g
  one_mul f := by ext x; rfl
  mul_one f := by ext x; rfl
  mul_assoc f g h := by ext x; rfl

@[simp] theorem comp_eval (f g : End) (x : V) : (f*g) x = f (g x) := rfl

def r : End :=
  ⟨extend id (fun x _ => x),fun {x y} h => extend_preserves id (fun x _ => x)
    (fun _ _ h => h) (fun _ _ _ _ h _ => h) x y h⟩

def c : End :=
  ⟨extend id (fun _ y => y),fun {x y} h => extend_preserves id (fun _ y => y)
    (fun _ _ h => h) (fun _ _ _ _ _ h => h) x y h⟩

def t (f : End) : End :=
  ⟨extend f (fun x _ => x),fun {x y} h => extend_preserves f (fun x _ => x)
    (fun _ _ h => f.map_adj h) (fun _ _ _ _ h _ => h) x y h⟩

@[simp] theorem r_a (x : V) : r (a x) = x := rfl
@[simp] theorem r_b (x y : V) : r (b x y) = x := rfl
@[simp] theorem c_a (x : V) : c (a x) = x := rfl
@[simp] theorem c_b (x y : V) : c (b x y) = y := rfl
@[simp] theorem t_a (f : End) (x : V) : t f (a x) = f x := rfl
@[simp] theorem t_b (f : End) (x y : V) : t f (b x y) = x := rfl

def d (f : End) : End :=
  ⟨fun z => b (r z) (t f z),fun h => ⟨r.map_adj h,(t f).map_adj h⟩⟩

def p : End :=
  ⟨fun z => b (r z) (r z),fun h => ⟨r.map_adj h,r.map_adj h⟩⟩

@[simp] theorem dd (f g : End) : d f*d g=p := by ext x; rfl
@[simp] theorem dp (f : End) : d f*p=p := by ext x; rfl
@[simp] theorem pd (f : End) : p*d f=p := by ext x; rfl
@[simp] theorem pp : p*p=p := by ext x; rfl

def D : Submonoid End where
  carrier := {f | f=1 ∨ f=p ∨ ∃ g : End, f=d g}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro f g hf hg
    change (f=1 ∨ f=p ∨ ∃ h : End, f=d h) at hf
    change (g=1 ∨ g=p ∨ ∃ h : End, g=d h) at hg
    change f*g=1 ∨ f*g=p ∨ ∃ h : End, f*g=d h
    rcases hf with rfl | rfl | ⟨u,rfl⟩
    · simpa only [one_mul] using hg
    · rcases hg with rfl | rfl | ⟨v,rfl⟩ <;> simp
    · rcases hg with rfl | rfl | ⟨v,rfl⟩ <;> simp

def Comm (S : Submonoid End) : Prop := ∀ f ∈ S, ∀ g ∈ S, f*g=g*f

theorem D_comm : Comm D := by
  intro f hf g hg
  change (f=1 ∨ f=p ∨ ∃ h : End, f=d h) at hf
  change (g=1 ∨ g=p ∨ ∃ h : End, g=d h) at hg
  rcases hf with rfl | rfl | ⟨u,rfl⟩ <;>
    rcases hg with rfl | rfl | ⟨v,rfl⟩ <;> simp

theorem powers_comm (f : End) : Comm (Submonoid.powers f) := by
  intro x hx y hy
  obtain ⟨n,rfl⟩ := hx
  obtain ⟨m,rfl⟩ := hy
  rw [← pow_add,← pow_add,Nat.add_comm]

def A := Submonoid.powers a_hom
def C := Submonoid.powers c

theorem decompose (f : End) : c*d f*a_hom=f := by
  ext x
  change c (b (r (a x)) (t f (a x))) = f x
  simp

theorem mem_D (f : End) : d f ∈ D := Or.inr (Or.inr ⟨f,rfl⟩)

theorem commutative_width_le_three :
    ∃ A D C : Submonoid End, Comm A ∧ Comm D ∧ Comm C ∧
      ∀ f : End, ∃ a ∈ A, ∃ d ∈ D, ∃ c ∈ C, f=c*d*a := by
  refine ⟨A,D,C,powers_comm _,D_comm,powers_comm _,?_⟩
  intro f
  refine ⟨a_hom,⟨1,pow_one _⟩,d f,mem_D f,c,⟨1,pow_one _⟩,?_⟩
  exact (decompose f).symm

/-- The graph is countably infinite and satisfies the defining extension
property of the countable random graph. This is the existential object
required in the original Q5.2. -/
theorem problem_5_2 :
    Countable V ∧ Infinite V ∧
    (∀ U W : Finset V, Disjoint U W →
      ∃ v : V, v ∉ U ∧ v ∉ W ∧
        (∀ x ∈ U, graph.Adj v x) ∧ ∀ x ∈ W, ¬ graph.Adj v x) ∧
    (∃ A D C : Submonoid End, Comm A ∧ Comm D ∧ Comm C ∧
      ∀ f : End, ∃ a ∈ A, ∃ d ∈ D, ∃ c ∈ C, f=c*d*a) :=
  ⟨inferInstance,inferInstance,extension_property,commutative_width_le_three⟩

#print axioms problem_5_2
#print axioms extension_property
#print axioms extend_preserves

end RadoEndomorphismWidth
