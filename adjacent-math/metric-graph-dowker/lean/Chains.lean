import Std

namespace VertexDowker
open Lean.Grind

variable {V C : Type} [DecidableEq V] [IntModule C]

structure Edge (V C : Type) where
  src : V
  dst : V
  coeff : C

structure Triangle (V C : Type) where
  a : V
  b : V
  c : V
  coeff : C

abbrev Chain (V C : Type) := List (Edge V C)
abbrev Faces (V C : Type) := List (Triangle V C)

def sumBy {A : Type} (f : A → C) : List A → C
  | [] => 0
  | x::xs => f x + sumBy f xs

theorem sumBy_append {A : Type} (f : A → C) (a b : List A) :
    sumBy f (a ++ b) = sumBy f a + sumBy f b := by
  induction a with
  | nil => simp [sumBy,AddCommMonoid.zero_add]
  | cons x a ih => simp only [List.cons_append,sumBy,ih]; grind

theorem sumBy_congr {A : Type} {f g : A → C} {L : List A}
    (h : ∀ x ∈ L, f x = g x) : sumBy f L = sumBy g L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [sumBy,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

theorem sumBy_map {A B : Type} (f : B → C) (g : A → B) (L : List A) :
    sumBy f (L.map g) = sumBy (fun a => f (g a)) L := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [List.map_cons,sumBy,ih]

theorem sumBy_flatMap {A B : Type} (f : B → C) (g : A → List B) (L : List A) :
    sumBy f (L.flatMap g) = sumBy (fun a => sumBy f (g a)) L := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.flatMap_cons,sumBy_append,sumBy,ih]

theorem sumBy_add {A : Type} (f g : A → C) (L : List A) :
    sumBy (fun x => f x + g x) L = sumBy f L + sumBy g L := by
  induction L with
  | nil => simp [sumBy,AddCommMonoid.add_zero]
  | cons x L ih => simp only [sumBy,ih]; grind

theorem sumBy_sub {A : Type} (f g : A → C) (L : List A) :
    sumBy (fun x => f x - g x) L = sumBy f L - sumBy g L := by
  induction L with
  | nil => simp [sumBy,AddCommGroup.sub_self]
  | cons x L ih => simp only [sumBy,ih]; grind

theorem sumBy_neg {A : Type} (f : A → C) (L : List A) :
    sumBy (fun x => - f x) L = -sumBy f L := by
  induction L with
  | nil => simp [sumBy,AddCommGroup.neg_zero]
  | cons x L ih => simp only [sumBy,ih]; grind

theorem sumBy_zero {A : Type} (L : List A) : sumBy (C := C) (fun _ => 0) L = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [sumBy,ih,AddCommMonoid.add_zero]

def edgeEval (e : Edge V C) (x y : V) : C :=
  (if x = e.src ∧ y = e.dst then e.coeff else 0) -
    (if x = e.dst ∧ y = e.src then e.coeff else 0)

def vertexEval (e : Edge V C) (x : V) : C :=
  (if x = e.dst then e.coeff else 0) - (if x = e.src then e.coeff else 0)

def eval (z : Chain V C) (x y : V) : C := sumBy (fun e => edgeEval e x y) z

def boundary (z : Chain V C) (x : V) : C := sumBy (fun e => vertexEval e x) z

def Cycle (z : Chain V C) : Prop := ∀ x, boundary z x = 0

def ChainEq (z w : Chain V C) : Prop := ∀ x y, eval z x y = eval w x y

def EdgesIn (E : V → V → Prop) (z : Chain V C) : Prop :=
  ∀ e ∈ z, E e.src e.dst

def FacesIn (T : V → V → V → Prop) (w : Faces V C) : Prop :=
  ∀ t ∈ w, T t.a t.b t.c

def triangleBoundary (t : Triangle V C) : Chain V C :=
  [⟨t.a,t.b,t.coeff⟩,⟨t.b,t.c,t.coeff⟩,⟨t.c,t.a,t.coeff⟩]

def faceBoundary (w : Faces V C) : Chain V C := w.flatMap triangleBoundary

-- Vanishing of H_1 in terms of weighted, oriented simplicial chains.
-- Triangles may be degenerate: their boundary is zero in the alternating
-- edge-chain representation. Edge loops are likewise zero.
def Bounds (T : V → V → V → Prop) (z : Chain V C) : Prop :=
  ∃ w : Faces V C, FacesIn T w ∧ ChainEq z (faceBoundary w)

def H1Zero (E : V → V → Prop) (T : V → V → V → Prop) : Prop :=
  ∀ z : Chain V C, EdgesIn E z → Cycle z → Bounds T z

theorem eval_append (z w : Chain V C) (x y : V) :
    eval (z ++ w) x y = eval z x y + eval w x y :=
  sumBy_append _ z w

theorem boundary_append (z w : Chain V C) (x : V) :
    boundary (z ++ w) x = boundary z x + boundary w x :=
  sumBy_append _ z w

def negChain (z : Chain V C) : Chain V C :=
  z.map (fun e => ⟨e.src,e.dst,-e.coeff⟩)

theorem eval_neg (z : Chain V C) (x y : V) :
    eval (negChain z) x y = -eval z x y := by
  unfold eval negChain
  rw [sumBy_map,← sumBy_neg]
  apply sumBy_congr
  intro e _
  unfold edgeEval
  by_cases h1 : x = e.src ∧ y = e.dst <;>
    by_cases h2 : x = e.dst ∧ y = e.src <;> simp [h1,h2] <;> grind

theorem boundary_neg (z : Chain V C) (x : V) :
    boundary (negChain z) x = -boundary z x := by
  unfold boundary negChain
  rw [sumBy_map,← sumBy_neg]
  apply sumBy_congr
  intro e _
  unfold vertexEval
  by_cases h1 : x = e.src <;> by_cases h2 : x = e.dst <;> simp [h1,h2] <;> grind

theorem bounds_congr {T : V → V → V → Prop} {z w : Chain V C}
    (h : ChainEq z w) (hw : Bounds T w) : Bounds T z := by
  obtain ⟨ts,hT,hE⟩ := hw
  exact ⟨ts,hT,fun x y => (h x y).trans (hE x y)⟩

theorem bounds_append {T : V → V → V → Prop} {z w : Chain V C}
    (hz : Bounds T z) (hw : Bounds T w) : Bounds T (z++w) := by
  obtain ⟨a,ha,hae⟩ := hz
  obtain ⟨b,hb,hbe⟩ := hw
  refine ⟨a++b,fun t ht => ?_,fun x y => ?_⟩
  · rcases List.mem_append.mp ht with h | h
    · exact ha t h
    · exact hb t h
  · rw [eval_append,hae,hbe]
    simp only [faceBoundary,List.flatMap_append,eval_append]

theorem bounds_mono {T S : V → V → V → Prop} {z : Chain V C}
    (h : Bounds T z) (he : ∀ a b c, T a b c → S a b c) : Bounds S z := by
  obtain ⟨ts,hT,hE⟩ := h
  exact ⟨ts,fun t ht => he _ _ _ (hT t ht),hE⟩

theorem bounds_transfer {T : V → V → V → Prop} {z w : Chain V C}
    (h : Bounds T (z ++ negChain w)) (hw : Bounds T w) : Bounds T z := by
  apply bounds_congr (w := (z ++ negChain w) ++ w) _ (bounds_append h hw)
  intro x y
  rw [eval_append,eval_append,eval_neg]
  grind

-- The chain-level coning identity, valid over any integer module.
theorem cone_edge_identity (p x y : V) (e : Edge V C) :
    eval (triangleBoundary ⟨p,e.src,e.dst,e.coeff⟩) x y =
      edgeEval e x y +
        ((if y = p then vertexEval e x else 0) -
          (if x = p then vertexEval e y else 0)) := by
  simp only [eval,triangleBoundary,sumBy,edgeEval,vertexEval]
  -- Split only the equality tests; all remaining identities are additive.
  by_cases hxp : x = p <;> by_cases hyp : y = p <;>
    by_cases hxa : x = e.src <;> by_cases hxb : x = e.dst <;>
    by_cases hya : y = e.src <;> by_cases hyb : y = e.dst <;>
    simp [hxp,hyp,hxa,hxb,hya,hyb] <;> grind

theorem sumBy_ite {A : Type} (f : A → C) (L : List A) (P : Prop) [Decidable P] :
    sumBy (fun a => if P then f a else 0) L = (if P then sumBy f L else 0) := by
  by_cases h : P
  · simp [h]
  · simp [h,sumBy_zero]

def coneFaces (p : V) (z : Chain V C) : Faces V C :=
  z.map (fun e => ⟨p,e.src,e.dst,e.coeff⟩)

theorem cone_identity (p : V) (z : Chain V C) (x y : V) :
    eval (faceBoundary (coneFaces p z)) x y =
      eval z x y + ((if y = p then boundary z x else 0) -
        (if x = p then boundary z y else 0)) := by
  unfold eval faceBoundary coneFaces boundary
  rw [sumBy_flatMap,sumBy_map]
  have h : sumBy (fun e : Edge V C => sumBy (fun e' => edgeEval e' x y)
      (triangleBoundary ⟨p,e.src,e.dst,e.coeff⟩)) z =
      sumBy (fun e : Edge V C => edgeEval e x y +
        ((if y = p then vertexEval e x else 0) - (if x = p then vertexEval e y else 0))) z :=
    sumBy_congr (fun e _ => cone_edge_identity p x y e)
  rw [h,sumBy_add,sumBy_sub,sumBy_ite,sumBy_ite]

theorem cone_bounds {T : V → V → V → Prop} (p : V) {z : Chain V C}
    (hz : Cycle z) (hT : ∀ e ∈ z, T p e.src e.dst) : Bounds T z := by
  refine ⟨coneFaces p z,?_,fun x y => ?_⟩
  · intro t ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    exact hT e he
  · rw [cone_identity,hz x,hz y]
    simp [AddCommGroup.sub_self,AddCommMonoid.add_zero]

#print axioms cone_bounds
end VertexDowker
