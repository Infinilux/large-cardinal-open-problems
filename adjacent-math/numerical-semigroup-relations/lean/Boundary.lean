import Filtration

namespace TangentCone
open Lean.Grind Std
variable {V R : Type} [IntModule R]

/-- Signed augmented boundary evaluated in an arbitrary coefficient group.
The empty face is included: boundary [v] evaluates on the empty face,
while the boundary of the empty face is zero. -/
def boundaryEval : List V → (List V → R) → R
  | [],_ => 0
  | a::as,f => f as-boundaryEval as (fun u => f (a::u))

theorem boundaryEval_zero (F : List V) : boundaryEval F (fun _ => (0:R))=0 := by
  induction F with
  | nil => rfl
  | cons a F ih => simp only [boundaryEval,ih]; grind

theorem boundaryEval_congr (F : List V) {f g : List V → R}
    (h : ∀ U,U.Sublist F → f U=g U) : boundaryEval F f=boundaryEval F g := by
  induction F generalizing f g with
  | nil => rfl
  | cons a F ih =>
    simp only [boundaryEval]
    rw [h F (List.sublist_cons_self _ _),ih (fun U hU => h (a::U) (.cons_cons a hU))]

theorem boundaryEval_add (F : List V) (f g : List V → R) :
    boundaryEval F (fun U => f U+g U)=boundaryEval F f+boundaryEval F g := by
  induction F generalizing f g with
  | nil => simp [boundaryEval]; grind
  | cons a F ih =>
    simp only [boundaryEval,ih]
    grind

theorem boundaryEval_sub (F : List V) (f g : List V → R) :
    boundaryEval F (fun U => f U-g U)=boundaryEval F f-boundaryEval F g := by
  induction F generalizing f g with
  | nil => simp [boundaryEval]; grind
  | cons a F ih =>
    simp only [boundaryEval,ih]
    grind

/-- The actual double boundary vanishes: deleting two vertices in opposite
orders cancels, including at the augmentation degree. -/
theorem boundaryEval_squared (F : List V) (f : List V → R) :
    boundaryEval F (fun U => boundaryEval U f)=0 := by
  induction F generalizing f with
  | nil => rfl
  | cons a F ih =>
    change boundaryEval F f-boundaryEval F (fun u => boundaryEval (a::u) f)=0
    have h : (fun u => boundaryEval (a::u) f)=(fun u => f u-boundaryEval u (fun w => f (a::w))) := rfl
    rw [h,boundaryEval_sub,ih]
    grind

/-- Explicit list of signed deleted vertices and remaining wedge faces.
The sign is the usual alternating Koszul/simplicial sign. -/
structure DeleteTerm (V : Type) where
  sign : Int
  vertex : V
  rest : List V

def deletions : List V → List (DeleteTerm V)
  | [] => []
  | a::as => ⟨1,a,as⟩ :: (deletions as).map (fun t => ⟨-t.sign,t.vertex,a::t.rest⟩)

theorem deletion_split {F : List V} {t : DeleteTerm V} (h : t∈deletions F) :
    ∃ u v, F=u++t.vertex::v ∧ t.rest=u++v := by
  induction F generalizing t with
  | nil => simp [deletions] at h
  | cons a F ih =>
    simp only [deletions,List.mem_cons,List.mem_map] at h
    rcases h with rfl | ⟨r,hr,rfl⟩
    · exact ⟨[],F,rfl,rfl⟩
    · obtain ⟨u,v,he,hr'⟩ := ih hr
      exact ⟨a::u,v,by simp [he],by simp [hr']⟩

def sumDeletes : List (DeleteTerm V) → (List V → R) → R
  | [],_ => 0
  | t::ts,f => t.sign • f t.rest+sumDeletes ts f

theorem sumDeletes_neg (ts : List (DeleteTerm V)) (a : V) (f : List V → R) :
    sumDeletes (ts.map fun t => ⟨-t.sign,t.vertex,a::t.rest⟩) f=
      -sumDeletes ts (fun U => f (a::U)) := by
  induction ts with
  | nil => simp [sumDeletes]; grind
  | cons t ts ih => simp only [List.map_cons,sumDeletes,ih,IntModule.neg_zsmul]; grind

theorem boundaryEval_deletions (F : List V) (f : List V → R) :
    boundaryEval F f=sumDeletes (deletions F) f := by
  induction F generalizing f with
  | nil => rfl
  | cons a F ih =>
    simp only [boundaryEval,deletions,sumDeletes,IntModule.one_zsmul,sumDeletes_neg,ih]
    grind

/-- If every codimension-one face has zero coefficient, so does the
boundary. This lemma also works for the void/augmentation conventions. -/
theorem sumDeletes_zero {ts : List (DeleteTerm V)} {f : List V → R}
    (h : ∀ t∈ts,f t.rest=0) : sumDeletes ts f=0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [sumDeletes,h t (by simp),ih (fun r hr => h r (by simp [hr])),IntModule.zsmul_zero]
    grind

namespace Generators
variable {e : Nat} (S : Generators e)

/-- Explicit tangent-cone monomial action: multiply the surviving basis
monomial in its filtration degree by generator i, yielding zero exactly
when the product lies one step deeper than the desired degree. -/
def variableAction (i : Fin (e+1)) (s : Nat) : Option Nat :=
  if S.ord (s+S.g i)=S.ord s+1 then some (s+S.g i) else none

structure Wedge (e : Nat) where
  residual : Nat
  face : Face e
  deriving DecidableEq

def wedgeSemigroupDegree (w : Wedge e) : Nat := w.residual+S.weight w.face
def wedgeStandardDegree (w : Wedge e) : Nat := S.ord w.residual+w.face.length

def wedgeGood (s d : Nat) (w : Wedge e) : Prop :=
  valid w.face ∧ S.Representable w.residual ∧
    S.wedgeSemigroupDegree w=s ∧ S.wedgeStandardDegree w=d

def wedgeOfFace (s : Nat) (F : Face e) : Wedge e := ⟨s-S.weight F,F⟩

theorem wedge_good_iff {s d : Nat} {w : Wedge e} :
    S.wedgeGood s d w ↔ S.active s d w.face ∧ w=S.wedgeOfFace s w.face := by
  rcases w with ⟨r,F⟩
  unfold wedgeGood active wedgeSemigroupDegree wedgeStandardDegree nu wedgeOfFace
  simp only
  constructor
  · rintro ⟨hv,hr,hs,hd⟩
    have he : r=s-S.weight F := by omega
    refine ⟨⟨hv,by omega,he ▸ hr,?_⟩,by rw [← he]⟩
    rw [← he]; exact hd
  · rintro ⟨⟨hv,hw,hr,hd⟩,he⟩
    have h' := congrArg Wedge.residual he
    simp at h'
    refine ⟨hv,h'.symm ▸ hr,by omega,?_⟩
    rw [h']; exact hd

/-- Koszul boundary computed by the actual monomial multiplication. -/
def koszulBoundary (w : Wedge e) : List (Int×Wedge e) :=
  (deletions w.face).filterMap fun t =>
    (S.variableAction t.vertex w.residual).map fun r => (t.sign,⟨r,t.rest⟩)

/-- Relative augmented simplicial boundary at the exact filtration level. -/
noncomputable def relativeBoundary (s d : Nat) (F : Face e) : List (Int×Face e) := by
  classical
  exact (deletions F).filterMap fun t => if S.active s d t.rest then some (t.sign,t.rest) else none

theorem variable_active_iff {s d : Nat} {F : Face e} (hF : S.active s d F)
    {t : DeleteTerm (Fin (e+1))} (ht : t∈deletions F) :
    S.ord (s-S.weight F+S.g t.vertex)=S.ord (s-S.weight F)+1 ↔ S.active s d t.rest := by
  obtain ⟨u,v,hF',hrest⟩ := deletion_split ht
  rw [hF'] at hF
  rw [hF',hrest]
  obtain ⟨hv,hw,hr,hν⟩ := hF
  obtain ⟨hw',hr',_⟩ := S.delete_data u v t.vertex hw hr
  have hweight : S.weight (u++t.vertex::v)=S.weight (u++v)+S.g t.vertex := by
    simp [S.weight_append,weight]; omega
  have he : s-S.weight (u++v)=s-S.weight (u++t.vertex::v)+S.g t.vertex := by omega
  have hv' : valid (u++v) :=
    (List.Sublist.append (List.Sublist.refl u) (List.sublist_cons_self t.vertex v)).trans hv
  change S.ord (s-S.weight (u++t.vertex::v))+(u++t.vertex::v).length=d at hν
  change _ ↔ valid (u++v) ∧ S.weight (u++v)≤s ∧ S.Representable (s-S.weight (u++v)) ∧ S.ord (s-S.weight (u++v))+(u++v).length=d
  simp only [hv',hw',hr',true_and]
  rw [he]
  simp only [List.length_append,List.length_cons] at hν ⊢
  omega

/-- Exact equality of signed boundary matrices after forgetting the
residual monomial (the semigroup-degree wedge determines it uniquely).
No homological invariant is assumed for this equality. -/
theorem filterMap_eq_of_pointwise {A B : Type} (l : List A) (f g : A → Option B)
    (h : ∀ x∈l,f x=g x) : l.filterMap f=l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.filterMap_cons,h a (by simp),ih (fun x hx => h x (by simp [hx]))]

theorem koszul_relative_boundary {s d : Nat} {F : Face e} (hF : S.active s d F) :
    (S.koszulBoundary (S.wedgeOfFace s F)).map (fun t => (t.1,t.2.face))=
      S.relativeBoundary s d F := by
  classical
  unfold koszulBoundary wedgeOfFace relativeBoundary
  rw [List.map_filterMap]
  apply filterMap_eq_of_pointwise
  intro t ht
  have he := S.variable_active_iff hF ht
  by_cases h : S.active s d t.rest
  · simp [h,variableAction,he.mpr h]
  · have hh := fun h' => h (he.mp h')
    simp [h,variableAction]
    exact hh

end Generators
end TangentCone
