import GridEstimate

namespace Frechet
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
variable [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)]

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem affine_inj (a h : R) (hh : h≠0) : Function.Injective (fun x : R => a+h*x) := by
  intro x y he
  have hxy : h*(x-y)=0 := by grind
  grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem erase_map_inj {S T : Type} [BEq S] [LawfulBEq S] [BEq T] [LawfulBEq T]
    (f : S → T) (hf : Function.Injective f) (as : List S) (x : S) :
    (as.map f).erase (f x)=(as.erase x).map f := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    by_cases h : a=x
    · subst a; simp
    · have hf' : f a≠f x := fun h' => h (hf h')
      simp [h,hf',ih]

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem linProduct_affine (ns : List R) (a h x : R) :
    linProduct (ns.map fun y => a+h*y) (a+h*x)=powerBound h ns.length*linProduct ns x := by
  induction ns with
  | nil => simp [powerBound,linProduct]; grind
  | cons b ns ih => simp only [List.map_cons,linProduct,List.length_cons,powerBound,ih]; grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem powerBound_ne {h : R} (hh : h≠0) (n : Nat) : powerBound h n≠0 := by
  induction n with
  | zero => simp [powerBound]; grind
  | succ n ih => simp only [powerBound]; grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableRel (α := R) (· ≤ ·)] in
theorem basis_affine (ns : List R) (hn : ns.Nodup) (a h x y : R) (hh : h≠0) :
    basis (ns.map fun u => a+h*u) (a+h*x) (a+h*y)=basis ns x y := by
  unfold basis
  rw [erase_map_inj _ (affine_inj a h hh),linProduct_affine,linProduct_affine]
  have hk := powerBound_ne hh (ns.erase x).length
  have hl := linProduct_nonzero (ns.erase x) x hn.not_mem_erase
  have hp : powerBound h (ns.erase x).length*linProduct (ns.erase x) x≠0 := by grind
  have hp' := Field.inv_mul_cancel hp
  have hl' := Field.inv_mul_cancel hl
  have he : (powerBound h (ns.erase x).length*linProduct (ns.erase x) x)⁻¹*
      powerBound h (ns.erase x).length=(linProduct (ns.erase x) x)⁻¹ := by grind
  have hg : (powerBound h (ns.erase x).length*linProduct (ns.erase x) x)⁻¹*
      (powerBound h (ns.erase x).length*linProduct (ns.erase x) y)=
      ((powerBound h (ns.erase x).length*linProduct (ns.erase x) x)⁻¹*
       powerBound h (ns.erase x).length)*linProduct (ns.erase x) y := by grind
  rw [hg,he]

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableRel (α := R) (· ≤ ·)] in
theorem interpolation_affine (ns as : List R) (hn : ns.Nodup) (f : R → R) (a h x : R) (hh : h≠0) :
    interpolateAux (ns.map fun u => a+h*u) f (as.map fun u => a+h*u) (a+h*x)=
      interpolateAux ns (fun u => f (a+h*u)) as x := by
  induction as with
  | nil => rfl
  | cons b as ih => simp only [List.map_cons,interpolateAux,basis_affine ns hn a h b x hh,ih]

/-- Fine normalized samples on two adjacent half-cells. -/
def halfNodes (m : Nat) (side : Bool) : List R :=
  (indexNodes (R := R) 1 m).map fun x => if side then x+1 else x

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem halfNodes_length (m : Nat) (side : Bool) :
    (halfNodes (R := R) m side).length=m := by simp [halfNodes,nodes_length]

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem halfNodes_mem (m : Nat) (side : Bool) (a : R) (ha : a∈halfNodes m side) :
    ∃ j, j<m ∧ a=(countR (j+if side then 1 else 0) : R) := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
  have hj := j.isLt
  refine ⟨j.val,hj,?_⟩
  rw [Nat.one_mul]
  cases side
  · simp
  · rfl

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem halfNodes_nodup (m : Nat) (side : Bool) : (halfNodes (R := R) m side).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj he
  simp only [halfNodes,List.getElem_map,indexNodes,List.getElem_ofFn,Nat.one_mul] at he
  have h' : countR (R := R) i=countR j := by cases side <;> simp_all <;> grind
  exact count_inj h'

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableRel (α := R) (· ≤ ·)] in
theorem interpolate_add (ns : List R) (u v : R → R) (x : R) :
    interpolate ns (fun y => u y+v y) x=interpolate ns u x+interpolate ns v x := by
  unfold interpolate
  have hh : ∀ as : List R,interpolateAux ns (fun y => u y+v y) as x=interpolateAux ns u as x+interpolateAux ns v as x := by
    intro as
    induction as with
    | nil => simp [interpolateAux]; grind
    | cons a as ih => simp only [interpolateAux,ih]; grind
  exact hh ns

end Frechet
