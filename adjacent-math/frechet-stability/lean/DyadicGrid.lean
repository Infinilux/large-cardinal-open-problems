import Reproduction

namespace Frechet
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
variable [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)]

def IsCell (b h x : R) (k : Nat) : Prop :=
  b+countR k*h≤x ∧ x<b+countR (k+1)*h

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem cell_exists (ha : Archimedean (R := R)) {b h x : R} (hh : 0<h) (hx : b≤x) :
    ∃ k,IsCell b h x k := by
  obtain ⟨n,hn,hu⟩ := mesh_cross ha hh (show 0≤x-b by grind)
  cases n with
  | zero =>
    have hzero : countR (R := R) 0*h=0 := by simp [countR]; grind
    rw [hzero] at hn; grind
  | succ k =>
    refine ⟨k,?_⟩
    unfold IsCell
    rw [count_mul_step] at hu
    grind

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem cell_unique {b h x : R} {i j : Nat} (hh : 0<h)
    (hi : IsCell b h x i) (hj : IsCell b h x j) : i=j := by
  unfold IsCell at *
  by_cases hij : i<j
  · have hn := OrderedRing.mul_le_mul_of_nonneg_right
      (count_mono (R := R) (show i+1≤j by omega)) (show 0≤h by grind)
    grind
  · by_cases hji : j<i
    · have hn := OrderedRing.mul_le_mul_of_nonneg_right
        (count_mono (R := R) (show j+1≤i by omega)) (show 0≤h by grind)
      grind
    · omega

noncomputable def cell (ha : Archimedean (R := R)) (b h x : R) : Nat := by
  classical
  exact if hk : 0<h ∧ b≤x then Classical.choose (cell_exists ha hk.1 hk.2) else 0

omit [DecidableEq R] in
theorem cell_spec (ha : Archimedean (R := R)) {b h x : R} (hh : 0<h) (hx : b≤x) :
    IsCell b h x (cell ha b h x) := by
  unfold cell
  rw [dite_eq_left ⟨hh,hx⟩]
  exact Classical.choose_spec (cell_exists ha hh hx)

def baseAt (b h : R) (k : Nat) : R := b+countR k*h

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem base_next (b h : R) (k : Nat) : baseAt b h (k+1)=baseAt b h k+h := by
  unfold baseAt; rw [count_mul_step]; grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem base_double (b δ : R) (k : Nat) : baseAt b δ (2*k)=baseAt b (δ+δ) k := by
  unfold baseAt
  have he : 2*k=k+k := by omega
  rw [he,count_add]; grind

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem child_cell {b δ x : R} {k : Nat} (hδ : 0<δ)
    (hk : IsCell b (δ+δ) x k) :
    (x<baseAt b (δ+δ) k+δ ∧ IsCell b δ x (2*k)) ∨
      (baseAt b (δ+δ) k+δ≤x ∧ IsCell b δ x (2*k+1)) := by
  have hc : 0<δ+δ := by grind
  change baseAt b (δ+δ) k≤x ∧ x<baseAt b (δ+δ) (k+1) at hk
  have h₀ := base_double b δ k
  have h₁ := base_next b δ (2*k)
  have h₂ := base_next b δ (2*k+1)
  have h₃ := base_next b (δ+δ) k
  by_cases hlt : x<baseAt b (δ+δ) k+δ
  · left
    exact ⟨hlt,by change baseAt b δ (2*k)≤x ∧ x<baseAt b δ (2*k+1); grind⟩
  · right
    exact ⟨by grind,by change baseAt b δ (2*k+1)≤x ∧ x<baseAt b δ (2*k+1+1); grind⟩

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem normalize_cell {b h x : R} {k : Nat} (hh : 0<h) (hk : IsCell b h x k) :
    0≤(x-baseAt b h k)/h ∧ (x-baseAt b h k)/h<1 := by
  change baseAt b h k≤x ∧ x<baseAt b h (k+1) at hk
  rw [base_next] at hk
  have hnon : 0≤x-baseAt b h k := by grind
  have hi := inv_pos hh
  constructor
  · rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_nonneg hnon (show 0≤h⁻¹ by grind)
  · have hp : x-baseAt b h k < h := by grind
    have hm := OrderedRing.mul_lt_mul_of_pos_right hp hi
    rw [Field.mul_inv_cancel (show h≠0 by grind)] at hm
    rw [Field.div_eq_mul_inv]; exact hm

/-- Interpolate a cell using its first m nodes. Normalized units make the
refinement constant independent of cell position and mesh. -/
def cellInterp (f : R → R) (m : Nat) (a h x : R) : R :=
  interpolate (indexNodes 1 m) (fun t => f (a+h*t)) ((x-a)/h)

noncomputable def gridInterp (ha : Archimedean (R := R)) (f : R → R)
    (m : Nat) (b h x : R) : R := cellInterp f m (baseAt b h (cell ha b h x)) h x

omit [DecidableRel (α := R) (· ≤ ·)] in
theorem cellInterp_at_grid (f : R → R) {m : Nat} (hm : 0<m) (a h : R) (_hh : h≠0) :
    cellInterp f m a h a=f a := by
  unfold cellInterp
  have he : (a-a)/h=(0:R) := by grind
  rw [he]
  have hm' : (0:R)∈indexNodes 1 m := by
    have hmem := nodes_mem (R := R) 1 m hm
    simpa [countR] using hmem
  rw [interpolation_exact _ _ (nodes_nodup (by decide) m) hm']
  grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem coarseNodes_map (m : Nat) :
    (indexNodes (R := R) 1 m).map (fun t => (0:R)+2*t)=indexNodes 2 m := by
  unfold indexNodes
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_def,Nat.one_mul]
  have h : 2*j.val=j.val+j.val := by omega
  rw [h,count_add]
  grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem fineNodes_map (m : Nat) (side : Bool) :
    (indexNodes (R := R) 1 m).map (fun t => halfBase side+1*t)=halfNodes m side := by
  unfold halfNodes
  congr 1
  funext t
  cases side <;> simp [halfBase] <;> grind

omit [DecidableRel (α := R) (· ≤ ·)] in
theorem scale_interp (f : R → R) (m : Nat) (a δ x : R) (hδ : 0<δ) :
    cellInterp f m a (δ+δ) x=
      interpolate (indexNodes 2 m) (fun t => f (a+δ*t)) ((x-a)/δ) := by
  let y := (x-a)/(δ+δ)
  have h₂ : (2:R)≠0 := by grind
  have he := interpolation_affine (indexNodes (R := R) 1 m) (indexNodes 1 m)
    (nodes_nodup (by decide : 0<1) m) (fun t => f (a+δ*t)) 0 2 y h₂
  change interpolate ((indexNodes 1 m).map (fun t => 0+2*t)) (fun t => f (a+δ*t)) (0+2*y)=
    interpolate (indexNodes 1 m) (fun t => f (a+δ*(0+2*t))) y at he
  rw [coarseNodes_map] at he
  have hfun : (fun t => f (a+δ*(0+2*t)))=(fun t => f (a+(δ+δ)*t)) := by funext t; congr 1; grind
  rw [hfun] at he
  have hc : 0+2*y=(x-a)/δ := by
    dsimp [y]
    have hne : δ≠0 := by grind
    have hne' : δ+δ≠0 := by grind
    have hi := Field.mul_inv_cancel hne
    have hi' := Field.mul_inv_cancel hne'
    grind
  rw [hc] at he
  exact he.symm

omit [DecidableRel (α := R) (· ≤ ·)] in
theorem child_interp (f : R → R) (m : Nat) (a δ x : R) (side : Bool) (hδ : 0<δ) :
    cellInterp f m (a+δ*halfBase side) δ x=
      interpolate (halfNodes m side) (fun t => f (a+δ*t)) ((x-a)/δ) := by
  let y := (x-(a+δ*halfBase side))/δ
  have h₁ : (1:R)≠0 := by grind
  have he := interpolation_affine (indexNodes (R := R) 1 m) (indexNodes 1 m)
    (nodes_nodup (by decide : 0<1) m) (fun t => f (a+δ*t)) (halfBase side) 1 y h₁
  change interpolate ((indexNodes 1 m).map (fun t => halfBase side+1*t)) (fun t => f (a+δ*t))
    (halfBase side+1*y)=interpolate (indexNodes 1 m) (fun t => f (a+δ*(halfBase side+1*t))) y at he
  rw [fineNodes_map] at he
  have hfun : (fun t => f (a+δ*(halfBase side+1*t)))=(fun t => f ((a+δ*halfBase side)+δ*t)) := by
    funext t; congr 1; grind
  rw [hfun] at he
  have hc : halfBase side+1*y=(x-a)/δ := by
    dsimp [y]
    have hh := Field.mul_inv_cancel (show δ≠0 by grind)
    grind
  rw [hc] at he
  exact he.symm

#print axioms child_cell
#print axioms scale_interp
#print axioms child_interp

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem scalar_count (h : R) (j : Nat) : h*countR j=j • h := by
  rw [count_smul]; simp only [← IntModule.zsmul_natCast_eq_nsmul]; grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem affine_samples (f : R → R) (m : Nat) (a δ : R) (j : Nat) :
    diffN m (fun n => f (a+δ*countR n)) j=pureDiff m δ f (a+δ*countR j) := by
  have hfun : (fun n => f (a+δ*countR n))=(fun n => f (a+n • δ)) := by
    funext n; rw [scalar_count]
  rw [hfun,diffN_along,scalar_count]

theorem refinementConstant_nonneg (m : Nat) (side : Bool) :
    0≤refinementConstant (R := R) m side :=
  OrderedRing.mul_nonneg (evenConstant_nonneg _ _) (majorant_nonneg _ _ (count_nonneg _))

def uniformRefinementConstant (m : Nat) : R :=
  refinementConstant m false+refinementConstant m true

theorem uniformConstant_nonneg (m : Nat) : 0≤uniformRefinementConstant (R := R) m := by
  have h₁ := refinementConstant_nonneg (R := R) m false
  have h₂ := refinementConstant_nonneg (R := R) m true
  unfold uniformRefinementConstant; grind

theorem refinement_le_uniform (m : Nat) (side : Bool) :
    refinementConstant (R := R) m side≤uniformRefinementConstant m := by
  have h₁ := refinementConstant_nonneg (R := R) m false
  have h₂ := refinementConstant_nonneg (R := R) m true
  unfold uniformRefinementConstant
  cases side <;> grind

/-- Actual piecewise Lagrange interpolants at consecutive grids obey the
uniform refinement estimate on a cell whose sample interval lies inside I. -/
theorem grid_refinement (ha : Archimedean (R := R)) (m : Nat) (hm : 2≤m)
    (I : OpenInterval R) (f ω : R → R) (hf : PureBound I ω f m)
    (b δ x : R) (hδ : 0<δ) (hx : b≤x) (hω : 0≤ω δ)
    (hleft : I.contains (baseAt b (δ+δ) (cell ha b (δ+δ) x)))
    (hright : I.contains (baseAt b (δ+δ) (cell ha b (δ+δ) x)+δ*countR (2*m-1))) :
    within (uniformRefinementConstant m*ω δ)
      (gridInterp ha f m b δ x-gridInterp ha f m b (δ+δ) x) := by
  let k := cell ha b (δ+δ) x
  let a := baseAt b (δ+δ) k
  have hcoarse : IsCell b (δ+δ) x k := cell_spec ha (by grind) hx
  let z := fun t => f (a+δ*t)
  have hseq : ∀ j,j+m≤2*m-1 → within (ω δ) (diffN m (fun n => z (countR n)) j) := by
    intro j hj
    change within (ω δ) (diffN m (fun n => f (a+δ*countR n)) j)
    rw [affine_samples]
    have hstart : I.contains (a+δ*countR j) := by
      apply I.convex hleft hright
      · have hn := OrderedRing.mul_nonneg (show 0≤δ by grind) (count_nonneg j)
        grind
      · have hh := OrderedRing.mul_le_mul_of_nonneg_left (count_mono (show j≤2*m-1 by omega)) (show 0≤δ by grind)
        grind
    have hend : I.contains (stepPoint (a+δ*countR j) δ m) := by
      have he : stepPoint (a+δ*countR j) δ m=a+δ*countR (j+m) := by
        rw [stepPoint_eq,← scalar_count,count_add]; grind
      rw [he]
      apply I.convex hleft hright
      · have hn := OrderedRing.mul_nonneg (show 0≤δ by grind) (count_nonneg (R := R) (j+m))
        grind
      · have hh := OrderedRing.mul_le_mul_of_nonneg_left (count_mono (R := R) hj) (show 0≤δ by grind)
        grind
    exact hf _ _ hδ hstart hend
  have hs : ∃ side : Bool,
      gridInterp ha f m b δ x=cellInterp f m (a+δ*halfBase side) δ x ∧
        halfBase side≤(x-a)/δ ∧ (x-a)/δ≤halfBase side+1 := by
    rcases child_cell hδ hcoarse with ⟨hlt,hchild⟩ | ⟨hle,hchild⟩
    · have hidx := cell_unique hδ (cell_spec ha hδ hx) hchild
      have hb : baseAt b δ (2*k)=a := base_double b δ k
      have hn := normalize_cell hδ hchild
      rw [hb] at hn
      refine ⟨false,?_,?_⟩
      · unfold gridInterp; rw [hidx,hb]
        congr 1; simp [halfBase]; grind
      · simp only [halfBase,Bool.false_eq_true,ite_false]
        have h₁ : (0:R)+1=1 := by grind
        rw [h₁]
        exact ⟨hn.1,by grind [hn.2]⟩
    · have hidx := cell_unique hδ (cell_spec ha hδ hx) hchild
      have hb : baseAt b δ (2*k+1)=a+δ := by rw [base_next,base_double]
      have hn := normalize_cell hδ hchild
      rw [hb] at hn
      have he : (x-a)/δ=(x-(a+δ))/δ+1 := by
        have hi := Field.mul_inv_cancel (show δ≠0 by grind)
        grind
      refine ⟨true,?_,?_⟩
      · unfold gridInterp; rw [hidx,hb]
        congr 1; simp [halfBase]; grind
      · simp only [halfBase,ite_true,he]
        grind [hn.1,hn.2]
  obtain ⟨side,hs,hx'⟩ := hs
  rw [hs]
  have hcoarse_eq : gridInterp ha f m b (δ+δ) x=cellInterp f m a (δ+δ) x := rfl
  rw [hcoarse_eq,scale_interp f m a δ x hδ,child_interp f m a δ x side hδ]
  have hh := refinement_bound ha m hm z (ω δ) hω hseq side ((x-a)/δ) hx'
  have hc := OrderedRing.mul_le_mul_of_nonneg_right (refinement_le_uniform (R := R) m side) hω
  unfold within at *
  change - (refinementConstant m side*ω δ) ≤ _ ∧ _ ≤ _ at hh
  exact ⟨by grind [hh.1],by grind [hh.2]⟩

#print axioms grid_refinement
end Frechet
