import Chains
import PersistenceBound

namespace VertexDowker
open Lean.Grind Std

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
variable {V W : Type} [DecidableEq V]

structure FiniteVertices (V : Type) where
  vertices : List V
  nodup : vertices.Nodup
  cover : ∀ v : V, v ∈ vertices

def weightsSum (F : FiniteVertices V) (x : V → R) : R := sumBy x F.vertices

def Nonnegative (x : V → R) : Prop := ∀ v, 0 ≤ x v

def Supported (L : V → Prop) (N : W → V → Prop) (x : V → R) : Prop :=
  ∃ w : W, ∀ v, x v ≠ 0 → L v ∧ N w v

-- Barycentric realization of the finite Dowker complex. The support is
-- a simplex precisely when it has a common relation-witness.
structure Realization (F : FiniteVertices V) (L : V → Prop) (N : W → V → Prop) where
  weights : V → R
  nonneg : Nonnegative weights
  sum_one : weightsSum F weights = 1
  support : Supported L N weights

omit [DecidableEq V] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem sumBy_mul_left {A : Type} (L : List A) (f : A → R) (c : R) :
    sumBy (fun a => c*f a) L = c * sumBy f L := by
  induction L with
  | nil => simp [sumBy,Semiring.mul_zero]
  | cons a L ih =>
    simp only [sumBy,ih,Semiring.left_distrib]

omit [DecidableEq V] in
theorem sumBy_nonneg {A : Type} (L : List A) (f : A → R)
    (h : ∀ a ∈ L, 0 ≤ f a) : 0 ≤ sumBy f L := by
  induction L with
  | nil => exact IsPreorder.le_refl _
  | cons a L ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    change 0 ≤ f a + sumBy f L
    grind

omit [DecidableEq V] in
theorem sumBy_le {A : Type} (L : List A) (f g : A → R)
    (h : ∀ a ∈ L, f a ≤ g a) : sumBy f L ≤ sumBy g L := by
  induction L with
  | nil => exact IsPreorder.le_refl _
  | cons a L ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    change f a + sumBy f L ≤ g a + sumBy g L
    grind

def countR {R : Type} [Zero R] [One R] [Add R] : Nat → R
  | 0 => 0
  | n+1 => countR n+1

omit [DecidableEq V] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem sumBy_const {A : Type} (L : List A) (r : R) :
    sumBy (fun _ => r) L = countR L.length*r := by
  induction L with
  | nil => simp [sumBy,countR,Semiring.zero_mul]
  | cons a L ih =>
    simp only [sumBy,ih,List.length_cons,countR,Semiring.right_distrib,Semiring.one_mul]
    grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem sumBy_delta' (F : FiniteVertices V) (v : V) (r : R) :
    sumBy (fun w => if w = v then r else 0) F.vertices = r := by
  have aux : ∀ L : List V, L.Nodup → v ∈ L →
      sumBy (fun w => if w = v then r else 0) L = r := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      intro hL hv
      obtain ⟨ha,hL'⟩ := List.nodup_cons.mp hL
      by_cases he : a = v
      · subst a
        have hh : sumBy (fun w => if w = v then r else 0) L = 0 := by
          calc
            _ = sumBy (C := R) (fun _ => 0) L := by
              apply sumBy_congr
              intro w hw
              have hn : w ≠ v := fun hh => ha (hh ▸ hw)
              simp [hn]
            _ = 0 := sumBy_zero L
        simp [sumBy,hh,AddCommMonoid.add_zero]
      · have hv' := (List.mem_cons.mp hv).resolve_left (Ne.symm he)
        simp [sumBy,he,ih hL' hv',AddCommMonoid.zero_add]
  exact aux _ F.nodup (F.cover v)

omit [DecidableEq V] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem sumBy_swap {A B : Type} (L : List A) (M : List B) (f : A → B → R) :
    sumBy (fun a => sumBy (f a) M) L = sumBy (fun b => sumBy (fun a => f a b) L) M := by
  induction L with
  | nil => simp [sumBy,sumBy_zero]
  | cons a L ih =>
    simp only [sumBy,ih]
    rw [sumBy_add]

def pushWeights (F : FiniteVertices V) (f : V → V) (x : V → R) (w : V) : R :=
  sumBy (fun v => if f v = w then x v else 0) F.vertices

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem push_sum (F : FiniteVertices V) (f : V → V) (x : V → R) :
    weightsSum F (pushWeights F f x) = weightsSum F x := by
  unfold weightsSum pushWeights
  rw [sumBy_swap]
  exact sumBy_congr (fun a _ => by simpa only [eq_comm] using sumBy_delta' F (f a) (x a))

theorem push_nonneg (F : FiniteVertices V) (f : V → V) (x : V → R) (hx : Nonnegative x) :
    Nonnegative (pushWeights F f x) := by
  intro w
  apply sumBy_nonneg
  intro v hv
  split
  · exact hx _
  · exact IsPreorder.le_refl _

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem push_nonzero (F : FiniteVertices V) (f : V → V) (x : V → R)
    {w : V} (h : pushWeights F f x w ≠ 0) :
    ∃ v, f v = w ∧ x v ≠ 0 := by
  classical
  apply Classical.byContradiction
  intro hn
  apply h
  unfold pushWeights
  calc
    _ = sumBy (C := R) (fun _ => 0) F.vertices := by
      apply sumBy_congr
      intro v hv
      by_cases he : f v = w
      · have hz : x v = 0 := Classical.byContradiction (fun hh => hn ⟨v,he,hh⟩)
        simp [he,hz]
      · simp [he]
    _ = 0 := sumBy_zero _

def WitnessMap (L L' : V → Prop) (N N' : W → V → Prop) (f : V → V) : Prop :=
  ∀ w v, L v → N w v → L' (f v) ∧ N' w (f v)

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem push_preserves_witness {L L' : V → Prop} {N N' : W → V → Prop}
    {f : V → V} (hf : WitnessMap L L' N N' f)
    (F : FiniteVertices V) (x : V → R) {w : W}
    (h : ∀ v, x v ≠ 0 → L v ∧ N w v) :
    ∀ v, pushWeights F f x v ≠ 0 → L' v ∧ N' w v := by
  intro v hv
  obtain ⟨u,rfl,hu⟩ := push_nonzero F f x hv
  exact hf w u (h u hu).1 (h u hu).2

def realizationMap {F : FiniteVertices V} {L L' : V → Prop} {N N' : W → V → Prop}
    (f : V → V) (hf : WitnessMap L L' N N' f)
    (x : Realization (R := R) F L N) : Realization (R := R) F L' N' where
  weights := pushWeights F f x.weights
  nonneg := push_nonneg F f x.weights x.nonneg
  sum_one := (push_sum F f x.weights).trans x.sum_one
  support := by
    obtain ⟨w,hw⟩ := x.support
    exact ⟨w,push_preserves_witness hf F _ hw⟩


theorem weights_upper (F : FiniteVertices V) (x : V → R)
    (hn : Nonnegative x) (hs : weightsSum F x = 1) (v : V) : x v ≤ 1 := by
  have h := sumBy_le F.vertices (fun w => if w = v then x v else 0) x
    (fun w _ => by
      by_cases he : w = v
      · subst w; simp
      · simpa [he] using hn w)
  rw [sumBy_delta' F v (x v)] at h
  change x v ≤ weightsSum F x at h
  rwa [hs] at h

def Close (delta : R) (x y : V → R) : Prop :=
  ∀ v, x v - y v ≤ delta ∧ y v - x v ≤ delta

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq V] in
theorem close_symm {delta : R} {x y : V → R} (h : Close delta x y) : Close delta y x :=
  fun v => (h v).symm

omit [DecidableEq V] in
theorem countR_nonneg (n : Nat) : (0 : R) ≤ countR n := by
  induction n with
  | zero => exact IsPreorder.le_refl _
  | succ n ih =>
    change 0 ≤ (countR n : R)+1
    have := OrderedRing.zero_lt_one (R := R)
    grind

theorem push_close (F : FiniteVertices V) (f : V → V) {x y : V → R} {delta : R}
    (hd : 0 ≤ delta) (h : Close delta x y) :
    Close (countR F.vertices.length * delta) (pushWeights F f x) (pushWeights F f y) := by
  have aux : ∀ x y : V → R, Close delta x y → ∀ w,
      pushWeights F f x w - pushWeights F f y w ≤ countR F.vertices.length * delta := by
    intro x y h w
    unfold pushWeights
    rw [← sumBy_sub,← sumBy_const]
    apply sumBy_le
    intro v hv
    by_cases he : f v = w
    · simpa [he] using (h v).1
    · simp [he,AddCommGroup.sub_self,hd]
  exact fun w => ⟨aux x y h w,aux y x (close_symm h) w⟩

def UnitParam (R : Type) [Field R] [LE R] := {t : R // 0 ≤ t ∧ t ≤ 1}

def mixWeights (t : R) (x y : V → R) : V → R :=
  fun v => (1-t)*x v + t*y v

def mixRealization {F : FiniteVertices V} {L : V → Prop} {N : W → V → Prop}
    (t : UnitParam R) (x y : Realization (R := R) F L N)
    (hw : ∃ w, (∀ v, x.weights v ≠ 0 → L v ∧ N w v) ∧
      (∀ v, y.weights v ≠ 0 → L v ∧ N w v)) : Realization (R := R) F L N where
  weights := mixWeights t.val x.weights y.weights
  nonneg := fun v => by
    have h1 : 0 ≤ 1-t.val := by have := t.property.2; grind
    have ha := OrderedRing.mul_nonneg h1 (x.nonneg v)
    have hb := OrderedRing.mul_nonneg t.property.1 (y.nonneg v)
    change 0 ≤ (1-t.val)*x.weights v + t.val*y.weights v
    grind
  sum_one := by
    unfold weightsSum mixWeights
    have hx := x.sum_one
    have hy := y.sum_one
    change sumBy x.weights F.vertices = 1 at hx
    change sumBy y.weights F.vertices = 1 at hy
    rw [sumBy_add,sumBy_mul_left,sumBy_mul_left,hx,hy]
    grind
  support := by
    obtain ⟨w,hx,hy⟩ := hw
    refine ⟨w,fun v hv => ?_⟩
    classical
    by_cases he : x.weights v = 0
    · by_cases he' : y.weights v = 0
      · exact False.elim (hv (by simp [mixWeights,he,he',Semiring.mul_zero,AddCommMonoid.add_zero]))
      · exact hy v he'
    · exact hx v he

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq V] in
theorem realization_ext {F : FiniteVertices V} {L : V → Prop} {N : W → V → Prop}
    {x y : Realization (R := R) F L N} (h : x.weights = y.weights) : x = y := by
  cases x; cases y; cases h; rfl

def zeroParam (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedRing R] : UnitParam R :=
  ⟨0,IsPreorder.le_refl _,Std.le_of_lt (OrderedRing.zero_lt_one (R := R))⟩

def oneParam (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedRing R] : UnitParam R :=
  ⟨1,Std.le_of_lt (OrderedRing.zero_lt_one (R := R)),IsPreorder.le_refl _⟩

omit [DecidableEq V] in
theorem mix_zero {F : FiniteVertices V} {L : V → Prop} {N : W → V → Prop}
    (x y : Realization (R := R) F L N)
    (hw : ∃ w, (∀ v, x.weights v ≠ 0 → L v ∧ N w v) ∧
      (∀ v, y.weights v ≠ 0 → L v ∧ N w v)) :
    mixRealization (zeroParam R) x y hw = x := by
  apply realization_ext
  funext v
  change (1-(0:R))*x.weights v + 0*y.weights v = x.weights v
  grind

omit [DecidableEq V] in
theorem mix_one {F : FiniteVertices V} {L : V → Prop} {N : W → V → Prop}
    (x y : Realization (R := R) F L N)
    (hw : ∃ w, (∀ v, x.weights v ≠ 0 → L v ∧ N w v) ∧
      (∀ v, y.weights v ≠ 0 → L v ∧ N w v)) :
    mixRealization (oneParam R) x y hw = y := by
  apply realization_ext
  funext v
  change (1-(1:R))*x.weights v + 1*y.weights v = y.weights v
  grind

omit [DecidableEq V] in
theorem unit_times_bound {a b d : R} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : b ≤ d) (hd : 0 ≤ d) : a*b ≤ d := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hb ha0
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right ha1 hd
  grind

omit [DecidableEq V] in
theorem mul_signed_bound {a b d : R} (ha : a ≤ d) (hna : -d ≤ a)
    (hb : b ≤ 1) (hnb : -1 ≤ b) : a*b ≤ d := by
  by_cases ha0 : 0 ≤ a
  · have h1 := OrderedRing.mul_le_mul_of_nonneg_left hb ha0
    grind
  · have han : 0 ≤ -a := by grind
    have hb' : -b ≤ 1 := by grind
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left hb' han
    have he : (-a)*(-b) = a*b := by grind
    rw [he] at h1
    grind

omit [DecidableEq V] in
theorem mix_diff_le {x x' y y' : V → R} {t u delta eta theta : R}
    (ht : 0 ≤ t ∧ t ≤ 1) (_hu : 0 ≤ u ∧ u ≤ 1)
    (hd : 0 ≤ delta) (he : 0 ≤ eta)
    (hX : Close delta x x') (hY : Close eta y y')
    (hunitX : ∀ v, 0 ≤ x' v ∧ x' v ≤ 1)
    (hunitY : ∀ v, 0 ≤ y' v ∧ y' v ≤ 1)
    (hparam : t-u ≤ theta ∧ u-t ≤ theta) (v : V) :
    mixWeights t x y v - mixWeights u x' y' v ≤ delta+eta+theta := by
  have h1 : (1-t)*(x v-x' v) ≤ delta :=
    unit_times_bound (by grind) (by grind) (hX v).1 hd
  have h2 : t*(y v-y' v) ≤ eta :=
    unit_times_bound ht.1 ht.2 (hY v).1 he
  have hx := hunitX v
  have hy := hunitY v
  have h3 : (t-u)*(y' v-x' v) ≤ theta :=
    mul_signed_bound hparam.1 (by grind) (by grind) (by grind)
  unfold mixWeights
  have heq : (1-t)*x v + t*y v - ((1-u)*x' v + u*y' v) =
    (1-t)*(x v-x' v) + t*(y v-y' v) + (t-u)*(y' v-x' v) := by grind
  rw [heq]
  grind

omit [DecidableEq V] in
theorem mix_close {x x' y y' : V → R} {t u delta eta theta : R}
    (ht : 0 ≤ t ∧ t ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1)
    (hd : 0 ≤ delta) (he : 0 ≤ eta)
    (hX : Close delta x x') (hY : Close eta y y')
    (hunitX : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    (hunitX' : ∀ v, 0 ≤ x' v ∧ x' v ≤ 1)
    (hunitY : ∀ v, 0 ≤ y v ∧ y v ≤ 1)
    (hunitY' : ∀ v, 0 ≤ y' v ∧ y' v ≤ 1)
    (hparam : t-u ≤ theta ∧ u-t ≤ theta) :
    Close (delta+eta+theta) (mixWeights t x y) (mixWeights u x' y') :=
  fun v => ⟨mix_diff_le ht hu hd he hX hY hunitX' hunitY' hparam v,
    mix_diff_le hu ht hd he (close_symm hX) (close_symm hY) hunitX hunitY hparam.symm v⟩

theorem realization_unit {F : FiniteVertices V} {L : V → Prop} {N : W → V → Prop}
    (x : Realization (R := R) F L N) (v : V) : 0 ≤ x.weights v ∧ x.weights v ≤ 1 :=
  ⟨x.nonneg v,weights_upper F x.weights x.nonneg x.sum_one v⟩

-- A map with a uniform Lipschitz constant in the coordinate sup metric
-- is continuous on the actual finite-dimensional geometric realization.
def LipMap {F : FiniteVertices V} {L L' : V → Prop} {N N' : W → V → Prop}
    (f : Realization (R := R) F L N → Realization (R := R) F L' N') : Prop :=
  ∃ K : R, 0 ≤ K ∧ ∀ delta, 0 ≤ delta → ∀ x y,
    Close delta x.weights y.weights → Close (K*delta) (f x).weights (f y).weights

theorem realizationMap_lip {F : FiniteVertices V} {L L' : V → Prop} {N N' : W → V → Prop}
    (f : V → V) (hf : WitnessMap L L' N N' f) :
    LipMap (R := R) (F := F) (realizationMap f hf) :=
  ⟨countR F.vertices.length,countR_nonneg _,fun _delta hd _x _y h =>
    push_close F f hd h⟩

namespace Realization

-- A controlled homotopy includes its explicit joint Lipschitz bound;
-- this is stronger than merely proving pointwise contiguity.
structure ControlledHomotopy {F : FiniteVertices V} {L : V → Prop} {N : W → V → Prop}
    (f g : Realization (R := R) F L N → Realization (R := R) F L N) where
  interpolate : UnitParam R → Realization (R := R) F L N → Realization (R := R) F L N
  zero_eq : ∀ x, interpolate (zeroParam R) x = f x
  one_eq : ∀ x, interpolate (oneParam R) x = g x
  lip : ∃ K : R, 0 ≤ K ∧ ∀ delta, 0 ≤ delta → ∀ t u x y,
    Close delta x.weights y.weights →
    (t.val-u.val ≤ delta ∧ u.val-t.val ≤ delta) →
    Close (K*delta) (interpolate t x).weights (interpolate u y).weights

end Realization

structure ControlledHomotopyEquiv (F : FiniteVertices V) (L L' : V → Prop)
    (N N' : W → V → Prop) where
  forward : Realization (R := R) F L N → Realization (R := R) F L' N'
  backward : Realization (R := R) F L' N' → Realization (R := R) F L N
  forward_lip : LipMap forward
  backward_lip : LipMap backward
  left_homotopy : Realization.ControlledHomotopy id (fun x => backward (forward x))
  right_homotopy : Realization.ControlledHomotopy id (fun x => forward (backward x))

theorem composite_witness {F : FiniteVertices V} {L L' : V → Prop} {N N' : W → V → Prop}
    {f g : V → V} (hf : WitnessMap L L' N N' f) (hg : WitnessMap L' L N' N g)
    (x : Realization (R := R) F L N) :
    ∃ w, (∀ v, x.weights v ≠ 0 → L v ∧ N w v) ∧
      (∀ v, (realizationMap g hg (realizationMap f hf x)).weights v ≠ 0 → L v ∧ N w v) := by
  obtain ⟨w,hx⟩ := x.support
  exact ⟨w,hx,push_preserves_witness hg F _ (push_preserves_witness hf F _ hx)⟩

def composite_homotopy {F : FiniteVertices V} {L L' : V → Prop} {N N' : W → V → Prop}
    {f g : V → V} (hf : WitnessMap L L' N N' f) (hg : WitnessMap L' L N' N g) :
    Realization.ControlledHomotopy (R := R) (F := F) id
      (fun x => realizationMap g hg (realizationMap f hf x)) where
  interpolate := fun t x => mixRealization t x (realizationMap g hg (realizationMap f hf x))
    (composite_witness hf hg x)
  zero_eq := fun x => mix_zero _ _ (composite_witness hf hg x)
  one_eq := fun x => mix_one _ _ (composite_witness hf hg x)
  lip := by
    let n : R := countR F.vertices.length
    have hn : 0 ≤ n := countR_nonneg _
    refine ⟨n*n+2,by have := OrderedRing.mul_nonneg hn hn; grind,fun delta hd t u x y h hp => ?_⟩
    let gx := realizationMap g hg (realizationMap f hf x)
    let gy := realizationMap g hg (realizationMap f hf y)
    have hpush : Close (n*(n*delta)) gx.weights gy.weights :=
      push_close F g (OrderedRing.mul_nonneg hn hd) (push_close F f hd h)
    have hh := mix_close t.property u.property hd
      (OrderedRing.mul_nonneg hn (OrderedRing.mul_nonneg hn hd))
      h hpush (realization_unit x) (realization_unit y)
      (realization_unit gx) (realization_unit gy) hp
    have he : delta+n*(n*delta)+delta = (n*n+2)*delta := by grind
    rw [he] at hh
    exact hh

-- Actual homotopy inverse maps with linear interpolation on the
-- geometric realization. This is the witness-containment criterion.
def witness_homotopy_equivalence (F : FiniteVertices V) {L L' : V → Prop}
    {N N' : W → V → Prop} (f g : V → V)
    (hf : WitnessMap L L' N N' f) (hg : WitnessMap L' L N' N g) :
    ControlledHomotopyEquiv (R := R) F L L' N N' where
  forward := realizationMap f hf
  backward := realizationMap g hg
  forward_lip := realizationMap_lip f hf
  backward_lip := realizationMap_lip g hg
  left_homotopy := composite_homotopy hf hg
  right_homotopy := composite_homotopy hg hf

#print axioms witness_homotopy_equivalence
end VertexDowker
