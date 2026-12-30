import LandmarkMetric

namespace VertexDowker
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def sixVertices : FiniteVertices V6 :=
  ⟨List.finRange 6,List.nodup_finRange 6,fun i => by simp⟩

abbrev LeftReal (R : Type) [Field R] [LE R] :=
  Realization (R := R) sixVertices L6 Witness6
abbrev RightReal (R : Type) [Field R] [LE R] :=
  Realization (R := R) sixVertices L6' Witness6

def vertexWeights (v : V6) : V6 → R := fun w => if w = v then 1 else 0

def vertexPoint {L : V6 → Prop} (v : V6) (hv : L v) :
    Realization (R := R) sixVertices L Witness6 where
  weights := vertexWeights v
  nonneg := fun w => by
    unfold vertexWeights
    split
    · exact Std.le_of_lt (OrderedRing.zero_lt_one (R := R))
    · exact IsPreorder.le_refl _
  sum_one := sumBy_delta' sixVertices v 1
  support := ⟨v,fun w hw => by
    have he : w = v := by
      apply Classical.byContradiction
      intro h
      exact hw (by simp [vertexWeights,h])
    subst w
    have h : ∀ v : V6, Witness6 v v := by unfold Witness6; decide
    exact ⟨hv,h v⟩⟩

theorem realization_has_vertex {L : V6 → Prop} (x : Realization (R := R) sixVertices L Witness6) :
    ∃ v, x.weights v ≠ 0 := by
  apply Classical.byContradiction
  intro h
  have hzero : weightsSum sixVertices x.weights = 0 := by
    unfold weightsSum
    calc
      _ = sumBy (C := R) (fun _ => 0) sixVertices.vertices :=
        sumBy_congr (fun v _ => Classical.byContradiction (fun hv => h ⟨v,hv⟩))
      _ = 0 := sumBy_zero _
  have he := hzero.symm.trans x.sum_one
  have := OrderedRing.zero_lt_one (R := R)
  grind

theorem vertex_point_support {L : V6 → Prop} {v : V6} (hv : L v) {w : V6}
    (hw : Witness6 w v) : ∀ u, (vertexPoint (R := R) v hv).weights u ≠ 0 → L u ∧ Witness6 w u := by
  intro u hu
  have he : u = v := by
    apply Classical.byContradiction
    intro hh
    exact hu (by simp [vertexPoint,vertexWeights,hh])
  subst u
  exact ⟨hv,hw⟩

theorem left_vertex_form (x : LeftReal R) :
    ∃ v, ∃ hv : L6 v, x = vertexPoint v hv := by
  obtain ⟨v,hv⟩ := realization_has_vertex x
  obtain ⟨w,hw⟩ := x.support
  have hL := (hw v hv).1
  have hzero : ∀ u, u ≠ v → x.weights u = 0 := by
    intro u hu
    apply Classical.byContradiction
    intro hn
    exact hu (L6_discrete u v ⟨(hw u hn).1,hL,w,(hw u hn).2,(hw v hv).2⟩)
  have hsum : weightsSum sixVertices x.weights = x.weights v := by
    unfold weightsSum
    calc
      _ = sumBy (fun u => if u = v then x.weights v else 0) sixVertices.vertices := by
        apply sumBy_congr
        intro u _
        by_cases he : u = v
        · subst u; simp
        · simp [he,hzero u he]
      _ = _ := sumBy_delta' sixVertices v _
  have hv1 := hsum.symm.trans x.sum_one
  refine ⟨v,hL,realization_ext (funext fun u => ?_)⟩
  by_cases he : u = v
  · subst u; simpa [vertexPoint,vertexWeights] using hv1
  · simp [vertexPoint,vertexWeights,he,hzero u he]

theorem left_close_eq {x y : LeftReal R} (h : Close (1/2:R) x.weights y.weights) : x = y := by
  obtain ⟨a,ha,rfl⟩ := left_vertex_form x
  obtain ⟨b,hb,rfl⟩ := left_vertex_form y
  by_cases he : a = b
  · subst b; rfl
  · have hh := (h a).1
    change vertexWeights a a - vertexWeights b a ≤ (1/2:R) at hh
    simp [vertexWeights,he] at hh
    grind

-- Uniform continuity on a finite-dimensional realization, in the same
-- coordinate sup metric used for the explicit homotopies.
def UCMap {F : FiniteVertices V6} {L L' : V6 → Prop}
    {f : Realization (R := R) F L Witness6 → Realization (R := R) F L' Witness6} : Prop :=
  ∀ eps : R, 0 < eps → ∃ delta : R, 0 < delta ∧ ∀ x y,
    Close delta x.weights y.weights → Close eps (f x).weights (f y).weights

def UCPath {F : FiniteVertices V6} {L : V6 → Prop}
    (x : UnitParam R → Realization (R := R) F L Witness6) : Prop :=
  ∀ eps : R, 0 < eps → ∃ delta : R, 0 < delta ∧ ∀ t u,
    t.val-u.val ≤ delta ∧ u.val-t.val ≤ delta → Close eps (x t).weights (x u).weights

-- An Archimedean ordered field admits arbitrarily fine finite grids on
-- its unit interval. This is a standard property of the real field.
def MeshProperty : Prop :=
  ∀ delta : R, 0 < delta → ∃ n : Nat, ∃ t : Nat → UnitParam R,
    t 0 = zeroParam R ∧ t n = oneParam R ∧
    ∀ i < n, (t (i+1)).val-(t i).val ≤ delta ∧ (t i).val-(t (i+1)).val ≤ delta

theorem left_path_constant (hm : MeshProperty (R := R)) (p : UnitParam R → LeftReal R)
    (hp : UCPath p) : p (zeroParam R) = p (oneParam R) := by
  have heps : (0:R) < 1/2 := by grind
  obtain ⟨delta,hd,hp⟩ := hp (1/2) heps
  obtain ⟨n,t,h0,h1,hmesh⟩ := hm delta hd
  have hstep : ∀ i < n, p (t i) = p (t (i+1)) :=
    fun i hi => left_close_eq (hp _ _ ((hmesh i hi).2 |> fun h => ⟨h,(hmesh i hi).1⟩))
  have hchain : ∀ i ≤ n, p (t 0) = p (t i) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; exact (ih (by omega)).trans (hstep i (by omega))
  rw [← h0,← h1]
  exact hchain n (Nat.le_refl _)

theorem map_constant_on_segment (hm : MeshProperty (R := R))
    (g : RightReal R → LeftReal R) (hg : UCMap (f := g))
    (x y : RightReal R)
    (hw : ∃ w, (∀ v, x.weights v ≠ 0 → L6' v ∧ Witness6 w v) ∧
      (∀ v, y.weights v ≠ 0 → L6' v ∧ Witness6 w v)) : g x = g y := by
  let path := fun t : UnitParam R => g (mixRealization t x y hw)
  have hp : UCPath path := by
    intro eps heps
    obtain ⟨delta,hd,hg'⟩ := hg eps heps
    refine ⟨delta,hd,fun t u htu => hg' _ _ ?_⟩
    have h0 : (0 : R) ≤ 0 := IsPreorder.le_refl _
    have hcX : Close (0:R) x.weights x.weights := fun v => by grind
    have hcY : Close (0:R) y.weights y.weights := fun v => by grind
    have hh := mix_close t.property u.property h0 h0 hcX hcY
      (realization_unit x) (realization_unit x) (realization_unit y) (realization_unit y) htu
    have heq : (0:R)+0+delta = delta := by grind
    rw [heq] at hh
    exact hh
  have h := left_path_constant hm path hp
  change g (mixRealization (zeroParam R) x y hw) = g (mixRealization (oneParam R) x y hw) at h
  rwa [mix_zero,mix_one] at h

theorem every_map_constant (hm : MeshProperty (R := R))
    (g : RightReal R → LeftReal R) (hg : UCMap (f := g)) : ∀ x y, g x = g y := by
  intro x y
  obtain ⟨a,ha⟩ := realization_has_vertex x
  obtain ⟨b,hb⟩ := realization_has_vertex y
  obtain ⟨wx,hx⟩ := x.support
  obtain ⟨wy,hy⟩ := y.support
  have hLa := (hx a ha).1
  have hLb := (hy b hb).1
  let A := vertexPoint (R := R) a hLa
  let B := vertexPoint (R := R) b hLb
  have h1 : g x = g A := map_constant_on_segment hm g hg x A
    ⟨wx,hx,vertex_point_support hLa (hx a ha).2⟩
  have h3 : g y = g B := map_constant_on_segment hm g hg y B
    ⟨wy,hy,vertex_point_support hLb (hy b hb).2⟩
  obtain ⟨w,hwa,hwb⟩ := L6'_pair a b hLa hLb
  have h2 : g A = g B := map_constant_on_segment hm g hg A B
    ⟨w,vertex_point_support hLa hwa,vertex_point_support hLb hwb⟩
  exact h1.trans (h2.trans h3.symm)

-- A compact-realization continuous homotopy equivalence would give
-- uniform continuous maps and, for each point, a uniform path from the
-- identity to the composite. Even this weaker return-homotopy data
-- is impossible for the two same-radius nets.
theorem no_uniform_return_homotopy (hm : MeshProperty (R := R))
    (f : LeftReal R → RightReal R) (g : RightReal R → LeftReal R)
    (hg : UCMap (f := g))
    (H : ∀ x : LeftReal R, ∃ p : UnitParam R → LeftReal R,
      UCPath p ∧ p (zeroParam R) = x ∧ p (oneParam R) = g (f x)) : False := by
  have hfix : ∀ x, x = g (f x) := by
    intro x
    obtain ⟨p,hp,h0,h1⟩ := H x
    have hh := left_path_constant hm p hp
    rwa [h0,h1] at hh
  let a := vertexPoint (R := R) (L := L6) 0 (by left; rfl)
  let b := vertexPoint (R := R) (L := L6) 3 (by right; rfl)
  have h := (hfix a).trans ((every_map_constant hm g hg (f a) (f b)).trans (hfix b).symm)
  have hv := congrArg (fun x : LeftReal R => x.weights 0) h
  change vertexWeights 0 0 = vertexWeights 3 0 at hv
  simp [vertexWeights] at hv
  have := OrderedRing.zero_lt_one (R := R)
  grind


theorem countR_mono {i j : Nat} (h : i ≤ j) : (countR i : R) ≤ countR j := by
  induction j with
  | zero =>
    have he : i = 0 := by omega
    subst i; exact IsPreorder.le_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · subst i; exact IsPreorder.le_refl _
    · have hl := ih (by omega)
      change (countR i : R) ≤ countR j+1
      have := OrderedRing.zero_lt_one (R := R)
      grind

def ArchimedeanScale : Prop := ∀ a : R, ∃ n : Nat, a < countR n

theorem archimedean_mesh (ha : ArchimedeanScale (R := R)) : MeshProperty (R := R) := by
  intro delta hd
  obtain ⟨n,hn⟩ := ha delta⁻¹
  let N : R := countR n
  have hdi : 0 < delta⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hd
  have hN : 0 < N := Std.lt_trans hdi hn
  have hNi : 0 < N⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hN
  have hne : N ≠ 0 := fun he => by rw [he] at hN; grind
  have hdne : delta ≠ 0 := fun h => by rw [h] at hd; grind
  have h1 := OrderedRing.mul_lt_mul_of_pos_left hn hd
  rw [Field.mul_inv_cancel hdne] at h1
  have h2 := OrderedRing.mul_lt_mul_of_pos_right h1 hNi
  have hi : N⁻¹ < delta := by
    have he : delta * N * N⁻¹ = delta := by grind
    change 1 * N⁻¹ < delta * N * N⁻¹ at h2
    rw [he] at h2
    grind
  let t : Nat → UnitParam R := fun i =>
    let x := (countR (min i n) : R)
    ⟨x*N⁻¹,OrderedRing.mul_nonneg (countR_nonneg _) (Std.le_of_lt hNi),by
      have hx : x ≤ N := countR_mono (Nat.min_le_right _ _)
      have he := OrderedRing.mul_le_mul_of_nonneg_right hx (Std.le_of_lt hNi)
      rw [Field.mul_inv_cancel hne] at he
      exact he⟩
  refine ⟨n,t,?_,?_,fun i hi' => ?_⟩
  · apply Subtype.ext
    change (countR (min 0 n) : R)*N⁻¹ = 0
    rw [Nat.zero_min,countR]; grind
  · apply Subtype.ext
    change (countR (min n n) : R)*N⁻¹ = 1
    rw [Nat.min_self]
    exact Field.mul_inv_cancel hne
  · change ((countR (min (i+1) n) : R)*N⁻¹ - (countR (min i n) : R)*N⁻¹ ≤ delta) ∧
        ((countR (min i n) : R)*N⁻¹ - (countR (min (i+1) n) : R)*N⁻¹ ≤ delta)
    rw [Nat.min_eq_left (by omega : i+1 ≤ n),Nat.min_eq_left (Nat.le_of_lt hi')]
    change ((countR i+1 : R)*N⁻¹ - countR i*N⁻¹ ≤ delta) ∧
      (countR i*N⁻¹ - (countR i+1 : R)*N⁻¹ ≤ delta)
    have hpos : 0 < delta := hd
    grind

theorem lip_modulus {K eps : R} (hK : 0 ≤ K) (heps : 0 < eps) :
    ∃ delta : R, 0 < delta ∧ K*delta ≤ eps := by
  let N := K+1
  have hN : 0 < N := by dsimp [N]; have := OrderedRing.zero_lt_one (R := R); grind
  have hNi : 0 < N⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hN
  let delta := eps*N⁻¹
  have hd := OrderedRing.mul_pos heps hNi
  have he : N ≠ 0 := fun h => by rw [h] at hN; grind
  have hh : N*delta = eps := by dsimp [delta]; grind
  have hle : K ≤ N := by dsimp [N]; have := OrderedRing.zero_lt_one (R := R); grind
  have h := OrderedRing.mul_le_mul_of_nonneg_right hle (Std.le_of_lt hd)
  exact ⟨delta,hd,by rwa [hh] at h⟩

theorem lip_to_UC {L L' : V6 → Prop}
    (f : Realization (R := R) sixVertices L Witness6 → Realization (R := R) sixVertices L' Witness6)
    (h : LipMap f) : UCMap (f := f) := by
  obtain ⟨K,hK,hf⟩ := h
  intro eps hp
  obtain ⟨delta,hd,hm⟩ := lip_modulus hK hp
  exact ⟨delta,hd,fun x y h v => by
    have hh := hf delta (Std.le_of_lt hd) x y h v
    exact ⟨scale_le_trans hh.1 hm,scale_le_trans hh.2 hm⟩⟩

theorem no_controlled_equivalence (ha : ArchimedeanScale (R := R)) :
    ¬ Nonempty (ControlledHomotopyEquiv (R := R) sixVertices L6 L6' Witness6 Witness6) := by
  rintro ⟨h⟩
  apply no_uniform_return_homotopy (archimedean_mesh ha) h.forward h.backward
    (lip_to_UC h.backward h.backward_lip)
  intro x
  let H := h.left_homotopy
  refine ⟨fun t => H.interpolate t x,?_,H.zero_eq x,H.one_eq x⟩
  obtain ⟨K,hK,hLip⟩ := H.lip
  intro eps hp
  obtain ⟨delta,hd,hm⟩ := lip_modulus hK hp
  have hclose : Close delta x.weights x.weights := fun v => by
    have := Std.le_of_lt hd
    grind
  exact ⟨delta,hd,fun t u h v => by
    have hh := hLip delta (Std.le_of_lt hd) t u x x hclose h v
    exact ⟨scale_le_trans hh.1 hm,scale_le_trans hh.2 hm⟩⟩

#print axioms archimedean_mesh
#print axioms no_uniform_return_homotopy
#print axioms no_controlled_equivalence
end VertexDowker
