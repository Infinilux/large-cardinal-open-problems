import Std

namespace StrongPathBurning

/-- Points of the d-fold product of the n-vertex path. -/
abbrev Point (n : Nat) : Nat → Type
  | 0 => PUnit
  | d+1 => Fin n × Point n d

/-- Coordinatewise L-infinity distance at most r, without an absolute-value
    convention for truncated natural subtraction. -/
def Close {n : Nat} (r : Nat) : {d : Nat} → Point n d → Point n d → Prop
  | 0, _, _ => True
  | _+1, x, y => x.1.val ≤ y.1.val+r ∧ y.1.val ≤ x.1.val+r ∧ Close r x.2 y.2

/-- The actual strong-product adjacency: a nontrivial step of at most one
    in every coordinate. -/
def Adj {n d : Nat} (x y : Point n d) : Prop := x ≠ y ∧ Close 1 x y

theorem close_refl {n d : Nat} (r : Nat) (x : Point n d) : Close r x x := by
  induction d with
  | zero => trivial
  | succ d ih =>
    exact ⟨by omega,by omega,ih x.2⟩

theorem close_symm {n d r : Nat} {x y : Point n d} (h : Close r x y) : Close r y x := by
  induction d with
  | zero => trivial
  | succ d ih =>
    obtain ⟨hx,hy,ht⟩ := h
    exact ⟨hy,hx,ih ht⟩

theorem close_zero_iff {n d : Nat} {x y : Point n d} : Close 0 x y ↔ x = y := by
  constructor
  · intro h
    induction d with
    | zero => cases x; cases y; rfl
    | succ d ih =>
      obtain ⟨hx,hy,ht⟩ := h
      exact Prod.ext (Fin.ext (by omega)) (ih ht)
  · rintro rfl
    exact close_refl 0 x

theorem close_one_iff {n d : Nat} {x y : Point n d} :
    Close 1 x y ↔ x = y ∨ Adj x y := by
  classical
  constructor
  · intro h
    by_cases he : x = y
    · exact Or.inl he
    · exact Or.inr ⟨he,h⟩
  · rintro (rfl|h)
    · exact close_refl _ _
    · exact h.2

theorem close_mono {n d r s : Nat} {x y : Point n d} (hr : r ≤ s) (h : Close r x y) :
    Close s x y := by
  induction d with
  | zero => trivial
  | succ d ih =>
    obtain ⟨hx,hy,ht⟩ := h
    exact ⟨by omega,by omega,ih ht⟩

theorem close_add {n d r s : Nat} {x y z : Point n d} (h₁ : Close r x y)
    (h₂ : Close s y z) : Close (r+s) x z := by
  induction d with
  | zero => trivial
  | succ d ih =>
    obtain ⟨hx,hy,ht⟩ := h₁
    obtain ⟨hx',hy',ht'⟩ := h₂
    exact ⟨by omega,by omega,ih ht ht'⟩

private theorem ordinal_step {n r : Nat} {x y : Fin n}
    (hx : x.val ≤ y.val+(r+1)) (hy : y.val ≤ x.val+(r+1)) :
    ∃ z : Fin n, x.val ≤ z.val+1 ∧ z.val ≤ x.val+1 ∧
      z.val ≤ y.val+r ∧ y.val ≤ z.val+r := by
  have hNx := x.isLt
  have hNy := y.isLt
  by_cases hl : x.val < y.val
  · refine ⟨⟨x.val+1,by omega⟩,?_⟩
    change x.val ≤ (x.val+1)+1 ∧ x.val+1 ≤ x.val+1 ∧ x.val+1 ≤ y.val+r ∧ y.val ≤ x.val+1+r
    omega
  · by_cases hr : y.val < x.val
    · refine ⟨⟨x.val-1,by omega⟩,?_⟩
      change x.val ≤ (x.val-1)+1 ∧ x.val-1 ≤ x.val+1 ∧ x.val-1 ≤ y.val+r ∧ y.val ≤ x.val-1+r
      omega
    · exact ⟨x,by omega,by omega,by omega,by omega⟩

/-- Exact decomposition of a cube ball into one permitted graph step
    followed by a smaller cube ball. -/
theorem close_succ_split {n d r : Nat} {x y : Point n d} :
    Close (r+1) x y ↔ ∃ z, Close 1 x z ∧ Close r z y := by
  constructor
  · intro h
    induction d with
    | zero => exact ⟨x,True.intro,True.intro⟩
    | succ d ih =>
      obtain ⟨hx,hy,ht⟩ := h
      obtain ⟨z,h1,h2,h3,h4⟩ := ordinal_step hx hy
      obtain ⟨t,ht1,ht2⟩ := ih ht
      exact ⟨(z,t),⟨h1,h2,ht1⟩,⟨h3,h4,ht2⟩⟩
  · rintro ⟨z,h1,h2⟩
    simpa only [Nat.add_comm 1] using close_add h1 h2

/-- Walking for r step slots, allowing a stationary slot, is precisely
    graph distance at most r on the strong product. -/
def WalkWithin {n d : Nat} : Nat → Point n d → Point n d → Prop
  | 0, x, y => x = y
  | r+1, x, y => ∃ z, (x = z ∨ Adj x z) ∧ WalkWithin r z y

theorem walk_iff_close {n d r : Nat} {x y : Point n d} :
    WalkWithin r x y ↔ Close r x y := by
  induction r generalizing x y with
  | zero => exact close_zero_iff.symm
  | succ r ih =>
    rw [close_succ_split]
    simp only [WalkWithin,close_one_iff,ih]

private def Extend {n d : Nat} (l : List (Fin n)) (r : List (Point n d)) :
    List (Point n (d+1)) := l.flatMap (fun a => r.map (fun x => (a,x)))

private theorem extend_mem {n d : Nat} {a : Fin n} {x : Point n d}
    {l : List (Fin n)} {r : List (Point n d)} :
    (a,x) ∈ Extend l r ↔ a ∈ l ∧ x ∈ r := by
  unfold Extend
  constructor
  · intro h
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,h⟩ := List.mem_map.mp h
    have h1 : b = a := (Prod.mk.inj h).1
    have h2 : y = x := (Prod.mk.inj h).2
    exact ⟨h1 ▸ hb,h2 ▸ hy⟩
  · rintro ⟨ha,hx⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨x,hx,rfl⟩⟩

private theorem extend_length {n d : Nat} (l : List (Fin n)) (r : List (Point n d)) :
    (Extend l r).length = l.length*r.length := by
  induction l with
  | nil => simp [Extend]
  | cons a l ih =>
    change ((r.map (fun x => (a,x))) ++ Extend l r).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem extend_nodup {n d : Nat} {l : List (Fin n)} {r : List (Point n d)}
    (hl : l.Nodup) (hr : r.Nodup) : (Extend l r).Nodup := by
  induction l with
  | nil => simp [Extend]
  | cons a l ih =>
    change ((r.map (fun x => (a,x))) ++ Extend l r).Nodup
    obtain ⟨h,aN⟩ := List.nodup_cons.mp hl
    refine List.nodup_append.mpr ⟨?_,ih aN,?_⟩
    · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.mp hr).imp (fun he hxy => he (Prod.mk.inj hxy).2)
    · intro x hx y hy he
      obtain ⟨z,_,hz⟩ := List.mem_map.mp hx
      subst x
      subst y
      exact h (extend_mem.mp hy).1

def enumerate (n : Nat) : (d : Nat) → List (Point n d)
  | 0 => [PUnit.unit]
  | d+1 => Extend (List.finRange n) (enumerate n d)

theorem enumerate_length (n d : Nat) : (enumerate n d).length = n^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [enumerate,extend_length,List.length_finRange,ih,Nat.pow_succ,Nat.mul_comm]

theorem enumerate_nodup (n d : Nat) : (enumerate n d).Nodup := by
  induction d with
  | zero => exact List.nodup_cons.mpr ⟨List.not_mem_nil,List.nodup_nil⟩
  | succ d ih => exact extend_nodup (List.nodup_finRange _) ih

theorem enumerate_complete {n d : Nat} (x : Point n d) : x ∈ enumerate n d := by
  induction d with
  | zero => cases x; exact List.mem_cons.mpr (Or.inl rfl)
  | succ d ih => exact extend_mem.mpr ⟨List.mem_finRange x.1,ih x.2⟩

private noncomputable def CoordList {n : Nat} (r : Nat) (a : Fin n) : List (Fin n) := by
  classical
  exact (List.finRange n).filter fun x => decide (x.val ≤ a.val+r ∧ a.val ≤ x.val+r)

private theorem coord_mem {n r : Nat} {a x : Fin n} :
    x ∈ CoordList r a ↔ x.val ≤ a.val+r ∧ a.val ≤ x.val+r := by
  classical
  simp [CoordList,List.mem_finRange]

private theorem coord_length {n : Nat} (r : Nat) (a : Fin n) :
    (CoordList r a).length ≤ 2*r+1 := by
  let l := (CoordList r a).map Fin.val
  have hN : l.Nodup := by
    unfold l
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    have hn : (CoordList r a).Nodup := by
      unfold CoordList
      exact (List.nodup_finRange _).sublist List.filter_sublist
    exact (List.nodup_iff_pairwise_ne.mp hn).imp (fun he hxy => he (Fin.ext hxy))
  have hsub : l ⊆ List.range' (a.val-r) (2*r+1) := by
    intro x hx
    obtain ⟨y,hy,hr⟩ := List.mem_map.mp hx
    subst x
    have hp := coord_mem.mp hy
    exact List.mem_range'.mpr ⟨y.val-(a.val-r),by omega,by omega⟩
  have h := hN.length_le_of_subset hsub
  simpa [l] using h

noncomputable def CubeList {n : Nat} (r : Nat) : {d : Nat} → Point n d → List (Point n d)
  | 0, _ => [PUnit.unit]
  | _+1, x => Extend (CoordList r x.1) (CubeList r x.2)

theorem cube_mem {n d r : Nat} {x y : Point n d} :
    y ∈ CubeList r x ↔ Close r x y := by
  induction d with
  | zero =>
    cases y
    exact ⟨fun _ => True.intro,fun _ => List.mem_cons.mpr (Or.inl rfl)⟩
  | succ d ih =>
    rcases y with ⟨a,b⟩
    change (a,b) ∈ Extend (CoordList r x.1) (CubeList r x.2) ↔ _
    rw [extend_mem,coord_mem,ih]
    exact ⟨fun ⟨⟨h1,h2⟩,h3⟩ => ⟨h2,h1,h3⟩,
      fun ⟨h1,h2,h3⟩ => ⟨⟨h2,h1⟩,h3⟩⟩

theorem cube_length {n d : Nat} (r : Nat) (x : Point n d) :
    (CubeList r x).length ≤ (2*r+1)^d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [CubeList,extend_length,Nat.pow_succ,Nat.mul_comm ((2*r+1)^d) (2*r+1)]
    exact Nat.mul_le_mul (coord_length r x.1) (ih x.2)

#print axioms walk_iff_close
#print axioms cube_length

end StrongPathBurning
