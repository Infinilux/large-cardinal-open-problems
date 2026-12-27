import UniformOrder

namespace StrongPathBurning

def slabSide (a : Nat) : Nat := 2*a+1

def slabCost (n e a : Nat) : Nat := (ceilDiv n (slabSide a))^e

def slabCount (n e a L : Nat) : Nat := L / slabCost n e a

def slabWidth (n e a L : Nat) : Nat := slabCount n e a L * slabSide a

theorem slab_cost_pos {n e a : Nat} (hn : 0 < n) : 0 < slabCost n e a :=
  Nat.pow_pos (ceil_pos hn (by unfold slabSide; omega))

private def firstCenter {n : Nat} (hn : 0 < n) (a c : Nat) : Fin n :=
  ⟨min (c+a) (n-1),Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)⟩

private theorem close_first {n : Nat} (hn : 0 < n) {a c : Nat} (x : Fin n)
    (hx : c ≤ x.val) (hy : x.val < c+slabSide a) :
    (firstCenter hn a c).val ≤ x.val+a ∧ x.val ≤ (firstCenter hn a c).val+a := by
  change min (c+a) (n-1) ≤ x.val+a ∧ x.val ≤ min (c+a) (n-1)+a
  have hN := x.isLt
  unfold slabSide at hy
  rw [Nat.min_def]
  split <;> exact ⟨by omega,by omega⟩

/-- A distinct list position for each box in the packed strips. Centres of
    boxes clipped by the boundary of the grid are clipped as well. -/
def boxes {n : Nat} (hn : 0 < n) (e a L off : Nat) : List (Point n (e+1)) :=
  (List.range (slabCount n e a L)).flatMap fun i =>
    (enumerate (ceilDiv n (slabSide a)) e).map fun y =>
      (firstCenter hn a (off+i*slabSide a),tileCenter hn a y)

private theorem sum_constant_nat {V : Type u} (l : List V) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length*c := by
  induction l with
  | nil => simp
  | cons a v ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_mul,Nat.one_mul]
    omega

theorem boxes_length {n : Nat} (hn : 0 < n) (e a L off : Nat) :
    (boxes hn e a L off).length = slabCount n e a L * slabCost n e a := by
  unfold boxes
  rw [List.length_flatMap]
  have he :
      (List.range (slabCount n e a L)).map
        (fun i => ((enumerate (ceilDiv n (slabSide a)) e).map fun y =>
          (firstCenter hn a (off+i*slabSide a),tileCenter hn a y)).length) =
      (List.range (slabCount n e a L)).map (fun _ => slabCost n e a) := by
    apply List.map_congr_left
    intro i _
    exact (List.length_map _).trans (enumerate_length _ _)
  rw [he,sum_constant_nat,List.length_range]

theorem boxes_slots {n : Nat} (hn : 0 < n) (e a L off : Nat) :
    (boxes hn e a L off).length ≤ L := by
  rw [boxes_length]
  exact Nat.div_mul_le_self _ _

theorem box_covers_strip {n e a L off : Nat} (hn : 0 < n) (x : Point n (e+1))
    (hl : off ≤ x.1.val) (hu : x.1.val < off + slabWidth n e a L) :
    ∃ p ∈ boxes hn e a L off, Close a p x := by
  let i := (x.1.val-off)/slabSide a
  have hs : 0 < slabSide a := by unfold slabSide; omega
  have hi : i < slabCount n e a L := by
    apply (Nat.div_lt_iff_lt_mul hs).mpr
    unfold slabWidth at hu
    omega
  let k := ceilDiv n (slabSide a)
  let y : Point k e := tileIndex a x.2
  let p : Point n (e+1) := (firstCenter hn a (off+i*slabSide a),tileCenter hn a y)
  have hp : p ∈ boxes hn e a L off := by
    unfold boxes
    apply List.mem_flatMap.mpr
    exact ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨y,enumerate_complete _,rfl⟩⟩
  refine ⟨p,hp,?_⟩
  have hSum := Nat.div_add_mod (x.1.val-off) (slabSide a)
  rw [Nat.mul_comm (slabSide a)] at hSum
  change i*slabSide a+(x.1.val-off)%slabSide a = x.1.val-off at hSum
  have hRem := Nat.mod_lt (x.1.val-off) hs
  have hFirst := close_first hn x.1 (a := a) (c := off+i*slabSide a) (by omega) (by omega)
  exact ⟨hFirst.1,hFirst.2,tile_center_close hn a x.2⟩

def totalSlabWidth (n e a : Nat) : List Nat → Nat
  | [] => 0
  | L :: rest => slabWidth n e a L + totalSlabWidth n e (a+L) rest

def assignRadii {n : Nat} (hn : 0 < n) (e : Nat) :
    List Nat → Nat → Nat → Nat → Option (Point n (e+1))
  | [], _, _, _ => none
  | L::rest, a, off, r =>
    if r < a+L then (boxes hn e a L off)[r-a]?
      else assignRadii hn e rest (a+L) (off+slabWidth n e a L) r

theorem assignment_covers {n e a off : Nat} (hn : 0 < n) (groups : List Nat)
    (x : Point n (e+1)) (hl : off ≤ x.1.val)
    (hu : x.1.val < off + totalSlabWidth n e a groups) :
    ∃ r, a ≤ r ∧ r < a+groups.sum ∧
      ∃ p, assignRadii hn e groups a off r = some p ∧ Close r p x := by
  induction groups generalizing a off with
  | nil =>
    simp only [totalSlabWidth,Nat.add_zero] at hu
    omega
  | cons L rest ih =>
    by_cases hFirst : x.1.val < off + slabWidth n e a L
    · obtain ⟨p,hp,hClose⟩ := box_covers_strip hn x hl hFirst
      obtain ⟨i,hi,hBox⟩ := List.mem_iff_getElem.mp hp
      have hBound := boxes_slots hn e a L off
      have hI : i < L := by omega
      have hIR : a+i < a+L := by omega
      refine ⟨a+i,by omega,by simp only [List.sum_cons]; omega,p,?_,close_mono (by omega) hClose⟩
      rw [assignRadii,ite_eq_left hIR,show a+i-a = i by omega,List.getElem?_eq_getElem hi,hBox]
    · have h' : x.1.val < off + slabWidth n e a L +
          totalSlabWidth n e (a+L) rest := by
        simp only [totalSlabWidth] at hu
        omega
      obtain ⟨r,hr,hR,p,hp,hClose⟩ := ih (by omega) h'
      refine ⟨r,by omega,by simp only [List.sum_cons]; omega,p,?_,hClose⟩
      rw [assignRadii,ite_eq_right (Nat.not_lt_of_le hr)]
      exact hp

def radiusWord {n d : Nat} (f : Nat → Option (Point n d)) : Nat → List (Option (Point n d))
  | 0 => []
  | t+1 => f t :: radiusWord f t

theorem radius_word_length {n d : Nat} (f : Nat → Option (Point n d)) (t : Nat) :
    (radiusWord f t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [radiusWord,ih]

theorem radius_word_covers {n d : Nat} {f : Nat → Option (Point n d)}
    {t r : Nat} {p x : Point n d} (hr : r < t) (he : f r = some p) (h : Close r p x) :
    Covered (radiusWord f t) x := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hR : r = t
    · subst t
      exact Or.inl ⟨p,he,(radius_word_length f r).symm ▸ h⟩
    · exact Or.inr (ih (by omega))

/-- Full discrete slab packing: if the total first-coordinate width is
    at least n, all boxes can be assigned **distinct available radii**
    and the resulting schedule can be legally executed in exactly
    the number of radii provided. -/
theorem slabs_burn {n e : Nat} (hn : 0 < n) (groups : List Nat)
    (hW : n ≤ totalSlabWidth n e 0 groups) :
    BurnsIn groups.sum n (e+1) := by
  let f := assignRadii hn e groups 0 0
  let w := radiusWord f groups.sum
  have hL : w.length = groups.sum := radius_word_length f _
  rw [← hL]
  apply burns_of_cover
  intro x
  have hX := x.1.isLt
  obtain ⟨r,_,hr,p,hp,hClose⟩ := assignment_covers (a := 0) (off := 0) hn groups x (Nat.zero_le _) (by omega)
  exact radius_word_covers (show r < groups.sum by omega) hp hClose

#print axioms slabs_burn

end StrongPathBurning
