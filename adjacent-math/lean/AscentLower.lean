import SimultaneousPatterns

namespace SimultaneousPatterns

def weighted (next : α → List α) : Nat → (α → Nat) → α → Nat
  | 0, f, s => f s
  | n+1, f, s => ((next s).map (weighted next n f)).sum

theorem weighted_one (n : Nat) (next : α → List α) (s : α) :
    weighted next n (fun _ => 1) s = walks next n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [weighted,walks]
    congr 1
    exact List.map_congr_left (fun a _ => ih a)

theorem weighted_comp (m n : Nat) (next : α → List α) (f : α → Nat) (s : α) :
    weighted next (m+n) f s = weighted next m (weighted next n f) s := by
  induction m generalizing s with
  | zero => simp [weighted]
  | succ m ih =>
    rw [show m+1+n = m+n+1 by omega]
    simp only [weighted]
    congr 1
    exact List.map_congr_left (fun a _ => ih a)

theorem sum_le_sublist {u w : List Nat} (h : u.Sublist w) : u.sum ≤ w.sum := by
  induction h with
  | slnil => simp
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.sum_cons]; omega

theorem le_sum_mem {u : List Nat} {v : Nat} (h : v ∈ u) : v ≤ u.sum := by
  simpa using sum_le_sublist (List.singleton_sublist.mpr h)

theorem weighted_child_le {next : α → List α} {n : Nat} {f : α → Nat} {s t : α}
    (h : t ∈ next s) : weighted next n f t ≤ weighted next (n+1) f s :=
  le_sum_mem (List.mem_map.mpr ⟨t,h,rfl⟩)

theorem cut_step {l r : List Bool} {a : Bool} :
    updateBits l a r ∈ step (l ++ a :: r) :=
  List.mem_map.mpr ⟨(l,a,r),mem_cuts.mpr rfl,rfl⟩

theorem cuts_append (u w : List α) :
    cuts (u ++ w) =
      (cuts u).map (fun (l,a,r) => (l,a,r++w)) ++
      (cuts w).map (fun (l,a,r) => (u++l,a,r)) := by
  induction u with
  | nil => simp [cuts]
  | cons a as ih =>
    simp only [List.cons_append,cuts,List.map_cons,ih,List.map_append,List.map_map,
      List.cons_append]
    rfl

def zeros (n : Nat) : List Bool := List.replicate n false

theorem zeros_append (a b : Nat) : zeros a ++ zeros b = zeros (a+b) := by
  induction a with
  | zero => simp [zeros]
  | succ a ih =>
    rw [show a+1+b = (a+b)+1 by omega]
    change ((false :: zeros a) ++ zeros b) = false :: zeros (a+b)
    rw [List.cons_append,ih]

theorem zero_cuts (b w : Nat) (h : w ≤ b) :
    ((List.range w).map (fun j => (zeros j,false,zeros (b-j-1)))).Sublist (cuts (zeros b)) := by
  induction w generalizing b with
  | zero => simp
  | succ w ih =>
    cases b with
    | zero => omega
    | succ b =>
      have hh := (ih b (by omega)).map (fun (l,a,r) => (false::l,a,r))
      have hh := List.Sublist.cons_cons ([],false,zeros b) hh
      rw [List.range_succ_eq_map]
      simp only [List.map_cons,List.map_map]
      change (([],false,zeros b) :: (List.range w).map
        (fun j => (zeros (j+1),false,zeros (b+1-(j+1)-1)))).Sublist (cuts (zeros (b+1)))
      simp only [zeros,List.replicate_succ,cuts]
      simp only [zeros,List.map_map] at hh
      simp only [show ∀ j, b+1-(j+1)-1 = b-j-1 from fun _ => by omega]
      exact hh

def single (a d : Nat) : List Bool := zeros a ++ true :: zeros d
def double (a b d : Nat) : List Bool := zeros a ++ true :: (zeros b ++ true :: zeros d)
def target (r : Nat) : List Bool := single (r-1) 1

theorem zeros_any (n : Nat) : (zeros n).any id = false := by
  induction n with
  | zero => rfl
  | succ n ih => change (false || (zeros n).any id) = false; simpa using ih

theorem zeros_keep (n : Nat) : (zeros n).filter (! ·) = zeros n := by
  apply List.filter_eq_self.mpr
  simp [zeros]

theorem middle_sublist (a b d w : Nat) (h : w ≤ b) :
    ((List.range w).map (fun j => double (a+j) (b-j-1) (d+1))).Sublist
      (step (double a b d)) := by
  let L := zeros a ++ [true]
  let R := true :: zeros d
  have hd : double a b d = L ++ (zeros b ++ R) := by
    simp [double,L,R,List.append_assoc]
  let extend : List Bool × Bool × List Bool → List Bool × Bool × List Bool := fun (l,x,r) => (L++l,x,r++R)
  have hc : ((cuts (zeros b)).map extend).Sublist (cuts (double a b d)) := by
    rw [hd,cuts_append L (zeros b ++ R),cuts_append (zeros b) R,List.map_append,List.map_map]
    apply List.Sublist.trans _ (List.sublist_append_right ..)
    exact List.sublist_append_left .. 
  have ha := (zero_cuts b w h).map extend |>.trans hc
  have hb := ha.map (fun (l,x,r) => updateBits l x r)
  change List.Sublist _ (step (double a b d)) at hb
  simp only [List.map_map] at hb
  have he : (List.range w).map (fun j => updateBits (extend (zeros j,false,zeros (b-j-1))).1
      (extend (zeros j,false,zeros (b-j-1))).2.1 (extend (zeros j,false,zeros (b-j-1))).2.2) =
      (List.range w).map (fun j => double (a+j) (b-j-1) (d+1)) := by
    apply List.map_congr_left
    intro j _
    simp only [extend,L,R,updateBits,List.any_append,zeros_any,
      List.any_cons,id_eq,Bool.true_or,Bool.false_or,ite_true,List.filter_append,zeros_keep,
      List.filter_cons,Bool.not_true,Bool.false_eq_true,ite_false,List.filter_nil,List.append_nil]
    change zeros a ++ zeros j ++ true :: (zeros (b-j-1) ++ true :: zeros d) ++ [false]
      = _
    rw [zeros_append]
    have hlast : zeros d ++ [false] = zeros (d+1) := zeros_append d 1
    simp only [double,List.append_assoc,List.cons_append,hlast]
  rw [← he]
  exact hb


theorem double_top (a b d : Nat) :
    single (a+b) (d+1) ∈ step (double a b d) := by
  let L := zeros a ++ true :: zeros b
  have h := @cut_step L (zeros d) true
  change updateBits L true (zeros d) ∈ _
    at h
  have he : L ++ true :: zeros d = double a b d := by
    simp [L,double,List.append_assoc]
  rw [he] at h
  have hu : updateBits L true (zeros d) = single (a+b) (d+1) := by
    have hd : zeros d ++ [false] = zeros (d+1) := zeros_append d 1
    simp [updateBits,L,List.any_append,zeros_any,List.filter_append,zeros_keep,
      zeros_append,hd,single]
  exact hu ▸ h

theorem single_last (a d : Nat) :
    target (a+d+1) ∈ step (single a (d+1)) := by
  let L := zeros a ++ true :: zeros d
  have h := @cut_step L [] false
  have he : L ++ [false] = single a (d+1) := by
    simp only [single,L,List.append_assoc,List.cons_append,show zeros d ++ [false] =
      zeros (d+1) from (zeros_append d 1)]
  change updateBits L false [] ∈ step (L ++ [false]) at h
  rw [he] at h
  have hu : updateBits L false [] = target (a+d+1) := by
    simp [updateBits,L,List.any_append,zeros_any,List.filter_append,zeros_keep,
      zeros_append,target,single]
    rfl
  exact hu ▸ h

theorem target_descend (r : Nat) (hr : 2 ≤ r) :
    double 0 (r-2) 1 ∈ step (target r) := by
  have h := @cut_step [] (single (r-2) 1) false
  have he : zeros (r-1) = false :: zeros (r-2) := by
    rw [show r-1 = (r-2)+1 by omega]
    rfl
  change double 0 (r-2) 1 ∈ step (false :: single (r-2) 1) at h
  have hs : target r = false :: single (r-2) 1 := by
    simp only [target,single,he,List.cons_append]
  simpa only [hs] using h

theorem target_repeat (r : Nat) : target r ∈ step (target r) := by
  have h := @cut_step (zeros (r-1)) (zeros 1) true
  simpa [updateBits,zeros_any,target,single] using h

theorem sum_map_lower (l : List α) (f : α → Nat) (b : Nat)
    (h : ∀ x ∈ l, b ≤ f x) : l.length * b ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hx := h x (List.mem_cons_self ..)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem double_block_lower (fuel w a b d r : Nat) (f : List Bool → Nat)
    (hr : a+b+d+1 = r) (hw : fuel*w ≤ b) :
    w^fuel * f (target r) ≤ weighted step (fuel+2) f (double a b d) := by
  induction fuel generalizing a b d with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul,← hr]
    have h1 := @weighted_child_le _ step 0 f _ _ (single_last (a+b) d)
    have h2 := @weighted_child_le _ step 1 f _ _ (double_top a b d)
    exact Nat.le_trans h1 h2
  | succ fuel ih =>
    have hb : w ≤ b := by rw [Nat.add_mul,Nat.one_mul] at hw; omega
    have hs := middle_sublist a b d w hb
    have hh : ∀ j ∈ List.range w, w^fuel * f (target r) ≤
        weighted step (fuel+2) f (double (a+j) (b-j-1) (d+1)) := by
      intro j hj
      have hj' := List.mem_range.mp hj
      rw [Nat.add_mul,Nat.one_mul] at hw
      exact ih _ _ _ (by omega) (by omega)
    have hcount := sum_map_lower (List.range w)
      (fun j => weighted step (fuel+2) f (double (a+j) (b-j-1) (d+1))) _ hh
    simp only [List.length_range] at hcount
    rw [Nat.pow_succ, Nat.mul_comm (w^fuel) w, Nat.mul_assoc]
    apply Nat.le_trans hcount
    have hMapped := (hs.map (weighted step (fuel+2) f))
    rw [List.map_map] at hMapped
    exact sum_le_sublist hMapped

theorem recurrent_block_lower (r B w : Nat) (f : List Bool → Nat)
    (hr : 2 ≤ r) (hw : B*w ≤ r-2) :
    w^B * f (target r) ≤ weighted step (B+3) f (target r) := by
  exact Nat.le_trans (double_block_lower B w 0 (r-2) 1 r f (by omega) hw)
    (weighted_child_le (target_descend r hr))

theorem walks_repeat_lower (r pad : Nat) : 1 ≤ walks step pad (target r) := by
  rw [← weighted_one]
  induction pad with
  | zero => exact Nat.le_refl _
  | succ p ih => exact Nat.le_trans ih (weighted_child_le (target_repeat r))

theorem walks_many_blocks (r B w t pad : Nat)
    (hr : 2 ≤ r) (hw : B*w ≤ r-2) :
    (w^B)^t ≤ walks step (t*(B+3)+pad) (target r) := by
  rw [← weighted_one]
  induction t with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add,Nat.pow_zero,weighted_one]
    exact walks_repeat_lower r pad
  | succ t ih =>
    rw [Nat.add_mul,Nat.one_mul, Nat.add_right_comm, Nat.add_comm (t*(B+3)+pad),
      weighted_comp, Nat.pow_succ,Nat.mul_comm ((w^B)^t)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (recurrent_block_lower r B w _ hr hw)


theorem initial_eq_target (r : Nat) (hr : 1 ≤ r) :
    bits (initial r (r+1)) = target r := by
  have har : r+1 = r-1+2 := by omega
  have hm : ((List.range (r-1)).map (fun i => i+2 == r+1)) = zeros (r-1) := by
    calc
      _ = (List.range (r-1)).map (fun _ => false) := List.map_congr_left (fun i hi => by
        have hi' := List.mem_range.mp hi
        simpa using show i+2 ≠ r+1 by omega)
      _ = _ := by
        have hh (l : List Nat) : l.map (fun _ => false) = zeros l.length := by
          induction l with
          | nil => rfl
          | cons a l ih => exact congrArg (false :: ·) ih
        simpa only [List.length_range] using hh (List.range (r-1))
  simp only [bits,initial,List.map_map]
  change ((List.range (r+1)).map (fun i => i+2 == r+1)) = target r
  have hR : List.range (r+1) = List.range (r-1) ++
      (List.range 2).map (fun i => r-1+i) := har ▸ List.range_add
  rw [hR,List.map_append,hm]
  have h1 : r-1 + 0 + 2 = r+1 := by omega
  have h2 : r-1 + 1 + 2 ≠ r+1 := by omega
  change zeros (r-1) ++ [r-1+0+2 == r+1,r-1+1+2 == r+1] = target r
  simp [h1,show (r-1+1+2 == r+1) = false from by simpa using h2,target,single,zeros]

theorem iter_last_le (m k : Nat) : 1 ≤ iter m (delta (k+m)) k := by
  induction m generalizing k with
  | zero => simp [iter,delta]
  | succ m ih =>
    change 1 ≤ iter m (delta (k+(m+1))) k + iter m (delta (k+(m+1))) (k+1)
    have he : k+(m+1) = k+1+m := by omega
    rw [he]
    have hh := ih (k+1)
    omega

/-- Explicit lower bound on the actual original avoidance class. The width
w, number B of inner ascents, number t of repeated blocks, and final padding
may be chosen freely subject to the two shown inequalities. -/
theorem original_count_block_lower (r B w t pad : Nat)
    (hr : 2 ≤ r) (hw : B*w ≤ r-2) :
    (w^B)^t ≤ ascentAvoidanceCount (2*r+1+t*(B+3)+pad) := by
  let q := t*(B+3)+pad
  let n := 2*r + q
  have hindex : 2*r+1+t*(B+3)+pad = n+1 := by dsimp [n,q]; omega
  have hrow : (w^B)^t ≤ row r q := by
    have hwalk := walks_many_blocks r B w t pad hr hw
    rw [← initial_eq_target r (by omega)] at hwalk
    apply Nat.le_trans hwalk
    unfold row
    apply le_sum_mem
    apply List.mem_map.mpr
    refine ⟨r-1,List.mem_range.mpr (by omega),?_⟩
    rw [show r-1+2 = r+1 by omega]
  have ha : 2*r-1 < n := by dsimp [n]; omega
  let M := (List.range n).map (fun m =>
        ((List.range (m+1)).map (fun s =>
          choose (m+1) (2*s) * row s (n-1-m))).sum)
  have hmem : ((List.range (2*r)).map (fun s =>
        choose (2*r) (2*s) * row s q)).sum ∈ M := by
    apply List.mem_map.mpr
    refine ⟨2*r-1,List.mem_range.mpr ha,?_⟩
    rw [show 2*r-1+1 = 2*r by omega,show n-1-(2*r-1) = q by dsimp [n]; omega]
  have hmid : choose (2*r) (2*r) * row r q ≤
      ((List.range (2*r)).map (fun s => choose (2*r) (2*s) * row s q)).sum :=
    le_sum_mem (List.mem_map.mpr ⟨r,List.mem_range.mpr (by omega),rfl⟩)
  have hch : 1 ≤ choose (2*r) (2*r) := by
    simpa only [Nat.zero_add,choose] using iter_last_le (2*r) 0
  calc
    _ ≤ row r q := hrow
    _ ≤ choose (2*r) (2*r) * row r q := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (row r q) hch
    _ ≤ _ := hmid
    _ ≤ M.sum := le_sum_mem hmem
    _ ≤ ascentAvoidanceCount (2*r+1+t*(B+3)+pad) := by
      rw [hindex,ordinaryGenerating_coefficients]
      change M.sum ≤ 2^n + M.sum
      exact Nat.le_add_left ..

end SimultaneousPatterns

#print axioms SimultaneousPatterns.original_count_block_lower
