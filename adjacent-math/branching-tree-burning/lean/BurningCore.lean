import UpperBound

namespace BranchBurning

inductive FullVertex where
  | core : Vertex → FullVertex
  | leaf : Vertex → Nat → FullVertex
  deriving DecidableEq

def anchor : FullVertex → Vertex
  | .core v => v
  | .leaf v _ => v

def depth : FullVertex → Nat
  | .core _ => 0
  | .leaf _ _ => 1

def OnFull (T : Tree) (k : Nat) : FullVertex → Prop
  | .core v => v ∈ T.verts
  | .leaf v i => v ∈ T.verts ∧ i < k-degree T v

def fullDist (a b : FullVertex) : Nat :=
  if a=b then 0 else depth a + dist (anchor a) (anchor b) + depth b

theorem fullDist_self (a : FullVertex) : fullDist a a=0 := by simp [fullDist]

theorem fullDist_symm (a b : FullVertex) : fullDist a b = fullDist b a := by
  unfold fullDist
  by_cases h : a=b
  · subst b; simp
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h),dist_symm]
    omega

theorem fullDist_triangle (a b c : FullVertex) :
    fullDist a c ≤ fullDist a b+fullDist b c := by
  by_cases hab : a=b
  · subst b; simp [fullDist_self]
  by_cases hbc : b=c
  · subst c; simp [fullDist_self]
  by_cases hac : a=c
  · subst c; rw [fullDist_self]; exact Nat.zero_le _
  simp only [fullDist,ite_eq_right hab,ite_eq_right hbc,ite_eq_right hac]
  have := dist_triangle (anchor a) (anchor b) (anchor c)
  omega

theorem fullDist_core (v w : Vertex) : fullDist (.core v) (.core w) = dist v w := by
  by_cases h : v=w
  · subst w; simp [fullDist_self,dist_self]
  · have h' : FullVertex.core v ≠ .core w := fun h' => h (FullVertex.core.inj h')
    simp [fullDist,h',anchor,depth]

theorem fullDist_leaf_core (v w : Vertex) (i : Nat) :
    fullDist (.leaf v i) (.core w) = dist v w+1 := by
  simp [fullDist,anchor,depth]; omega

theorem fullDist_core_leaf (v w : Vertex) (i : Nat) :
    fullDist (.core v) (.leaf w i) = dist v w+1 := by simp [fullDist,anchor,depth]

def FullAdj : FullVertex → FullVertex → Prop
  | .core v,.core w => Adj v w
  | .leaf v _,.core w => v=w
  | .core v,.leaf w _ => v=w
  | .leaf _ _,.leaf _ _ => False

theorem fullAdj_dist {a b : FullVertex} (h : FullAdj a b) : fullDist a b=1 := by
  cases a <;> cases b
  · exact (fullDist_core _ _).trans (adj_dist h)
  · rename_i v w i
    change v=w at h
    subst w; simp [fullDist_core_leaf,dist_self]
  · rename_i v i w
    change v=w at h
    subst w; simp [fullDist_leaf_core,dist_self]
  · exact False.elim h

inductive FullWalk (T : Tree) (k : Nat) : FullVertex → FullVertex → Nat → Prop where
  | nil {a} (ha : OnFull T k a) : FullWalk T k a a 0
  | step {a b c} {n} (ha : OnFull T k a) (h : FullAdj a b)
      (p : FullWalk T k b c n) : FullWalk T k a c (n+1)

theorem fullWalk_lower {T : Tree} {k : Nat} {a b : FullVertex} {n : Nat}
    (h : FullWalk T k a b n) : fullDist a b ≤ n := by
  induction h with
  | nil ha => rw [fullDist_self]; exact Nat.le_refl _
  | @step a b c n ha h p ih =>
    have ht := fullDist_triangle a b c
    rw [fullAdj_dist h] at ht
    omega

theorem lift_walk {T : Tree} {k : Nat} {v w : Vertex} {n : Nat}
    (h : Walk T v w n) : FullWalk T k (.core v) (.core w) n := by
  induction h with
  | nil hv => exact .nil hv
  | step hv h p ih => exact .step hv (b := .core _) h ih

theorem fullWalk_concat {T : Tree} {k : Nat} {a b c : FullVertex} {n m : Nat}
    (h : FullWalk T k a b n) (g : FullWalk T k b c m) : FullWalk T k a c (n+m) := by
  induction h with
  | nil _ => simpa using g
  | @step a b d n ha he h ih =>
    rw [Nat.add_right_comm]
    exact .step ha he (ih g)

theorem anchor_onFull {T : Tree} {k : Nat} {a : FullVertex} (h : OnFull T k a) :
    anchor a ∈ T.verts := by cases a; exact h; exact h.1

theorem to_anchor {T : Tree} {k : Nat} {a : FullVertex} (h : OnFull T k a) :
    FullWalk T k a (.core (anchor a)) (depth a) := by
  cases a with
  | core v => exact .nil h
  | leaf v i => exact .step h (b := .core v) rfl (.nil h.1)

theorem from_anchor {T : Tree} {k : Nat} {a : FullVertex} (h : OnFull T k a) :
    FullWalk T k (.core (anchor a)) a (depth a) := by
  cases a with
  | core v => exact .nil h
  | leaf v i => exact .step h.1 (b := .leaf v i) rfl (.nil h)

theorem fullWalk_shortest (T : Tree) (k : Nat) {a b : FullVertex}
    (ha : OnFull T k a) (hb : OnFull T k b) : FullWalk T k a b (fullDist a b) := by
  by_cases h : a=b
  · subst b; rw [fullDist_self]; exact .nil ha
  · rw [fullDist,ite_eq_right h]
    exact fullWalk_concat (fullWalk_concat (to_anchor ha)
      (lift_walk (walk_shortest T (anchor_onFull ha) (anchor_onFull hb)))) (from_anchor hb)

-- A planned ignition of positive radius may be projected onto its internal parent.
theorem move_center {a b : FullVertex} {r : Nat} (hr : 1≤r)
    (h : fullDist a b ≤ r) : fullDist (.core (anchor a)) b ≤ r := by
  cases a with
  | core v => exact h
  | leaf v i =>
    by_cases he : b=.leaf v i
    · subst b
      simp [anchor,fullDist_core_leaf,dist_self]; exact hr
    · cases b with
      | core w =>
        simp only [fullDist_leaf_core] at h
        simp only [anchor,fullDist_core]
        omega
      | leaf w j =>
        have hn : FullVertex.leaf v i ≠ .leaf w j := Ne.symm he
        simp only [fullDist,ite_eq_right hn,anchor,depth] at h
        simp only [anchor,fullDist_core_leaf]
        omega

-- A finite ball-cover schedule (one planned ignition per round).
def ActualCover (T : Tree) (k : Nat) (S : List (FullVertex × Nat)) : Prop :=
  (∀ b ∈ S, OnFull T k b.1) ∧
    ∀ v, OnFull T k v → ∃ b ∈ S, fullDist b.1 v ≤ b.2

-- The nonnegative radii 0,...,t-1, exactly once each.
def Radii (S : List (FullVertex × Nat)) (t : Nat) : Prop :=
  (S.map Prod.snd).Perm (List.range t)

def positive (S : List (FullVertex × Nat)) : List (FullVertex × Nat) :=
  S.filter (fun b => b.2>0)

def trimmed (S : List (FullVertex × Nat)) : List (Vertex × Nat) :=
  (positive S).map (fun b => (anchor b.1,b.2-1))

theorem mem_positive {S : List (FullVertex × Nat)} {b : FullVertex × Nat} :
    b ∈ positive S ↔ b ∈ S ∧ 0<b.2 := by simp [positive]

theorem zero_unique {S : List (FullVertex × Nat)} {t : Nat} (hR : Radii S t)
    {a b : FullVertex × Nat} (ha : a∈S) (hb : b∈S) (ha0 : a.2=0) (hb0 : b.2=0) : a=b := by
  have hn : (S.map Prod.snd).Nodup := (List.Perm.nodup_iff hR).mpr List.nodup_range
  have he := ha0.trans hb0.symm
  clear hR ha0 hb0 t
  induction S with
  | nil => simp at ha
  | cons x S ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp ha with haeq | hat
    · subst a
      rcases List.mem_cons.mp hb with hbeq | hbt
      · exact hbeq.symm
      · exact False.elim (hx (List.mem_map.mpr ⟨b,hbt,he.symm⟩))
    · rcases List.mem_cons.mp hb with hbeq | hbt
      · subst b
        exact False.elim (hx (List.mem_map.mpr ⟨a,hat,he⟩))
      · exact ih hat hbt hs



theorem trimmed_radii {S : List (FullVertex × Nat)} {t : Nat} (ht : 1≤t)
    (hR : Radii S t) : ((trimmed S).map Prod.snd).Perm (List.range (t-1)) := by
  have h := hR.filter (fun n : Nat => n>0)
  have he : t=(t-1)+1 := by omega
  rw [he,List.range_succ_eq_map] at h
  have h' := h.map (fun n => n-1)
  simp only [List.filter_map,List.filter_cons] at h'
  change ((trimmed S).map Prod.snd).Perm _
  have hleft : (List.filter (fun n : Nat => n>0) (S.map Prod.snd)).map (fun n => n-1) =
      (trimmed S).map Prod.snd := by
    simp [trimmed,positive,List.filter_map,List.map_map,Function.comp_def]
  have hright : (List.filter (fun n : Nat => n>0) (List.range t)).map (fun n => n-1) =
      List.range (t-1) := by
    conv => lhs; rw [he,List.range_succ_eq_map]
    simp [List.filter_map,Function.comp_def,List.map_map]
  have hh := (hR.filter (fun n : Nat => n>0)).map (fun n => n-1)
  rw [hleft,hright] at hh
  exact hh

theorem trimmed_nodup {S : List (FullVertex × Nat)} {t : Nat} (ht : 1≤t)
    (hR : Radii S t) : (trimmed S).Nodup := by
  have h := (List.Perm.nodup_iff (trimmed_radii ht hR)).mpr List.nodup_range
  apply List.Pairwise.imp (R := fun a b : Vertex × Nat => a.2 ≠ b.2)
  · intro a b hn he
    exact hn (congrArg Prod.snd he)
  exact List.pairwise_map.mp h

theorem trimmed_centers {T : Tree} {k : Nat} {S : List (FullVertex × Nat)}
    (h : ActualCover T k S) : ∀ b ∈ trimmed S, b.1 ∈ T.verts := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact anchor_onFull (h.1 a (mem_positive.mp ha).1)

-- Any leaf outside the positive-radius trimmed core balls must be
-- exactly the radius-zero ignition vertex.
theorem uncovered_leaf_zero {T : Tree} {k : Nat} {S : List (FullVertex × Nat)}
    (h : ActualCover T k S) {v : Vertex} {i : Nat}
    (hv : v∈T.verts) (hi : i<k-degree T v) (hW : ¬Covered (trimmed S) v) :
    (FullVertex.leaf v i,0) ∈ S := by
  obtain ⟨b,hb,hd⟩ := h.2 (.leaf v i) ⟨hv,hi⟩
  by_cases hr : b.2=0
  · have he : b.1=.leaf v i := by
      by_cases hn : b.1=.leaf v i
      · exact hn
      · simp only [fullDist,ite_eq_right hn,depth] at hd
        omega
    have hb' : b = (.leaf v i,0) := Prod.ext he hr
    rwa [hb'] at hb
  · have hh := move_center (by omega : 1≤b.2) hd
    rw [fullDist_core_leaf] at hh
    exact False.elim (hW ⟨(anchor b.1,b.2-1),List.mem_map.mpr
      ⟨b,mem_positive.mpr ⟨hb,by omega⟩,rfl⟩,by dsimp; omega⟩)

theorem sumN_le_one {X : Type} (L : List X) (hL : L.Nodup) (f : X → Nat)
    (h1 : ∀ x ∈ L, f x≤1)
    (h2 : ∀ x ∈ L, ∀ y ∈ L, 0<f x → 0<f y → x=y) : sumN f L≤1 := by
  induction L with
  | nil => simp [sumN]
  | cons a L ih =>
    obtain ⟨ha,hnd⟩ := List.nodup_cons.mp hL
    have hh1 : ∀ x ∈ L, f x≤1 := fun x hx => h1 x (by simp [hx])
    have hh2 : ∀ x ∈ L, ∀ y ∈ L, 0<f x → 0<f y → x=y :=
      fun x hx y hy => h2 x (by simp [hx]) y (by simp [hy])
    have hi := ih hnd hh1 hh2
    by_cases hz : f a=0
    · simpa [sumN,hz] using hi
    · have hzero : ∀ x ∈ L, f x=0 := by
        intro x hx
        by_cases h : f x=0
        · exact h
        · exact False.elim (ha ((h2 a (by simp) x (by simp [hx]) (by omega) (by omega)).symm ▸ hx))
      have he := sumN_congr L f (fun _ => 0) hzero
      rw [sumN_const,Nat.mul_zero] at he
      simp only [sumN,he,Nat.add_zero]
      exact h1 a (by simp)

theorem actual_cover_deficiency {T : Tree} {k t : Nat} {S : List (FullVertex × Nat)}
    (h : ActualCover T k S) (hR : Radii S t) :
    sumN (fun v => k-degree T v) (select T.verts (fun v => ¬Covered (trimmed S) v)) ≤ 1 := by
  let L := select T.verts (fun v => ¬Covered (trimmed S) v)
  apply sumN_le_one L (select_nodup T.nodup _)
  · intro v hv
    obtain ⟨hvT,hW⟩ := mem_select.mp hv
    by_cases hh : k-degree T v≤1
    · exact hh
    · have h0 := uncovered_leaf_zero h hvT (by omega : 0<k-degree T v) hW
      have h1 := uncovered_leaf_zero h hvT (by omega : 1<k-degree T v) hW
      have he := zero_unique hR h0 h1 rfl rfl
      cases he
  · intro v hv w hw hp hq
    obtain ⟨hvT,hvW⟩ := mem_select.mp hv
    obtain ⟨hwT,hwW⟩ := mem_select.mp hw
    have h0 := uncovered_leaf_zero h hvT hp hvW
    have h1 := uncovered_leaf_zero h hwT hq hwW
    have he := zero_unique hR h0 h1 rfl rfl
    exact FullVertex.leaf.inj (congrArg Prod.fst he) |>.1

theorem sumN_perm {X : Type} {L M : List X} (h : L.Perm M) (f : X → Nat) :
    sumN f L = sumN f M := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [sumN,ih]
  | swap a b L => simp only [sumN]; omega
  | trans h g ih jh => exact ih.trans jh

theorem sumN_map {X Y : Type} (L : List X) (g : X → Y) (f : Y → Nat) :
    sumN f (L.map g) = sumN (fun x => f (g x)) L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [sumN,ih]

def maxCore (k t : Nat) : Nat :=
  sumN (ballSize k) (List.range (t-1)) + (t-2)/(k-2)

theorem burning_core_upper (T : Tree) (k t : Nat) (hk : 3≤k) (ht : 2≤t)
    (hdeg : ∀ v∈T.verts, degree T v≤k)
    (S : List (FullVertex × Nat)) (h : ActualCover T k S) (hR : Radii S t) :
    T.verts.length ≤ maxCore k t := by
  have hrad := trimmed_radii (by omega : 1≤t) hR
  have hlen := hrad.length_eq
  simp at hlen
  have hb := core_order_bound T (trimmed S) k hk
      (trimmed_nodup (by omega : 1≤t) hR) (by omega) (trimmed_centers h)
      hdeg (actual_cover_deficiency h hR)
  have hs := sumN_perm hrad (ballSize k)
  rw [sumN_map] at hs
  rw [hs,hlen] at hb
  have he : t-1-1=t-2 := by omega
  rw [he] at hb
  exact hb

#print axioms fullWalk_shortest
#print axioms burning_core_upper
end BranchBurning
