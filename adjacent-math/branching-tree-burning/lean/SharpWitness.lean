import Assembly

namespace BranchBurning

def lineVerts (w : Nat) : List Vertex := (List.range w).map (fun n => List.replicate n 0)

theorem line_mem {w : Nat} {v : Vertex} : v∈lineVerts w ↔
    v=List.replicate v.length 0 ∧ v.length<w := by
  constructor
  · intro h
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp h
    simp [List.mem_range.mp hn]
  · rintro ⟨he,hl⟩
    exact List.mem_map.mpr ⟨v.length,List.mem_range.mpr hl,he.symm⟩

def lineTree (w : Nat) (hw : 0<w) : Tree where
  verts := lineVerts w
  nodup := nodup_map_inj List.nodup_range _ (fun n m h => by simpa using congrArg List.length h)
  root := line_mem.mpr ⟨rfl,hw⟩
  closed := by
    intro x y hy hp
    obtain ⟨he,hl⟩ := line_mem.mp hy
    have hx := pref_length hp
    obtain ⟨z,hz⟩ := hp
    rw [hz] at he
    have h := List.append_eq_replicate_iff.mp he
    exact line_mem.mpr ⟨h.2.1,by omega⟩

theorem line_order (w : Nat) (hw : 0<w) : (lineTree w hw).verts.length=w := by simp [lineTree,lineVerts]

theorem line_degree (w : Nat) (hw : 0<w) {v : Vertex}
    (hv : v∈(lineTree w hw).verts) :
    degree (lineTree w hw) v=(if v.length+1<w then 1 else 0)+(if v=[] then 0 else 1) := by
  classical
  let T := lineTree w hw
  obtain ⟨he,hl⟩ := line_mem.mp hv
  rw [degree_eq_child T hv]
  congr 1
  unfold childCount
  by_cases h : v.length+1<w
  · rw [ite_eq_left h]
    have hx : v++[0]∈T.verts := by
      apply line_mem.mpr
      refine ⟨?_,by simp [h]⟩
      conv => lhs; rw [he]
      change List.replicate v.length 0 ++ List.replicate 1 0 = _
      rw [List.replicate_append_replicate]; simp
    rw [select_congr T.verts _ (fun x => x=v++[0]) (fun x hxT => by
      constructor
      · intro hx
        obtain ⟨a,rfl⟩ := (parent_edge_iff _ _).mp hx
        have ha : a∈v++[a] := by simp
        have hxEq := (line_mem.mp hxT).1
        rw [hxEq] at ha
        have h0 := (List.mem_replicate.mp ha).2
        rw [h0]
      · rintro rfl; exact (parent_edge_iff _ _).mpr ⟨0,rfl⟩)]
    exact select_singleton_len T.verts T.nodup _ hx
  · rw [ite_eq_right h]
    apply select_false_len
    intro x hxT hx
    obtain ⟨a,rfl⟩ := (parent_edge_iff _ _).mp hx
    have hh := (line_mem.mp hxT).2
    simp at hh
    omega

def target (k : Nat) (v : Vertex) : Nat := if v=[] then k-1 else k

theorem line_target_gt (k w : Nat) (hk : 3≤k) (hw : 0<w) {v : Vertex}
    (hv : v∈(lineTree w hw).verts) :
    degree (lineTree w hw) v<target k v := by
  rw [line_degree w hw hv]
  by_cases he : v=[]
  · simp [target,he]; split <;> omega
  · simp [target,he]; split <;> omega

noncomputable def slotsFor (T : Tree) (k : Nat) : List Vertex :=
  T.verts.flatMap (fun v => List.replicate (target k v-degree T v) v)

theorem slots_mem_old {T : Tree} {k : Nat} {v : Vertex} (hv : v∈slotsFor T k) :
    v∈T.verts := by
  obtain ⟨x,hx,hv⟩ := List.mem_flatMap.mp hv
  exact (List.mem_replicate.mp hv).2 ▸ hx

theorem slots_count (T : Tree) (k : Nat) {v : Vertex} (hv : v∈T.verts) :
    (slotsFor T k).count v=target k v-degree T v := by
  have aux : ∀ L : List Vertex, L.Nodup → v∈L →
      (L.flatMap (fun x => List.replicate (target k x-degree T x) x)).count v =
        target k v-degree T v := by
    intro L hn hm
    induction L with
    | nil => simp at hm
    | cons a L ih =>
      obtain ⟨ha,hnd⟩ := List.nodup_cons.mp hn
      rw [List.flatMap_cons,List.count_append,List.count_replicate]
      rcases List.mem_cons.mp hm with rfl | hvL
      · have h0 : (L.flatMap (fun x => List.replicate (target k x-degree T x) x)).count v=0 := by
          apply List.count_eq_zero.mpr
          intro h
          obtain ⟨x,hx,hv⟩ := List.mem_flatMap.mp h
          exact ha ((List.mem_replicate.mp hv).2 ▸ hx)
        simp [h0]
      · have hne : a≠v := fun h => ha (h ▸ hvL)
        simp [hne,ih hnd hvL]
  exact aux _ T.nodup hv

theorem slots_length (T : Tree) (k : Nat) :
    (slotsFor T k).length=sumN (fun v => target k v-degree T v) T.verts := by
  unfold slotsFor
  generalize T.verts=L
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_cons,sumN,ih]

theorem target_sum (T : Tree) (k : Nat) (hk : 1≤k) :
    sumN (target k) T.verts+1=k*T.verts.length := by
  classical
  have hsum : sumN (target k) T.verts+sumN (fun v => if v=[] then 1 else 0) T.verts =
      sumN (fun _ => k) T.verts := by
    rw [←sumN_add]
    apply sumN_congr
    intro v hv
    by_cases h : v=[] <;> simp [target,h] <;> omega
  rw [sum_nonroot,sumN_const] at hsum
  have he := select_singleton_len T.verts T.nodup [] T.root
  rw [he,Nat.mul_comm] at hsum
  exact hsum

theorem line_slots_length (k w : Nat) (hk : 3≤k) (hw : 0<w) :
    (slotsFor (lineTree w hw) k).length=(k-2)*w+1 := by
  let T := lineTree w hw
  have hsum : sumN (fun v => target k v-degree T v) T.verts+sumN (degree T) T.verts =
      sumN (target k) T.verts := by
    rw [←sumN_add]
    apply sumN_congr
    intro v hv
    have h : degree T v<target k v := line_target_gt k w hk hw hv
    omega
  have hd := sum_core_degrees T
  have ht := target_sum T k (by omega)
  have hlen : T.verts.length=w := line_order w hw
  rw [hlen] at hd ht
  have hm : (k-2)*w+2*w=k*w := by
    rw [←Nat.add_mul,Nat.sub_add_cancel (by omega : 2≤k)]
  rw [slots_length]
  change sumN (fun v => target k v-degree T v) T.verts=_
  omega

theorem line_slot_nonempty_all (k w : Nat) (hk : 3≤k) (hw : 0<w)
    {v : Vertex} (hv : v∈(lineTree w hw).verts) :
    v∈slotsFor (lineTree w hw) k := by
  apply List.count_pos_iff.mp
  rw [slots_count _ _ hv]
  have := line_target_gt k w hk hw hv
  omega



def makeSchedule (z : FullVertex) (B : List (Vertex × Nat)) : List (FullVertex × Nat) :=
  (z,0)::B.map (fun b => (FullVertex.core b.1,b.2+1))

theorem map_succ_radii (B : List (Vertex × Nat)) :
    (B.map (fun b => b.2+1))=(B.map Prod.snd).map Nat.succ := by
  simp [List.map_map,Function.comp_def,Nat.succ_eq_add_one]

theorem schedule_radii (z : FullVertex) (B : List (Vertex × Nat)) (t : Nat)
    (ht : 1≤t) (h : B.map Prod.snd=List.range (t-1)) : Radii (makeSchedule z B) t := by
  unfold Radii makeSchedule
  have he : t=(t-1)+1 := by omega
  rw [List.map_cons,List.map_map]
  change (0::(B.map (fun b => b.2+1))).Perm (List.range t)
  rw [map_succ_radii,h,he,List.range_succ_eq_map]
  exact List.Perm.refl _

theorem schedule_cover (T : Tree) (k : Nat) (z : FullVertex) (B : List (Vertex × Nat))
    (hz : OnFull T k z) (hcenters : ∀ b∈B, b.1∈T.verts)
    (hcore : ∀ v∈T.verts, ∃ b∈B, dist b.1 v≤b.2+1)
    (hleaf : ∀ v∈T.verts, ∀ i<k-degree T v, FullVertex.leaf v i=z ∨
      ∃ b∈B, dist b.1 v≤b.2) :
    ActualCover T k (makeSchedule z B) := by
  constructor
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hz
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
      exact hcenters a ha
  · intro v hv
    cases v with
    | core v =>
      obtain ⟨b,hb,hd⟩ := hcore v hv
      refine ⟨(.core b.1,b.2+1),List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨b,hb,rfl⟩)),?_⟩
      exact (fullDist_core _ _).symm ▸ hd
    | leaf v i =>
      rcases hleaf v hv.1 i hv.2 with h | ⟨b,hb,hd⟩
      · exact ⟨(z,0),List.mem_cons.mpr (Or.inl rfl),by rw [h,fullDist_self]; exact Nat.le_refl _⟩
      · refine ⟨(.core b.1,b.2+1),List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨b,hb,rfl⟩)),?_⟩
        rw [fullDist_core_leaf]
        exact Nat.add_le_add_right hd 1

-- A schedule for the extremal positive path case.
theorem sharp_with_path (k t w : Nat) (hk : 3≤k) (ht : 2≤t) (hw : 0<w)
    (hcap : (k-2)*w+1≤t-1) :
    ∃ T : Tree, ∃ S : List (FullVertex × Nat),
      (∀ v∈T.verts, degree T v≤k) ∧
      T.verts.length=sumN (ballSize k) (List.range (t-1))+w ∧
      ActualCover T k S ∧ Radii S t := by
  let P := lineTree w hw
  let sl := slotsFor P k
  have hsl : sl≠[] := by
    apply List.length_pos_iff.mp
    rw [line_slots_length k w hk hw]
    omega
  have hlen : sl.length≤(List.range (t-1)).length := by
    rw [line_slots_length k w hk hw,List.length_range]
    exact hcap
  let A := batchAssembly k hk sl (List.range (t-1)) hsl hlen P (fun v hv => slots_mem_old hv)
  let T := A.tree
  let z := FullVertex.leaf [] 0
  have htarget : ∀ v∈P.verts, degree T v=target k v := by
    intro v hv
    rw [A.oldDegree v hv,slots_count P k hv]
    have hh : degree P v<target k v := line_target_gt k w hk hw hv
    omega
  have hdg : ∀ v∈T.verts, degree T v≤k := by
    intro v hv
    by_cases h : v∈P.verts
    · rw [htarget v h]; unfold target; split <;> omega
    · exact A.newDegree v hv h
  have hz : OnFull T k z := by
    change []∈T.verts ∧ 0<k-degree T []
    refine ⟨A.old [] P.root,?_⟩
    rw [htarget [] P.root]
    simp [target]; omega
  refine ⟨T,makeSchedule z A.balls,hdg,?_,?_,schedule_radii z A.balls t (by omega) A.radii⟩
  · rw [A.order,line_order w hw,Nat.add_comm]
  · apply schedule_cover T k z A.balls hz A.centers
    · intro v hv
      by_cases h : v∈P.verts
      · exact A.slotCover v (line_slot_nonempty_all k w hk hw h)
      · obtain ⟨b,hb,hd⟩ := A.newCover v hv h
        exact ⟨b,hb,by omega⟩
    · intro v hv i hi
      by_cases h : v∈P.verts
      · rw [htarget v h] at hi
        by_cases he : v=[]
        · subst v
          simp [target] at hi
          have hi0 : i=0 := by omega
          exact Or.inl (by rw [hi0])
        · simp [target,he] at hi
      · exact Or.inr (A.newCover v hv h)

theorem radius_zero_tree (k : Nat) : (boundaryBall k 0).verts=[[]] := by
  have hnodup := (boundaryBall k 0).nodup
  cases he : (boundaryBall k 0).verts with
  | nil => have h := (boundaryBall k 0).root; rw [he] at h; simp at h
  | cons a L =>
    have hroot := (boundaryBall k 0).root
    have ha : a∈(boundaryBall k 0).verts := by rw [he]; simp
    have hdist := (boundary_mem.mp ha).2
    have h0 : dist [] a=0 := Nat.eq_zero_of_le_zero hdist
    have ha0 := (dist_eq_zero.mp h0).symm
    subst a
    rw [he] at hnodup
    have hL : L=[] := List.eq_nil_iff_forall_not_mem.mpr (fun v hv => by
      have hmem : v∈(boundaryBall k 0).verts := by rw [he]; simp [hv]
      have hd := (boundary_mem.mp hmem).2
      have heq : v=[] := (dist_eq_zero.mp (Nat.eq_zero_of_le_zero hd)).symm
      exact (List.nodup_cons.mp hnodup).1 (heq ▸ hv))
    rw [hL]

-- No auxiliary path vertices: start with the radius-zero ball,
-- then join all remaining balls to it in a chain.
theorem sharp_no_path (k t : Nat) (hk : 3≤k) (ht : 2≤t) :
    ∃ T : Tree, ∃ S : List (FullVertex × Nat),
      (∀ v∈T.verts, degree T v≤k) ∧
      T.verts.length=sumN (ballSize k) (List.range (t-1)) ∧
      ActualCover T k S ∧ Radii S t := by
  let P := boundaryBall k 0
  let rs := (List.range (t-1)).drop 1
  have he : List.range (t-1)=0::rs := by
    have h : t-1=(t-2)+1 := by omega
    change List.range (t-1)=0::(List.range (t-1)).drop 1
    rw [h,List.range_succ_eq_map]
    rfl
  by_cases hr : rs=[]
  · let B : List (Vertex × Nat) := [([],0)]
    have hrads : B.map Prod.snd=List.range (t-1) := by rw [he,hr]; rfl
    refine ⟨P,makeSchedule (.core []) B,?_,?_,?_,schedule_radii _ _ t (by omega) hrads⟩
    · intro v hv
      have h0 : v=[] := by have hh := radius_zero_tree k; simpa [P,hh] using hv
      subst v
      have := boundary_root_degree k 0 hk
      change degree (boundaryBall k 0) []≤k
      omega
    · rw [he,hr,boundary_order_exact k 0 hk]; simp [sumN]
    · apply schedule_cover P k (.core []) B P.root
      · intro b hb; have h := List.mem_singleton.mp hb; subst b; exact P.root
      · intro v hv
        have h : v=[] := by rw [show P.verts=[[]] from radius_zero_tree k] at hv; exact List.mem_singleton.mp hv
        subst v
        exact ⟨([],0),by simp [B],by simp [dist_self]⟩
      · intro v hv i hi
        have h : v=[] := by rw [show P.verts=[[]] from radius_zero_tree k] at hv; exact List.mem_singleton.mp hv
        subst v
        exact Or.inr ⟨([],0),by simp [B],by simp [dist_self]⟩
  · let A := chainAssembly k hk rs hr P [] P.root
    let T := A.tree
    let B := (([],0) : Vertex × Nat)::A.balls
    have hrad : B.map Prod.snd=List.range (t-1) := by
      change 0::A.balls.map Prod.snd=_
      rw [A.radii,←he]
    refine ⟨T,makeSchedule (.core []) B,?_,?_,?_,schedule_radii _ _ t (by omega) hrad⟩
    · intro v hv
      by_cases h : v∈P.verts
      · have h0 : v=[] := by rw [show P.verts=[[]] from radius_zero_tree k] at h; exact List.mem_singleton.mp h
        subst v
        rw [A.oldDegree [] P.root]
        have hh : ([[]] : List Vertex).count []=1 := by simp
        rw [hh]
        have hroot : degree P []≤1 := boundary_root_degree k 0 hk
        omega
      · exact A.newDegree v hv h
    · rw [A.order,he]
      change (boundaryBall k 0).verts.length+sumN _ rs=_
      rw [boundary_order_exact k 0 hk]; rfl
    · apply schedule_cover T k (.core []) B (A.old [] P.root)
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact A.old [] P.root
        · exact A.centers b hb
      · intro v hv
        by_cases h : v∈P.verts
        · have h0 : v=[] := by rw [show P.verts=[[]] from radius_zero_tree k] at h; exact List.mem_singleton.mp h
          subst v
          exact ⟨([],0),by simp [B],by simp [dist_self]⟩
        · obtain ⟨b,hb,hd⟩ := A.newCover v hv h
          exact ⟨b,List.mem_cons.mpr (Or.inr hb),by omega⟩
      · intro v hv i hi
        apply Or.inr
        by_cases h : v∈P.verts
        · have h0 : v=[] := by rw [show P.verts=[[]] from radius_zero_tree k] at h; exact List.mem_singleton.mp h
          subst v
          exact ⟨([],0),by simp [B],by simp [dist_self]⟩
        · obtain ⟨b,hb,hd⟩ := A.newCover v hv h
          exact ⟨b,List.mem_cons.mpr (Or.inr hb),hd⟩

theorem sharp_core_order (k t : Nat) (hk : 3≤k) (ht : 2≤t) :
    ∃ T : Tree, ∃ S : List (FullVertex × Nat),
      (∀ v∈T.verts, degree T v≤k) ∧
      T.verts.length=maxCore k t ∧ ActualCover T k S ∧ Radii S t := by
  let w := (t-2)/(k-2)
  have hcap : (k-2)*w+1≤t-1 := by
    have hh := Nat.mul_div_le (t-2) (k-2)
    change (k-2)*w≤t-2 at hh
    omega
  by_cases hw : w=0
  · obtain ⟨T,S,hd,ho,hc,hr⟩ := sharp_no_path k t hk ht
    refine ⟨T,S,hd,?_,hc,hr⟩
    change T.verts.length=sumN _ _+w
    rw [hw,Nat.add_zero]
    exact ho
  · obtain ⟨T,S,hd,ho,hc,hr⟩ := sharp_with_path k t w hk ht (Nat.pos_of_ne_zero hw) hcap
    exact ⟨T,S,hd,ho,hc,hr⟩

-- Both sharp bound and attainment for augmented branching trees.
theorem exact_maximum_order (k t : Nat) (hk : 3≤k) (ht : 2≤t) :
    (∃ T : Tree, ∃ S : List (FullVertex × Nat),
      (∀ v∈T.verts, degree T v≤k) ∧ ActualCover T k S ∧ Radii S t ∧
      (fullVerts T k).length=(k-1)*maxCore k t+2) ∧
    (∀ T : Tree, (∀ v∈T.verts, degree T v≤k) → ∀ S,
      ActualCover T k S → Radii S t → (fullVerts T k).length≤(k-1)*maxCore k t+2) := by
  obtain ⟨T,S,hd,ho,hc,hr⟩ := sharp_core_order k t hk ht
  exact ⟨⟨T,S,hd,hc,hr,by rw [full_order T k (by omega) hd,ho]⟩,
    fun T hd S hc hr => full_burning_order_upper T k t hk ht hd S hc hr⟩

#print axioms exact_maximum_order
end BranchBurning
