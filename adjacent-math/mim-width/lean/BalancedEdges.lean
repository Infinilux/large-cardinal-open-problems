import TreeExpand

namespace AffineWidth

variable {n r s : Nat}

abbrev BigVertex (n r s : Nat) := Vertex n (r+1) (s+1)

def weight (v : Fin n) (C : List (BigVertex n r s)) : Nat :=
  (C.filter fun x => decide (x.cloud=v)).length

def totalWeight (r s : Nat) : Nat := (r+1)*(s+1)

theorem weight_append (v : Fin n) (C D : List (BigVertex n r s)) :
    weight v (C++D)=weight v C+weight v D := by
  simp [weight,List.filter_append]

theorem weight_single (v : Fin n) (x : BigVertex n r s) :
    weight v [x]≤1 := by
  unfold weight
  exact List.length_filter_le _ _

theorem weight_mono (v : Fin n) {C D : List (BigVertex n r s)}
    (hn : C.Nodup) (h : C⊆D) : weight v C≤weight v D := by
  unfold weight
  have hsub : C.filter (fun x => decide (x.cloud=v)) ⊆ D.filter (fun x => decide (x.cloud=v)) := by
    intro x hx
    obtain ⟨hx,he⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨h hx,he⟩
  exact (List.filter_sublist.nodup hn).length_le_of_subset hsub

theorem cloud_count_as_filter (B : Cut (BigVertex n r s)) (v : Fin n) (b : Bool) :
    cloudSideCount B v b=((cloudTree (r:=r) (s:=s) v).leaves.filter fun x => B x == b).length := by
  rw [cloud_leaves,List.filter_flatMap,List.length_flatMap]
  unfold cloudSideCount packetSideCount
  apply sum_map_congr
  intro p _
  rw [List.filter_map,List.length_map]
  rfl

theorem cloud_leaves_length (v : Fin n) :
    (cloudTree (r:=r) (s:=s) v).leaves.length=totalWeight r s := by
  rw [cloud_leaves,List.length_flatMap]
  rw [sum_map_congr _ (g:=fun _ => s+1) (by intro p _; simp),sum_const,List.length_finRange]
  rfl

theorem two_filters_length {V : Type} (C : List V) (A : V → Bool) :
    (C.filter fun x => A x == true).length+
      (C.filter fun x => A x == false).length=C.length := by
  induction C with
  | nil => rfl
  | cons x C ih =>
    cases he : A x with
    | false => simp [he] at ih ⊢; omega
    | true => simp [he] at ih ⊢; omega

theorem two_cloud_counts (B : Cut (BigVertex n r s)) (v : Fin n) :
    cloudSideCount B v true+cloudSideCount B v false=totalWeight r s := by
  rw [cloud_count_as_filter,cloud_count_as_filter,two_filters_length,cloud_leaves_length]

/-- Actual cloud leaf weight equals the packet-side count when the
tree's leaf labels are distinct. -/
theorem weight_count (v : Fin n) (C : List (BigVertex n r s)) (hn : C.Nodup) :
    weight v C=cloudSideCount (cutOfList C) v true := by
  rw [cloud_count_as_filter]
  unfold weight
  let L := C.filter fun x => decide (x.cloud=v)
  let R := (cloudTree (r:=r) (s:=s) v).leaves.filter fun x => cutOfList C x == true
  change L.length=R.length
  have eqMem (x : BigVertex n r s) : x∈L ↔ x∈R := by
    simp [L,R,mem_cloud_leaves,cutOfList,and_comm]
  exact Nat.le_antisymm
    ((List.filter_sublist.nodup hn).length_le_of_subset (fun x hx => (eqMem x).mp hx))
    ((List.filter_sublist.nodup (cloud_leaves_nodup v)).length_le_of_subset (fun x hx => (eqMem x).mpr hx))

theorem weight_total (v : Fin n) (t : Tree (BigVertex n r s)) (h : ValidTree t) :
    weight v t.leaves=totalWeight r s := by
  rw [weight_count v t.leaves h.1,cloud_count_as_filter]
  have he : ((cloudTree (r:=r) (s:=s) v).leaves.filter fun x => cutOfList t.leaves x == true)=
      (cloudTree (r:=r) (s:=s) v).leaves := by
    apply List.filter_eq_self.mpr
    intro x _
    simp [cutOfList,h.2 x]
  rw [he,cloud_leaves_length]

theorem weight_disjoint_bound (v : Fin n) {C D : List (BigVertex n r s)}
    (hC : C.Nodup) (_hD : D.Nodup) (hd : ∀ x∈C,x∉D) :
    weight v C≤cloudSideCount (cutOfList D) v false := by
  rw [cloud_count_as_filter]
  unfold weight
  apply List.Nodup.length_le_of_subset (List.filter_sublist.nodup hC)
  intro x hx
  obtain ⟨hx,hv⟩ := List.mem_filter.mp hx
  exact List.mem_filter.mpr ⟨mem_cloud_leaves.mpr (decide_eq_true_eq.mp hv),by simp [cutOfList,hd x hx]⟩

namespace Tree
abbrev Path := List Bool

def atPath {V : Type} (t : Tree V) : Path → Option (Tree V)
  | [] => some t
  | b::p => match t with
    | .leaf _ => none
    | .fork l r => (if b then r else l).atPath p

theorem atPath_append {V : Type} (t : Tree V) (p q : Path) :
    t.atPath (p++q)=(t.atPath p).bind (fun u => u.atPath q) := by
  induction p generalizing t with
  | nil => rfl
  | cons b p ih =>
    cases t
    · rfl
    · cases b <;> exact ih _

theorem atPath_leaves_sublist {V : Type} {t u : Tree V} {p : Path}
    (h : t.atPath p=some u) : u.leaves.Sublist t.leaves := by
  induction p generalizing t with
  | nil => have he : t=u := Option.some.inj h; subst t; exact List.Sublist.refl _
  | cons b p ih =>
    cases t with
    | leaf v => contradiction
    | fork l r =>
      cases b
      · exact (ih h).trans (List.sublist_append_left _ _)
      · exact (ih h).trans (List.sublist_append_right _ _)

theorem atPath_cluster {V : Type} {t u : Tree V} {p : Path}
    (h : t.atPath p=some u) : u.leaves∈t.clusters := by
  induction p generalizing t with
  | nil => have he : t=u := Option.some.inj h; subst t; exact leaf_cluster _
  | cons b p ih =>
    cases t with
    | leaf v => contradiction
    | fork l r =>
      cases b
      · change l.atPath p=some u at h
        simp [clusters,ih h]
      · change r.atPath p=some u at h
        simp [clusters,ih h]

theorem atPath_nested {V : Type} {t u v : Tree V} {p q : Path}
    (hp : t.atPath p=some u) (hq : t.atPath q=some v) (h : p.IsPrefix q) :
    v.leaves.Sublist u.leaves := by
  obtain ⟨z,rfl⟩ := h
  rw [atPath_append,hp] at hq
  exact atPath_leaves_sublist hq

theorem prefix_cons_cancel {p q : Path} {b : Bool} :
    (b::p).IsPrefix (b::q) ↔ p.IsPrefix q := by
  constructor
  · rintro ⟨z,he⟩
    exact ⟨z,(List.cons.inj he).2⟩
  · rintro ⟨z,he⟩
    exact ⟨z,congrArg (List.cons b) he⟩

/-- Different nonnested branches have disjoint leaf labels in a valid
decomposition. -/
theorem atPath_disjoint {V : Type} {t u v : Tree V} (hn : t.leaves.Nodup)
    {p q : Path} (hp : t.atPath p=some u) (hq : t.atPath q=some v)
    (h1 : ¬p.IsPrefix q) (h2 : ¬q.IsPrefix p) :
    ∀ x∈u.leaves,x∉v.leaves := by
  induction p generalizing t q with
  | nil => exact False.elim (h1 List.nil_prefix)
  | cons b p ih =>
    cases q with
    | nil => exact False.elim (h2 List.nil_prefix)
    | cons c q =>
      cases t with
      | leaf a => contradiction
      | fork l r =>
        have hh := List.nodup_append.mp hn
        cases b <;> cases c
        · exact ih hh.1 hp hq (fun he => h1 (prefix_cons_cancel.mpr he))
            (fun he => h2 (prefix_cons_cancel.mpr he))
        · change l.atPath p=some u at hp
          change r.atPath q=some v at hq
          intro x hx hy
          exact hh.2.2 x ((atPath_leaves_sublist hp).subset hx) x ((atPath_leaves_sublist hq).subset hy) rfl
        · change r.atPath p=some u at hp
          change l.atPath q=some v at hq
          intro x hx hy
          exact hh.2.2 x ((atPath_leaves_sublist hq).subset hy) x ((atPath_leaves_sublist hp).subset hx) rfl
        · exact ih hh.2.1 hp hq (fun he => h1 (prefix_cons_cancel.mpr he))
            (fun he => h2 (prefix_cons_cancel.mpr he))

end Tree

/-- Binary heavy descent: if a cluster weighs more than two thirds
of the total, descend to a heavier child until both children weigh
at most two thirds. At least one child weighs at least one third.
This produces a balanced nonroot edge without importing a centroid
theorem. -/
theorem balanced_descent (v : Fin n) (t : Tree (BigVertex n r s)) (M : Nat) (hM : 2≤M)
    (h : 2*M<3*weight v t.leaves) :
    ∃ p u,p≠[] ∧ t.atPath p=some u ∧ M≤3*weight v u.leaves ∧
      3*weight v u.leaves≤2*M := by
  induction t with
  | leaf x =>
    have hh := weight_single v x
    change 2*M<3*weight v [x] at h
    omega
  | fork l r ih ih' =>
    by_cases hl : 2*M<3*weight v l.leaves
    · obtain ⟨p,u,_,hp,hlo,hhi⟩ := ih hl
      exact ⟨false::p,u,by simp,hp,hlo,hhi⟩
    · by_cases hr : 2*M<3*weight v r.leaves
      · obtain ⟨p,u,_,hp,hlo,hhi⟩ := ih' hr
        exact ⟨true::p,u,by simp,hp,hlo,hhi⟩
      · change 2*M<3*weight v (l.leaves++r.leaves) at h
        rw [weight_append] at h
        by_cases hleft : M≤3*weight v l.leaves
        · exact ⟨[false],l,by simp,rfl,hleft,by omega⟩
        · exact ⟨[true],r,by simp,rfl,by omega,by omega⟩

theorem balanced_edge (t : Tree (BigVertex n r s)) (h : ValidTree t)
    (hM : 2≤totalWeight r s) (v : Fin n) :
    ∃ p u,p≠[] ∧ t.atPath p=some u ∧ totalWeight r s≤3*weight v u.leaves ∧
      3*weight v u.leaves≤2*totalWeight r s := by
  apply balanced_descent v t _ hM
  rw [weight_total v t h]
  omega

#print axioms weight_count
#print axioms balanced_edge
#print axioms Tree.atPath_disjoint
end AffineWidth
