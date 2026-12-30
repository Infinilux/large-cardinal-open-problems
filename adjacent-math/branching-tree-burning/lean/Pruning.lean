import SharpWitness

namespace BranchBurning

def Terminal (T : Tree) (v : Vertex) : Prop :=
  v∈T.verts ∧ v≠[] ∧ ∀ x∈T.verts, Pref v x → x=v

theorem max_length_vertex (L : List Vertex) (h : L≠[]) :
    ∃ v∈L, ∀ x∈L, x.length≤v.length := by
  induction L with
  | nil => contradiction
  | cons v L ih =>
    by_cases hl : L=[]
    · subst L
      exact ⟨v,by simp,by intro x hx; have he := List.mem_singleton.mp hx; rw [he]; exact Nat.le_refl _⟩
    · obtain ⟨p,hp,hm⟩ := ih hl
      by_cases h : p.length≤v.length
      · refine ⟨v,by simp,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_refl _
        · exact Nat.le_trans (hm x hx) h
      · refine ⟨p,by simp [hp],?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact hm x hx

theorem terminal_exists (T : Tree) (h : 1<T.verts.length) : ∃ v, Terminal T v := by
  obtain ⟨v,hv,hm⟩ := max_length_vertex T.verts (by intro he; rw [he] at h; simp at h)
  have hn : v≠[] := by
    intro he; subst v
    have hsub : ∀ x∈T.verts, x∈([[]] : List Vertex) := by
      intro x hx
      have hh := hm x hx
      have he : x=[] := List.length_eq_zero_iff.mp (by simpa using hh)
      exact List.mem_singleton.mpr he
    have hh := T.nodup.length_le_of_subset hsub
    simp at hh; omega
  exact ⟨v,hv,hn,fun x hx hp => (pref_same_length hp (Nat.le_antisymm (pref_length hp) (hm x hx))).symm⟩

def prune (T : Tree) (v : Vertex) (hv : Terminal T v) : Tree where
  verts := T.verts.erase v
  nodup := T.nodup.erase v
  root := (List.mem_erase_of_ne hv.2.1.symm).mpr T.root
  closed := by
    intro x y hy hp
    have hyT := List.mem_of_mem_erase hy
    have hne : x≠v := by
      intro h; subst x
      have he := hv.2.2 y hyT hp
      subst y; exact T.nodup.not_mem_erase hy
    exact (List.mem_erase_of_ne hne).mpr (T.closed hyT hp)

theorem prune_mem {T : Tree} {v : Vertex} {hv : Terminal T v} {x : Vertex} :
    x∈(prune T v hv).verts ↔ x∈T.verts ∧ x≠v := by
  constructor
  · intro h
    refine ⟨List.mem_of_mem_erase h,?_⟩
    intro he; subst x; exact T.nodup.not_mem_erase h
  · rintro ⟨h,hn⟩
    exact (List.mem_erase_of_ne hn).mpr h

theorem prune_order (T : Tree) (v : Vertex) (hv : Terminal T v) :
    (prune T v hv).verts.length=T.verts.length-1 :=
  List.length_erase_of_mem hv.1

theorem terminal_neighbor {T : Tree} {v u : Vertex} (hv : Terminal T v) (hu : u∈T.verts) :
    Adj v u ↔ u=parent v := by
  constructor
  · rintro (⟨a,ha⟩ | ⟨a,ha⟩)
    · have he := hv.2.2 u hu ⟨[a],ha⟩
      rw [he] at ha
      have hh := congrArg List.length ha
      simp at hh
    · rw [ha,parent_snoc]
  · intro h
    subst u
    obtain ⟨q,a,he⟩ := snoc_decomposition hv.2.1
    subst v
    exact Or.inr ⟨a,by rw [parent_snoc]⟩

theorem prune_parent_mem {T : Tree} {v : Vertex} (hv : Terminal T v) :
    parent v ∈ (prune T v hv).verts := by
  apply prune_mem.mpr
  refine ⟨parent_mem T hv.1 hv.2.1,?_⟩
  obtain ⟨p,a,rfl⟩ := snoc_decomposition hv.2.1
  rw [parent_snoc]
  intro h
  have hh := congrArg List.length h
  simp at hh

theorem prune_degree (T : Tree) (v : Vertex) (hv : Terminal T v) {u : Vertex}
    (hu : u∈(prune T v hv).verts) :
    degree (prune T v hv) u+(if u=parent v then 1 else 0)=degree T u := by
  classical
  have he : select (T.verts.erase v) (Adj u)=(select T.verts (Adj u)).erase v := by
    unfold select
    exact (List.erase_filter).symm
  unfold degree
  change (select (T.verts.erase v) (Adj u)).length+_ = _
  rw [he]
  by_cases h : u=parent v
  · rw [ite_eq_left h]
    have hm : v∈select T.verts (Adj u) := mem_select.mpr
      ⟨hv.1,adj_symm ((terminal_neighbor hv (prune_mem.mp hu).1).mpr h)⟩
    rw [List.length_erase_of_mem hm]
    have := List.length_pos_of_mem hm
    omega
  · rw [ite_eq_right h,Nat.add_zero,List.erase_of_not_mem]
    intro hm
    exact h ((terminal_neighbor hv (prune_mem.mp hu).1).mp (adj_symm (mem_select.mp hm).2))

noncomputable def project (T : Tree) (k : Nat) (v : Vertex) (a : FullVertex) : FullVertex :=
  if anchor a=v then .leaf (parent v) (k-degree T (parent v)) else a

theorem project_on (T : Tree) (k : Nat) (v : Vertex) (hv : Terminal T v)
    (hdeg : ∀ u∈T.verts, degree T u≤k)
    {a : FullVertex} (ha : OnFull T k a) :
    OnFull (prune T v hv) k (project T k v a) := by
  classical
  let U := prune T v hv
  by_cases he : anchor a=v
  · rw [project,ite_eq_left he]
    have hp := prune_parent_mem hv
    have hd := prune_degree T v hv hp
    have hb := hdeg (parent v) (prune_mem.mp hp).1
    rw [ite_eq_left rfl] at hd
    exact ⟨hp,by omega⟩
  · rw [project,ite_eq_right he]
    cases a with
    | core u =>
      exact prune_mem.mpr ⟨ha,he⟩
    | leaf u i =>
      have hu : u∈U.verts := prune_mem.mpr ⟨ha.1,he⟩
      have hd := prune_degree T v hv hu
      have hi := ha.2
      exact ⟨hu,by omega⟩

theorem project_surj (T : Tree) (k : Nat) (v : Vertex) (hv : Terminal T v)
    (hdeg : ∀ u∈T.verts, degree T u≤k)
    {a : FullVertex} (ha : OnFull (prune T v hv) k a) :
    ∃ b, OnFull T k b ∧ project T k v b=a := by
  classical
  let U := prune T v hv
  cases a with
  | core u =>
    obtain ⟨hu,hn⟩ := prune_mem.mp ha
    exact ⟨.core u,hu,by simp [project,anchor,hn]⟩
  | leaf u i =>
    obtain ⟨hu,hn⟩ := prune_mem.mp ha.1
    have hd := prune_degree T v hv ha.1
    have hi := ha.2
    have hbound := hdeg u hu
    by_cases h : i<k-degree T u
    · exact ⟨.leaf u i,⟨hu,h⟩,by simp [project,anchor,hn]⟩
    · by_cases he : u=parent v
      · subst u
        rw [ite_eq_left rfl] at hd
        have hidx : i=k-degree T (parent v) := by omega
        exact ⟨.core v,hv.1,by simp [project,anchor,hidx]⟩
      · rw [ite_eq_right he,Nat.add_zero] at hd
        omega

theorem project_edge (T : Tree) (k : Nat) (v : Vertex) (hv : Terminal T v)
    {a b : FullVertex} (ha : OnFull T k a) (hb : OnFull T k b) (he : FullAdj a b) :
    fullDist (project T k v a) (project T k v b)≤1 := by
  classical
  cases a with
  | core x =>
    cases b with
    | core y =>
      by_cases hx : x=v
      · subst x
        have hy : y=parent v := (terminal_neighbor hv hb).mp he
        subst y
        have hn := (prune_mem.mp (prune_parent_mem hv)).2
        simp [project,anchor,hn,fullDist_leaf_core,dist_self]
      · by_cases hy : y=v
        · subst y
          have hxx : x=parent v := (terminal_neighbor hv ha).mp (adj_symm he)
          subst x
          simp [project,anchor,hx,fullDist_core_leaf,dist_self]
        · simp [project,anchor,hx,hy]
          rw [fullAdj_dist he]
          exact Nat.le_refl _
    | leaf y i =>
      change x=y at he
      subst y
      by_cases h : x=v
      · simp [project,anchor,h,fullDist_self]
      · simp [project,anchor,h,fullDist_core_leaf,dist_self]
  | leaf x i =>
    cases b with
    | core y =>
      change x=y at he
      subst y
      by_cases h : x=v
      · simp [project,anchor,h,fullDist_self]
      · simp [project,anchor,h,fullDist_leaf_core,dist_self]
    | leaf y j => exact False.elim he

theorem fullWalk_start {T : Tree} {k : Nat} {a b : FullVertex} {n : Nat}
    (h : FullWalk T k a b n) : OnFull T k a := by cases h <;> assumption

theorem project_walk (T : Tree) (k : Nat) (v : Vertex) (hv : Terminal T v)
    {a b : FullVertex} {n : Nat} (h : FullWalk T k a b n) :
    fullDist (project T k v a) (project T k v b)≤n := by
  induction h with
  | nil ha => rw [fullDist_self]; exact Nat.le_refl _
  | @step a b c n ha he p ih =>
    have h1 := project_edge T k v hv ha (fullWalk_start p) he
    have h2 := fullDist_triangle (project T k v a) (project T k v b) (project T k v c)
    omega

theorem prune_cover (T : Tree) (k t : Nat) (v : Vertex) (hv : Terminal T v)
    (hdeg : ∀ u∈T.verts, degree T u≤k)
    (S : List (FullVertex × Nat)) (hc : ActualCover T k S) (hr : Radii S t) :
    ∃ R : List (FullVertex × Nat), ActualCover (prune T v hv) k R ∧ Radii R t := by
  let R := S.map (fun b => (project T k v b.1,b.2))
  refine ⟨R,⟨?_,?_⟩,?_⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact project_on T k v hv hdeg (hc.1 a ha)
  · intro a ha
    obtain ⟨b,hb,he⟩ := project_surj T k v hv hdeg ha
    obtain ⟨c,hcS,hd⟩ := hc.2 b hb
    have hwalk := fullWalk_shortest T k (hc.1 c hcS) hb
    have hh := project_walk T k v hv hwalk
    rw [he] at hh
    exact ⟨(project T k v c.1,c.2),List.mem_map.mpr ⟨c,hcS,rfl⟩,Nat.le_trans hh hd⟩
  · unfold Radii at *
    change ((S.map (fun b => (project T k v b.1,b.2))).map Prod.snd).Perm _
    simpa [List.map_map,Function.comp_def] using hr



theorem prune_to_size (k t m n : Nat) (hm : 1≤m) :
    ∀ T : Tree, T.verts.length=m+n →
      (∀ v∈T.verts, degree T v≤k) →
      ∀ S : List (FullVertex × Nat), ActualCover T k S → Radii S t →
      ∃ U : Tree, ∃ R : List (FullVertex × Nat), U.verts.length=m ∧
        (∀ u∈U.verts, degree U u≤k) ∧ ActualCover U k R ∧ Radii R t := by
  induction n with
  | zero =>
    intro T hlen hd S hc hr
    exact ⟨T,S,by simpa using hlen,hd,hc,hr⟩
  | succ n ih =>
    intro T hlen hd S hc hr
    obtain ⟨v,hv⟩ := terminal_exists T (by omega)
    obtain ⟨R,hcR,hrR⟩ := prune_cover T k t v hv hd S hc hr
    let U := prune T v hv
    have hU : U.verts.length=m+n := by
      rw [prune_order T v hv]
      omega
    apply ih U hU _ R hcR hrR
    intro u hu
    have h1 := prune_degree T v hv hu
    change degree U u+_ = _ at h1
    have h2 := hd u (prune_mem.mp hu).1
    omega

-- Complete minimum-via-order criterion for the ball-cover burning
-- formulation on finite rooted-core branching trees.
theorem burning_size_iff (k t m : Nat) (hk : 3≤k) (ht : 2≤t) (hm : 1≤m) :
    (∃ T : Tree, ∃ S : List (FullVertex × Nat),
      T.verts.length=m ∧ (∀ v∈T.verts, degree T v≤k) ∧
      ActualCover T k S ∧ Radii S t) ↔ m≤maxCore k t := by
  constructor
  · rintro ⟨T,S,hT,hd,hc,hr⟩
    rw [←hT]
    exact burning_core_upper T k t hk ht hd S hc hr
  · intro h
    obtain ⟨T,S,hd,ho,hc,hr⟩ := sharp_core_order k t hk ht
    exact prune_to_size k t m (maxCore k t-m) hm T (by omega) hd S hc hr

theorem burning_vertex_order_iff (k t m : Nat) (hk : 3≤k) (ht : 2≤t) (hm : 1≤m) :
    (∃ T : Tree, ∃ S : List (FullVertex × Nat),
      (fullVerts T k).length=(k-1)*m+2 ∧ (∀ v∈T.verts, degree T v≤k) ∧
      ActualCover T k S ∧ Radii S t) ↔ m≤maxCore k t := by
  constructor
  · rintro ⟨T,S,ho,hd,hc,hr⟩
    rw [full_order T k (by omega) hd] at ho
    have he : T.verts.length=m := by
      have hmult : (k-1)*T.verts.length=(k-1)*m := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0<k-1) hmult
    exact (burning_size_iff k t m hk ht hm).mp ⟨T,S,he,hd,hc,hr⟩
  · intro h
    obtain ⟨T,S,ho,hd,hc,hr⟩ := (burning_size_iff k t m hk ht hm).mpr h
    exact ⟨T,S,by rw [full_order T k (by omega) hd,ho],hd,hc,hr⟩

#print axioms burning_size_iff
#print axioms burning_vertex_order_iff
end BranchBurning
