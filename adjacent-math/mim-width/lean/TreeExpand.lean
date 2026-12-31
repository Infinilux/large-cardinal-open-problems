import CutBounds

namespace AffineWidth

/-- Rooting a ternary branch decomposition at a subdivided edge
gives a binary tree. Every nonroot cluster is an edge cut. We also
include the full cluster, whose width is zero. -/
inductive Tree (V : Type) where
  | leaf : V → Tree V
  | fork : Tree V → Tree V → Tree V

namespace Tree
variable {V W : Type}

def leaves : Tree V → List V
  | .leaf v => [v]
  | .fork t u => leaves t++leaves u

def clusters : Tree V → List (List V)
  | .leaf v => [[v]]
  | .fork t u => leaves (.fork t u)::(clusters t++clusters u)

def bind : Tree V → (V → Tree W) → Tree W
  | .leaf v,f => f v
  | .fork t u,f => .fork (bind t f) (bind u f)

theorem leaves_bind (t : Tree V) (f : V → Tree W) :
    (t.bind f).leaves=t.leaves.flatMap fun v => (f v).leaves := by
  induction t with
  | leaf v => simp [bind,leaves]
  | fork t u ih ih' => simp [bind,leaves,List.flatMap_append,ih,ih']

theorem leaf_cluster (t : Tree V) : t.leaves∈t.clusters := by cases t <;> simp [leaves,clusters]

theorem cluster_sub (t : Tree V) (C : List V) (h : C∈t.clusters) : C⊆t.leaves := by
  induction t with
  | leaf v => simp [clusters] at h; subst C; exact fun _ he => he
  | fork t u ih ih' =>
    simp only [clusters,List.mem_cons,List.mem_append] at h
    rcases h with rfl|h|h
    · exact fun _ he => he
    · exact fun v hv => List.mem_append_left _ (ih h hv)
    · exact fun v hv => List.mem_append_right _ (ih' h hv)

/-- Every cut after leaf substitution is either a whole-cluster lift
or a genuine internal cut of one inserted rooted tree. -/
theorem cluster_bind (t : Tree V) (f : V → Tree W) (C : List W)
    (h : C∈(t.bind f).clusters) :
    (∃ D∈t.clusters,C=D.flatMap (fun v => (f v).leaves)) ∨
      ∃ v∈t.leaves,C∈(f v).clusters := by
  induction t with
  | leaf v => exact .inr ⟨v,by simp [leaves],h⟩
  | fork t u ih ih' =>
    simp only [bind,clusters,List.mem_cons,List.mem_append] at h
    rcases h with h|h|h
    · exact .inl ⟨(Tree.fork t u).leaves,leaf_cluster _,h.trans (leaves_bind (Tree.fork t u) f)⟩
    · rcases ih h with ⟨D,hD,he⟩|⟨v,hv,hC⟩
      · exact .inl ⟨D,by simp [clusters,hD],he⟩
      · exact .inr ⟨v,List.mem_append_left _ hv,hC⟩
    · rcases ih' h with ⟨D,hD,he⟩|⟨v,hv,hC⟩
      · exact .inl ⟨D,by simp [clusters,hD],he⟩
      · exact .inr ⟨v,List.mem_append_right _ hv,hC⟩

/-- A concrete comb construction on any nonempty finite leaf list. -/
def comb (v : V) : List V → Tree V
  | [] => .leaf v
  | w::ws => .fork (.leaf v) (comb w ws)

theorem leaves_comb (v : V) (l : List V) : (comb v l).leaves=v::l := by
  induction l generalizing v with
  | nil => rfl
  | cons w l ih => simp [comb,leaves,ih]

def finiteTree (n : Nat) : Tree (Fin (n+1)) :=
  comb 0 ((List.finRange n).map Fin.succ)

theorem finiteTree_leaves (n : Nat) : (finiteTree n).leaves=List.finRange (n+1) := by
  rw [finiteTree,leaves_comb,List.finRange_succ]

end Tree

def cutOfList {V : Type} [DecidableEq V] (C : List V) : Cut V :=
  fun v => decide (v∈C)

theorem flatMap_leaves_nodup {V W : Type} (l : List V) (f : V → List W)
    (hl : l.Nodup) (hn : ∀ v∈l,(f v).Nodup)
    (hd : ∀ v∈l,∀ u∈l,v≠u → ∀ x∈f v,x∉f u) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have he := List.nodup_cons.mp hl
    apply List.nodup_append.mpr
    refine ⟨hn v (by simp),ih he.2 (fun u hu => hn u (by simp [hu]))
      (fun a ha b hb hne x hx => hd a (by simp [ha]) b (by simp [hb]) hne x hx),?_⟩
    intro x hx y hy hxy
    obtain ⟨u,hu,huy⟩ := List.mem_flatMap.mp hy
    exact hd v (by simp) u (by simp [hu]) (fun e => he.1 (e.symm ▸ hu)) x hx (hxy ▸ huy)

variable {n r s : Nat}

def packetTree (v : Fin n) (p : Fin (r+1)) : Tree (Vertex n (r+1) (s+1)) :=
  (Tree.finiteTree s).bind fun j => .leaf ⟨v,p,j⟩

def cloudTree (v : Fin n) : Tree (Vertex n (r+1) (s+1)) :=
  (Tree.finiteTree r).bind fun p => packetTree (s:=s) v p

theorem packet_leaves (v : Fin n) (p : Fin (r+1)) :
    (packetTree (s:=s) v p).leaves=(List.finRange (s+1)).map fun j => ⟨v,p,j⟩ := by
  rw [packetTree,Tree.leaves_bind,Tree.finiteTree_leaves]
  induction List.finRange (s+1) with
  | nil => rfl
  | cons a l ih =>
    simp only [Tree.leaves] at ih ⊢
    simp [ih]

theorem cloud_leaves (v : Fin n) :
    (cloudTree (r:=r) (s:=s) v).leaves=(List.finRange (r+1)).flatMap
      fun p => (List.finRange (s+1)).map fun j => ⟨v,p,j⟩ := by
  rw [cloudTree,Tree.leaves_bind,Tree.finiteTree_leaves]
  congr 1
  funext p
  exact packet_leaves v p

theorem mem_packet_leaves {v : Fin n} {p : Fin (r+1)} {x : Vertex n (r+1) (s+1)} :
    x∈(packetTree (s:=s) v p).leaves ↔ x.cloud=v ∧ x.packet=p := by
  rw [packet_leaves]
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact ⟨rfl,rfl⟩
  · rintro ⟨hc,hp⟩
    exact List.mem_map.mpr ⟨x.layer,List.mem_finRange _,vertex_ext hc.symm hp.symm rfl⟩

theorem mem_cloud_leaves {v : Fin n} {x : Vertex n (r+1) (s+1)} :
    x∈(cloudTree (r:=r) (s:=s) v).leaves ↔ x.cloud=v := by
  rw [cloud_leaves]
  constructor
  · intro h
    obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    rfl
  · intro h
    exact List.mem_flatMap.mpr ⟨x.packet,List.mem_finRange _,List.mem_map.mpr
      ⟨x.layer,List.mem_finRange _,vertex_ext h.symm rfl rfl⟩⟩

theorem nodup_map_inj_tree {α β : Type} (l : List α) (f : α → β) (h : l.Nodup)
    (hi : ∀ a b,f a=f b → a=b) : (l.map f).Nodup := by
  apply pairwise_map_on f l h
  intro a _ b _ hn he
  exact hn (hi a b he)

theorem packet_leaves_nodup (v : Fin n) (p : Fin (r+1)) :
    (packetTree (s:=s) v p).leaves.Nodup := by
  rw [packet_leaves]
  exact nodup_map_inj_tree _ _ (List.nodup_finRange _) (fun _ _ he => congrArg Vertex.layer he)

theorem cloud_leaves_nodup (v : Fin n) :
    (cloudTree (r:=r) (s:=s) v).leaves.Nodup := by
  rw [cloudTree,Tree.leaves_bind,Tree.finiteTree_leaves]
  apply flatMap_leaves_nodup _ _ (List.nodup_finRange _)
  · exact fun p _ => packet_leaves_nodup v p
  · intro p _ q _ hne x hx hq
    have hp := (mem_packet_leaves.mp hx).2
    have hq' := (mem_packet_leaves.mp hq).2
    exact hne (hp.symm.trans hq')

def ValidTree {V : Type} (t : Tree V) : Prop :=
  t.leaves.Nodup ∧ ∀ v,v∈t.leaves

theorem expand_valid {t : Tree (Fin n)} (h : ValidTree t) :
    ValidTree (t.bind (cloudTree (r:=r) (s:=s))) := by
  unfold ValidTree
  rw [Tree.leaves_bind]
  refine ⟨flatMap_leaves_nodup _ _ h.1 (fun v _ => cloud_leaves_nodup v) ?_,?_⟩
  · intro v _ u _ hne x hx hu
    exact hne ((mem_cloud_leaves.mp hx).symm.trans (mem_cloud_leaves.mp hu))
  · intro x
    exact List.mem_flatMap.mpr ⟨x.cloud,h.2 _,mem_cloud_leaves.mpr rfl⟩

/-- A whole-cluster lift has exactly the intended whole-cloud cut. -/
theorem whole_cluster_cut (D : List (Fin n)) :
    cutOfList (D.flatMap fun v => (cloudTree (r:=r) (s:=s) v).leaves)=
      wholeCut (cutOfList D) := by
  funext x
  have he : x∈D.flatMap (fun v => (cloudTree (r:=r) (s:=s) v).leaves) ↔ x.cloud∈D := by
    constructor
    · intro h
      obtain ⟨v,hv,hx⟩ := List.mem_flatMap.mp h
      exact (mem_cloud_leaves.mp hx).symm ▸ hv
    · intro h
      exact List.mem_flatMap.mpr ⟨x.cloud,h,mem_cloud_leaves.mpr rfl⟩
  simp [cutOfList,wholeCut,he]

/-- Every internal cut of a cloud comb either isolates whole packets
or a subset of one packet, as in the actual upper construction. -/
theorem internal_cut_bound (G : Graph (Fin n)) (k : Nat) (v : Fin n)
    (C : List (Vertex n (r+1) (s+1))) (h : C∈(cloudTree v).clusters) (t : Kind) :
    cloudMeasure G k (cutOfList C) t≤s+1 := by
  obtain ⟨D,hD,he⟩|⟨p,hp,hC⟩ := Tree.cluster_bind (Tree.finiteTree r) (packetTree (s:=s) v) C h
  · apply isolate_packets_measure v
    intro x hx
    have hx' : x∈C := decide_eq_true_eq.mp hx
    rw [he] at hx'
    obtain ⟨p,hp,hxp⟩ := List.mem_flatMap.mp hx'
    obtain ⟨hc,hp'⟩ := mem_packet_leaves.mp hxp
    refine ⟨hc,?_⟩
    intro j
    apply decide_eq_true_eq.mpr
    rw [he]
    exact List.mem_flatMap.mpr ⟨p,hp,mem_packet_leaves.mpr ⟨rfl,hp'⟩⟩
  · apply isolate_packet_measure v p
    intro x hx
    exact mem_packet_leaves.mp (Tree.cluster_sub _ _ hC (decide_eq_true_eq.mp hx))

theorem whole_trivial_zero {G : Graph (Fin n)} {A : Cut (Fin n)}
    (h : ¬NontrivialCut A) (k : Nat) (m : Mode) :
    cloudValue G k (wholeCut (r:=r) (s:=s) A) m=0 := by
  obtain ⟨M,hM,hLen⟩ := (cloudValue_optimal G k (wholeCut (r:=r) (s:=s) A) m).1
  cases M with
  | nil => exact hLen.symm
  | cons e l =>
    have he := hM.1 e (by simp)
    exact False.elim (h ⟨⟨e.1.cloud,he.1⟩,e.2.cloud,he.2.1⟩)

theorem whole_trivial_measure {G : Graph (Fin n)} {A : Cut (Fin n)}
    (h : ¬NontrivialCut A) (k : Nat) (t : Kind) :
    cloudMeasure G k (wholeCut (r:=r) (s:=s) A) t=0 := by
  cases t <;> simp [cloudMeasure,whole_trivial_zero h]

theorem measure_pos_of_edge {G : Graph (Fin n)} {A : Cut (Fin n)}
    (t : Kind) {e : Edge (Fin n)} (he : Cross G A e) : 1≤measure G A t := by
  cases t
  · exact value_pos_of_edge _ he
  · exact Nat.le_min.mpr ⟨value_pos_of_edge _ he,value_pos_of_edge _ he⟩
  · exact Nat.le_trans (value_pos_of_edge upperLeft he) (Nat.le_max_left _ _)
  · exact value_pos_of_edge _ he

theorem singleton_cluster_of_mem {V : Type} (t : Tree V) (v : V)
    (h : v∈t.leaves) : [v]∈t.clusters := by
  induction t with
  | leaf u =>
    have he : v=u := List.mem_singleton.mp h
    subst v
    simp [Tree.clusters]
  | fork t u ih ih' =>
    rcases List.mem_append.mp h with h|h
    · simp [Tree.clusters,ih h]
    · simp [Tree.clusters,ih' h]

/-- The actual bound over all edge clusters of a rooted binary
decomposition, including the harmless full cluster. -/
def TreeBound (G : Graph (Fin n)) (t : Tree (Fin n)) (kind : Kind) (w : Nat) : Prop :=
  ∀ C∈t.clusters,measure G (cutOfList C) kind≤w

def CloudTreeBound (G : Graph (Fin n)) (k : Nat) (t : Tree (Vertex n r s))
    (kind : Kind) (w : Nat) : Prop :=
  ∀ C∈t.clusters,cloudMeasure G k (cutOfList C) kind≤w

theorem nonempty_graph_width_pos {G : Graph (Fin n)} {t : Tree (Fin n)}
    (hvalid : ValidTree t) {kind : Kind} {w : Nat} (hb : TreeBound G t kind w)
    {u v : Fin n} (he : G.adj u v) : 1≤w := by
  have hne : u≠v := fun h => G.loopless u (h.symm ▸ he)
  have hc := singleton_cluster_of_mem t u (hvalid.2 _)
  have hx : Cross G (cutOfList [u]) (u,v) := by
    refine ⟨by simp [cutOfList],by simp [cutOfList,Ne.symm hne],he⟩
  exact Nat.le_trans (measure_pos_of_edge kind hx) (hb [u] hc)

theorem whole_measure_layers {G : Graph (Fin n)} {A : Cut (Fin n)}
    (h : NontrivialCut A) (k l : Nat) (hs : s=k+l) (hr : s≤r) (t : Kind) :
    cloudMeasure G k (wholeCut (r:=r) (s:=s) A) t=k*measure G A t+l := by
  subst s
  exact whole_measure_affine h k l hr t

/-- Full upper-decomposition construction: replace every leaf by the
actual cloud comb and every packet leaf by its actual packet comb.
All internal and whole-cluster cut bounds follow from the finite
matching proofs, not from a presumed optimal decomposition. -/
theorem affine_upper_tree {G : Graph (Fin n)} {t : Tree (Fin n)}
    (hvalid : ValidTree t) (kind : Kind) {w : Nat} (hb : TreeBound G t kind w)
    (hw : 1≤w) (k l : Nat) (hs : s+1=k+l) (hr : s+1≤r+1) :
    ValidTree (t.bind (cloudTree (r:=r) (s:=s))) ∧
      CloudTreeBound G k (t.bind (cloudTree (r:=r) (s:=s))) kind (k*w+l) := by
  classical
  refine ⟨expand_valid hvalid,?_⟩
  intro C hC
  rcases Tree.cluster_bind t (cloudTree (r:=r) (s:=s)) C hC with h|h
  · obtain ⟨D,hD,rfl⟩ := h
    rw [whole_cluster_cut]
    by_cases hnon : NontrivialCut (cutOfList D)
    · rw [whole_measure_layers hnon k l hs hr]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left k (hb D hD)) l
    · rw [whole_trivial_measure hnon k kind]
      exact Nat.zero_le _
  · obtain ⟨v,_,h⟩ := h
    have hbound := internal_cut_bound G k v C h kind
    have hw' := Nat.mul_le_mul_left k hw
    rw [Nat.mul_one] at hw'
    omega

#print axioms expand_valid
#print axioms internal_cut_bound
#print axioms affine_upper_tree
end AffineWidth
