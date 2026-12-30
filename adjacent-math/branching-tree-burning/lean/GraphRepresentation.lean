import BurningProcess

namespace BranchBurning

structure FiniteGraph where
  verts : List Nat
  nodup : verts.Nodup
  edge : Nat → Nat → Prop
  symm : ∀ {a b}, edge a b → edge b a
  loopless : ∀ a, ¬edge a a

-- Simple paths from r, written as the successive vertices after r.
inductive SimplePath (G : FiniteGraph) (r : Nat) : Vertex → Nat → Prop where
  | nil (hr : r∈G.verts) : SimplePath G r [] r
  | snoc {p u v} (h : SimplePath G r p u) (hn : v∉r::p)
      (hv : v∈G.verts) (he : G.edge u v) : SimplePath G r (p++[v]) v

def IsTree (G : FiniteGraph) : Prop :=
  ∀ r∈G.verts, ∀ v∈G.verts, ∃ p, SimplePath G r p v ∧
    ∀ q, SimplePath G r q v → q=p

theorem path_endpoint {G : FiniteGraph} {r p v} (h : SimplePath G r p v) :
    p.getLastD r=v := by
  cases h
  · rfl
  · exact List.getLastD_concat

theorem path_end_mem {G : FiniteGraph} {r p v} (h : SimplePath G r p v) :
    v∈G.verts := by cases h <;> assumption

theorem path_root_mem {G : FiniteGraph} {r p v} (h : SimplePath G r p v) :
    r∈G.verts := by induction h <;> assumption

theorem path_nodes_mem {G : FiniteGraph} {r p v} (h : SimplePath G r p v) :
    ∀ u∈r::p, u∈G.verts := by
  induction h with
  | nil hr =>
    intro u hu
    have he := List.mem_singleton.mp hu
    exact he ▸ hr
  | @snoc p u v h hn hv he ih =>
    intro x hx
    change x∈(r::p)++[v] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x hx
    · exact (List.mem_singleton.mp hx) ▸ hv

theorem path_end_in_nodes {G : FiniteGraph} {r p v} (h : SimplePath G r p v) :
    v∈r::p := by
  cases h with
  | nil => simp
  | snoc => simp

theorem path_nodup {G : FiniteGraph} {r p v} (h : SimplePath G r p v) : (r::p).Nodup := by
  induction h with
  | nil => simp
  | @snoc p u v h hn hv he ih =>
    change ((r::p)++[v]).Nodup
    exact List.nodup_append.mpr ⟨ih,by simp,fun x hx y hy hxy => hn
      (by exact (hxy.trans (List.mem_singleton.mp hy)) ▸ hx)⟩

theorem path_prefix {G : FiniteGraph} {r p v} (h : SimplePath G r p v)
    {q : Vertex} (hq : Pref q p) : ∃ u, SimplePath G r q u := by
  induction h generalizing q with
  | nil hr =>
    have he : q=[] := List.length_eq_zero_iff.mp (by have := pref_length hq; simpa using this)
    subst q; exact ⟨r,.nil hr⟩
  | @snoc p u v h hn hv he ih =>
    by_cases hlen : q.length=(p++[v]).length
    · have heq := pref_same_length hq hlen
      subst q; exact ⟨v,.snoc h hn hv he⟩
    · rcases pref_compare hq (show Pref p (p++[v]) from ⟨[v],rfl⟩) with hp | hp
      · exact ih hp
      · have h1 := pref_length hp
        have h2 := pref_length hq
        simp at hlen h2
        have heq : p=q := pref_same_length hp (by omega)
        subst q; exact ⟨u,h⟩

theorem path_node_prefix {G : FiniteGraph} {r p v} (h : SimplePath G r p v)
    {u : Nat} (hu : u∈r::p) :
    ∃ q, Pref q p ∧ SimplePath G r q u := by
  induction h with
  | nil hr =>
    have he := List.mem_singleton.mp hu
    subst u
    exact ⟨[],pref_refl _,.nil hr⟩
  | @snoc p x v h hn hv he ih =>
    change u∈(r::p)++[v] at hu
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨q,hq,hp⟩ := ih hu
      exact ⟨q,pref_trans hq ⟨[v],rfl⟩,hp⟩
    · have h0 := List.mem_singleton.mp hu
      subst u
      exact ⟨p++[v],pref_refl _,.snoc h hn hv he⟩

noncomputable def code (G : FiniteGraph) (h : IsTree G) (r : Nat) (hr : r∈G.verts) (v : Nat) : Vertex := by
  classical
  exact if hv : v∈G.verts then Classical.choose (h r hr v hv) else []

theorem code_path (G : FiniteGraph) (h : IsTree G) (r : Nat) (hr : r∈G.verts)
    {v : Nat} (hv : v∈G.verts) : SimplePath G r (code G h r hr v) v := by
  classical
  unfold code
  rw [dite_eq_left hv]
  exact (Classical.choose_spec (h r hr v hv)).1

theorem code_unique (G : FiniteGraph) (h : IsTree G) (r : Nat) (hr : r∈G.verts)
    {v : Nat} {p : Vertex} (hp : SimplePath G r p v) : p=code G h r hr v := by
  classical
  have hv := path_end_mem hp
  unfold code
  rw [dite_eq_left hv]
  exact (Classical.choose_spec (h r hr v hv)).2 p hp

theorem code_inj (G : FiniteGraph) (h : IsTree G) (r : Nat) (hr : r∈G.verts)
    {u v : Nat} (hu : u∈G.verts) (hv : v∈G.verts)
    (he : code G h r hr u=code G h r hr v) : u=v := by
  have h1 := path_endpoint (code_path G h r hr hu)
  have h2 := path_endpoint (code_path G h r hr hv)
  rw [he] at h1
  exact h1.symm.trans h2

theorem code_root (G : FiniteGraph) (h : IsTree G) (r : Nat) (hr : r∈G.verts) :
    code G h r hr r=[] := (code_unique G h r hr (.nil hr)).symm

theorem code_node_pref (G : FiniteGraph) (h : IsTree G) (r : Nat) (hr : r∈G.verts)
    {u v : Nat} (hv : v∈G.verts) (hu : u∈r::code G h r hr v) :
    Pref (code G h r hr u) (code G h r hr v) := by
  obtain ⟨p,hp,hq⟩ := path_node_prefix (code_path G h r hr hv) hu
  rwa [code_unique G h r hr hq] at hp

theorem path_snoc_inv {G : FiniteGraph} {r : Nat} {p : Vertex} {v : Nat}
    (h : SimplePath G r (p++[v]) v) : ∃ u, SimplePath G r p u ∧ G.edge u v := by
  generalize he : p++[v]=q at h
  cases h with
  | nil => simp at he
  | @snoc p' u w hp hn hw hE =>
    have heq := List.append_cancel_right he
    subst p'
    exact ⟨u,hp,hE⟩

theorem code_adj (G : FiniteGraph) (h : IsTree G) (r : Nat) (hr : r∈G.verts)
    {u v : Nat} (hu : u∈G.verts) (hv : v∈G.verts) :
    G.edge u v ↔ Adj (code G h r hr u) (code G h r hr v) := by
  classical
  constructor
  · intro he
    by_cases hn : v∈r::code G h r hr u
    · have hp := code_node_pref G h r hr hu hn
      have hne : u≠v := fun e => G.loopless u (e ▸ he)
      have hlt : (code G h r hr v).length < (code G h r hr u).length := by
        have hlen := pref_length hp
        by_cases hEq : (code G h r hr v).length=(code G h r hr u).length
        · exact False.elim (hne (code_inj G h r hr hu hv (pref_same_length hp hEq).symm))
        · omega
      have hnu : u∉r::code G h r hr v := by
        intro hm
        have hLen := pref_length (code_node_pref G h r hr hv hm)
        omega
      have hq := code_unique G h r hr (.snoc (code_path G h r hr hv) hnu hu (G.symm he))
      exact Or.inr ⟨u,hq.symm⟩
    · have hq := code_unique G h r hr (.snoc (code_path G h r hr hu) hn hv he)
      exact Or.inl ⟨v,hq.symm⟩
  · intro he
    have aux : ∀ {a b} (ha : a∈G.verts) (hb : b∈G.verts),
        (∃ x, code G h r hr b=code G h r hr a++[x]) → G.edge a b := by
      intro a b ha hb hex
      obtain ⟨x,hx⟩ := hex
      have hpb := code_path G h r hr hb
      rw [hx] at hpb
      have hbEnd := path_endpoint hpb
      rw [List.getLastD_concat] at hbEnd
      subst x
      obtain ⟨u,hp,hE⟩ := path_snoc_inv hpb
      have hpCode := code_unique G h r hr hp
      have hui := code_inj G h r hr (path_end_mem hp) ha hpCode.symm
      subst u; exact hE
    rcases he with h1 | h2
    · exact aux hu hv h1
    · exact G.symm (aux hv hu h2)

noncomputable def prefixRepresentation (G : FiniteGraph) (h : IsTree G) (r : Nat)
    (hr : r∈G.verts) : Tree where
  verts := G.verts.map (code G h r hr)
  nodup := by
    apply List.pairwise_map.mpr
    have aux : ∀ L : List Nat, L.Nodup → (∀ v∈L, v∈G.verts) →
        List.Pairwise (fun a b => code G h r hr a ≠ code G h r hr b) L := by
      intro L hn hsub
      induction L with
      | nil => exact List.Pairwise.nil
      | cons a l ih =>
        apply List.pairwise_cons.mpr
        obtain ⟨ha,hl⟩ := List.nodup_cons.mp hn
        refine ⟨?_,ih hl (fun v hv => hsub v (by simp [hv]))⟩
        intro b hb he
        have heq := code_inj G h r hr (hsub a (by simp)) (hsub b (by simp [hb])) he
        exact ha (heq.symm ▸ hb)
    exact aux G.verts G.nodup (fun _ h => h)
  root := List.mem_map.mpr ⟨r,hr,code_root G h r hr⟩
  closed := by
    intro p q hq hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
    obtain ⟨u,hu⟩ := path_prefix (code_path G h r hr hv) hp
    exact List.mem_map.mpr ⟨u,path_end_mem hu,(code_unique G h r hr hu).symm⟩



noncomputable def graphDegree (G : FiniteGraph) (v : Nat) : Nat :=
  (select G.verts (G.edge v)).length

theorem code_degree (G : FiniteGraph) (h : IsTree G) (r : Nat) (hr : r∈G.verts)
    {v : Nat} (hv : v∈G.verts) :
    degree (prefixRepresentation G h r hr) (code G h r hr v)=graphDegree G v := by
  unfold degree graphDegree
  change (select (G.verts.map (code G h r hr)) (Adj (code G h r hr v))).length=_
  rw [select_map,List.length_map,select_congr G.verts _ (G.edge v)
    (fun x hx => (code_adj G h r hr hv hx).symm)]

theorem graph_degree_two (G : FiniteGraph) {v a b : Nat}
    (ha : a∈G.verts) (hb : b∈G.verts) (hea : G.edge v a) (heb : G.edge v b) (hn : a≠b) :
    2≤graphDegree G v := by
  have hh : ([a,b] : List Nat).Nodup := by simp [hn]
  exact hh.length_le_of_subset (fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mem_select.mpr ⟨ha,hea⟩
    · have he := List.mem_singleton.mp hx
      subst x; exact mem_select.mpr ⟨hb,heb⟩)

theorem graph_degree_one_neighbor (G : FiniteGraph) {v : Nat}
    (hd : graphDegree G v=1) : ∃ u∈G.verts, G.edge v u ∧
      ∀ w∈G.verts, G.edge v w → w=u := by
  let L := select G.verts (G.edge v)
  have hl : L.length=1 := hd
  obtain ⟨u,hu⟩ := List.length_eq_one_iff.mp hl
  have hm : u∈L := by rw [hu]; simp
  obtain ⟨huT,huE⟩ := mem_select.mp hm
  refine ⟨u,huT,huE,?_⟩
  intro w hw he
  have hmem : w∈L := mem_select.mpr ⟨hw,he⟩
  rw [hu] at hmem
  exact List.mem_singleton.mp hmem

def Branching (G : FiniteGraph) (k : Nat) : Prop :=
  ∀ v∈G.verts, graphDegree G v=1 ∨ graphDegree G v=k

def Internal (G : FiniteGraph) (k : Nat) (v : Nat) : Prop := graphDegree G v=k

noncomputable def coreGraph (G : FiniteGraph) (k : Nat) : FiniteGraph where
  verts := select G.verts (Internal G k)
  nodup := select_nodup G.nodup _
  edge := G.edge
  symm := G.symm
  loopless := G.loopless

theorem mem_core {G : FiniteGraph} {k v : Nat} :
    v∈(coreGraph G k).verts ↔ v∈G.verts ∧ Internal G k v := mem_select

-- A path between internal nodes cannot have a leaf as an intermediate
-- vertex: the predecessor and successor are distinct neighbors.
theorem predecessor_internal {G : FiniteGraph} {k r u v : Nat} {p : Vertex}
    (_hk : 3≤k) (hB : Branching G k) (hr : Internal G k r)
    (hp : SimplePath G r p u) (hn : v∉r::p) (hv : v∈G.verts) (he : G.edge u v) :
    Internal G k u := by
  cases hp with
  | nil => exact hr
  | @snoc p w u h hn' hu hw =>
    have hmem : w∈r::p := path_end_in_nodes h
    have hne : w≠v := by
      intro h
      subst w
      exact hn (List.mem_cons.mpr (by rcases List.mem_cons.mp hmem with h | h; exact Or.inl h; exact Or.inr (List.mem_append.mpr (Or.inl h))))
    have h2 := graph_degree_two G (path_end_mem h) hv (G.symm hw) he hne
    rcases hB u hu with h1 | h1
    · omega
    · exact h1

theorem core_path {G : FiniteGraph} {k r v : Nat} {p : Vertex}
    (hk : 3≤k) (hB : Branching G k) (hr : Internal G k r)
    (hv : Internal G k v) (h : SimplePath G r p v) :
    SimplePath (coreGraph G k) r p v := by
  induction h with
  | nil hrG => exact .nil (mem_core.mpr ⟨hrG,hr⟩)
  | @snoc p u v hp hn hvG he ih =>
    have hu := predecessor_internal hk hB hr hp hn hvG he
    exact .snoc (ih hu) hn (mem_core.mpr ⟨hvG,hv⟩) he

theorem core_path_lift {G : FiniteGraph} {k r v : Nat} {p : Vertex}
    (h : SimplePath (coreGraph G k) r p v) : SimplePath G r p v := by
  induction h with
  | nil hr => exact .nil (mem_core.mp hr).1
  | snoc hp hn hv he ih => exact .snoc ih hn (mem_core.mp hv).1 he

theorem core_is_tree (G : FiniteGraph) (k : Nat) (hk : 3≤k) (hT : IsTree G)
    (hB : Branching G k) : IsTree (coreGraph G k) := by
  intro r hr v hv
  obtain ⟨p,hp,hu⟩ := hT r (mem_core.mp hr).1 v (mem_core.mp hv).1
  exact ⟨p,core_path hk hB (mem_core.mp hr).2 (mem_core.mp hv).2 hp,
    fun q hq => hu q (core_path_lift hq)⟩

-- Two adjacent leaves form an entire connected component of two vertices.
theorem path_from_two_leaves {G : FiniteGraph} {a b v : Nat} {p : Vertex}
    (ha : a∈G.verts) (hb : b∈G.verts) (he : G.edge a b)
    (hda : graphDegree G a=1) (hdb : graphDegree G b=1)
    (h : SimplePath G a p v) : v=a ∨ v=b := by
  have hna : ∀ x∈G.verts, G.edge a x → x=b := by
    intro x hx hxE
    by_cases h : x=b
    · exact h
    · have := graph_degree_two G hx hb hxE he h
      omega
  have hnb : ∀ x∈G.verts, G.edge b x → x=a := by
    intro x hx hxE
    by_cases h : x=a
    · exact h
    · have := graph_degree_two G hx ha hxE (G.symm he) h
      omega
  induction h with
  | nil => exact Or.inl rfl
  | @snoc p u w hp hn hw hE ih =>
    rcases ih with rfl | rfl
    · exact Or.inr (hna w hw hE)
    · exact False.elim (hn (List.mem_cons.mpr (Or.inl (hnb w hw hE))))

theorem leaf_internal_neighbor (G : FiniteGraph) (k : Nat) (hk : 3≤k)
    (hT : IsTree G) (hB : Branching G k) (r : Nat) (hr : r∈(coreGraph G k).verts)
    {v : Nat} (hv : v∈G.verts) (hvd : graphDegree G v=1) :
    ∃ u∈(coreGraph G k).verts, G.edge v u ∧
      ∀ w∈G.verts, G.edge v w → w=u := by
  obtain ⟨u,hu,he,huniq⟩ := graph_degree_one_neighbor G hvd
  rcases hB u hu with h1 | h1
  · obtain ⟨p,hp,_⟩ := hT v hv r (mem_core.mp hr).1
    rcases path_from_two_leaves hv hu he hvd h1 hp with heq | heq
    · subst r
      have h2 := (mem_core.mp hr).2
      unfold Internal at h2
      omega
    · subst r
      have h2 := (mem_core.mp hr).2
      unfold Internal at h2
      omega
  · exact ⟨u,mem_core.mpr ⟨hu,h1⟩,he,huniq⟩

noncomputable def leafList (G : FiniteGraph) (k u : Nat) : List Nat :=
  select G.verts (fun v => G.edge u v ∧ ¬Internal G k v)

theorem core_degree_split (G : FiniteGraph) (k : Nat) (u : Nat) :
    graphDegree (coreGraph G k) u+(leafList G k u).length=graphDegree G u := by
  have h := select_partition (select G.verts (G.edge u)) (Internal G k)
  rw [select_select,select_select] at h
  unfold graphDegree coreGraph leafList
  simp only [select_select]
  rw [select_congr G.verts _ (fun v => G.edge u v ∧ Internal G k v)
    (fun v _ => and_comm)]
  exact h

theorem leafList_length (G : FiniteGraph) (k u : Nat) (hu : u∈(coreGraph G k).verts) :
    (leafList G k u).length=k-graphDegree (coreGraph G k) u := by
  have h := core_degree_split G k u
  have h2 : graphDegree G u=k := (mem_core.mp hu).2
  omega

theorem core_deg_bound (G : FiniteGraph) (k : Nat) {u : Nat} (hu : u∈(coreGraph G k).verts) :
    graphDegree (coreGraph G k) u≤k := by
  have h := core_degree_split G k u
  have h2 : graphDegree G u=k := (mem_core.mp hu).2
  omega

#print axioms core_is_tree
#print axioms leafList_length
end BranchBurning
