import GraphRepresentation

namespace BranchBurning

structure CoreRep (G : FiniteGraph) (k : Nat) where
  hk : 3≤k
  hT : IsTree G
  hB : Branching G k
  root : Nat
  hr : root∈(coreGraph G k).verts

namespace CoreRep

noncomputable def tree {G : FiniteGraph} {k : Nat} (R : CoreRep G k) : Tree :=
  prefixRepresentation (coreGraph G k) (core_is_tree G k R.hk R.hT R.hB) R.root R.hr

noncomputable def enc {G : FiniteGraph} {k : Nat} (R : CoreRep G k) (v : Nat) : Vertex :=
  code (coreGraph G k) (core_is_tree G k R.hk R.hT R.hB) R.root R.hr v

def dec {G : FiniteGraph} {k : Nat} (R : CoreRep G k) (v : Vertex) : Nat :=
  v.getLastD R.root

theorem enc_mem {G : FiniteGraph} {k : Nat} (R : CoreRep G k) {u : Nat}
    (hu : u∈(coreGraph G k).verts) : R.enc u∈R.tree.verts :=
  List.mem_map.mpr ⟨u,hu,rfl⟩

theorem dec_enc {G : FiniteGraph} {k : Nat} (R : CoreRep G k) {u : Nat}
    (hu : u∈(coreGraph G k).verts) : R.dec (R.enc u)=u :=
  path_endpoint (code_path _ _ _ _ hu)

theorem dec_mem {G : FiniteGraph} {k : Nat} (R : CoreRep G k) {v : Vertex}
    (hv : v∈R.tree.verts) : R.dec v∈(coreGraph G k).verts := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  change R.dec (R.enc u)∈(coreGraph G k).verts
  rw [R.dec_enc hu]
  exact hu

theorem enc_dec {G : FiniteGraph} {k : Nat} (R : CoreRep G k) {v : Vertex}
    (hv : v∈R.tree.verts) : R.enc (R.dec v)=v := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  change R.enc (R.dec (R.enc u))=R.enc u
  rw [R.dec_enc hu]

theorem dec_inj {G : FiniteGraph} {k : Nat} (R : CoreRep G k) {v w : Vertex}
    (hv : v∈R.tree.verts) (hw : w∈R.tree.verts) (h : R.dec v=R.dec w) : v=w :=
  (R.enc_dec hv).symm.trans ((congrArg R.enc h).trans (R.enc_dec hw))

theorem dec_degree {G : FiniteGraph} {k : Nat} (R : CoreRep G k) {v : Vertex}
    (hv : v∈R.tree.verts) : degree R.tree v=graphDegree (coreGraph G k) (R.dec v) := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  change degree R.tree (R.enc u)=graphDegree (coreGraph G k) (R.dec (R.enc u))
  rw [R.dec_enc hu]
  exact code_degree _ _ _ _ hu

theorem degree_bound {G : FiniteGraph} {k : Nat} (R : CoreRep G k) {v : Vertex}
    (hv : v∈R.tree.verts) : degree R.tree v≤k := by
  rw [R.dec_degree hv]
  exact core_deg_bound G k (R.dec_mem hv)

theorem dec_adj {G : FiniteGraph} {k : Nat} (R : CoreRep G k) {v w : Vertex}
    (hv : v∈R.tree.verts) (hw : w∈R.tree.verts) :
    G.edge (R.dec v) (R.dec w) ↔ Adj v w := by
  have he := code_adj (coreGraph G k) (core_is_tree G k R.hk R.hT R.hB)
      R.root R.hr (R.dec_mem hv) (R.dec_mem hw)
  change G.edge (R.dec v) (R.dec w) ↔ Adj (R.enc (R.dec v)) (R.enc (R.dec w)) at he
  rwa [R.enc_dec hv,R.enc_dec hw] at he

noncomputable def decode {G : FiniteGraph} {k : Nat} (R : CoreRep G k) : FullVertex → Nat
  | .core v => R.dec v
  | .leaf v i => (leafList G k (R.dec v)).getD i R.root

theorem leaf_index_bound {G : FiniteGraph} {k : Nat} (R : CoreRep G k) {v : Vertex} {i : Nat}
    (hv : OnFull R.tree k (.leaf v i)) : i<(leafList G k (R.dec v)).length := by
  rw [leafList_length G k _ (R.dec_mem hv.1),←R.dec_degree hv.1]
  exact hv.2

theorem decode_leaf_mem {G : FiniteGraph} {k : Nat} (R : CoreRep G k) {v : Vertex} {i : Nat}
    (hv : OnFull R.tree k (.leaf v i)) :
    R.decode (.leaf v i)∈leafList G k (R.dec v) := by
  have hi := R.leaf_index_bound hv
  simp only [decode,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.getElem_mem hi

theorem decode_mem {G : FiniteGraph} {k : Nat} (R : CoreRep G k) {a : FullVertex}
    (ha : OnFull R.tree k a) : R.decode a∈G.verts := by
  cases a with
  | core v => exact (mem_core.mp (R.dec_mem ha)).1
  | leaf v i => exact (mem_select.mp (R.decode_leaf_mem ha)).1

theorem decode_core_internal {G : FiniteGraph} {k : Nat} (R : CoreRep G k) {v : Vertex}
    (hv : OnFull R.tree k (.core v)) : Internal G k (R.decode (.core v)) :=
  (mem_core.mp (R.dec_mem hv)).2

theorem decode_leaf_noninternal {G : FiniteGraph} {k : Nat} (R : CoreRep G k) {v : Vertex} {i : Nat}
    (hv : OnFull R.tree k (.leaf v i)) : ¬Internal G k (R.decode (.leaf v i)) :=
  (mem_select.mp (R.decode_leaf_mem hv)).2.2

theorem decode_leaf_edge {G : FiniteGraph} {k : Nat} (R : CoreRep G k) {v : Vertex} {i : Nat}
    (hv : OnFull R.tree k (.leaf v i)) :
    G.edge (R.dec v) (R.decode (.leaf v i)) :=
  (mem_select.mp (R.decode_leaf_mem hv)).2.1

theorem decode_leaf_unique_neighbor {G : FiniteGraph} {k : Nat} (R : CoreRep G k)
    {v : Vertex} {i : Nat} (hv : OnFull R.tree k (.leaf v i)) {u : Nat}
    (hu : u∈G.verts) (he : G.edge (R.decode (.leaf v i)) u) : u=R.dec v := by
  have hdeg : graphDegree G (R.decode (.leaf v i))=1 := by
    rcases R.hB _ (R.decode_mem hv) with h | h
    · exact h
    · exact False.elim (R.decode_leaf_noninternal hv h)
  by_cases h : u=R.dec v
  · exact h
  · have := graph_degree_two G hu (mem_core.mp (R.dec_mem hv.1)).1 he
      (G.symm (R.decode_leaf_edge hv)) h
    omega

theorem decode_surj {G : FiniteGraph} {k : Nat} (R : CoreRep G k) {u : Nat}
    (hu : u∈G.verts) : ∃ a, OnFull R.tree k a ∧ R.decode a=u := by
  classical
  by_cases hi : Internal G k u
  · have hc : u∈(coreGraph G k).verts := mem_core.mpr ⟨hu,hi⟩
    exact ⟨.core (R.enc u),R.enc_mem hc,R.dec_enc hc⟩
  · have hd : graphDegree G u=1 := (R.hB u hu).resolve_right hi
    obtain ⟨w,hw,he,_⟩ := leaf_internal_neighbor G k R.hk R.hT R.hB R.root R.hr hu hd
    let v := R.enc w
    have hv : v∈R.tree.verts := R.enc_mem hw
    have hvw : R.dec v=w := R.dec_enc hw
    have hm : u∈leafList G k w := mem_select.mpr ⟨hu,G.symm he,hi⟩
    let i := (leafList G k w).idxOf u
    have hidx : i<(leafList G k w).length := List.idxOf_lt_length_iff.mpr hm
    have hle : i<k-degree R.tree v := by
      rw [R.dec_degree hv,hvw,←leafList_length G k w hw]
      exact hidx
    refine ⟨.leaf v i,⟨hv,hle⟩,?_⟩
    simp only [decode,hvw,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx,Option.getD_some]
    exact List.getElem_idxOf hidx

theorem decode_inj {G : FiniteGraph} {k : Nat} (R : CoreRep G k)
    {a b : FullVertex} (ha : OnFull R.tree k a) (hb : OnFull R.tree k b)
    (h : R.decode a=R.decode b) : a=b := by
  cases a with
  | core v =>
    cases b with
    | core w => exact congrArg FullVertex.core (R.dec_inj ha hb h)
    | leaf w i =>
      exact False.elim (R.decode_leaf_noninternal hb (h ▸ R.decode_core_internal ha))
  | leaf v i =>
    cases b with
    | core w =>
      exact False.elim (R.decode_leaf_noninternal ha (h.symm ▸ R.decode_core_internal hb))
    | leaf w j =>
      have h1 : R.dec v=R.dec w := R.decode_leaf_unique_neighbor hb
        (mem_core.mp (R.dec_mem ha.1)).1 (h ▸ G.symm (R.decode_leaf_edge ha))
      have h2 := R.dec_inj ha.1 hb.1 h1
      subst w
      have hi := R.leaf_index_bound ha
      have hj := R.leaf_index_bound hb
      simp only [decode,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hj,Option.getD_some] at h
      have he := (List.Nodup.getElem_inj (select_nodup G.nodup _)).mp h
      subst j; rfl

theorem decode_adj {G : FiniteGraph} {k : Nat} (R : CoreRep G k)
    {a b : FullVertex} (ha : OnFull R.tree k a) (hb : OnFull R.tree k b) :
    G.edge (R.decode a) (R.decode b) ↔ FullAdj a b := by
  cases a with
  | core v =>
    cases b with
    | core w => exact R.dec_adj ha hb
    | leaf w i =>
      constructor
      · intro he
        exact R.dec_inj ha hb.1 (R.decode_leaf_unique_neighbor hb (R.decode_mem ha) (G.symm he))
      · intro he
        change v=w at he
        subst w
        exact R.decode_leaf_edge hb
  | leaf v i =>
    cases b with
    | core w =>
      constructor
      · intro he
        exact R.dec_inj ha.1 hb (R.decode_leaf_unique_neighbor ha (R.decode_mem hb) he).symm
      · intro he
        change v=w at he
        subst w
        exact G.symm (R.decode_leaf_edge ha)
    | leaf w j =>
      constructor
      · intro he
        have hh := R.decode_leaf_unique_neighbor ha (R.decode_mem hb) he
        exact R.decode_leaf_noninternal hb (hh.symm ▸ (mem_core.mp (R.dec_mem ha.1)).2)
      · exact False.elim

theorem nodup_decode {G : FiniteGraph} {k : Nat} (R : CoreRep G k) :
    ((fullVerts R.tree k).map R.decode).Nodup := by
  apply List.pairwise_map.mpr
  have aux : ∀ L : List FullVertex, L.Nodup → (∀ a∈L, OnFull R.tree k a) →
      List.Pairwise (fun a b => R.decode a≠R.decode b) L := by
    intro L hn hsub
    induction L with
    | nil => exact List.Pairwise.nil
    | cons a L ih =>
      obtain ⟨ha,hL⟩ := List.nodup_cons.mp hn
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih hL (fun v hv => hsub v (by simp [hv]))⟩
      intro b hb he
      exact ha ((R.decode_inj (hsub a (by simp)) (hsub b (by simp [hb])) he).symm ▸ hb)
  exact aux _ (full_nodup R.tree k) (fun a ha => mem_fullVerts.mp ha)

theorem order_eq {G : FiniteGraph} {k : Nat} (R : CoreRep G k) :
    (fullVerts R.tree k).length=G.verts.length := by
  have h1 := R.nodup_decode.length_le_of_subset (l₂ := G.verts)
    (fun v hv => by obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv; exact R.decode_mem (mem_fullVerts.mp ha))
  have h2 := G.nodup.length_le_of_subset (l₂ := (fullVerts R.tree k).map R.decode)
    (fun v hv => by obtain ⟨a,ha,he⟩ := R.decode_surj hv; exact List.mem_map.mpr ⟨a,mem_fullVerts.mpr ha,he⟩)
  simp at h1 h2
  omega

end CoreRep

#print axioms CoreRep.decode_adj
#print axioms CoreRep.order_eq
end BranchBurning
