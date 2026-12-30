import LabelledGraph

namespace BranchBurning

namespace CoreRep

noncomputable def encode {G : FiniteGraph} {k : Nat} (R : CoreRep G k) (u : Nat) : FullVertex := by
  classical
  exact if hu : u∈G.verts then Classical.choose (R.decode_surj hu) else .core []

theorem encode_on {G : FiniteGraph} {k : Nat} (R : CoreRep G k) {u : Nat}
    (hu : u∈G.verts) : OnFull R.tree k (R.encode u) := by
  classical
  rw [encode,dite_eq_left hu]
  exact (Classical.choose_spec (R.decode_surj hu)).1

theorem decode_encode {G : FiniteGraph} {k : Nat} (R : CoreRep G k) {u : Nat}
    (hu : u∈G.verts) : R.decode (R.encode u)=u := by
  classical
  rw [encode,dite_eq_left hu]
  exact (Classical.choose_spec (R.decode_surj hu)).2

theorem encode_decode {G : FiniteGraph} {k : Nat} (R : CoreRep G k) {a : FullVertex}
    (ha : OnFull R.tree k a) : R.encode (R.decode a)=a :=
  R.decode_inj (R.encode_on (R.decode_mem ha)) ha (R.decode_encode (R.decode_mem ha))

theorem encode_adj {G : FiniteGraph} {k : Nat} (R : CoreRep G k) {u v : Nat}
    (hu : u∈G.verts) (hv : v∈G.verts) :
    G.edge u v ↔ FullAdj (R.encode u) (R.encode v) := by
  have he := R.decode_adj (R.encode_on hu) (R.encode_on hv)
  rwa [R.decode_encode hu,R.decode_encode hv] at he

end CoreRep

theorem graph_walk_to_full {G : FiniteGraph} {T : Tree} {k : Nat} (f : Nat → FullVertex)
    (hf : ∀ u∈G.verts, OnFull T k (f u))
    (hE : ∀ u∈G.verts, ∀ v∈G.verts, G.edge u v → FullAdj (f u) (f v))
    {u v n : Nat} (h : GraphWalk G u v n) : FullWalk T k (f u) (f v) n := by
  induction h with
  | nil hu => exact .nil (hf _ hu)
  | @snoc w v n h hv he ih =>
    have hw := graph_walk_end h
    have h1 : FullWalk T k (f w) (f v) 1 := .step (hf _ hw) (hE w hw v hv he) (.nil (hf _ hv))
    exact fullWalk_concat ih h1

theorem full_walk_to_graph {G : FiniteGraph} {T : Tree} {k : Nat} (f : FullVertex → Nat)
    (hf : ∀ a, OnFull T k a → f a∈G.verts)
    (hE : ∀ a, OnFull T k a → ∀ b, OnFull T k b → FullAdj a b → G.edge (f a) (f b))
    {a b : FullVertex} {n : Nat} (h : FullWalk T k a b n) : GraphWalk G (f a) (f b) n := by
  induction h with
  | nil ha => exact .nil (hf _ ha)
  | @step a b c n ha he h ih =>
    exact graphWalk_prepend (hf _ ha) (hE a ha b (fullWalk_start h) he) ih

def GraphFinal (G : FiniteGraph) (P : List (Nat × Nat)) (v : Nat) : Prop :=
    ∃ b∈P, ∃ n≤b.2, GraphWalk G b.1 v n

def GraphBefore (G : FiniteGraph) (P : List (Nat × Nat)) (r v : Nat) : Prop :=
    ∃ b∈P, ∃ n, n+r+1≤b.2 ∧ GraphWalk G b.1 v n

def GraphCover (G : FiniteGraph) (S : List (Nat × Nat)) (t : Nat) : Prop :=
    (∀ b∈S, b.1∈G.verts) ∧ (S.map Prod.snd).Perm (List.range t) ∧
    ∀ v∈G.verts, GraphFinal G S v

-- Actual chronological rounds on a finite unweighted graph, expressed
-- using propagation by graph walks rather than a supplied metric.
inductive GraphLegal (G : FiniteGraph) : Nat → List (Nat × Nat) → Prop where
  | done {P} (h : ∀ v∈G.verts, GraphFinal G P v) : GraphLegal G 0 P
  | ignite {r P c} (hc : c∈G.verts) (hn : ¬GraphBefore G P r c)
      (h : GraphLegal G r ((c,r)::P)) : GraphLegal G (r+1) P
  | stop {r P} (h : ∀ v∈G.verts, GraphBefore G P r v) : GraphLegal G (r+1) P

-- Transfer a graph run to a full-vertex run under an edge-preserving
-- bijection. The two maps also preserve all finite walk lengths.
theorem graph_run_to_full {G : FiniteGraph} {T : Tree} {k t : Nat}
    (f : Nat → FullVertex) (g : FullVertex → Nat)
    (hf : ∀ u∈G.verts, OnFull T k (f u))
    (hg : ∀ a, OnFull T k a → g a∈G.verts)
    (hgf : ∀ u∈G.verts, g (f u)=u)
    (hfg : ∀ a, OnFull T k a → f (g a)=a)
    (hE : ∀ u∈G.verts, ∀ v∈G.verts, G.edge u v → FullAdj (f u) (f v))
    (hE' : ∀ a, OnFull T k a → ∀ b, OnFull T k b → FullAdj a b → G.edge (g a) (g b))
    {P : List (Nat × Nat)} (hp : ∀ b∈P, b.1∈G.verts) (h : GraphLegal G t P) :
    LegalRun T k t (P.map (fun b => (f b.1,b.2))) := by
  have hprop : ∀ P : List (Nat × Nat), (∀ b∈P, b.1∈G.verts) →
      ∀ a, OnFull T k a → ∀ r,
      GraphBefore G P r (g a) ↔ Before (P.map (fun b => (f b.1,b.2))) r a := by
    intro P hP a ha r
    constructor
    · rintro ⟨b,hb,n,hn,hw⟩
      have H := graph_walk_to_full f hf hE hw
      rw [hfg a ha] at H
      have hd := fullWalk_lower H
      exact ⟨(f b.1,b.2),List.mem_map.mpr ⟨b,hb,rfl⟩,by dsimp; omega⟩
    · rintro ⟨b,hb,hd⟩
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
      have H := full_walk_to_graph g hg hE' (fullWalk_shortest T k (hf c.1 (hP c hc)) ha)
      rw [hgf c.1 (hP c hc)] at H
      exact ⟨c,hc,_,hd,H⟩
  induction h with
  | done hc =>
    apply LegalRun.done
    intro a ha
    obtain ⟨b,hb,n,hn,hw⟩ := hc (g a) (hg a ha)
    have H := graph_walk_to_full f hf hE hw
    rw [hfg a ha] at H
    exact ⟨(f b.1,b.2),List.mem_map.mpr ⟨b,hb,rfl⟩,Nat.le_trans (fullWalk_lower H) hn⟩
  | @ignite r P c hc hn h ih =>
    have ha := hf c hc
    have hnot : ¬Before (P.map (fun b => (f b.1,b.2))) r (f c) := by
      intro hB
      have he := (hprop P hp (f c) ha r).mpr hB
      rw [hgf c hc] at he
      exact hn he
    apply LegalRun.ignite ha hnot
    exact ih (fun b hb => by rcases List.mem_cons.mp hb with rfl | hb; exact hc; exact hp b hb)
  | @stop r P h =>
    apply LegalRun.stop
    intro a ha
    exact (hprop P hp a ha r).mp (h (g a) (hg a ha))

theorem full_run_to_graph {G : FiniteGraph} {T : Tree} {k t : Nat}
    (f : Nat → FullVertex) (g : FullVertex → Nat)
    (hf : ∀ u∈G.verts, OnFull T k (f u))
    (hg : ∀ a, OnFull T k a → g a∈G.verts)
    (hgf : ∀ u∈G.verts, g (f u)=u)
    (hfg : ∀ a, OnFull T k a → f (g a)=a)
    (hE : ∀ u∈G.verts, ∀ v∈G.verts, G.edge u v → FullAdj (f u) (f v))
    (hE' : ∀ a, OnFull T k a → ∀ b, OnFull T k b → FullAdj a b → G.edge (g a) (g b))
    {P : List (FullVertex × Nat)} (hp : ∀ b∈P, OnFull T k b.1) (h : LegalRun T k t P) :
    GraphLegal G t (P.map (fun b => (g b.1,b.2))) := by
  have hprop : ∀ P : List (FullVertex × Nat), (∀ b∈P, OnFull T k b.1) →
      ∀ v∈G.verts, ∀ r,
      Before P r (f v) ↔ GraphBefore G (P.map (fun b => (g b.1,b.2))) r v := by
    intro P hP v hv r
    constructor
    · rintro ⟨b,hb,hd⟩
      have H := full_walk_to_graph g hg hE' (fullWalk_shortest T k (hP b hb) (hf v hv))
      rw [hgf v hv] at H
      exact ⟨(g b.1,b.2),List.mem_map.mpr ⟨b,hb,rfl⟩,_,hd,H⟩
    · rintro ⟨b,hb,n,hn,hw⟩
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
      have H := graph_walk_to_full f hf hE hw
      rw [hfg c.1 (hP c hc)] at H
      have hd := fullWalk_lower H
      exact ⟨c,hc,by dsimp at hn; omega⟩
  induction h with
  | done hc =>
    apply GraphLegal.done
    intro v hv
    obtain ⟨b,hb,hd⟩ := hc (f v) (hf v hv)
    have H := full_walk_to_graph g hg hE' (fullWalk_shortest T k (hp b hb) (hf v hv))
    rw [hgf v hv] at H
    exact ⟨(g b.1,b.2),List.mem_map.mpr ⟨b,hb,rfl⟩,_,hd,H⟩
  | @ignite r P c hc hn h ih =>
    have hv := hg c hc
    have hnot : ¬GraphBefore G (P.map (fun b => (g b.1,b.2))) r (g c) := by
      intro hB
      have hC := (hprop P hp (g c) hv r).mpr hB
      rw [hfg c hc] at hC
      exact hn hC
    apply GraphLegal.ignite hv hnot
    exact ih (fun b hb => by rcases List.mem_cons.mp hb with rfl | hb; exact hc; exact hp b hb)
  | @stop r P h =>
    apply GraphLegal.stop
    intro v hv
    exact (hprop P hp v hv r).mp (h (f v) (hf v hv))

theorem internal_exists_of_large (G : FiniteGraph) (k : Nat) (hT : IsTree G)
    (hB : Branching G k) (hlen : 2<G.verts.length) :
    ∃ r, r∈(coreGraph G k).verts := by
  classical
  by_cases h : ∃ r, r∈(coreGraph G k).verts
  · exact h
  · have hall : ∀ v∈G.verts, graphDegree G v=1 := by
      intro v hv
      rcases hB v hv with hh | hh
      · exact hh
      · exact False.elim (h ⟨v,mem_core.mpr ⟨hv,hh⟩⟩)
    have hex : ∃ a∈G.verts, True := by
      cases he : G.verts with
      | nil => rw [he] at hlen; simp at hlen
      | cons a l => exact ⟨a,by simp,trivial⟩
    obtain ⟨a,ha,_⟩ := hex
    obtain ⟨b,hb,hab,_⟩ := graph_degree_one_neighbor G (hall a ha)
    have hsub : ∀ v∈G.verts, v∈([a,b] : List Nat) := by
      intro v hv
      obtain ⟨p,hp,_⟩ := hT a ha v hv
      rcases path_from_two_leaves ha hb hab (hall a ha) (hall b hb) hp with rfl | rfl <;> simp
    have hh := G.nodup.length_le_of_subset hsub
    simp at hh; omega

theorem general_burning_upper (G : FiniteGraph) (k t : Nat) (hk : 3≤k) (ht : 2≤t)
    (hT : IsTree G) (hB : Branching G k) (h : GraphLegal G t []) :
    G.verts.length≤(k-1)*maxCore k t+2 := by
  classical
  by_cases hlen : 2<G.verts.length
  · obtain ⟨r,hr⟩ := internal_exists_of_large G k hT hB hlen
    let R : CoreRep G k := ⟨hk,hT,hB,r,hr⟩
    have hrun : LegalRun R.tree k t [] := graph_run_to_full R.encode R.decode
      (fun _ h => R.encode_on h) (fun _ h => R.decode_mem h) (fun _ h => R.decode_encode h) (fun _ h => R.encode_decode h)
      (fun u hu v hv => (R.encode_adj hu hv).mp)
      (fun a ha b hb => (R.decode_adj ha hb).mpr) (by simp) h
    obtain ⟨S,hS,hrS⟩ := legal_to_cover hrun
    rw [←R.order_eq]
    exact full_burning_order_upper R.tree k t hk ht (fun v hv => R.degree_bound hv) S hS hrS
  · omega

theorem labelled_legal (T : Tree) (k t : Nat) (h : LegalRun T k t []) :
    GraphLegal (labelledGraph T k) t [] :=
  full_run_to_graph (labelledDecode T k) (labelledEncode T k)
    (fun _ h => labelled_decode_on h) (fun _ h => labelled_encode_mem h)
    (fun _ h => labelled_encode_decode h) (fun _ h => labelled_decode_encode h)
    (fun _ _ _ _ h => h.2.2)
    (fun _ ha _ hb => (labelled_adj ha hb).mpr) (by simp) h

-- Full graph-theoretic minimum-size criterion, not tied to the
-- explicit prefix representation used for constructing the witnesses.
theorem general_burning_order_iff (k t m : Nat) (hk : 3≤k) (ht : 2≤t) (hm : 1≤m) :
    (∃ G : FiniteGraph, IsTree G ∧ Branching G k ∧
      G.verts.length=(k-1)*m+2 ∧ GraphLegal G t []) ↔ m≤maxCore k t := by
  constructor
  · rintro ⟨G,hT,hB,ho,h⟩
    have hU := general_burning_upper G k t hk ht hT hB h
    rw [ho] at hU
    have hm' : (k-1)*m≤(k-1)*maxCore k t := by omega
    exact Nat.le_of_mul_le_mul_left hm' (by omega)
  · intro h
    obtain ⟨T,ho,hd,hr⟩ := (legal_burning_size_iff k t m hk ht hm).mpr h
    exact ⟨labelledGraph T k,labelled_tree T k,labelled_branching T k hd,
      by rw [labelled_order,full_order T k (by omega) hd,ho],labelled_legal T k t hr⟩

#print axioms general_burning_order_iff
end BranchBurning
