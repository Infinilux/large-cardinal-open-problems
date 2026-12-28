import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Extreme wild numbers of finite edge-coloured graphs

Anders–Foster-Greenwood–Garcia–Krawzik, arXiv:2508.06711, Questions 7.1–7.2.
A colour class and a wild subset of the edges are represented by actual
spanning `SimpleGraph` subgraphs. A used-colour family partitions the
edge set; it is not a family of disjoint vertex sets.
-/

namespace WildNumber
open SimpleGraph Set
open scoped Classical
noncomputable section

variable {V : Type*} {ι : Type*}

/-- An edge colouring given by its nonempty, pairwise disjoint edge
classes, which cover all edges. These are the fibres of a surjection from
the edge set to the set of used colours. -/
structure EdgeColoring (G : SimpleGraph V) (ι : Type*) where
  color : ι → SimpleGraph V
  le (i : ι) : color i ≤ G
  used (i : ι) : (color i).edgeSet.Nonempty
  disjoint : Pairwise (fun i j => Disjoint (color i).edgeSet (color j).edgeSet)
  cover (e : Sym2 V) : e ∈ G.edgeSet → ∃ i, e ∈ (color i).edgeSet

def Wild {G : SimpleGraph V} (c : EdgeColoring G ι) (W : SimpleGraph V) : Prop :=
  W ≤ G ∧ ∀ i, (c.color i ⊔ W).Connected

theorem wild_full {G : SimpleGraph V} (hG : G.Connected) (c : EdgeColoring G ι) : Wild c G :=
  ⟨le_rfl,fun _ => Connected.mono le_sup_right hG⟩

theorem wild_exists_num {G : SimpleGraph V} (hG : G.Connected) (c : EdgeColoring G ι) :
    ∃ n : ℕ, ∃ W : SimpleGraph V, Wild c W ∧ W.edgeSet.ncard = n :=
  ⟨G.edgeSet.ncard,G,wild_full hG c,rfl⟩

/-- The least actual cardinality of a colour-connecting edge set. -/
def wld {G : SimpleGraph V} (hG : G.Connected) (c : EdgeColoring G ι) : ℕ :=
  Nat.find (wild_exists_num hG c)

theorem wld_exists {G : SimpleGraph V} (hG : G.Connected) (c : EdgeColoring G ι) :
    ∃ W, Wild c W ∧ W.edgeSet.ncard = wld hG c := Nat.find_spec (wild_exists_num hG c)

theorem wld_le {G : SimpleGraph V} (hG : G.Connected) (c : EdgeColoring G ι)
    {W : SimpleGraph V} (hW : Wild c W) : wld hG c ≤ W.edgeSet.ncard :=
  Nat.find_min' (wild_exists_num hG c) ⟨W,hW,rfl⟩

/-- If every edge of H is already reachable in K, every H-walk is also
reachable in K. This applies in particular to spanning forests. -/
theorem reachable_of_adj_reachable {H K : SimpleGraph V}
    (h : ∀ x y, H.Adj x y → K.Reachable x y) {x y : V} (hr : H.Reachable x y) : K.Reachable x y := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact Reachable.rfl
  | cons ha p ih => exact (h _ _ ha).trans ih

theorem sup_reachable_of_left {F H C : SimpleGraph V}
    (h : ∀ x y, H.Reachable x y → F.Reachable x y) {x y : V}
    (hr : (C ⊔ H).Reachable x y) : (C ⊔ F).Reachable x y := by
  apply reachable_of_adj_reachable _ hr
  intro x y ha
  rcases (sup_adj C H x y).mp ha with hC|hH
  · exact hC.reachable.mono le_sup_left
  · exact (h _ _ hH.reachable).mono le_sup_right

theorem wild_spanning_forest {G : SimpleGraph V} (c : EdgeColoring G ι)
    {W : SimpleGraph V} (hW : Wild c W) :
    ∃ F ≤ W, F.IsAcyclic ∧ Wild c F ∧ F.Reachable = W.Reachable := by
  obtain ⟨F,hFW,hF,hreach⟩ := W.exists_isAcyclic_reachable_eq_le
  refine ⟨F,hFW,hF,⟨hFW.trans hW.1,?_⟩,hreach⟩
  intro i
  have := (hW.2 i).nonempty
  exact ⟨fun x y => sup_reachable_of_left (fun a b h => by rwa [hreach])
    ((hW.2 i).preconnected x y)⟩

theorem wld_min_forest {G : SimpleGraph V} (hG : G.Connected) (c : EdgeColoring G ι) [Finite V] :
    ∃ F, F.IsAcyclic ∧ Wild c F ∧ F.edgeSet.ncard = wld hG c := by
  obtain ⟨W,hW,hn⟩ := wld_exists hG c
  obtain ⟨F,hFW,hF,hWF,_⟩ := wild_spanning_forest c hW
  refine ⟨F,hF,hWF,le_antisymm ?_ (wld_le hG c hWF)⟩
  rw [← hn]
  exact Set.ncard_mono (edgeSet_mono hFW)

theorem wld_upper {G : SimpleGraph V} (hG : G.Connected) (c : EdgeColoring G ι) [Finite V] :
    wld hG c ≤ Nat.card V - 1 := by
  obtain ⟨T,hT,hTree⟩ := hG.exists_isTree_le
  have hw : Wild c T := ⟨hT,fun i => Connected.mono le_sup_right hTree.connected⟩
  have he := hTree.ncard_edgeSet_add_one
  have hle := wld_le hG c hw
  omega

theorem wld_zero {G : SimpleGraph V} (hG : G.Connected) (c : EdgeColoring G ι) [Finite V] :
    wld hG c = 0 ↔ ∀ i, (c.color i).Connected := by
  constructor
  · intro h
    obtain ⟨W,hW,he⟩ := wld_exists hG c
    rw [h,Set.ncard_eq_zero] at he
    have hW' : W = ⊥ := edgeSet_inj.mp (he.trans edgeSet_bot.symm)
    simpa [hW'] using hW.2
  · intro h
    have hw : Wild c ⊥ := ⟨bot_le,by simpa using h⟩
    have hle := wld_le hG c hw
    simpa using hle

/-- There are exactly two components when they are distinct and exhaust
all vertices. -/
theorem two_components_of_cover (H : SimpleGraph V) (u v : V)
    (hne : ¬ H.Reachable u v) (hcover : ∀ x, H.Reachable x u ∨ H.Reachable x v) :
    Nat.card H.ConnectedComponent = 2 := by
  apply Nat.card_eq_two_iff.mpr
  refine ⟨H.connectedComponentMk u,H.connectedComponentMk v,fun h => hne (ConnectedComponent.exact h),?_⟩
  ext C
  induction C using ConnectedComponent.ind with
  | h x =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_univ,iff_true,ConnectedComponent.eq]
    exact hcover x

theorem two_components_cover {H : SimpleGraph V} {u v : V}
    (hcard : Nat.card H.ConnectedComponent = 2) (hne : ¬ H.Reachable u v) :
    ∀ x, H.Reachable x u ∨ H.Reachable x v := by
  obtain ⟨C,D,hCD,hpair⟩ := Nat.card_eq_two_iff.mp hcard
  have hh (x : V) : H.connectedComponentMk x = C ∨ H.connectedComponentMk x = D := by
    have hmem : H.connectedComponentMk x ∈ ({C,D} : Set H.ConnectedComponent) := by rw [hpair]; trivial
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hmem
  intro x
  have huv : H.connectedComponentMk u ≠ H.connectedComponentMk v := fun h => hne (ConnectedComponent.exact h)
  have he : H.connectedComponentMk x = H.connectedComponentMk u ∨
      H.connectedComponentMk x = H.connectedComponentMk v := by
    rcases hh u with hu|hu <;> rcases hh v with hv|hv <;> rcases hh x with hx|hx <;> aesop
  exact he.imp ConnectedComponent.exact ConnectedComponent.exact

theorem walk_property {K : SimpleGraph V} (P : V → Prop)
    (h : ∀ x y, K.Adj x y → P y → P x) {x y : V} (p : K.Walk x y) : P y → P x := by
  induction p with
  | nil => exact id
  | cons ha p ih => exact fun hy => h _ _ ha (ih hy)

/-- A graph made connected by one edge was either already connected, or
had two distinct components covering the endpoints. -/
theorem connected_sup_edge_iff {H : SimpleGraph V} {u v : V} (hne : u ≠ v) :
    (H ⊔ edge u v).Connected ↔ H.Connected ∨
      (Nat.card H.ConnectedComponent = 2 ∧ ¬ H.Reachable u v) := by
  constructor
  · intro h
    have hcover (x : V) : H.Reachable x u ∨ H.Reachable x v := by
      obtain ⟨p⟩ := h.preconnected x u
      apply walk_property (fun x => H.Reachable x u ∨ H.Reachable x v) ?_ p (Or.inl Reachable.rfl)
      intro x y ha ih
      rcases (sup_adj H (edge u v) x y).mp ha with hH|hE
      · exact ih.imp (hH.reachable.trans) (hH.reachable.trans)
      · rcases (edge_adj _ _ _ _).mp hE with ⟨(⟨rfl,_⟩|⟨rfl,_⟩),_⟩
        · exact Or.inl Reachable.rfl
        · exact Or.inr Reachable.rfl
    by_cases hu : H.Reachable u v
    · left
      have := h.nonempty
      refine ⟨fun x y => ?_⟩
      have hr (x : V) : H.Reachable x u := (hcover x).elim id (fun h => h.trans hu.symm)
      exact (hr x).trans (hr y).symm
    · exact Or.inr ⟨two_components_of_cover H u v hu hcover,hu⟩
  · rintro (h|⟨hcard,hu⟩)
    · exact Connected.mono le_sup_left h
    · have : Nonempty V := ⟨u⟩
      refine ⟨fun x y => ?_⟩
      have huv : (H ⊔ edge u v).Reachable v u :=
        (show (edge u v).Adj v u from (edge_adj _ _ _ _).mpr ⟨Or.inr ⟨rfl,rfl⟩,hne.symm⟩).reachable.mono le_sup_right
      have hr (x : V) : (H ⊔ edge u v).Reachable x u :=
        (two_components_cover hcard hu x).elim (fun h => h.mono le_sup_left)
          (fun h => (h.mono le_sup_left).trans huv)
      exact (hr x).trans (hr y).symm

/-- Q7.1 first extreme. All disconnected colour graphs have two components
and one common graph edge crosses every one of their component cuts. -/
theorem wild_one_iff {G : SimpleGraph V} (hG : G.Connected) (c : EdgeColoring G ι) [Finite V] :
    wld hG c = 1 ↔
      (∃ i, ¬ (c.color i).Connected) ∧ ∃ u v, G.Adj u v ∧
        ∀ i, (c.color i).Connected ∨
          (Nat.card (c.color i).ConnectedComponent = 2 ∧ ¬ (c.color i).Reachable u v) := by
  constructor
  · intro h
    have hn : ¬ ∀ i, (c.color i).Connected := by
      intro hc
      have hz := (wld_zero hG c).mpr hc
      omega
    push Not at hn
    obtain ⟨W,hW,he⟩ := wld_exists hG c
    rw [h,Set.ncard_eq_one] at he
    obtain ⟨e,he⟩ := he
    obtain ⟨u,v⟩ := e
    have hWuv : W.Adj u v := by
      change s(u,v) ∈ W.edgeSet
      rw [he]
      exact Set.mem_singleton _
    have hne := hWuv.ne
    have he' : W = edge u v := edgeSet_inj.mp (he.trans (edgeSet_edge_of_ne hne).symm)
    refine ⟨hn,u,v,hW.1 hWuv,fun i => (connected_sup_edge_iff hne).mp ?_⟩
    rw [← he']
    exact hW.2 i
  · rintro ⟨⟨i,hi⟩,u,v,huv,h⟩
    have hW : Wild c (edge u v) :=
      ⟨(edge_le_iff G).mpr (Or.inr huv),fun i => (connected_sup_edge_iff huv.ne).mpr (h i)⟩
    have hle := wld_le hG c hW
    rw [edgeSet_edge_of_ne huv.ne,Set.ncard_singleton] at hle
    have hn : wld hG c ≠ 0 := fun hz => hi ((wld_zero hG c).mp hz i)
    omega

/-- Retain exactly the graph edges whose endpoints belong to the same
side of a specified cut. -/
def withinGraph (G : SimpleGraph V) (A : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ A ↔ y ∈ A)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

theorem within_le (G : SimpleGraph V) (A : Set V) : withinGraph G A ≤ G := fun _ _ h => h.1

theorem reachable_preserves {H : SimpleGraph V} (P : V → Prop)
    (h : ∀ x y, H.Adj x y → (P x ↔ P y)) {x y : V} (hr : H.Reachable x y) : P x ↔ P y := by
  exact ⟨walk_property P (fun x y ha => (h x y ha).mpr) hr.symm.some,
    walk_property P (fun x y ha => (h x y ha).mpr) hr.some⟩

/-- A path through a connected induced side is a path within the cut graph. -/
theorem within_reachable_iff (G : SimpleGraph V) (A : Set V)
    (hA : (G.induce A).Connected) (hAc : (G.induce Aᶜ).Connected) (x y : V) :
    (withinGraph G A).Reachable x y ↔ (x ∈ A ↔ y ∈ A) := by
  constructor
  · exact reachable_preserves (H := withinGraph G A) (· ∈ A) (fun _ _ h => h.2)
  · intro h
    by_cases hx : x ∈ A
    · let f : G.induce A →g withinGraph G A := {
        toFun := Subtype.val
        map_rel' := fun {u v} ha => ⟨ha,⟨fun _ => v.2,fun _ => u.2⟩⟩ }
      exact (hA.preconnected ⟨x,hx⟩ ⟨y,h.mp hx⟩).map f
    · let f : G.induce Aᶜ →g withinGraph G A := {
        toFun := Subtype.val
        map_rel' := fun {u v} ha => ⟨ha,⟨fun hu => False.elim (u.2 hu),fun hv => False.elim (v.2 hv)⟩⟩ }
      exact (hAc.preconnected ⟨x,hx⟩ ⟨y,fun hy => hx (h.mpr hy)⟩).map f

/-- Every connected graph has an edge crossing every nontrivial cut. -/
theorem connected_crosses (H : SimpleGraph V) (hH : H.Connected) (A : Set V)
    (ha : A.Nonempty) (hc : Aᶜ.Nonempty) : ∃ x ∈ A, ∃ y ∉ A, H.Adj x y := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hc
  by_contra! hn
  have hp : ∀ x y, H.Adj x y → (x ∈ A ↔ y ∈ A) := by
    intro u v huv
    exact ⟨fun hu => by_contra (fun hv => hn u hu v hv huv),
      fun hv => by_contra (fun hu => hn v hv u hu huv.symm)⟩
  exact hy ((reachable_preserves (· ∈ A) hp (hH.preconnected x y)).mp hx)

/-- A rainbow bond is precisely a nontrivial cut with both induced sides
connected and at least one edge of every used colour crossing it. -/
def RainbowBond {G : SimpleGraph V} (c : EdgeColoring G ι) : Prop :=
    ∃ A : Set V, A.Nonempty ∧ Aᶜ.Nonempty ∧ (G.induce A).Connected ∧
      (G.induce Aᶜ).Connected ∧ ∀ i, ∃ x ∈ A, ∃ y ∉ A, (c.color i).Adj x y

/-- A rainbow bond provides a wild forest with exactly |V|-2 edges. -/
theorem rainbow_bond_small {G : SimpleGraph V} (hG : G.Connected) (c : EdgeColoring G ι)
    [Finite V] (hc : RainbowBond c) : wld hG c + 2 ≤ Nat.card V := by
  obtain ⟨A,ha,hac,hA,hAc,hcross⟩ := hc
  let H := withinGraph G A
  obtain ⟨F,hFH,hF,hreach⟩ := H.exists_isAcyclic_reachable_eq_le
  have hiff (x y : V) : F.Reachable x y ↔ (x∈A ↔ y∈A) := by
    rw [hreach]
    exact within_reachable_iff G A hA hAc x y
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hac
  have hcard := two_components_of_cover F u v
    (fun h => hv ((hiff u v).mp h |>.mp hu)) (fun x => by
      by_cases hx : x ∈ A
      · exact Or.inl ((hiff x u).mpr ⟨fun _ => hu,fun _ => hx⟩)
      · exact Or.inr ((hiff x v).mpr ⟨fun hx' => False.elim (hx hx'),fun hv' => False.elim (hv hv')⟩))
  have hW : Wild c F := by
    refine ⟨hFH.trans (within_le G A),?_⟩
    intro i
    obtain ⟨x,hx,y,hy,hxy⟩ := hcross i
    have : Nonempty V := ⟨x⟩
    refine ⟨fun s t => ?_⟩
    have hreach' (z : V) : (c.color i ⊔ F).Reachable z x := by
      by_cases hz : z ∈ A
      · exact ((hiff z x).mpr ⟨fun _ => hx,fun _ => hz⟩).mono le_sup_right
      · have hz' : F.Reachable z y := (hiff z y).mpr
          ⟨fun hz' => False.elim (hz hz'),fun hy' => False.elim (hy hy')⟩
        exact (hz'.mono le_sup_right).trans (hxy.symm.reachable.mono le_sup_left)
    exact (hreach' s).trans (hreach' t).symm
  have he := hF.ncard_edgeSet_add_card_connectedComponent
  rw [hcard] at he
  have hl := wld_le hG c hW
  omega

/-- Removing one edge from a finite spanning tree leaves exactly two
components. -/
theorem tree_delete_two {T : SimpleGraph V} [Finite V] (hT : T.IsTree)
    {e : Sym2 V} (he : e ∈ T.edgeSet) : Nat.card (T.deleteEdges {e}).ConnectedComponent = 2 := by
  have hF : (T.deleteEdges {e}).IsAcyclic := hT.isAcyclic.anti (deleteEdges_le _)
  have hcnt := hF.ncard_edgeSet_add_card_connectedComponent
  have ht := hT.ncard_edgeSet_add_one
  have hd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr he)
  rw [Set.ncard_singleton,← edgeSet_deleteEdges] at hd
  omega

/-- Any small colour-connecting forest extends to a spanning tree. One
edge outside the forest cuts the tree into two connected sides; every
colour must cross that cut. This proves the converse of the preceding
construction, rather than just a sufficient bond condition. -/
theorem small_rainbow_bond {G : SimpleGraph V} (hG : G.Connected) (c : EdgeColoring G ι)
    [Finite V] (hsmall : wld hG c + 2 ≤ Nat.card V) : RainbowBond c := by
  obtain ⟨F,hFa,hWF,hcard⟩ := wld_min_forest hG c
  obtain ⟨T,hFT,hTG,hT⟩ := hG.exists_isTree_le_of_le_of_isAcyclic hWF.1 hFa
  have hTcard := hT.ncard_edgeSet_add_one
  have hex : ∃ e ∈ T.edgeSet, e ∉ F.edgeSet := by
    by_contra! h
    have hle := Set.ncard_mono (show T.edgeSet ⊆ F.edgeSet from h)
    omega
  obtain ⟨e,he,heF⟩ := hex
  obtain ⟨u,v⟩ := e
  let H := T.deleteEdges {s(u,v)}
  have hFT' : F ≤ H := by
    intro x y ha
    apply deleteEdges_adj.mpr
    refine ⟨hFT ha,?_⟩
    intro hx
    apply heF
    have hm : s(x,y) ∈ F.edgeSet := ha
    rw [Set.mem_singleton_iff.mp hx] at hm
    exact hm
  have hHG : H ≤ G := (deleteEdges_le _).trans hTG
  have hcard2 : Nat.card H.ConnectedComponent = 2 := tree_delete_two hT he
  have hne : ¬ H.Reachable u v := (isBridge_iff).mp ((isAcyclic_iff_forall_isBridge.mp hT.isAcyclic) he)
  let A := (H.connectedComponentMk u).supp
  have hA (x : V) : x ∈ A ↔ H.Reachable x u :=
    ((H.connectedComponentMk u).mem_supp_iff x).trans ConnectedComponent.eq
  have hAc : Aᶜ = (H.connectedComponentMk v).supp := by
    ext x
    change x ∉ A ↔ x ∈ (H.connectedComponentMk v).supp
    rw [hA,(H.connectedComponentMk v).mem_supp_iff,ConnectedComponent.eq]
    exact ⟨fun h => (two_components_cover hcard2 hne x).resolve_left h,
      fun h h' => hne (h'.symm.trans h)⟩
  have hu : u ∈ A := (hA u).mpr Reachable.rfl
  have hv : v ∈ Aᶜ := fun hv => hne ((hA v).mp hv).symm
  refine ⟨A,⟨u,hu⟩,⟨v,hv⟩,?_,?_,?_⟩
  · exact Connected.mono (fun _ _ ha => hHG ha) (H.connectedComponentMk u).connected_toSimpleGraph
  · rw [hAc]
    exact Connected.mono (fun _ _ ha => hHG ha) (H.connectedComponentMk v).connected_toSimpleGraph
  · intro i
    obtain ⟨x,hx,y,hy,hxy⟩ := connected_crosses _ (hWF.2 i) A ⟨u,hu⟩ ⟨v,hv⟩
    refine ⟨x,hx,y,hy,?_⟩
    rcases (sup_adj (c.color i) F x y).mp hxy with hc|hf
    · exact hc
    · exact False.elim (hy ((hA y).mpr ((hFT' hf).reachable.symm.trans ((hA x).mp hx))))

/-- Q7.1 second extreme: wild number |V|-1 iff there is no rainbow bond.
The negation says literally that every bond misses a used colour. -/
theorem wild_max_iff {G : SimpleGraph V} (hG : G.Connected) (c : EdgeColoring G ι)
    [Finite V] (hn : 2 ≤ Nat.card V) :
    wld hG c = Nat.card V - 1 ↔ ¬ RainbowBond c := by
  constructor
  · intro h hb
    have hl := rainbow_bond_small hG c hb
    omega
  · intro h
    have hu := wld_upper hG c
    by_contra hn'
    apply h
    apply small_rainbow_bond hG c
    omega

/-- A graph with at most two edges is acyclic; every cycle in a simple graph
has at least three distinct edges. -/
theorem acyclic_of_at_most_two {H : SimpleGraph V} [Finite V] (h : H.edgeSet.ncard ≤ 2) : H.IsAcyclic := by
  by_contra hn
  obtain ⟨v,p,hp⟩ := not_isAcyclic_iff_exists_isCycle.mp hn
  have hl := hp.isCircuit.three_le_length
  have he := hp.isTrail.length_le_ncard_edgeSet
  omega

/-- A subgraph with edges drawn from G and any set of edges of G have the
same edge-set representation; no loops are inadvertently introduced. -/
theorem from_subset_edges {G : SimpleGraph V} {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet) :
    (fromEdgeSet S).edgeSet = S := by
  rw [edgeSet_fromEdgeSet]
  ext e
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h,G.not_isDiag_of_mem_edgeSet (hS h)⟩

/-- In an acyclic supergraph, an edge joining vertices that are already
connected in a subgraph belongs to the subgraph. -/
theorem acyclic_adj_of_sub_reachable {F T : SimpleGraph V} (hFT : F ≤ T)
    (hT : T.IsAcyclic) {u v : V} (he : T.Adj u v) (hr : F.Reachable u v) : F.Adj u v := by
  by_contra hn
  have hsub : F ≤ T.deleteEdges {s(u,v)} := by
    intro x y ha
    refine deleteEdges_adj.mpr ⟨hFT ha,?_⟩
    intro hm
    apply hn
    have hm' := Set.mem_singleton_iff.mp hm
    change s(u,v) ∈ F.edgeSet
    exact hm' ▸ (show s(x,y) ∈ F.edgeSet from ha)
  have hbridge := (isAcyclic_iff_forall_isBridge.mp hT) (show s(u,v) ∈ T.edgeSet from he)
  exact (isBridge_iff.mp hbridge) (hr.mono hsub)

/-- To connect a graph A using edges of B when A∪B is connected, exactly
components(A)-1 edges suffice. This is proved using actual spanning
forests and extending them to a spanning tree, not a quotient-graph axiom. -/
theorem connect_with_few_edges {A B : SimpleGraph V} [Finite V] (h : (A ⊔ B).Connected) :
    ∃ W ≤ B, (A ⊔ W).Connected ∧ W.edgeSet.ncard + 1 = Nat.card A.ConnectedComponent := by
  obtain ⟨F,hFA,hF,hreach⟩ := A.exists_isAcyclic_reachable_eq_le
  obtain ⟨T,hFT,hT,hTa⟩ := h.exists_isTree_le_of_le_of_isAcyclic (hFA.trans le_sup_left) hF
  let W := T.deleteEdges F.edgeSet
  have hWB : W ≤ B := by
    intro u v huv
    obtain ⟨ht,hn⟩ := deleteEdges_adj.mp huv
    rcases (sup_adj A B u v).mp (hT ht) with ha|hb
    · exact False.elim (hn (show s(u,v) ∈ F.edgeSet from
          acyclic_adj_of_sub_reachable hFT hTa.isAcyclic ht (by rw [hreach]; exact ha.reachable)))
    · exact hb
  have hTW : T ≤ A ⊔ W := by
    intro u v huv
    by_cases he : s(u,v) ∈ F.edgeSet
    · exact Or.inl (hFA he)
    · exact Or.inr (deleteEdges_adj.mpr ⟨huv,he⟩)
  have hcount := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hFT)
  rw [← edgeSet_deleteEdges] at hcount
  have hAf := hF.ncard_edgeSet_add_card_connectedComponent
  have hAt := hTa.ncard_edgeSet_add_one
  have hcc : Nat.card F.ConnectedComponent = Nat.card A.ConnectedComponent := by
    unfold SimpleGraph.ConnectedComponent
    rw [hreach]
  rw [hcc] at hAf
  refine ⟨W,hWB,Connected.mono hTW hTa.connected,?_⟩
  change (T.deleteEdges F.edgeSet).edgeSet.ncard + 1 = _
  omega

theorem connect_edges_lower {A W : SimpleGraph V} [Finite V] (h : (A ⊔ W).Connected) :
    Nat.card A.ConnectedComponent ≤ W.edgeSet.ncard + 1 := by
  obtain ⟨B,hB,_,hcnt⟩ := connect_with_few_edges h
  have hl := Set.ncard_mono (edgeSet_mono hB)
  omega

theorem color_sup_eq {G : SimpleGraph V} (c : EdgeColoring G (Fin 2)) : c.color 0 ⊔ c.color 1 = G := by
  apply le_antisymm (sup_le (c.le _) (c.le _))
  intro u v ha
  obtain ⟨i,hi⟩ := c.cover s(u,v) ha
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi

/-- The exact two-colour formula, valid for every surjective two-colouring
of a connected finite simple graph. -/
theorem wild_two_colors {G : SimpleGraph V} [Finite V] (hG : G.Connected)
    (c : EdgeColoring G (Fin 2)) :
    wld hG c + 2 = Nat.card (c.color 0).ConnectedComponent + Nat.card (c.color 1).ConnectedComponent := by
  let A := c.color 0
  let B := c.color 1
  have hAB : A ⊔ B = G := color_sup_eq c
  have hABc : (A ⊔ B).Connected := hAB.symm ▸ hG
  obtain ⟨X,hXB,hAX,hX⟩ := connect_with_few_edges hABc
  obtain ⟨Y,hYA,hBY,hY⟩ := connect_with_few_edges (by simpa [sup_comm] using hABc : (B ⊔ A).Connected)
  have hXY : Wild c (X ⊔ Y) := by
    refine ⟨sup_le (hXB.trans (c.le 1)) (hYA.trans (c.le 0)),?_⟩
    intro i
    fin_cases i
    · exact Connected.mono (sup_le_sup le_rfl le_sup_left) hAX
    · exact Connected.mono (sup_le_sup le_rfl le_sup_right) hBY
  have hd : Disjoint X.edgeSet Y.edgeSet :=
    (c.disjoint (show (1:Fin 2) ≠ 0 by decide)).mono (edgeSet_mono hXB) (edgeSet_mono hYA)
  have hXYcount : (X ⊔ Y).edgeSet.ncard = X.edgeSet.ncard + Y.edgeSet.ncard := by
    rw [edgeSet_sup,Set.ncard_union_eq hd]
  have hu := wld_le hG c hXY
  rw [hXYcount] at hu
  obtain ⟨W,hW,hWcard⟩ := wld_exists hG c
  have hWsplit : W = (W ⊓ A) ⊔ (W ⊓ B) := by
    apply le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    intro u v ha
    have hg := hW.1 ha
    rw [← hAB] at hg
    rcases (sup_adj A B u v).mp hg with ha'|hb'
    · exact Or.inl ⟨ha,ha'⟩
    · exact Or.inr ⟨ha,hb'⟩
  have hWa : (A ⊔ (W ⊓ B)).Connected := by
    apply Connected.mono ?_ (hW.2 0)
    intro u v ha
    rcases ha with ha|hw
    · exact Or.inl ha
    · have h := hW.1 hw
      rw [← hAB] at h
      rcases h with ha|hb
      · exact Or.inl ha
      · exact Or.inr ⟨hw,hb⟩
  have hWb : (B ⊔ (W ⊓ A)).Connected := by
    apply Connected.mono ?_ (hW.2 1)
    intro u v ha
    rcases ha with hb|hw
    · exact Or.inl hb
    · have h := hW.1 hw
      rw [← hAB] at h
      rcases h with ha|hb
      · exact Or.inr ⟨hw,ha⟩
      · exact Or.inl hb
  have hca := connect_edges_lower hWa
  have hcb := connect_edges_lower hWb
  have hWd : Disjoint (W ⊓ A).edgeSet (W ⊓ B).edgeSet :=
    (c.disjoint (show (0:Fin 2) ≠ 1 by decide)).mono (edgeSet_mono inf_le_right) (edgeSet_mono inf_le_right)
  have hsum : W.edgeSet.ncard = (W ⊓ A).edgeSet.ncard + (W ⊓ B).edgeSet.ncard := by
    conv_lhs => rw [hWsplit]
    rw [edgeSet_sup,Set.ncard_union_eq hWd]
  change wld hG c + 2 = Nat.card A.ConnectedComponent + Nat.card B.ConnectedComponent
  omega

/-- The colour-family presentation indeed gives exactly a surjective edge
colouring, including its individual fibres. -/
theorem EdgeColoring.fibres {G : SimpleGraph V} (c : EdgeColoring G ι) :
    ∃ f : G.edgeSet → ι, Function.Surjective f ∧
      ∀ e i, f e = i ↔ e.1 ∈ (c.color i).edgeSet := by
  choose f hf using fun e : G.edgeSet => c.cover e.1 e.2
  have he (e : G.edgeSet) (i : ι) : f e = i ↔ e.1 ∈ (c.color i).edgeSet := by
    constructor
    · rintro rfl
      exact hf e
    · intro hi
      by_contra hn
      exact Set.disjoint_left.mp (c.disjoint hn) (hf e) hi
  refine ⟨f,fun i => ?_,he⟩
  obtain ⟨e,he'⟩ := c.used i
  exact ⟨⟨e,edgeSet_mono (c.le i) he'⟩,(he _ i).mpr he'⟩

/-- If at most one colour is used, every existing colour is the full graph. -/
theorem wild_subsingleton_colors {G : SimpleGraph V} [Finite V] [Subsingleton ι]
    (hG : G.Connected) (c : EdgeColoring G ι) : wld hG c = 0 := by
  apply (wld_zero hG c).mpr
  intro i
  have h : c.color i = G := by
    apply le_antisymm (c.le i)
    intro u v ha
    obtain ⟨j,hj⟩ := c.cover s(u,v) ha
    have he : j=i := Subsingleton.elim _ _
    exact he ▸ hj
  rw [h]
  exact hG

/-- A tree with at least two used colours needs every edge wild. -/
theorem wild_tree_many {G : SimpleGraph V} [Finite V] [Nontrivial ι]
    (hG : G.Connected) (hT : G.IsTree) (c : EdgeColoring G ι) :
    wld hG c = Nat.card V - 1 := by
  obtain ⟨W,hW,hcnt⟩ := wld_exists hG c
  have he : W = G := by
    apply le_antisymm hW.1
    intro u v ha
    by_contra hn
    obtain ⟨i,hi⟩ := c.cover s(u,v) ha
    obtain ⟨j,hji⟩ := exists_ne i
    have hj : ¬(c.color j).Adj u v := fun h => Set.disjoint_left.mp (c.disjoint hji) h hi
    have hsub : c.color j ⊔ W ≤ G.deleteEdges {s(u,v)} := by
      intro x y hxy
      have hGxy := (sup_le (c.le j) hW.1) hxy
      refine deleteEdges_adj.mpr ⟨hGxy,?_⟩
      intro hh
      have hh' := Set.mem_singleton_iff.mp hh
      have hu : s(u,v) ∈ (c.color j ⊔ W).edgeSet := hh' ▸ (show s(x,y) ∈ (c.color j ⊔ W).edgeSet from hxy)
      exact (sup_adj (c.color j) W u v).mp hu |>.elim hj hn
    have hbridge := (isAcyclic_iff_forall_isBridge.mp hT.isAcyclic) (show s(u,v) ∈ G.edgeSet from ha)
    exact (isBridge_iff.mp hbridge) (((hW.2 j).preconnected u v).mono hsub)
  rw [he] at hcnt
  have hsize := hT.ncard_edgeSet_add_one
  omega

open scoped BigOperators

/-- Connected nontrivial cycle graphs have degree two everywhere and
therefore exactly as many edges as vertices. -/
theorem cycles_edge_card {G : SimpleGraph V} [Finite V] (hn : 2 ≤ Nat.card V)
    (hG : G.Connected) (hC : G.IsCycles) : G.edgeSet.ncard = Nat.card V := by
  let _ : Fintype V := Fintype.ofFinite V
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card]; omega)
  have hdeg (v : V) : G.degree v = 2 := by
    obtain ⟨w,hw⟩ := hG.preconnected.exists_adj_of_nontrivial v
    rw [← G.ncard_neighborSet]
    exact hC ⟨w,hw⟩
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  have he : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [G.edgeFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  rw [he,← Nat.card_eq_fintype_card] at hsum
  change Nat.card V * 2 = 2 * G.edgeSet.ncard at hsum
  omega

/-- A subgraph of a connected cycle is connected exactly when it omits at
most one edge. -/
theorem cycle_connected_missing {G H : SimpleGraph V} [Finite V] (hn : 2 ≤ Nat.card V)
    (hG : G.Connected) (hC : G.IsCycles) (hH : H ≤ G) :
    H.Connected ↔ (G.edgeSet \ H.edgeSet).ncard ≤ 1 := by
  have hgsize := cycles_edge_card hn hG hC
  have hsize := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hH)
  constructor
  · intro hh
    have hbound := hh.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_coe_set_eq] at hbound
    omega
  · intro hh
    have hcases : (G.edgeSet \ H.edgeSet).ncard = 0 ∨ (G.edgeSet \ H.edgeSet).ncard = 1 := by omega
    rcases hcases with hz|ho
    · rw [Set.ncard_eq_zero] at hz
      have hge : G ≤ H := by
        intro u v he
        by_contra he'
        have hm : s(u,v) ∈ G.edgeSet \ H.edgeSet := ⟨he,he'⟩
        rw [hz] at hm
        exact hm
      exact Connected.mono hge hG
    · rw [Set.ncard_eq_one] at ho
      obtain ⟨e,he⟩ := ho
      have heG : e ∈ G.edgeSet := by
        have hmem : e ∈ G.edgeSet \ H.edgeSet := by rw [he]; simp
        exact hmem.1
      have hdel : H = G.deleteEdges {e} := by
        apply edgeSet_inj.mp
        rw [edgeSet_deleteEdges]
        ext f
        constructor
        · intro hf
          refine ⟨edgeSet_mono hH hf,?_⟩
          intro hh'
          have hh'' : f ∈ G.edgeSet \ H.edgeSet := by rwa [he]
          exact hh''.2 hf
        · intro h
          by_contra hn'
          apply h.2
          rw [← he]
          exact ⟨h.1,hn'⟩
      obtain ⟨u,v⟩ := e
      rw [hdel]
      apply hG.preconnected.connected_deleteEdges_of_not_isBridge
      exact fun hb => (isBridge_iff.mp hb) (hC.reachable_deleteEdges heG)

/-- For two distinct used colours, at most two of a cycle's edges can be
left nonwild. For three distinct colours, at most one can be left. -/
theorem cycle_nonwild_bound {G : SimpleGraph V} [Finite V] (hn : 2 ≤ Nat.card V)
    (hG : G.Connected) (hC : G.IsCycles) (c : EdgeColoring G ι) {W : SimpleGraph V}
    (hw : Wild c W) (i j : ι) (hij : i ≠ j) :
    (G.edgeSet \ W.edgeSet).ncard ≤ 2 := by
  let N := G.edgeSet \ W.edgeSet
  have hmissing (k : ι) : (N \ (c.color k).edgeSet).ncard ≤ 1 := by
    have h := (cycle_connected_missing hn hG hC (sup_le (c.le k) hw.1)).mp (hw.2 k)
    rw [edgeSet_sup] at h
    have he : N \ (c.color k).edgeSet = G.edgeSet \ ((c.color k).edgeSet ∪ W.edgeSet) := by
      ext e
      simp [N,and_assoc,and_comm]
    rwa [he]
  have hcnt (k : ι) : (N \ (c.color k).edgeSet).ncard + (N ∩ (c.color k).edgeSet).ncard = N.ncard := by
    have he := Set.ncard_sdiff_add_ncard_of_subset (Set.inter_subset_left : N ∩ (c.color k).edgeSet ⊆ N)
    have hEq : N \ (N ∩ (c.color k).edgeSet) = N \ (c.color k).edgeSet := by
      ext e; simp
    rwa [hEq] at he
  have hd : Disjoint (N ∩ (c.color i).edgeSet) (N ∩ (c.color j).edgeSet) :=
    (c.disjoint hij).mono Set.inter_subset_right Set.inter_subset_right
  have ht := Set.ncard_union_eq hd
  have hle := Set.ncard_mono (show (N ∩ (c.color i).edgeSet) ∪ (N ∩ (c.color j).edgeSet) ⊆ N from
    union_subset Set.inter_subset_left Set.inter_subset_left)
  rw [ht] at hle
  change N.ncard ≤ 2
  have hi := hcnt i
  have hj := hcnt j
  have hmi := hmissing i
  have hmj := hmissing j
  omega

theorem cycle_nonwild_bound_three {G : SimpleGraph V} [Finite V] (hn : 2 ≤ Nat.card V)
    (hG : G.Connected) (hC : G.IsCycles) (c : EdgeColoring G ι) {W : SimpleGraph V}
    (hw : Wild c W) (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (G.edgeSet \ W.edgeSet).ncard ≤ 1 := by
  let N := G.edgeSet \ W.edgeSet
  let P (a : ι) := N ∩ (c.color a).edgeSet
  have hmissing (a : ι) : (N \ (c.color a).edgeSet).ncard ≤ 1 := by
    have h := (cycle_connected_missing hn hG hC (sup_le (c.le a) hw.1)).mp (hw.2 a)
    rw [edgeSet_sup] at h
    have he : N \ (c.color a).edgeSet = G.edgeSet \ ((c.color a).edgeSet ∪ W.edgeSet) := by
      ext e; simp [N,and_assoc,and_comm]
    rwa [he]
  have hcnt (a : ι) : (N \ (c.color a).edgeSet).ncard + (P a).ncard = N.ncard := by
    have he := Set.ncard_sdiff_add_ncard_of_subset (show P a ⊆ N from Set.inter_subset_left)
    have hEq : N \ P a = N \ (c.color a).edgeSet := by
      ext e; simp [P]
    rwa [hEq] at he
  have hd (a b : ι) (hab : a≠b) : Disjoint (P a) (P b) :=
    (c.disjoint hab).mono Set.inter_subset_right Set.inter_subset_right
  have hd' : Disjoint (P i ∪ P j) (P k) := by
    apply Set.disjoint_left.mpr
    intro e he hk
    exact he.elim (fun hi => Set.disjoint_left.mp (hd i k hik) hi hk)
      (fun hj => Set.disjoint_left.mp (hd j k hjk) hj hk)
  have hsum := Set.ncard_union_eq hd'
  rw [Set.ncard_union_eq (hd i j hij)] at hsum
  have hle := Set.ncard_mono (show (P i ∪ P j) ∪ P k ⊆ N from
    union_subset (union_subset Set.inter_subset_left Set.inter_subset_left) Set.inter_subset_left)
  rw [hsum] at hle
  change N.ncard ≤ 1
  have hi := hcnt i
  have hj := hcnt j
  have hk := hcnt k
  have hmi := hmissing i
  have hmj := hmissing j
  have hmk := hmissing k
  omega

/-- The cycle wild number is |V|-2 with exactly two used colours. -/
theorem wild_cycle_two {G : SimpleGraph V} [Finite V] (hn : 2 ≤ Nat.card V)
    (hG : G.Connected) (hC : G.IsCycles) (c : EdgeColoring G (Fin 2)) :
    wld hG c = Nat.card V - 2 := by
  have hsize := cycles_edge_card hn hG hC
  obtain ⟨W,hW,hWsize⟩ := wld_exists hG c
  have hbound := cycle_nonwild_bound hn hG hC c hW 0 1 (by decide)
  have hsum := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hW.1)
  obtain ⟨e,he⟩ := c.used 0
  obtain ⟨f,hf⟩ := c.used 1
  have hne : e ≠ f := fun h => Set.disjoint_left.mp (c.disjoint (show (0:Fin 2) ≠ 1 by decide)) he (h.symm ▸ hf)
  let R : Set (Sym2 V) := {e,f}
  let X := G.deleteEdges R
  have hRG : R ⊆ G.edgeSet := by
    intro a ha
    rcases (show a=e ∨ a=f from by simpa only [R,Set.mem_insert_iff,Set.mem_singleton_iff] using ha) with rfl|rfl
    · exact edgeSet_mono (c.le 0) he
    · exact edgeSet_mono (c.le 1) hf
  have hX : Wild c X := by
    refine ⟨deleteEdges_le _,?_⟩
    intro i
    apply (cycle_connected_missing hn hG hC (sup_le (c.le i) (deleteEdges_le _))).mpr
    have hs : G.edgeSet \ (c.color i ⊔ X).edgeSet ⊆ R \ (c.color i).edgeSet := by
      intro a ha
      rw [edgeSet_sup,edgeSet_deleteEdges] at ha
      have hci : a ∉ (c.color i).edgeSet := fun hc => ha.2 (Or.inl hc)
      have hr : a ∈ R := by
        by_contra hnr
        exact ha.2 (Or.inr ⟨ha.1,hnr⟩)
      exact ⟨hr,hci⟩
    fin_cases i
    · have hsub : R \ (c.color 0).edgeSet ⊆ ({f} : Set (Sym2 V)) := by
        intro a ha
        rcases (show a=e ∨ a=f from by simpa only [R,Set.mem_insert_iff,Set.mem_singleton_iff] using ha.1) with rfl|rfl
        · exact False.elim (ha.2 he)
        · simp
      exact (Set.ncard_mono (hs.trans hsub)).trans_eq (Set.ncard_singleton _)
    · have hsub : R \ (c.color 1).edgeSet ⊆ ({e} : Set (Sym2 V)) := by
        intro a ha
        rcases (show a=e ∨ a=f from by simpa only [R,Set.mem_insert_iff,Set.mem_singleton_iff] using ha.1) with rfl|rfl
        · simp
        · exact False.elim (ha.2 hf)
      exact (Set.ncard_mono (hs.trans hsub)).trans_eq (Set.ncard_singleton _)
  have hxs := Set.ncard_sdiff_add_ncard_of_subset hRG
  have hR : R.ncard=2 := Set.ncard_pair hne
  rw [hR,← edgeSet_deleteEdges] at hxs
  have hu := wld_le hG c hX
  change wld hG c ≤ (G.deleteEdges R).edgeSet.ncard at hu
  omega

/-- The cycle wild number is |V|-1 with at least three used colours. -/
theorem wild_cycle_three {G : SimpleGraph V} [Finite V] (hn : 2 ≤ Nat.card V)
    (hG : G.Connected) (hC : G.IsCycles) (c : EdgeColoring G ι)
    (i j k : ι) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    wld hG c = Nat.card V - 1 := by
  have hsize := cycles_edge_card hn hG hC
  obtain ⟨W,hW,hWsize⟩ := wld_exists hG c
  have hb := cycle_nonwild_bound_three hn hG hC c hW i j k hij hik hjk
  have hsum := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hW.1)
  have hu := wld_upper hG c
  omega

/-- The graph-theoretic meaning of a connected graph consisting of cycles:
there is a single simple cycle whose edge set is the whole graph. -/
theorem cycle_graph_iff {G : SimpleGraph V} [Finite V] (hn : 2 ≤ Nat.card V)
    (hG : G.Connected) : G.IsCycles ↔
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.toSubgraph.spanningCoe = G := by
  constructor
  · intro hc
    let _ : Fintype V := Fintype.ofFinite V
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    obtain ⟨v⟩ := hG.nonempty
    obtain ⟨w,hw⟩ := hG.preconnected.exists_adj_of_nontrivial v
    let C := G.connectedComponentMk v
    obtain ⟨p,hp,hverts⟩ := hc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := C) (show v ∈ C.supp from ConnectedComponent.connectedComponentMk_mem) ⟨w,hw⟩
    refine ⟨v,p,hp,?_⟩
    ext x y
    have hx : x ∈ p.toSubgraph.verts := by
      rw [hverts,C.mem_supp_iff,ConnectedComponent.eq]
      exact hG.preconnected x v
    rw [Subgraph.spanningCoe_adj]
    exact hp.adj_toSubgraph_iff_of_isCycles hc hx y
  · rintro ⟨v,p,hp,he⟩
    rw [← he]
    exact hp.isCycles_spanningCoe_toSubgraph

/-- A nontrivial connected bridgeless graph with |V| edges is a cycle.
The argument is the handshaking lemma and degree ≥ 2; this avoids any
unproved uniqueness-of-cycle characterization. -/
theorem unicyclic_bridgeless_isCycle {G : SimpleGraph V} [Finite V] (hn : 2 ≤ Nat.card V)
    (hG : G.Connected) (hsize : G.edgeSet.ncard = Nat.card V)
    (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) : G.IsCycles := by
  let _ : Fintype V := Fintype.ofFinite V
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card]; omega)
  have hdeg (v : V) : 2 ≤ G.degree v := by
    obtain ⟨w,hw⟩ := hG.preconnected.exists_adj_of_nontrivial v
    have hr : (G.deleteEdges {s(v,w)}).Reachable v w := by
      by_contra hnr
      exact hb s(v,w) hw (isBridge_iff.mpr hnr)
    obtain ⟨p⟩ := hr
    have hadj := p.adj_snd (p.not_nil_of_ne hw.ne)
    obtain ⟨hGadj,hnedge⟩ := deleteEdges_adj.mp hadj
    have hne : w ≠ p.snd := fun he => hnedge (by simp [he])
    have hsub : ({w,p.snd} : Set V) ⊆ G.neighborSet v := by
      intro x hx
      rcases (show x=w ∨ x=p.snd from by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hx) with rfl|rfl
      · exact hw
      · exact hGadj
    rw [← G.ncard_neighborSet]
    exact (Set.ncard_pair hne).symm.trans_le (Set.ncard_mono hsub)
  have hsum := G.sum_degrees_eq_twice_card_edges
  have he : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [G.edgeFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  rw [he,hsize,Nat.card_eq_fintype_card] at hsum
  intro v hv
  rw [G.ncard_neighborSet]
  by_contra hne
  have hlt : 2 < G.degree v := lt_of_le_of_ne (hdeg v) (Ne.symm hne)
  have hstrict : ∑ x : V, (2 : ℕ) < ∑ x : V, G.degree x := by
    apply Finset.sum_lt_sum
    · intro x _
      exact hdeg x
    · exact ⟨v,Finset.mem_univ _,hlt⟩
  rw [hsum] at hstrict
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hstrict
  change Fintype.card V * 2 < 2 * Fintype.card V at hstrict
  omega

/-- The red edges of a two-colouring can be prescribed as any nonempty
proper subset of the full graph's edges. -/
def binaryColor (G : SimpleGraph V) (S : Set (Sym2 V)) (hS : S ⊆ G.edgeSet)
    (h₀ : S.Nonempty) (h₁ : (G.edgeSet \ S).Nonempty) : EdgeColoring G (Fin 2) where
  color := fun i => if i=0 then fromEdgeSet S else G.deleteEdges S
  le := fun i => by
    by_cases hi : i=0
    · simp only [hi,ite_true]
      exact (fromEdgeSet_le G).mpr (Set.sdiff_subset.trans hS)
    · simp only [hi,ite_false]
      exact deleteEdges_le _
  used := fun i => by
    by_cases hi : i=0
    · simpa [hi,from_subset_edges hS] using h₀
    · simpa [hi,edgeSet_deleteEdges] using h₁
  disjoint := fun {i j} hij => by
    fin_cases i <;> fin_cases j <;> simp_all [from_subset_edges hS,edgeSet_deleteEdges,Set.disjoint_sdiff_right,Set.disjoint_sdiff_left]
  cover := fun e he => by
    by_cases h : e ∈ S
    · exact ⟨0,by simpa [from_subset_edges hS] using h⟩
    · exact ⟨1,by simpa [edgeSet_deleteEdges] using (show e ∈ G.edgeSet \ S from ⟨he,h⟩)⟩

theorem binaryColor_red (G : SimpleGraph V) (S : Set (Sym2 V)) (hS : S ⊆ G.edgeSet)
    (h₀ : S.Nonempty) (h₁ : (G.edgeSet \ S).Nonempty) :
    (binaryColor G S hS h₀ h₁).color 0 = fromEdgeSet S := by simp [binaryColor]

theorem binaryColor_blue (G : SimpleGraph V) (S : Set (Sym2 V)) (hS : S ⊆ G.edgeSet)
    (h₀ : S.Nonempty) (h₁ : (G.edgeSet \ S).Nonempty) :
    (binaryColor G S hS h₀ h₁).color 1 = G.deleteEdges S := by simp [binaryColor]

/-- If a red one- or two-edge forest is chosen outside a spanning tree,
the complementary blue graph stays connected. The exact two-colour
formula then evaluates the wild number. -/
theorem binary_forest_blue_connected {G : SimpleGraph V} [Finite V] (hG : G.Connected)
    (S : Set (Sym2 V)) (hS : S ⊆ G.edgeSet) (h₀ : S.Nonempty) (h₁ : (G.edgeSet \ S).Nonempty)
    (hsmall : S.ncard ≤ 2) (hblue : (G.deleteEdges S).Connected) :
    wld hG (binaryColor G S hS h₀ h₁) + S.ncard + 1 = Nat.card V := by
  have h := wild_two_colors hG (binaryColor G S hS h₀ h₁)
  rw [binaryColor_red,binaryColor_blue,card_connectedComponent_eq_one_iff.mpr hblue] at h
  have hred := acyclic_of_at_most_two (H := fromEdgeSet S) (by rwa [from_subset_edges hS])
  have hr := hred.ncard_edgeSet_add_card_connectedComponent
  rw [from_subset_edges hS] at hr
  omega

/-- Removing a bridge of a connected graph leaves exactly two components. -/
theorem bridge_delete_two {G : SimpleGraph V} (hG : G.Connected) {e : Sym2 V}
    (he : e ∈ G.edgeSet) (hb : G.IsBridge e) : Nat.card (G.deleteEdges {e}).ConnectedComponent = 2 := by
  obtain ⟨u,v⟩ := e
  have ha : G.Adj u v := he
  let H := G.deleteEdges {s(u,v)}
  have hEq : H ⊔ edge u v = G := by
    apply le_antisymm (sup_le (deleteEdges_le _) ((edge_le_iff G).mpr (Or.inr ha)))
    intro x y hxy
    by_cases h : s(x,y) = s(u,v)
    · right
      change s(x,y) ∈ (edge u v).edgeSet
      rw [edgeSet_edge_of_ne ha.ne,h]
      simp
    · exact Or.inl (deleteEdges_adj.mpr ⟨hxy,fun hh => h (Set.mem_singleton_iff.mp hh)⟩)
  have hc : (H ⊔ edge u v).Connected := hEq.symm ▸ hG
  have hne : ¬H.Reachable u v := isBridge_iff.mp hb
  rcases (connected_sup_edge_iff ha.ne).mp hc with h|h
  · exact False.elim (hne (h.preconnected u v))
  · exact h.1

/-- For a singleton red bridge, the wild number is |V|-1. -/
theorem binary_bridge_wild {G : SimpleGraph V} [Finite V] (hG : G.Connected)
    {e : Sym2 V} (he : e ∈ G.edgeSet) (hb : G.IsBridge e)
    (h₁ : (G.edgeSet \ {e}).Nonempty) :
    wld hG (binaryColor G {e} (singleton_subset_iff.mpr he) (Set.singleton_nonempty e) h₁) = Nat.card V - 1 := by
  let c := binaryColor G {e} (singleton_subset_iff.mpr he) (Set.singleton_nonempty e) h₁
  have h := wild_two_colors hG c
  rw [binaryColor_red,binaryColor_blue,bridge_delete_two hG he hb] at h
  have hred := acyclic_of_at_most_two (H := fromEdgeSet {e}) (by rw [from_subset_edges (singleton_subset_iff.mpr he),Set.ncard_singleton]; decide)
  have hr := hred.ncard_edgeSet_add_card_connectedComponent
  rw [from_subset_edges (singleton_subset_iff.mpr he),Set.ncard_singleton] at hr
  change wld hG c = _
  omega

/-- Q7.2: equality of wild numbers for every surjective colouring with the
same finite number of used colours. -/
def ColorIndependent {G : SimpleGraph V} (hG : G.Connected) : Prop :=
  ∀ ℓ : ℕ, ∀ c d : EdgeColoring G (Fin ℓ), wld hG c = wld hG d

/-- Trees and cycles give the same value for all colourings of a fixed
finite colour cardinality. -/
theorem tree_or_cycle_color_independent {G : SimpleGraph V} [Finite V] (hn : 2 ≤ Nat.card V)
    (hG : G.Connected) (hc : G.IsTree ∨ G.IsCycles) : ColorIndependent hG := by
  intro ℓ c d
  by_cases hℓ : ℓ ≤ 1
  · have : Subsingleton (Fin ℓ) := Fintype.card_le_one_iff_subsingleton.mp (by simpa using hℓ)
    rw [wild_subsingleton_colors hG c,wild_subsingleton_colors hG d]
  · have : Nontrivial (Fin ℓ) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using Nat.lt_of_not_ge hℓ)
    rcases hc with ht|hcyc
    · rw [wild_tree_many hG ht c,wild_tree_many hG ht d]
    · by_cases htwo : ℓ=2
      · subst ℓ
        rw [wild_cycle_two hn hG hcyc c,wild_cycle_two hn hG hcyc d]
      · have hthree : 3≤ℓ := by omega
        let a : Fin ℓ := ⟨0,by omega⟩
        let b : Fin ℓ := ⟨1,by omega⟩
        let z : Fin ℓ := ⟨2,by omega⟩
        have hab : a≠b := fun h => by have := congrArg Fin.val h; contradiction
        have haz : a≠z := fun h => by have := congrArg Fin.val h; contradiction
        have hbz : b≠z := fun h => by
          have h' : (1 : ℕ) = 2 := congrArg Fin.val h
          omega
        rw [wild_cycle_three hn hG hcyc c a b z hab haz hbz,
          wild_cycle_three hn hG hcyc d a b z hab haz hbz]

/-- A graph that is neither a tree nor a cycle admits two surjective
2-colourings having distinct wild numbers. -/
theorem non_tree_cycle_variation {G : SimpleGraph V} [Finite V] (hn : 2 ≤ Nat.card V)
    (hG : G.Connected) (hT : ¬G.IsTree) (hC : ¬G.IsCycles) :
    ∃ c d : EdgeColoring G (Fin 2), wld hG c ≠ wld hG d := by
  obtain ⟨T,hTG,ht⟩ := hG.exists_isTree_le
  have hts := ht.ncard_edgeSet_add_one
  have hGsize : Nat.card V ≤ G.edgeSet.ncard := by
    have hu := Set.ncard_mono (edgeSet_mono hTG)
    have hn' : G.edgeSet.ncard + 1 ≠ Nat.card V := fun he =>
      hT ((isTree_iff_connected_and_card).mpr ⟨hG,he⟩)
    omega
  let U := G.edgeSet \ T.edgeSet
  have hUs := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hTG)
  have hUne : U.Nonempty := by
    apply (Set.ncard_pos).mp
    change 0 < (G.edgeSet \ T.edgeSet).ncard
    omega
  obtain ⟨e,he⟩ := hUne
  have heG : e ∈ G.edgeSet := he.1
  have heT : e ∉ T.edgeSet := he.2
  have hTnonempty : T.edgeSet.Nonempty := by apply (Set.ncard_pos).mp; omega
  have hblue (S : Set (Sym2 V)) (hs : S ⊆ U) : (G.deleteEdges S).Connected := by
    apply Connected.mono ?_ ht.connected
    intro u v ha
    exact deleteEdges_adj.mpr ⟨hTG ha,fun h => (hs h).2 ha⟩
  have hS0 : ({e}:Set (Sym2 V)) ⊆ U := singleton_subset_iff.mpr he
  have hS0G : ({e}:Set (Sym2 V)) ⊆ G.edgeSet := singleton_subset_iff.mpr heG
  have hS0nonempty : (G.edgeSet \ {e}).Nonempty := by
    obtain ⟨f,hf⟩ := hTnonempty
    exact ⟨f,edgeSet_mono hTG hf,fun hm => heT ((Set.mem_singleton_iff.mp hm) ▸ hf)⟩
  let c := binaryColor G {e} hS0G (Set.singleton_nonempty e) hS0nonempty
  have hc := binary_forest_blue_connected hG {e} hS0G (Set.singleton_nonempty e) hS0nonempty
    (by simp) (hblue _ hS0)
  rw [Set.ncard_singleton] at hc
  by_cases htwo : Nat.card V = G.edgeSet.ncard
  · have hbridge : ∃ b ∈ G.edgeSet, G.IsBridge b := by
      by_contra! h
      exact hC (unicyclic_bridgeless_isCycle hn hG htwo.symm h)
    obtain ⟨b,hb,hbridge⟩ := hbridge
    have hBnonempty : (G.edgeSet \ {b}).Nonempty := by
      apply (Set.ncard_pos).mp
      have hd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hb)
      rw [Set.ncard_singleton] at hd
      omega
    let d := binaryColor G {b} (Set.singleton_subset_iff.mpr hb) (Set.singleton_nonempty b) hBnonempty
    have hd := binary_bridge_wild hG hb hbridge hBnonempty
    refine ⟨c,d,?_⟩
    change wld hG c + 1 + 1 = Nat.card V at hc
    change wld hG d = Nat.card V - 1 at hd
    omega
  · have hmore : 1 < U.ncard := by
      change 1 < (G.edgeSet \ T.edgeSet).ncard
      omega
    obtain ⟨f,hf,hfe⟩ := U.exists_ne_of_one_lt_ncard hmore e
    let S : Set (Sym2 V) := {e,f}
    have hS : S ⊆ U := by
      intro a ha
      rcases (show a=e ∨ a=f from by simpa only [S,Set.mem_insert_iff,Set.mem_singleton_iff] using ha) with rfl|rfl
      · exact he
      · exact hf
    have hSG : S ⊆ G.edgeSet := fun a ha => (hS ha).1
    have hSnonempty : S.Nonempty := ⟨e,by simp [S]⟩
    have hSblue : (G.edgeSet \ S).Nonempty := by
      obtain ⟨b,hb⟩ := hTnonempty
      exact ⟨b,edgeSet_mono hTG hb,fun h => (hS h).2 hb⟩
    let d := binaryColor G S hSG hSnonempty hSblue
    have hScard : S.ncard=2 := Set.ncard_pair hfe.symm
    have hd := binary_forest_blue_connected hG S hSG hSnonempty hSblue (by omega) (hblue _ hS)
    rw [hScard] at hd
    change wld hG c + 1 + 1 = Nat.card V at hc
    change wld hG d + 2 + 1 = Nat.card V at hd
    exact ⟨c,d,by omega⟩

/-- Complete classification, including failure already for two colours.
For connected nontrivial simple graphs the cycle condition is literally
being one cycle by `cycle_graph_iff`. -/
theorem color_independent_iff_tree_or_cycle {G : SimpleGraph V} [Finite V]
    (hn : 2 ≤ Nat.card V) (hG : G.Connected) :
    ColorIndependent hG ↔ G.IsTree ∨ G.IsCycles := by
  constructor
  · intro h
    by_contra! hn'
    obtain ⟨c,d,he⟩ := non_tree_cycle_variation hn hG hn'.1 hn'.2
    exact he (h 2 c d)
  · exact tree_or_cycle_color_independent hn hG

/-- A surjective function on graph edges yields its full family of
monochromatic graphs, in the source paper's precise convention. -/
def EdgeColoring.ofSurjective {G : SimpleGraph V} (f : G.edgeSet → ι)
    (hf : Function.Surjective f) : EdgeColoring G ι := by
  let S (i : ι) : Set (Sym2 V) := {e | ∃ he : e ∈ G.edgeSet, f ⟨e,he⟩ = i}
  have hS (i : ι) : S i ⊆ G.edgeSet := fun _ h => h.1
  have hE (i : ι) : (fromEdgeSet (S i)).edgeSet = S i := from_subset_edges (hS i)
  refine {
    color := fun i => fromEdgeSet (S i)
    le := fun i => (fromEdgeSet_le G).mpr (Set.sdiff_subset.trans (hS i))
    used := fun i => ?_
    disjoint := fun {i j} hij => ?_
    cover := fun e he => ?_ }
  · obtain ⟨e,he⟩ := hf i
    exact ⟨e.1, (hE i).symm ▸ ⟨e.2,he⟩⟩
  · apply Set.disjoint_left.mpr
    intro e hi hj
    obtain ⟨he,hi'⟩ := (hE i) ▸ hi
    obtain ⟨_hj,hj'⟩ := (hE j) ▸ hj
    exact hij (hi'.symm.trans hj')
  · exact ⟨f ⟨e,he⟩, (hE _).symm ▸ ⟨he,rfl⟩⟩

theorem EdgeColoring.ofSurjective_fibre {G : SimpleGraph V} (f : G.edgeSet → ι)
    (hf : Function.Surjective f) (e : G.edgeSet) (i : ι) :
    f e = i ↔ e.1 ∈ ((EdgeColoring.ofSurjective f hf).color i).edgeSet := by
  have hS : {a : Sym2 V | ∃ ha : a ∈ G.edgeSet, f ⟨a,ha⟩ = i} ⊆ G.edgeSet :=
    fun _ h => h.1
  change f e = i ↔ e.1 ∈ (fromEdgeSet {a : Sym2 V | ∃ ha : a ∈ G.edgeSet, f ⟨a,ha⟩ = i}).edgeSet
  rw [from_subset_edges hS]
  exact ⟨fun h => ⟨e.2,h⟩,fun h => h.2⟩

/-- The one-vertex graph is a tree; this version includes every finite
connected simple graph without imposing the nontriviality convention. -/
theorem color_independent_iff_tree_or_cycle_all {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) : ColorIndependent hG ↔ G.IsTree ∨ G.IsCycles := by
  by_cases hn : 2 ≤ Nat.card V
  · exact color_independent_iff_tree_or_cycle hn hG
  · let _ : Fintype V := Fintype.ofFinite V
    have : Nonempty V := hG.nonempty
    have hs : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    have ht : G.IsTree := IsTree.of_subsingleton
    have hi : ColorIndependent hG := by
      intro ℓ c d
      have hcu := wld_upper hG c
      have hdu := wld_upper hG d
      omega
    exact ⟨fun _ => Or.inl ht, fun _ => hi⟩

theorem wild_max_iff_all {G : SimpleGraph V} (hG : G.Connected) (c : EdgeColoring G ι)
    [Finite V] : wld hG c = Nat.card V - 1 ↔ ¬ RainbowBond c := by
  by_cases hn : 2 ≤ Nat.card V
  · exact wild_max_iff hG c hn
  · have hu := wld_upper hG c
    have hz : wld hG c = Nat.card V - 1 := by omega
    let _ : Fintype V := Fintype.ofFinite V
    have hs : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    have hnb : ¬ RainbowBond c := by
      rintro ⟨A, ⟨a,ha⟩, ⟨b,hb⟩, _⟩
      have h : a = b := Subsingleton.elim _ _
      exact hb (h ▸ ha)
    exact ⟨fun _ => hnb,fun _ => hz⟩

/-- Wild numbers depend on the monochromatic graphs, irrespective of
proof fields in the colour-family representation. -/
theorem wld_congr_colors {G : SimpleGraph V} (hG : G.Connected)
    (c d : EdgeColoring G ι) (hcd : ∀ i, c.color i = d.color i) :
    wld hG c = wld hG d := by
  obtain ⟨W,hW,hsize⟩ := wld_exists hG c
  obtain ⟨X,hX,hxsize⟩ := wld_exists hG d
  have hW' : Wild d W := ⟨hW.1,fun i => hcd i ▸ hW.2 i⟩
  have hX' : Wild c X := ⟨hX.1,fun i => (hcd i).symm ▸ hX.2 i⟩
  exact le_antisymm ((wld_le hG c hX').trans_eq hxsize)
    ((wld_le hG d hW').trans_eq hsize)

/-- Exact Q7.2 statement in terms of arbitrary surjective functions on
the edge set, rather than the equivalent family representation. -/
theorem color_independent_surjections_iff_tree_or_cycle {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) :
    (∀ ℓ : ℕ, ∀ f g : G.edgeSet → Fin ℓ, ∀ (hf : Function.Surjective f)
      (hg : Function.Surjective g),
        wld hG (EdgeColoring.ofSurjective f hf) = wld hG (EdgeColoring.ofSurjective g hg))
      ↔ G.IsTree ∨ G.IsCycles := by
  rw [← color_independent_iff_tree_or_cycle_all hG]
  constructor
  · intro h ℓ c d
    obtain ⟨f,hf,hfc⟩ := c.fibres
    obtain ⟨g,hg,hgd⟩ := d.fibres
    have hc (i : Fin ℓ) : c.color i = (EdgeColoring.ofSurjective f hf).color i := by
      apply edgeSet_inj.mp
      ext e
      constructor
      · intro he
        have hE : e ∈ G.edgeSet := edgeSet_mono (c.le i) he
        exact (EdgeColoring.ofSurjective_fibre f hf ⟨e,hE⟩ i).mp ((hfc _ _).mpr he)
      · intro he
        have hE : e ∈ G.edgeSet := edgeSet_mono ((EdgeColoring.ofSurjective f hf).le i) he
        exact (hfc ⟨e,hE⟩ i).mp ((EdgeColoring.ofSurjective_fibre f hf ⟨e,hE⟩ i).mpr he)
    have hd (i : Fin ℓ) : d.color i = (EdgeColoring.ofSurjective g hg).color i := by
      apply edgeSet_inj.mp
      ext e
      constructor
      · intro he
        have hE : e ∈ G.edgeSet := edgeSet_mono (d.le i) he
        exact (EdgeColoring.ofSurjective_fibre g hg ⟨e,hE⟩ i).mp ((hgd _ _).mpr he)
      · intro he
        have hE : e ∈ G.edgeSet := edgeSet_mono ((EdgeColoring.ofSurjective g hg).le i) he
        exact (hgd ⟨e,hE⟩ i).mp ((EdgeColoring.ofSurjective_fibre g hg ⟨e,hE⟩ i).mpr he)
    rw [wld_congr_colors hG c _ hc, wld_congr_colors hG d _ hd]
    exact h ℓ f g hf hg
  · intro h ℓ f g hf hg
    exact h ℓ (EdgeColoring.ofSurjective f hf) (EdgeColoring.ofSurjective g hg)

#print axioms color_independent_surjections_iff_tree_or_cycle
#print axioms EdgeColoring.ofSurjective_fibre
#print axioms color_independent_iff_tree_or_cycle_all
#print axioms wild_max_iff_all
#print axioms color_independent_iff_tree_or_cycle
#print axioms non_tree_cycle_variation
#print axioms cycle_graph_iff
#print axioms wild_cycle_two
#print axioms wild_cycle_three
#print axioms wild_tree_many
#print axioms wild_two_colors
#print axioms wild_max_iff
#print axioms wild_one_iff
end
end WildNumber
