module
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

@[expose] public section
namespace TotalCliqueIsolation

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V}

/-- A walk with every vertex lying in a specified admissible region. -/
inductive Via (G : SimpleGraph V) (P : V → Prop) : V → V → Prop
  | refl {v} : P v → Via G P v v
  | tail {u v w} : Via G P u v → G.Adj v w → P w → Via G P u w

def Connected (G : SimpleGraph V) : Prop := ∀ u v, Via G (fun _ => True) u v

/-- Deleting fewer than l vertices leaves all surviving vertices mutually
reachable. The usual size convention is included. -/
def VertexConnected (G : SimpleGraph V) (l : Nat) : Prop :=
  l < Fintype.card V ∧
    ∀ D : Finset V, D.card<l → ∀ a b, a∉D → b∉D → Via G (· ∉ D) a b

def Clique (G : SimpleGraph V) (k : Nat) (A : Finset V) : Prop :=
  A.card=k ∧ ∀ a ∈ A, ∀ b ∈ A, a≠b → G.Adj a b

def Dominated (G : SimpleGraph V) (D : Finset V) (v : V) : Prop :=
  v ∈ D ∨ ∃ a ∈ D, G.Adj a v

/-- No isolates in G[D], and the undominated vertices contain no k-clique. -/
def TotalIsolating (G : SimpleGraph V) (k : Nat) (D : Finset V) : Prop :=
  (∀ a ∈ D, ∃ b ∈ D, G.Adj a b) ∧
  ∀ A : Finset V, Clique G k A → ∃ a ∈ A, Dominated G D a

/-- The witness attains the minimum among actual total isolating sets. -/
def ExactNumber (G : SimpleGraph V) (k m : Nat) : Prop :=
  (∃ D : Finset V, TotalIsolating G k D ∧ D.card=m) ∧
  ∀ D : Finset V, TotalIsolating G k D → m≤D.card

omit [Fintype V] in
private theorem crossing_path {P : V → Prop} (p : Via G P a b) (A : Finset V)
    (ha : a ∈ A) (hb : b ∉ A) : ∃ x ∈ A, ∃ y ∉ A, P y ∧ G.Adj x y := by
  induction p with
  | refl _ => exact (hb ha).elim
  | @tail v w p hav hp ih =>
    by_cases h : v∈A
    · exact ⟨v,h,w,hb,hp,hav⟩
    · exact ih h

omit [Fintype V] in
private theorem crossing_connected (hG : Connected G) (A : Finset V)
    (a : V) (ha : a∈A) (b : V) (hb : b∉A) : ∃ x∈A, ∃ y∉A, G.Adj x y := by
  obtain ⟨x,hx,y,hy,_,he⟩ := crossing_path (hG a b) A ha hb
  exact ⟨x,hx,y,hy,he⟩

omit [Fintype V] [DecidableEq V] in
private theorem another (A : Finset V) (ha : 1<A.card) (a : V) :
    ∃ b∈A, b≠a := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp ha
  by_cases h : x=a
  · exact ⟨y,hy,fun e => hxy (h.trans e.symm)⟩
  · exact ⟨x,hx,h⟩

omit [Fintype V] in
private theorem dominates_clique (hA : Clique G k A) (ha : a∈A) (b : V) :
    ∀ v ∈ A, Dominated G {a,b} v := by
  intro v hv
  by_cases h : v=a
  · exact .inl (by simp [h])
  · exact .inr ⟨a,by simp,hA.2 a ha v hv (Ne.symm h)⟩

omit [Fintype V] in
private theorem pair_total (h : G.Adj a b) : ∀ x ∈ ({a,b} : Finset V),
    ∃ y ∈ ({a,b} : Finset V), G.Adj x y := by
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b,by simp,h⟩
  · exact ⟨a,by simp,(G.adj_comm _ _).mp h⟩

private theorem dominates_enough (S D : Finset V)
    (hS : ∀ x ∈ S, Dominated G D x) (hsize : Fintype.card V < S.card+k) :
    ∀ A : Finset V, Clique G k A → ∃ a ∈ A, Dominated G D a := by
  intro A hA
  by_cases hd : Disjoint S A
  · have hu := Finset.card_le_univ (S ∪ A)
    rw [Finset.card_union_of_disjoint hd,hA.1] at hu
    exact (Nat.not_le_of_lt hsize hu).elim
  · obtain ⟨a,hs,ha⟩ := Finset.not_disjoint_iff.mp hd
    exact ⟨a,ha,hS a hs⟩

private theorem edge_witness (h : G.Adj a b) (S : Finset V)
    (hS : ∀ x∈S, Dominated G {a,b} x) (hsize : Fintype.card V < S.card+k) :
    ∃ D : Finset V, TotalIsolating G k D ∧ D.card=2 := by
  have hn : a≠b := fun e => G.irrefl (e ▸ h)
  exact ⟨{a,b},⟨pair_total h,dominates_enough S _ hS hsize⟩,Finset.card_pair hn⟩

private theorem two_extra_vertices {a b x y : V}
    (h : G.Adj a b) (hA : Clique G k A) (ha : a∈A)
    (hxA : x∉A) (hyA : y∉A) (hxy : x≠y)
    (hx : Dominated G {a,b} x) (hy : Dominated G {a,b} y)
    (hsize : Fintype.card V ≤ 2*k+1) :
    ∃ D : Finset V, TotalIsolating G k D ∧ D.card=2 := by
  let S := insert x (insert y A)
  have hm : S.card = k+2 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy,hxA]),
      Finset.card_insert_of_notMem hyA,hA.1]
  apply edge_witness h S _ (by omega)
  intro t ht
  simp only [S,Finset.mem_insert] at ht
  rcases ht with rfl | rfl | ht
  · exact hx
  · exact hy
  · exact dominates_clique hA ha b t ht

omit [Fintype V] [DecidableEq V] in
theorem lower_two (hA : Clique G k A) (hD : TotalIsolating G k D) : 2≤D.card := by
  obtain ⟨a,_,ha⟩ := hD.2 A hA
  obtain ⟨u,hu⟩ : ∃ u, u∈D := by
    rcases ha with hm | ⟨b,hb,_⟩
    · exact ⟨a,hm⟩
    · exact ⟨b,hb⟩
  obtain ⟨v,hv,he⟩ := hD.1 u hu
  have hn : u≠v := fun h => G.irrefl (h ▸ he)
  exact (Finset.one_lt_card.mpr ⟨u,hu,v,hv,hn⟩)

/-- For 2 ≤ k and n ≤ 2k+1 a connected graph containing a k-clique has
total k-clique isolation number exactly two. -/
theorem exact_two_small_order (hG : Connected G) (hk : 2≤k)
    (hn : Fintype.card V ≤ 2*k+1) (hA : Clique G k A) : ExactNumber G k 2 := by
  classical
  refine ⟨?_,fun D hD => lower_two hA hD⟩
  have hlargeA : 1<A.card := by rw [hA.1]; omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hlargeA
  by_cases hsmall : Fintype.card V < 2*k
  · exact edge_witness (hA.2 a ha b hb hab) A (dominates_clique hA ha b) (by rw [hA.1]; omega)
  · let X := Finset.univ.filter fun x => x∉A ∧ ∃ u∈A, G.Adj u x
    have hX (x : V) : x∈X ↔ x∉A ∧ ∃ u∈A, G.Adj u x := by simp [X]
    by_cases ht : 1<X.card
    · obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp ht
      obtain ⟨hxA,u,hu,hux⟩ := (hX x).mp hx
      obtain ⟨hyA,v,hv,hvy⟩ := (hX y).mp hy
      by_cases huv : u=v
      · subst v
        obtain ⟨w,hw,hwu⟩ := another A hlargeA u
        apply two_extra_vertices (hA.2 u hu w hw hwu.symm) hA hu hxA hyA hxy _ _ hn
        · exact .inr ⟨u,by simp,hux⟩
        · exact .inr ⟨u,by simp,hvy⟩
      · apply two_extra_vertices (hA.2 u hu v hv huv) hA hu hxA hyA hxy _ _ hn
        · exact .inr ⟨u,by simp,hux⟩
        · exact .inr ⟨v,by simp,hvy⟩
    · have hAn : A.card < (Finset.univ : Finset V).card := by
        simp only [Finset.card_univ,hA.1]
        omega
      obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hAn
      obtain ⟨u,hu,x,hxA,hux⟩ := crossing_connected hG A a ha z hz
      have hx : x∈X := (hX x).mpr ⟨hxA,u,hu,hux⟩
      have hUnique (y : V) (hy : y∈X) : y=x := by
        by_cases h : y=x
        · exact h
        · exact (ht (Finset.one_lt_card.mpr ⟨y,hy,x,hx,h⟩)).elim
      let B := insert x A
      have hBn : B.card < (Finset.univ : Finset V).card := by
        simp only [B,Finset.card_insert_of_notMem hxA,Finset.card_univ,hA.1]
        omega
      obtain ⟨z',_,hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card hBn
      obtain ⟨w,hw,y,hyB,hwy⟩ := crossing_connected hG B x (by simp [B]) z' hz'
      have hyA : y∉A := fun h => hyB (Finset.mem_insert_of_mem h)
      have hxy : x≠y := fun h => hyB (by simp [B,h])
      have hwx : w=x := by
        by_cases h : w=x
        · exact h
        · have hwA : w∈A := by simpa [B,h] using hw
          have hy : y∈X := (hX y).mpr ⟨hyA,w,hwA,hwy⟩
          exact (hxy (hUnique y hy).symm).elim
      subst w
      apply two_extra_vertices hux hA hu hxA hyA hxy _ _ hn
      · exact .inl (by simp)
      · exact .inr ⟨x,by simp,hwy⟩

omit [Fintype V] [DecidableEq V] in
theorem exact_zero_no_clique (h : ∀ A : Finset V, ¬Clique G k A) : ExactNumber G k 0 := by
  refine ⟨⟨∅,⟨by simp,?_⟩,by simp⟩,fun _ _ => Nat.zero_le _⟩
  intro A hA
  exact (h A hA).elim

/-- The connectivity range n≤min(2k+l−1,3k−1), written with strict
inequalities to avoid truncated subtraction. -/
theorem exact_two_vertex_connected (hG : VertexConnected G l) (hk : 2≤k)
    (hnl : Fintype.card V < 2*k+l) (hnk : Fintype.card V < 3*k)
    (hA : Clique G k A) : ExactNumber G k 2 := by
  classical
  refine ⟨?_,fun D hD => lower_two hA hD⟩
  have hA2 : 1<A.card := by rw [hA.1]; omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hA2
  by_cases hB : ∃ B : Finset V, Clique G k B ∧ Disjoint A B
  · obtain ⟨B,hB,hdis⟩ := hB
    have hB2 : 1<B.card := by rw [hB.1]; omega
    obtain ⟨v,hv,_,_,_⟩ := Finset.one_lt_card.mp hB2
    let S := A ∪ B
    let R := Finset.univ \ S
    have hS : S.card=2*k := by rw [Finset.card_union_of_disjoint hdis,hA.1,hB.1]; omega
    have hR : R.card<l := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,hS]
      have hfit := Finset.card_le_univ S
      rw [hS] at hfit
      omega
    have haR : a∉R := by simp [R,S,ha]
    have hvR : v∉R := by simp [R,S,hv]
    have hvA : v∉A := Finset.disjoint_left.mp hdis.symm hv
    obtain ⟨x,hx,y,hy,hyR,hxy⟩ := crossing_path (hG.2 R hR a v haR hvR) A ha hvA
    have hyB : y∈B := by simpa [R,S,hy] using hyR
    apply edge_witness hxy S _ (by rw [hS]; omega)
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact dominates_clique hA hx y z hz
    · have hh := dominates_clique hB hyB x z hz
      have hpair : ({y,x} : Finset V) = {x,y} := by ext t; simp [or_comm]
      exact hpair ▸ hh
  · refine ⟨{a,b},⟨pair_total (hA.2 a ha b hb hab),?_⟩,Finset.card_pair hab⟩
    intro B hB'
    have hd : ¬Disjoint A B := fun h => hB ⟨B,hB',h⟩
    obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp hd
    exact ⟨x,hy,dominates_clique hA ha b _ hx⟩

noncomputable def closedNeighborhood (G : SimpleGraph V) (a : V) : Finset V := by
  classical
  exact Finset.univ.filter fun x => x=a ∨ G.Adj a x

@[simp] theorem mem_closedNeighborhood :
    x∈closedNeighborhood G a ↔ x=a ∨ G.Adj a x := by
  classical
  simp [closedNeighborhood]

private theorem edge_closed_neighbors (a b : V) :
    ∀ x ∈ closedNeighborhood G a ∪ closedNeighborhood G b, Dominated G {a,b} x := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · rcases mem_closedNeighborhood.mp hx with rfl | he
    · exact .inl (by simp)
    · exact .inr ⟨a, by simp, he⟩
  · rcases mem_closedNeighborhood.mp hx with rfl | he
    · exact .inl (by simp)
    · exact .inr ⟨b, by simp, he⟩

private theorem same_on_walk (p : Via G P a b)
    (h : ∀ u v, G.Adj u v → closedNeighborhood G u = closedNeighborhood G v) :
    closedNeighborhood G a = closedNeighborhood G b := by
  induction p with
  | refl _ => rfl
  | tail _ hadj _ ih => exact ih.trans (h _ _ hadj)

/-- The exact-two minimum-degree range. The closed neighborhood lower
bound l+1 is the minimum degree lower bound l in a simple graph. -/
theorem exact_two_minimum_degree (hG : Connected G) (hk : 2≤k)
    (hn : Fintype.card V ≤ k+l+1) (hdeg : ∀ a, l+1 ≤ (closedNeighborhood G a).card)
    (hA : Clique G k A) : ExactNumber G k 2 := by
  classical
  refine ⟨?_,fun D hD => lower_two hA hD⟩
  by_cases h : ∃ a b, G.Adj a b ∧ closedNeighborhood G a ≠ closedNeighborhood G b
  · obtain ⟨a,b,he,hne⟩ := h
    let S := closedNeighborhood G a ∪ closedNeighborhood G b
    have hS : l+2 ≤ S.card := by
      by_cases hc : l+2 ≤ S.card
      · exact hc
      · have h₁ := hdeg a
        have h₂ := hdeg b
        have ha : closedNeighborhood G a = S :=
          Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
        have hb : closedNeighborhood G b = S :=
          Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
        exact (hne (ha.trans hb.symm)).elim
    exact edge_witness he S (edge_closed_neighbors a b) (by omega)
  · have hall (u v : V) (he : G.Adj u v) :
        closedNeighborhood G u = closedNeighborhood G v := by
      by_cases hs : closedNeighborhood G u = closedNeighborhood G v
      · exact hs
      · exact (h ⟨u,v,he,hs⟩).elim
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (by rw [hA.1]; omega : 1<A.card)
    have he := hA.2 a ha b hb hab
    refine ⟨{a,b},⟨pair_total he,?_⟩,Finset.card_pair hab⟩
    intro B hB
    obtain ⟨x,hx,_,_,_⟩ := Finset.one_lt_card.mp (by rw [hB.1]; omega : 1<B.card)
    have hm : x∈closedNeighborhood G x := mem_closedNeighborhood.mpr (.inl rfl)
    have hh : closedNeighborhood G a = closedNeighborhood G x := same_on_walk (hG a x) hall
    have hx' : x∈closedNeighborhood G a := hh.symm ▸ hm
    exact ⟨x,hx,edge_closed_neighbors a b x (Finset.mem_union_left _ hx')⟩

/-- Complete graphs attain two whenever k≥2 and there are at least k vertices. -/
theorem complete_graph_attains_two (hk : 2≤k) (hn : k≤Fintype.card V) :
    ExactNumber (⊤ : SimpleGraph V) k 2 := by
  obtain ⟨A,_,hAc⟩ := Finset.exists_subset_card_eq (by simpa using hn : k ≤ (Finset.univ : Finset V).card)
  have hA : Clique (⊤ : SimpleGraph V) k A := ⟨hAc,fun a _ b _ hab => (SimpleGraph.top_adj a b).mpr hab⟩
  refine ⟨?_,fun D hD => lower_two hA hD⟩
  obtain ⟨a,_,b,_,hab⟩ := Finset.one_lt_card.mp (by rw [hAc]; omega : 1<A.card)
  have he := (SimpleGraph.top_adj a b).mpr hab
  refine ⟨{a,b},⟨pair_total he,?_⟩,Finset.card_pair hab⟩
  intro B hB
  obtain ⟨x,hx,_,_,_⟩ := Finset.one_lt_card.mp (by rw [hB.1]; omega : 1<B.card)
  refine ⟨x,hx,?_⟩
  by_cases h : x=a
  · exact .inl (by simp [h])
  · exact .inr ⟨a,by simp,(SimpleGraph.top_adj a x).mpr (Ne.symm h)⟩

#print axioms exact_two_small_order
#print axioms exact_zero_no_clique
#print axioms exact_two_vertex_connected
#print axioms exact_two_minimum_degree
#print axioms complete_graph_attains_two

end TotalCliqueIsolation
