import ConnectivitySmallOrder

namespace TotalCliqueIsolation

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V}

def withoutEdge (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ ((u=a ∧ v=b) ∨ (u=b ∧ v=a))
  symm := ⟨by
    intro u v h
    exact ⟨(G.adj_comm _ _).mp h.1,fun k => by
      rcases k with k | k
      · exact h.2 (.inr ⟨k.2,k.1⟩)
      · exact h.2 (.inl ⟨k.2,k.1⟩)⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- Connectivity is preserved after deleting any single undirected edge.
Deleting a nonedge is allowed and does nothing. -/
def TwoEdgeConnected (G : SimpleGraph V) : Prop :=
  Connected G ∧ ∀ a b, Connected (withoutEdge G a b)

omit [Fintype V] in
private theorem path_cross (p : Via G P a b) (S : Finset V) (ha : a∈S) (hb : b∉S) :
    ∃ u∈S, ∃ v∉S, G.Adj u v := by
  induction p with
  | refl _ => exact (hb ha).elim
  | @tail u v _ he _ ih =>
    by_cases h : u∈S
    · exact ⟨u,h,v,hb,he⟩
    · exact ih h

omit [Fintype V] in
private theorem two_total (h : G.Adj a b) :
    ∀ x∈({a,b} : Finset V), ∃ y∈({a,b} : Finset V), G.Adj x y := by
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b,by simp,h⟩
  · exact ⟨a,by simp,(G.adj_comm _ _).mp h⟩

omit [Fintype V] in
private theorem vertex_in_clique_dom (hA : Clique G k A) (ha : a∈A) (b : V) (x : V) (hx : x∈A) :
    Dominated G {a,b} x := by
  by_cases he : x=a
  · exact .inl (by simp [he])
  · exact .inr ⟨a,by simp,hA.2 a ha x hx (Ne.symm he)⟩

private theorem enough (h : G.Adj a b) (S : Finset V)
    (hS : ∀ x∈S, Dominated G {a,b} x) (hsize : Fintype.card V < S.card+k) :
    ∃ D : Finset V, TotalIsolating G k D ∧ D.card=2 := by
  have hab : a≠b := fun e => G.irrefl (e ▸ h)
  refine ⟨{a,b},⟨two_total h,?_⟩,Finset.card_pair hab⟩
  intro A hA
  by_cases hd : Disjoint S A
  · have hu := Finset.card_le_univ (S∪A)
    rw [Finset.card_union_of_disjoint hd,hA.1] at hu
    exact (Nat.not_le_of_lt hsize hu).elim
  · obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp hd
    exact ⟨x,hy,hS x hx⟩

def Attached (G : SimpleGraph V) (A : Finset V) (p : V) : Prop :=
  ∃ a∈A, G.Adj p a

omit [Fintype V] in
private theorem attaches_some (hG : Connected G) {A B : Finset V} {a q p : V}
    (ha : a∈A) (hp : p∉A) (hcover : ∀ x, x∈A ∨ x∈B ∨ x=p ∨ x=q)
    (hcross : ∀ u∈A, ∀ v∈B, ¬ G.Adj u v) : Attached G A p ∨ Attached G A q := by
  obtain ⟨u,hu,v,hv,he⟩ := path_cross (hG a p) A ha hp
  rcases hcover v with h | h | rfl | rfl
  · exact (hv h).elim
  · exact (hcross u hu v h he).elim
  · exact .inl ⟨u,hu,(G.adj_comm _ _).mp he⟩
  · exact .inr ⟨u,hu,(G.adj_comm _ _).mp he⟩

omit [Fintype V] in
private theorem no_one_edge_split (hG : TwoEdgeConnected G) {A B : Finset V} {p q a b : V}
    (ha : a∈A) (hb : b∈B) (hdis : Disjoint A B) (hpB : p∉B)
    (hcover : ∀ x, x∈A ∨ x∈B ∨ x=p ∨ x=q)
    (hcross : ∀ u∈A, ∀ v∈B, ¬ G.Adj u v)
    (hp : ¬ Attached G B p) (hq : ¬ Attached G A q) : False := by
  have hb' : b∉insert p A := by
    have hne : b≠p := fun h => hpB (h ▸ hb)
    simp [hne,Finset.disjoint_left.mp hdis.symm hb]
  obtain ⟨x,hx,y,hy,he⟩ := path_cross (hG.2 p q a b) (insert p A)
    (Finset.mem_insert_of_mem ha) hb'
  have ha' : y∉A := fun e => hy (Finset.mem_insert_of_mem e)
  have hp' : y≠p := fun e => hy (by simp [e])
  have hy' : y∈B ∨ y=q := by
    rcases hcover y with h | h | h | h
    · exact (ha' h).elim
    · exact .inl h
    · exact (hp' h).elim
    · exact .inr h
  rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases hy' with hy' | rfl
  · exact hp ⟨y,hy',he.1⟩
  · exact he.2 (.inl ⟨rfl,rfl⟩)
  · exact hcross x hx y hy' he.1
  · exact hq ⟨x,hx,(G.adj_comm _ _).mp he.1⟩

omit [Fintype V] in
private theorem a_common_connector (hG : TwoEdgeConnected G) {A B : Finset V} {a b p q : V}
    (ha : a∈A) (hb : b∈B) (hdis : Disjoint A B)
    (hpA : p∉A) (hpB : p∉B) (hqB : q∉B)
    (hcover : ∀ x, x∈A ∨ x∈B ∨ x=p ∨ x=q)
    (hcross : ∀ u∈A, ∀ v∈B, ¬ G.Adj u v) :
    (Attached G A p ∧ Attached G B p) ∨ (Attached G A q ∧ Attached G B q) := by
  have hrev (u : V) (hu : u∈B) (v : V) (hv : v∈A) : ¬ G.Adj u v :=
    fun he => hcross v hv u hu ((G.adj_comm _ _).mp he)
  have hc' x : x∈B ∨ x∈A ∨ x=p ∨ x=q := by
    rcases hcover x with h | h | h | h <;> tauto
  rcases attaches_some hG.1 ha hpA hcover hcross with hAp | hAq <;>
    rcases attaches_some hG.1 hb hpB hc' hrev with hBp | hBq
  · exact .inl ⟨hAp,hBp⟩
  · by_cases hp : Attached G B p
    · exact .inl ⟨hAp,hp⟩
    · by_cases hq : Attached G A q
      · exact .inr ⟨hq,hBq⟩
      · exact (no_one_edge_split hG ha hb hdis hpB hcover hcross hp hq).elim
  · by_cases hq : Attached G B q
    · exact .inr ⟨hAq,hq⟩
    · by_cases hp : Attached G A p
      · exact .inl ⟨hp,hBp⟩
      · have hc x : x∈A ∨ x∈B ∨ x=q ∨ x=p := by rcases hcover x with h | h | h | h <;> tauto
        exact (no_one_edge_split hG ha hb hdis hqB hc hcross hq hp).elim
  · exact .inr ⟨hAq,hBq⟩

omit [Fintype V] in
private theorem remaining_clique {A B : Finset V} {p q a b : V}
    (hk : 1≤k) (hA : Clique G k A) (hB : Clique G k B)
    (ha : a∈A) (hb : b∈B) (hqB : q∉B)
    (hpa : G.Adj p a) (hpb : G.Adj p b)
    (hcover : ∀ x, x∈A ∨ x∈B ∨ x=p ∨ x=q)
    (hfail : ¬ TotalIsolating G k {a,p}) :
    ∀ z∈B.erase b, G.Adj q z := by
  classical
  obtain ⟨C,hC,hCD⟩ : ∃ C : Finset V, Clique G k C ∧ ∀ z∈C, ¬Dominated G {a,p} z := by
    by_cases h : ∃ C : Finset V, Clique G k C ∧ ∀ z∈C, ¬Dominated G {a,p} z
    · exact h
    · exfalso
      apply hfail
      refine ⟨two_total ((G.adj_comm _ _).mp hpa),?_⟩
      intro C hC
      by_cases he : ∃ z∈C, Dominated G {a,p} z
      · exact he
      · exact (h ⟨C,hC,fun z hz hd => he ⟨z,hz,hd⟩⟩).elim
  let S := insert q (B.erase b)
  have hCS : C⊆S := by
    intro z hz
    rcases hcover z with h | h | h | h
    · exact (hCD z hz (vertex_in_clique_dom hA ha p z h)).elim
    · have hne : z≠b := fun e => hCD z hz (.inr ⟨p,by simp,e.symm ▸ hpb⟩)
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne,h⟩)
    · subst z
      exact (hCD p hz (.inl (by simp))).elim
    · subst z
      exact Finset.mem_insert_self _ _
  have hsCard : S.card=k := by
    have hqE : q∉B.erase b := fun h => hqB (Finset.mem_erase.mp h).2
    rw [Finset.card_insert_of_notMem hqE,Finset.card_erase_of_mem hb,hB.1]
    omega
  have hEq : C=S := Finset.eq_of_subset_of_card_le hCS (by rw [hsCard,hC.1])
  intro z hz
  have hn : q≠z := fun e => hqB (e ▸ (Finset.mem_erase.mp hz).2)
  exact hC.2 q (hEq.symm ▸ Finset.mem_insert_self q (B.erase b))
    z (hEq.symm ▸ Finset.mem_insert_of_mem hz) hn

omit [Fintype V] in
private theorem pair_swap (a b : V) : ({a,b} : Finset V) = {b,a} := by
  ext t
  simp [or_comm]

private theorem shared_connector_witness {A B : Finset V} {p q : V}
    (hk : 3≤k) (hn : Fintype.card V=2*k+2)
    (hA : Clique G k A) (hB : Clique G k B) (hdis : Disjoint A B)
    (hqA : q∉A) (hqB : q∉B) (hcover : ∀ x, x∈A ∨ x∈B ∨ x=p ∨ x=q)
    (hpA : Attached G A p) (hpB : Attached G B p) :
    ∃ D : Finset V, TotalIsolating G k D ∧ D.card=2 := by
  obtain ⟨a,ha,hpa⟩ := hpA
  obtain ⟨b,hb,hpb⟩ := hpB
  have hpa' : a≠p := fun h => G.irrefl (h ▸ hpa)
  have hpb' : b≠p := fun h => G.irrefl (h ▸ hpb)
  by_cases h1 : TotalIsolating G k {a,p}
  · exact ⟨{a,p},h1,Finset.card_pair hpa'⟩
  by_cases h2 : TotalIsolating G k {b,p}
  · exact ⟨{b,p},h2,Finset.card_pair hpb'⟩
  have hcov' x : x∈B ∨ x∈A ∨ x=p ∨ x=q := by
    rcases hcover x with h | h | h | h <;> tauto
  have qB := remaining_clique (by omega) hA hB ha hb hqB hpa hpb hcover h1
  have qA := remaining_clique (by omega) hB hA hb ha hqA hpb hpa hcov' h2
  have hA' : 1<(A.erase a).card := by rw [Finset.card_erase_of_mem ha,hA.1]; omega
  have hB' : 1<(B.erase b).card := by rw [Finset.card_erase_of_mem hb,hB.1]; omega
  obtain ⟨a',ha',_,_,_⟩ := Finset.one_lt_card.mp hA'
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hB'
  have huA := Finset.disjoint_left.mp hdis.symm (Finset.mem_erase.mp hu).2
  have hvA := Finset.disjoint_left.mp hdis.symm (Finset.mem_erase.mp hv).2
  let S := insert q (insert u (insert v A))
  have hS : S.card=k+3 := by
    have hqu : q≠u := fun e => hqB (e.symm ▸ (Finset.mem_erase.mp hu).2)
    have hqv : q≠v := fun e => hqB (e.symm ▸ (Finset.mem_erase.mp hv).2)
    rw [Finset.card_insert_of_notMem (by simp [hqu,hqv,hqA]),
      Finset.card_insert_of_notMem (by simp [huv,huA]),Finset.card_insert_of_notMem hvA,hA.1]
  apply enough ((G.adj_comm _ _).mp (qA a' ha')) S _ (by rw [hS]; omega)
  intro z hz
  simp only [S,Finset.mem_insert] at hz
  rcases hz with hz | hz | hz | hz
  · subst z; exact .inl (by simp)
  · subst z; exact .inr ⟨q,by simp,qB u hu⟩
  · subst z; exact .inr ⟨q,by simp,qB v hv⟩
  · exact vertex_in_clique_dom hA (Finset.mem_erase.mp ha').2 q z hz

/-- The remaining small-order extension: if the graph has no bridge,
k≥3, and n≤2k+2, its total k-clique isolation number is 2 whenever
a k-clique exists. -/
theorem exact_two_two_edge_connected (hG : TwoEdgeConnected G) (hk : 3≤k)
    (hn : Fintype.card V≤2*k+2) (hA : Clique G k A) : ExactNumber G k 2 := by
  classical
  by_cases hsmall : Fintype.card V≤2*k+1
  · exact exact_two_small_order hG.1 (by omega) hsmall hA
  have hn' : Fintype.card V=2*k+2 := by omega
  refine ⟨?_,fun D hD => lower_two hA hD⟩
  obtain ⟨a,ha,a',ha',haa⟩ := Finset.one_lt_card.mp (by rw [hA.1]; omega : 1<A.card)
  by_cases hB : ∃ B : Finset V, Clique G k B ∧ Disjoint A B
  · obtain ⟨B,hB,hdis⟩ := hB
    obtain ⟨b,hb,_,_,_⟩ := Finset.one_lt_card.mp (by rw [hB.1]; omega : 1<B.card)
    let S := A∪B
    have hS : S.card=2*k := by rw [Finset.card_union_of_disjoint hdis,hA.1,hB.1]; omega
    by_cases hcross : ∃ u∈A, ∃ v∈B, G.Adj u v
    · obtain ⟨u,hu,v,hv,he⟩ := hcross
      apply enough he S _ (by rw [hS]; omega)
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact vertex_in_clique_dom hA hu v x h
      · exact pair_swap v u ▸ vertex_in_clique_dom hB hv u x h
    · have hc (u : V) (hu : u∈A) (v : V) (hv : v∈B) : ¬G.Adj u v :=
        fun h => hcross ⟨u,hu,v,hv,h⟩
      let R := Finset.univ \ S
      have hR : R.card=2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,hS,hn']
        omega
      obtain ⟨p,q,_,hpq⟩ := Finset.card_eq_two.mp hR
      have pR : p∈R := by rw [hpq]; simp
      have qR : q∈R := by rw [hpq]; simp
      have hpA : p∉A := fun h => (Finset.mem_sdiff.mp pR).2 (Finset.mem_union_left _ h)
      have hpB : p∉B := fun h => (Finset.mem_sdiff.mp pR).2 (Finset.mem_union_right _ h)
      have hqA : q∉A := fun h => (Finset.mem_sdiff.mp qR).2 (Finset.mem_union_left _ h)
      have hqB : q∉B := fun h => (Finset.mem_sdiff.mp qR).2 (Finset.mem_union_right _ h)
      have hcover (x : V) : x∈A ∨ x∈B ∨ x=p ∨ x=q := by
        by_cases h : x∈S
        · rcases Finset.mem_union.mp h with h | h
          · exact .inl h
          · exact .inr (.inl h)
        · have hh := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,h⟩
          change x∈R at hh
          rw [hpq] at hh
          exact .inr (.inr (by simpa using hh))
      rcases a_common_connector hG ha hb hdis hpA hpB hqB hcover hc with h | h
      · exact shared_connector_witness hk hn' hA hB hdis hqA hqB hcover h.1 h.2
      · have hcover' x : x∈A ∨ x∈B ∨ x=q ∨ x=p := by
          rcases hcover x with h | h | h | h <;> tauto
        exact shared_connector_witness hk hn' hA hB hdis hpA hpB hcover' h.1 h.2
  · refine ⟨{a,a'},⟨two_total (hA.2 a ha a' ha' haa),?_⟩,Finset.card_pair haa⟩
    intro B hB'
    have h : ¬Disjoint A B := fun h => hB ⟨B,hB',h⟩
    obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp h
    exact ⟨x,hy,vertex_in_clique_dom hA ha a' x hx⟩

#print axioms exact_two_two_edge_connected

end TotalCliqueIsolation
