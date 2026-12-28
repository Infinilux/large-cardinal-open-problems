import WAPRamsey
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical
namespace HiddenClique
noncomputable section
variable {A : Type}

abbrev I4 := Fin 4
def nxt : I4→I4 := finRotate 4

def Adj4 (i j : I4) : Prop := i=j ∨ nxt i=j ∨ nxt j=i

theorem edge_adj (i j k : I4) (hi : i=k ∨ i=nxt k) (hj : j=k ∨ j=nxt k) : Adj4 i j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Adj4,nxt]

theorem adjacent_edge (i j : I4) (h : Adj4 i j) : ∃ k : I4, (i=k ∨ i=nxt k) ∧ (j=k ∨ j=nxt k) := by
  rcases h with h|h|h
  · exact ⟨i,Or.inl rfl,Or.inl h.symm⟩
  · exact ⟨i,Or.inl rfl,Or.inr h.symm⟩
  · exact ⟨j,Or.inr h.symm,Or.inl rfl⟩

/-- The four-cycle has no triangle of three distinct petals. -/
theorem no_third (i j k : I4) (hne : i≠j) (hij : Adj4 i j) (hki : Adj4 k i) (hkj : Adj4 k j) : k=i ∨ k=j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Adj4,nxt]

variable (R : Set A) (P : I4→Set A)

def edgeSet (i : I4) : Set A := R∪(P i∪P (nxt i))
def allLabels : Set A := R∪⋃i,P i

variable (disR : ∀ i, Disjoint R (P i)) (disP : Pairwise (Function.onFun Disjoint P))

include disR disP in
theorem petal_in_edge {i k : I4} {x : A} (hx : x∈P i) (he : x∈edgeSet R P k) : i=k ∨ i=nxt k := by
  rcases he with hR|hP|hP
  · exact (Set.disjoint_left.mp (disR i) hR hx).elim
  · by_cases h : i=k; exact Or.inl h
    exact (Set.disjoint_left.mp (disP h) hx hP).elim
  · by_cases h : i=nxt k; exact Or.inr h
    exact (Set.disjoint_left.mp (disP h) hx hP).elim

/-- Glue the four edge diagrams, adding no crossing relations. -/
def unionFour (d : I4→Data A) : Data A where
  G := fun x y => ∃ i,(d i).G x y
  S := fun x y => ∃ i,(d i).S x y
  T := fun x y => ∃ i,(d i).T x y
  U := fun x => ∃ i,(d i).U x
  P := fun Q => ∃ i,(d i).P Q

variable {d : I4→Data A}
variable (hs : ∀ i, Supported (d i) (edgeSet R P i))

theorem edge_subset_all (i : I4) : edgeSet R P i ⊆ allLabels R P := by
  intro x hx
  rcases hx with h|h|h
  · exact Or.inl h
  · exact Or.inr (mem_iUnion.mpr ⟨i,h⟩)
  · exact Or.inr (mem_iUnion.mpr ⟨nxt i,h⟩)

include hs in
theorem four_supported : Supported (unionFour d) (allLabels R P) := by
  constructor
  · rintro x y ⟨i,h⟩; exact ⟨edge_subset_all R P i (hs i |>.G h |>.1),edge_subset_all R P i (hs i |>.G h |>.2)⟩
  · rintro x y ⟨i,h⟩; exact ⟨edge_subset_all R P i (hs i |>.S h |>.1),edge_subset_all R P i (hs i |>.S h |>.2)⟩
  · rintro x y ⟨i,h⟩; exact ⟨edge_subset_all R P i (hs i |>.T h |>.1),edge_subset_all R P i (hs i |>.T h |>.2)⟩
  · rintro x ⟨i,h⟩; exact edge_subset_all R P i (hs i |>.U h)
  · rintro Q ⟨i,h⟩; exact (hs i |>.P h).trans (edge_subset_all R P i)

include hs in
theorem four_agree (ha : ∀ i j, Agree (d i) (d j) (edgeSet R P i ∩ edgeSet R P j)) (i : I4) :
    Agree (unionFour d) (d i) (edgeSet R P i) := by
  constructor
  · intro x hx y hy; constructor
    · rintro ⟨j,h⟩; exact (ha j i |>.G x ⟨(hs j).G h |>.1,hx⟩ y ⟨(hs j).G h |>.2,hy⟩).mp h
    · exact fun h => ⟨i,h⟩
  · intro x hx y hy; constructor
    · rintro ⟨j,h⟩; exact (ha j i |>.S x ⟨(hs j).S h |>.1,hx⟩ y ⟨(hs j).S h |>.2,hy⟩).mp h
    · exact fun h => ⟨i,h⟩
  · intro x hx y hy; constructor
    · rintro ⟨j,h⟩; exact (ha j i |>.T x ⟨(hs j).T h |>.1,hx⟩ y ⟨(hs j).T h |>.2,hy⟩).mp h
    · exact fun h => ⟨i,h⟩
  · intro x hx; constructor
    · rintro ⟨j,h⟩; exact (ha j i |>.U x ⟨(hs j).U h,hx⟩).mp h
    · exact fun h => ⟨i,h⟩
  · intro Q hQ; constructor
    · rintro ⟨j,h⟩; exact (ha j i |>.P Q (fun x hx => ⟨(hs j).P h hx,hQ hx⟩)).mp h
    · exact fun h => ⟨i,h⟩

include disR disP hs in
theorem clique_petal_adj {Q : Set A} (hcl : Clique (unionFour d) Q)
    {i j : I4} {x y : A} (hx : x∈Q∩P i) (hy : y∈Q∩P j) : Adj4 i j := by
  by_cases h : i=j
  · exact Or.inl h
  have hne : x≠y := fun e => Set.disjoint_left.mp (disP h) hx.2 (e.symm ▸ hy.2)
  obtain ⟨k,hg⟩ := hcl x hx.1 y hy.1 hne
  exact edge_adj i j k (petal_in_edge R P disR disP hx.2 ((hs k).G hg).1)
    (petal_in_edge R P disR disP hy.2 ((hs k).G hg).2)

include disR disP hs in
/-- Any clique in the glued diagram lies in one edge diagram. This is
the key square argument, real for arbitrary-size finite certificates. -/
theorem four_clique_side {Q : Set A} (hQ : Q⊆allLabels R P) (hcl : Clique (unionFour d) Q) :
    ∃ i, Q⊆edgeSet R P i := by
  by_cases h : ∃ i j : I4, i≠j ∧ (Q∩P i).Nonempty ∧ (Q∩P j).Nonempty
  · obtain ⟨i,j,hne,⟨x,hx⟩,⟨y,hy⟩⟩ := h
    have hij := clique_petal_adj R P disR disP hs hcl hx hy
    obtain ⟨k,hki,hkj⟩ := adjacent_edge i j hij
    refine ⟨k,?_⟩
    intro z hz
    rcases hQ hz with hr|hp
    · exact Or.inl hr
    obtain ⟨l,hl⟩ := mem_iUnion.mp hp
    have hli := clique_petal_adj R P disR disP hs hcl ⟨hz,hl⟩ hx
    have hlj := clique_petal_adj R P disR disP hs hcl ⟨hz,hl⟩ hy
    rcases no_third i j l hne hij hli hlj with rfl|rfl
    · rcases hki with rfl|h'; exact Or.inr (Or.inl hl); exact Or.inr (Or.inr (h' ▸ hl))
    · rcases hkj with rfl|h'; exact Or.inr (Or.inl hl); exact Or.inr (Or.inr (h' ▸ hl))
  · by_cases h' : ∃ i : I4,(Q∩P i).Nonempty
    · obtain ⟨i,hi⟩ := h'
      refine ⟨i,?_⟩
      intro x hx
      rcases hQ hx with hr|hp
      · exact Or.inl hr
      obtain ⟨j,hj⟩ := mem_iUnion.mp hp
      have he : j=i := by
        by_contra hne
        exact h ⟨j,i,hne,⟨x,hx,hj⟩,hi⟩
      exact Or.inr (Or.inl (he ▸ hj))
    · refine ⟨0,?_⟩
      intro x hx
      rcases hQ hx with hr|hp
      · exact Or.inl hr
      obtain ⟨j,hj⟩ := mem_iUnion.mp hp
      exact (h' ⟨j,x,hx,hj⟩).elim

include disR disP hs in
/-- All certificates in the square are tested wholly in one edge
structure, so its free four-cycle gluing satisfies the legality rule. -/
theorem four_valid (hv : ∀ i, Valid (d i)) (ha : ∀ i j, Agree (d i) (d j) (edgeSet R P i ∩ edgeSet R P j)) :
    Valid (unionFour d) := by
  have hag := four_agree R P hs ha
  refine ⟨fun {_ _} ⟨i,h⟩ => ⟨i,(hv i).symm h⟩,fun x ⟨i,h⟩ => (hv i).irrefl x h,?_,?_⟩
  · rintro Q ⟨i,h⟩
    obtain ⟨hf,hc,hcl⟩ := (hv i).support Q h
    exact ⟨hf,hc,hcl.transfer (hag i).symm ((hs i).P h)⟩
  · intro n r z b hc
    have hQ := hc.subset_of_supported (four_supported R P hs)
    obtain ⟨i,hi⟩ := four_clique_side R P disR disP hs hQ hc.clique
    exact ((hag i).P _ (subset_union_left.trans hi)).trans ((hv i).rule _ _ _ (hc.transfer (hag i) hi))

#print axioms four_clique_side
#print axioms four_valid
end
end HiddenClique
