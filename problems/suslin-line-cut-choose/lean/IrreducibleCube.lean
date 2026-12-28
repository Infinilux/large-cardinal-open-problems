import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Order
import Mathlib.Order.Zorn

/-!
Compact irreducible restrictions and finite coordinate decisions in actual
Cantor cubes. Auxiliary proof for Chiozini--Csernák--Soukup Problem 7.2
(arXiv:2510.05754v3, PDF numbering).
-/
namespace CubeGames
open Set Function
open scoped Topology
noncomputable section

variable {X I : Type*} [TopologicalSpace X] [CompactSpace X]

def cylinder (F : Finset I) (z : I → Bool) : Set (I → Bool) :=
  {v | ∀ i ∈ F, v i = z i}

lemma cylinder_closed (F : Finset I) (z : I → Bool) : IsClosed (cylinder F z) := by
  convert (isClosed_iInter fun i : I => isClosed_iInter fun _ : i∈F =>
    isClosed_eq (continuous_apply i) (continuous_const (y:=z i))) using 1
  ext v; simp [cylinder]

lemma cylinder_inside {O : Set (I → Bool)} (hO : IsOpen O) {z : I → Bool} (hz : z∈O) :
    ∃ F : Finset I, cylinder F z ⊆ O := by
  obtain ⟨F,u,hu,hs⟩ := isOpen_pi_iff.1 hO z hz
  refine ⟨F,fun v hv => hs ?_⟩
  intro i hi
  rw [hv i hi]
  exact (hu i hi).2

/-- Intersections of a descending family of nonempty compact closed sets
are nonempty, and a continuous image commutes with this intersection. The
ambient full space handles an empty history. -/
lemma image_iInter_chain {Y J : Type*} [TopologicalSpace Y] [T2Space Y]
    [LinearOrder J] {q : X→Y} (hq : Continuous q) {D : J→Set X}
    (hD : ∀ j, IsClosed (D j)) (hanti : Antitone D)
    (hsur : Surjective q) :
    q '' (⋂ j, D j) = ⋂ j, q '' D j := by
  apply Subset.antisymm
  · rintro y ⟨x,hx,rfl⟩
    exact mem_iInter.2 fun j => ⟨x,mem_iInter.1 hx j,rfl⟩
  · intro y hy
    by_cases hJ : Nonempty J
    · have : Nonempty J := hJ
      let E : J→Set X := fun j => D j ∩ q ⁻¹' {y}
      have hc : ∀ j,IsClosed (E j) := fun j =>
        (hD j).inter (isClosed_singleton.preimage hq)
      have hd : Directed (· ⊇ ·) E := by
        intro a b
        refine ⟨max a b,?_,?_⟩
        · exact inter_subset_inter_left _ (hanti (le_max_left a b))
        · exact inter_subset_inter_left _ (hanti (le_max_right a b))
      have hn : ∀ j,(E j).Nonempty := by
        intro j
        obtain ⟨x,hx,he⟩ := mem_iInter.1 hy j
        exact ⟨x,hx,he⟩
      obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        E hd hn (fun j => (hc j).isCompact) hc
      exact ⟨x,mem_iInter.2 fun j => (mem_iInter.1 hx j).1,
        (mem_iInter.1 hx (Classical.choice hJ)).2⟩
    · obtain ⟨x,rfl⟩ := hsur y
      exact ⟨x,mem_iInter.2 fun j => (hJ ⟨j⟩).elim,rfl⟩

/-- Zorn minimum among closed subsets with exactly a prescribed image. -/
lemma exists_irreducible {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {q : X→Y} (hq : Continuous q)
    {K : Set X} (hK : IsClosed K) :
    ∃ L : Set X, IsClosed L ∧ L ⊆ K ∧ q '' L=q '' K ∧
      ∀ M : Set X, IsClosed M → M⊆L → q '' M=q '' K → M=L := by
  let P : Set (Set X) := {L | IsClosed L ∧ L ⊆ K ∧ q '' L=q '' K}
  have hPm : K∈P := ⟨hK,Subset.rfl,rfl⟩
  obtain ⟨L,hL,hmin⟩ := zorn_superset P (by
    intro c hc hchain
    by_cases hn : c.Nonempty
    · let L := ⋂₀ c
      have hcl : IsClosed L := isClosed_sInter fun t ht => (hc ht).1
      have hsub : L⊆K := by
        obtain ⟨t,ht⟩ := hn
        exact (sInter_subset_of_mem ht).trans (hc ht).2.1
      have himg : q '' L = q '' K := by
        apply Subset.antisymm (image_mono hsub)
        intro y hy
        let E : Set X → Set X := fun t => t ∩ q ⁻¹' {y}
        let F : {t // t∈c} → Set X := fun t => E t.1
        have : Nonempty {t // t∈c} := ⟨⟨hn.choose,hn.choose_spec⟩⟩
        have hF : ∀ t, IsClosed (F t) := fun t =>
          (hc t.2).1.inter (isClosed_singleton.preimage hq)
        have hd : Directed (· ⊇ ·) F := by
          intro a b
          rcases hchain.total a.2 b.2 with hab | hba
          · exact ⟨a,Subset.rfl,inter_subset_inter_left _ hab⟩
          · exact ⟨b,inter_subset_inter_left _ hba,Subset.rfl⟩
        have hne : ∀ t,(F t).Nonempty := by
          intro t
          have ht : y∈q '' t.1 := (hc t.2).2.2.symm ▸ hy
          obtain ⟨x,hx,he⟩ := ht
          exact ⟨x,hx,he⟩
        obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
          F hd hne (fun t => (hF t).isCompact) hF
        refine ⟨x,mem_sInter.2 fun t ht => (mem_iInter.1 hx ⟨t,ht⟩).1,?_⟩
        exact (mem_iInter.1 hx ⟨hn.choose,hn.choose_spec⟩).2
      exact ⟨L,⟨hcl,hsub,himg⟩,fun t ht => sInter_subset_of_mem ht⟩
    · exact ⟨K,hPm,fun t ht => (hn ⟨t,ht⟩).elim⟩)
  refine ⟨L,hL.1,hL.2.1,hL.2.2,?_⟩
  intro M hM hsub himg
  exact Subset.antisymm hsub (hmin ⟨hM,hsub.trans hL.2.1,himg⟩ hsub)

/-- One arbitrary open query can be answered while restricting its image
by only finitely many coordinate equalities. -/
lemma one_query {q : X→(I→Bool)} (hq : Continuous q)
    {K : Set X} (hK : IsClosed K) (hne : K.Nonempty)
    {U : Set X} (hU : IsOpen U) :
    ∃ (V : Set X) (F : Finset I) (z : I→Bool) (answer : Bool),
      IsClosed V ∧ V.Nonempty ∧ V⊆K ∧
      V⊆(if answer then U else Uᶜ) ∧
      q '' V = (q '' K) ∩ cylinder F z := by
  obtain ⟨L,hL,hsub,himg,hmin⟩ := exists_irreducible hq hK
  by_cases hempty : L ∩ U = ∅
  · refine ⟨L,∅,fun _ => false,false,hL,?_,hsub,?_,?_⟩
    · have : (q '' L).Nonempty := himg.symm ▸ hne.image q
      exact this.of_image
    · intro x hx
      simp only [Bool.false_eq_true, ↓reduceIte, mem_compl_iff]
      intro hu
      have : x∈L∩U := ⟨hx,hu⟩
      rw [hempty] at this
      exact this.elim
    · rw [himg]
      simp [cylinder]
  · have hNE : (L∩U).Nonempty := nonempty_iff_ne_empty.2 hempty
    have hclosed : IsClosed (L\U) := hL.sdiff hU
    have hproper : L\U ≠ L := by
      obtain ⟨x,hx,hu⟩ := hNE
      intro he
      have hx' : x∈L\U := he.symm ▸ hx
      exact hx'.2 hu
    have hnot : q '' (L\U) ≠ q '' K := by
      intro he
      exact hproper (hmin _ hclosed sdiff_subset he)
    have himgsub : q '' (L\U) ⊆ q '' K := image_mono (sdiff_subset.trans hsub)
    have hd : ((q '' K) \ (q '' (L\U))).Nonempty :=
      nonempty_iff_ne_empty.2 (by
        intro he
        apply hnot (Subset.antisymm himgsub ?_)
        intro y hy
        by_contra hy
        have hh : y ∈ q '' K \ q '' (L\U) := ⟨‹y∈q '' K›,hy⟩
        rw [he] at hh
        exact hh.elim)
    obtain ⟨z,hz,hout⟩ := hd
    have hO : IsOpen ((q '' (L\U))ᶜ) :=
      (hclosed.isCompact.image hq).isClosed.isOpen_compl
    obtain ⟨F,hF⟩ := cylinder_inside hO hout
    let V := L ∩ q ⁻¹' cylinder F z
    have hV : IsClosed V := hL.inter ((cylinder_closed F z).preimage hq)
    have hVs : V⊆L := inter_subset_left
    have hVu : V⊆U := by
      intro x hx
      by_contra hxu
      exact (hF hx.2) ⟨x,⟨hx.1,hxu⟩,rfl⟩
    have hVe : q '' V = q '' K ∩ cylinder F z := by
      rw [image_inter_preimage, himg]
    have hVn : V.Nonempty := by
      have : z∈q '' V := hVe.symm ▸ ⟨hz,fun _ _ => rfl⟩
      obtain ⟨x,hx,_⟩ := this
      exact ⟨x,hx⟩
    exact ⟨V,F,z,true,hV,hVn,hVs.trans hsub,hVu,hVe⟩

end
end CubeGames
