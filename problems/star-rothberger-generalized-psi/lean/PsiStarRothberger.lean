import PsiCrossingAndTopology

namespace PsiStar
open Set Function Cardinal Order
open scoped Cardinal Topology
noncomputable section

variable {K L : Type} [LinearOrder K] [WellFoundedLT K] [LinearOrder L] [WellFoundedLT L]

def PsiCover (F : L→Set K) (U : Set (Set (K⊕L))) : Prop :=
  (∀ V∈U,psiOpen F V) ∧ ∀ x : K⊕L,∃ V∈U,x∈V

def star {X : Type} (U : Set (Set X)) (V : Set X) : Set X :=
  {x | ∃ W∈U, (W∩V).Nonempty ∧ x∈W}

lemma self_mem_star {X : Type} {U : Set (Set X)} {V : Set X}
    (hV : V∈U) {x : X} (hx : x∈V) : x∈star U V :=
  ⟨V,hV,⟨x,hx,hx⟩,hx⟩

lemma union_le_card {X I : Type} {κ : Cardinal.{0}} (hκ : ℵ₀≤κ)
    (hI : #I≤κ) (B : I→Set X) (hB : ∀ i,#(B i)≤κ) : #(⋃ i,B i)≤κ := by
  apply (mk_iUnion_le B).trans
  exact (mul_le_mul' hI (ciSup_le' hB)).trans_eq (mul_eq_self hκ)

/-- One star of any cover of size at most κ has remainder of size at
most κ. This is the principal new argument answering Problem 4.25. -/
theorem oneStar (h : Frame K L) {F : L→Set K} (hcross : Crossing F)
    {U : Set (Set (K⊕L))} (hU : PsiCover F U) (hUc : #U≤#K) :
    ∃ V∈U,#((star U V)ᶜ : Set (K⊕L))≤#K := by
  choose W hW using fun a : L=>hU.2 (Sum.inr a)
  let assign : L→U := fun a=>⟨W a,(hW a).1⟩
  have hc : ∀ a,∃ δ : K,∀ x∈F a,δ<x → Sum.inl x∈W a :=
    fun a=>hU.1 _ (hW a).1 a (hW a).2
  choose d hd using hc
  obtain ⟨V,hV⟩ := infinite_pigeonhole assign h.regularL.aleph0_le
    (by rw [h.regularL.cof_ord]; exact hUc.trans_lt h.kappa_lt_lambda)
  let Bad := {Z : U // ¬(Z.1∩V.1).Nonempty}
  have hsmall : ∀ Z : Bad, #(assign ⁻¹' {Z.1})≤#K := by
    intro Z
    by_contra hn
    have hz : #L≤#(assign ⁻¹' {Z.1}) := by
      rw [h.succCard]
      exact Order.succ_le_of_lt (lt_of_not_ge hn)
    obtain ⟨a,ha,b,hb,x,hxA,hxB,hpa,hqb⟩ :=
      crossing_large h hcross hV.ge hz d d
    have ha' : assign a=V := ha
    have hb' : assign b=Z.1 := hb
    have heen : W a=V.1 := congrArg Subtype.val ha'
    have heem : W b=Z.1.1 := congrArg Subtype.val hb'
    exact Z.2 ⟨Sum.inl x,heem ▸ hd b x hxB hqb,heen ▸ hd a x hxA hpa⟩
  let R : Set L := ⋃ Z : Bad, assign ⁻¹' {Z.1}
  have hR : #R≤#K :=
    union_le_card h.regularK.aleph0_le ((mk_subtype_le _).trans hUc) _ hsmall
  have hsub : (star U V.1)ᶜ⊆(range (Sum.inl : K→K⊕L)) ∪ Sum.inr '' R := by
    intro x hx
    cases x with
    | inl a => exact Or.inl ⟨a,rfl⟩
    | inr a =>
      have hb : ¬((assign a).1∩V.1).Nonempty := by
        intro hz
        exact hx ⟨W a,(hW a).1,hz,(hW a).2⟩
      exact Or.inr ⟨a,mem_iUnion.2 ⟨⟨assign a,hb⟩,rfl⟩,rfl⟩
  refine ⟨V.1,V.2,(mk_le_mk_of_subset hsub).trans ?_⟩
  apply (mk_union_le _ _).trans
  apply (add_le_add (mk_range_le (f:=Sum.inl)) (mk_image_le.trans hR)).trans_eq
  exact add_eq_self h.regularK.aleph0_le

/-- The source's star-κ-Rothberger property for κ-sized open covers. -/
def StarRothberger (F : L→Set K) : Prop :=
  ∀ U : K→Set (Set (K⊕L)), (∀ i,PsiCover F (U i) ∧ #(U i)=#K) →
    ∃ V : K→Set (K⊕L),(∀ i,V i∈U i) ∧ ∀ x : K⊕L,∃ i,x∈star (U i) (V i)

theorem starRothberger_of_crossing (h : Frame K L) {F : L→Set K}
    (hcross : Crossing F) : StarRothberger F := by
  classical
  have : Infinite K := aleph0_le_mk_iff.1 h.regularK.aleph0_le
  let i₀ : K := Classical.choice (inferInstance : Nonempty K)
  intro U hU
  obtain ⟨V₀,hV₀,hrem⟩ := oneStar h hcross (hU i₀).1 (hU i₀).2.le
  let R : Set (K⊕L) := (star (U i₀) V₀)ᶜ
  have hKrest : #({i₀}ᶜ : Set K)=#K :=
    mk_compl_of_infinite ({i₀} : Set K) (by rw [mk_singleton]; exact one_lt_aleph0.trans_le h.regularK.aleph0_le)
  let e : R ↪ ({i₀}ᶜ : Set K) := Classical.choice ((Cardinal.le_def _ _).1
    (hrem.trans_eq hKrest.symm))
  choose W hW using fun i (x : K⊕L)=>(hU i).1.2 x
  let V : K→Set (K⊕L) := fun i=>if i=i₀ then V₀
    else if h : ∃ x : R,(e x).1=i then W i h.choose.1 else W i (Sum.inl i₀)
  refine ⟨V,?_ ,?_⟩
  · intro i
    unfold V
    split_ifs
    · rwa [‹i=i₀›]
    · exact (hW _ _).1
    · exact (hW _ _).1
  · intro x
    by_cases hx : x∈star (U i₀) V₀
    · exact ⟨i₀,by simpa [V] using hx⟩
    · let x' : R := ⟨x,hx⟩
      let j := (e x').1
      have hj : j≠i₀ := (e x').2
      have he : ∃ y : R,(e y).1=j := ⟨x',rfl⟩
      refine ⟨j,?_⟩
      unfold V
      rw [ite_eq_right hj,dite_eq_left he]
      have hy : he.choose=x' := e.injective (Subtype.ext he.choose_spec)
      rw [hy]
      exact self_mem_star (hW j x).1 (hW j x).2

/-- The generalized Luzin family yields the desired star-κ-Rothberger
space outright; the cardinal-equality hypotheses are handled separately. -/
theorem generalizedPsi_starRothberger (h : Frame K L) :
    StarRothberger (family h) :=
  starRothberger_of_crossing h (generalized_luzin_family h).2.2

end
end PsiStar
