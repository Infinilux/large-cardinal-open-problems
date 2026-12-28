import PsiStarRothberger

namespace PsiStar
open Set Function Cardinal Order
open scoped Cardinal
noncomputable section

/-- Source's eventually different dominating family definition. The
agreement-set bound is equivalent to eventual difference at a regular
cardinal, since every set of size < κ is bounded. -/
def EventuallyDifferentFamily (K : Type) (E : Set (K→K)) : Prop :=
  ∀ g : K→K,∃ f∈E,#({i : K | f i=g i} : Set K)<#K

def inequalityNumber (K : Type) : Cardinal.{0} :=
  sInf {c | ∃ E : Set (K→K), EventuallyDifferentFamily K E ∧ #E=c}

variable {K L : Type} [LinearOrder K] [WellFoundedLT K] [LinearOrder L] [WellFoundedLT L]

lemma no_small_ED (h : Frame K L) {E : Set (K→K)} (hE : #E≤#K) :
    ¬EventuallyDifferentFamily K E := by
  classical
  have : Nonempty K := mk_ne_zero_iff.1 (aleph0_pos.trans_le h.regularK.aleph0_le).ne'
  let e : E ↪ K := Classical.choice ((Cardinal.le_def _ _).1 hE)
  let g : K→K := fun i=>if h : ∃ f : E,i∈block h (e f) then h.choose.1 i
    else Classical.choice ‹Nonempty K›
  have hagree : ∀ f : E, block h (e f) ⊆ {i | f.1 i=g i} := by
    intro f i hi
    have he : ∃ f : E,i∈block h (e f) := ⟨f,hi⟩
    change f.1 i = g i
    unfold g
    rw [dite_eq_left he]
    have hf : he.choose=f := by
      by_contra hn
      exact Set.disjoint_left.1 (block_disjoint h (fun heq=>hn (e.injective heq)))
        he.choose_spec hi
    rw [hf]
  intro hed
  obtain ⟨f,hf,hfsmall⟩ := hed g
  let f' : E := ⟨f,hf⟩
  exact hfsmall.not_ge ((block_size h (e f')).symm.trans_le
    (mk_le_mk_of_subset (hagree f')))

lemma ED_univ (h : Frame K L) : EventuallyDifferentFamily K (univ : Set (K→K)) := by
  classical
  have : Nontrivial K := one_lt_iff_nontrivial.1 (one_lt_aleph0.trans_le h.regularK.aleph0_le)
  obtain ⟨a,b,hab⟩ := exists_pair_ne K
  intro g
  let f : K→K := fun i=>if g i=a then b else a
  refine ⟨f,mem_univ _,?_⟩
  have he : {i : K | f i=g i}=∅ := by
    ext i
    simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
    unfold f
    split_ifs with h
    · exact h ▸ hab.symm
    · exact Ne.symm h
  rw [he,mk_set_eq_zero_iff.2 (rfl : (∅ : Set K)=∅)]
  exact aleph0_pos.trans_le h.regularK.aleph0_le

lemma inequality_upper (h : Frame K L) : inequalityNumber K≤2^#K := by
  apply csInf_le (OrderBot.bddBelow _)
  refine ⟨univ,ED_univ h,?_⟩
  simp only [mk_univ,Cardinal.mk_arrow,Cardinal.lift_id]
  exact power_eq_two_power h.regularK.aleph0_le
    (natCast_le_aleph0.trans h.regularK.aleph0_le) le_rfl

lemma inequality_lower (h : Frame K L) : #K < inequalityNumber K := by
  have hne : ({c | ∃ E : Set (K→K),EventuallyDifferentFamily K E ∧ #E=c} :
    Set Cardinal.{0}).Nonempty := ⟨#(univ : Set (K→K)),univ,ED_univ h,rfl⟩
  apply lt_of_not_ge
  intro hle
  obtain ⟨E,hE,he⟩ := csInf_mem hne
  exact no_small_ED h (he.trans_le hle) hE

theorem inequality_eq_succ_of_gch (h : Frame K L) (hgch : 2^#K=Order.succ (#K)) :
    inequalityNumber K=Order.succ (#K) := by
  apply le_antisymm
  · rw [← hgch]
    exact inequality_upper h
  · exact Order.succ_le_of_lt (inequality_lower h)

/-- The cofinal family of the source's inclusion poset [λ]^κ. -/
def CofinalUniformFamily (κ : Cardinal.{0}) (L : Type) (E : Set (Set L)) : Prop :=
  (∀ T∈E,#T=κ) ∧ ∀ S : Set L,#S=κ → ∃ T∈E,S⊆T

def uniformCofinality (κ : Cardinal.{0}) (L : Type) : Cardinal.{0} :=
  sInf {c | ∃ E : Set (Set L),CofinalUniformFamily κ L E ∧ #E=c}

def initialSegments (_h : Frame K L) : Set (Set L) :=
  {S | ∃ a : L,#(Iio a)=#K ∧ S=Iio a}

lemma initialSegments_card (_h : Frame K L) : #(initialSegments _h)≤#L :=
  (mk_le_mk_of_subset (show initialSegments _h ⊆ range (Iio : L→Set L) from
    fun _ ⟨a,_,he⟩=>⟨a,he.symm⟩)).trans mk_range_le

lemma initialSegments_cofinal (h : Frame K L) :
    CofinalUniformFamily (#K) L (initialSegments h) := by
  refine ⟨?_ ,?_⟩
  · rintro T ⟨a,ha,rfl⟩
    exact ha
  · intro S hS
    obtain ⟨b,hb⟩ := h.small_boundedL (hS.trans_lt h.kappa_lt_lambda)
    obtain ⟨a,ha,hab⟩ := h.large_unboundedL (S:=univ) (by rw [mk_univ]) b
    have hs : S⊆Iio a := fun x hx=>(hb hx).trans_lt hab
    exact ⟨Iio a,⟨a,le_antisymm (h.index_le a)
      (hS.symm.trans_le (mk_le_mk_of_subset hs)),rfl⟩,hs⟩

lemma uniformFamily_large (h : Frame K L) {E : Set (Set L)}
    (hE : CofinalUniformFamily (#K) L E) : #L≤#E := by
  have hex : ∃ S : Set L,#S=#K :=
    le_mk_iff_exists_set.1 h.kappa_lt_lambda.le
  obtain ⟨S,hS⟩ := hex
  have hcover : (⋃₀ E)=(univ : Set L) := by
    ext x
    simp only [mem_sUnion,mem_univ,iff_true]
    have hS' : #(insert x S : Set L)=#K := by
      refine le_antisymm ((mk_insert_le.trans (by
        rw [hS,add_eq_left h.regularK.aleph0_le (one_le_aleph0.trans h.regularK.aleph0_le)])))
        (hS.symm.trans_le (mk_le_mk_of_subset (subset_insert _ _)))
    obtain ⟨T,hT,hst⟩ := hE.2 _ hS'
    exact ⟨T,hT,hst (mem_insert _ _)⟩
  by_contra hn
  have hsmall : #E≤#K := (Order.lt_succ_iff_of_not_isMax (not_isMax _)).1
    ((lt_of_not_ge hn).trans_eq h.succCard)
  have hc : #(⋃ T : E,T.1)≤#K :=
    union_le_card h.regularK.aleph0_le hsmall _ (fun T=>(hE.1 T.1 T.2).le)
  rw [← sUnion_eq_iUnion,hcover,mk_univ] at hc
  exact h.kappa_lt_lambda.not_ge hc

theorem uniformCofinality_eq (h : Frame K L) : uniformCofinality (#K) L=#L := by
  have hC := initialSegments_cofinal h
  have hU : uniformCofinality (#K) L≤#(initialSegments h) :=
    csInf_le (OrderBot.bddBelow _) ⟨initialSegments h,hC,rfl⟩
  refine le_antisymm (hU.trans (initialSegments_card h)) ?_
  have hn : ({c | ∃ E : Set (Set L),CofinalUniformFamily (#K) L E ∧ #E=c} :
    Set Cardinal.{0}).Nonempty := ⟨#(initialSegments h),initialSegments h,hC,rfl⟩
  obtain ⟨E,hE,he⟩ := csInf_mem hn
  exact (uniformFamily_large h hE).trans_eq he

end
end PsiStar
