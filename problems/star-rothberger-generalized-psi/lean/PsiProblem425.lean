import PsiCardinalInvariants

/-!
# Alam--Chandra Problem 4.25 (arXiv:2611.40859v1, PDF p. 26)
The proposed implication is false under the stated local cardinal
arithmetic assumptions, in particular under CH and 2^ω₁=ω₂.
This is a conditional counterexample, not a proof that ZFC proves CH.
-/
namespace PsiStar
open Set Function Cardinal Order
open scoped Cardinal Topology
noncomputable section

def powerBelow (κ : Cardinal.{0}) : Cardinal.{0} :=
  sSup ((fun μ : Cardinal.{0}=>κ^μ) '' Iio κ)

lemma powerBelow_eq (κ : Cardinal.{0}) (hκ : ℵ₀≤κ)
    (hpow : ∀ μ<κ,κ^μ≤κ) : powerBelow κ=κ := by
  have h1 : 1<κ := one_lt_aleph0.trans_le hκ
  have hm : κ∈((fun μ : Cardinal.{0}=>κ^μ) '' Iio κ) := ⟨1,h1,by simp⟩
  have hb : BddAbove ((fun μ : Cardinal.{0}=>κ^μ) '' Iio κ) :=
    ⟨κ,by rintro _ ⟨x,hx,rfl⟩; exact hpow _ hx⟩
  exact le_antisymm (csSup_le ⟨_,hm⟩ (by rintro _ ⟨x,hx,rfl⟩; exact hpow _ hx)) (le_csSup hb hm)

lemma powerBelow_alephOne_of_CH (hCH : (2 : Cardinal.{0})^ℵ₀=ℵ₁) :
    powerBelow ℵ₁=ℵ₁ := by
  apply powerBelow_eq ℵ₁ aleph0_lt_aleph_one.le
  intro μ hμ
  have hle := lt_aleph_one_iff.1 hμ
  apply (power_le_power_left (ne_of_gt (aleph0_pos.trans aleph0_lt_aleph_one)) hle).trans
  rw [← hCH,← power_mul,aleph0_mul_aleph0]

abbrev KType (κ : Cardinal.{0}) := κ.ord.ToType
abbrev LType (κ : Cardinal.{0}) := (Order.succ κ).ord.ToType

lemma mk_KType (κ : Cardinal.{0}) : #(KType κ)=κ := by
  rw [mk_toType,card_ord]

lemma mk_LType (κ : Cardinal.{0}) : #(LType κ)=Order.succ κ := by
  rw [mk_toType,card_ord]

theorem frameFor (κ : Cardinal.{0}) (hκ : κ.IsRegular) : Frame (KType κ) (LType κ) :=
  ⟨by simpa only [mk_KType] using hκ,
    by simp only [mk_KType],
    by rw [mk_KType,Ordinal.type_toType],
    by rw [mk_LType,Ordinal.type_toType]⟩

section Relabel
variable {K L M : Type} [LinearOrder K]

/-- Relabeling the nonisolated points gives the same Ψ-space. -/
def relabel (e : L≃M) : K⊕L ≃ K⊕M := Equiv.sumCongr (Equiv.refl K) e

lemma relabel_open {F : L→Set K} {G : M→Set K} (e : L≃M)
    (he : ∀ a,F a=G (e a)) (U : Set (K⊕M)) :
    psiOpen G U ↔ psiOpen F (relabel e ⁻¹' U) := by
  constructor
  · intro h a ha
    have ha' : Sum.inr (e a)∈U := ha
    obtain ⟨δ,hδ⟩ := h (e a) ha'
    exact ⟨δ,fun x hx hlt=>hδ x ((he a) ▸ hx) hlt⟩
  · intro h b hb
    obtain ⟨a,rfl⟩ := e.surjective b
    have hb' : Sum.inr a∈relabel e ⁻¹' U := hb
    obtain ⟨δ,hδ⟩ := h a hb'
    exact ⟨δ,fun x hx hlt=>hδ x ((he a).symm ▸ hx) hlt⟩

lemma relabel_starRothberger {F : L→Set K} {G : M→Set K}
    (e : L≃M) (he : ∀ a,F a=G (e a)) (hF : StarRothberger F) :
    StarRothberger G := by
  let q : K⊕L ≃ K⊕M := relabel e
  intro U hU
  let P : K→Set (Set (K⊕L)) := fun i=>(fun V : Set (K⊕M)=>q ⁻¹' V) '' U i
  have hPinj : Injective (fun V : Set (K⊕M)=>q ⁻¹' V) := fun V W heq => by
    ext y
    obtain ⟨x,rfl⟩ := q.surjective y
    exact congrArg (fun s : Set (K⊕L)=>x∈s) heq |>.to_iff
  have hP : ∀ i,PsiCover F (P i) ∧ #(P i)=#K := by
    intro i
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro _ ⟨V,hV,rfl⟩
      exact (relabel_open e he V).1 ((hU i).1.1 V hV)
    · intro x
      obtain ⟨V,hV,hx⟩ := (hU i).1.2 (q x)
      exact ⟨q ⁻¹' V,⟨V,hV,rfl⟩,hx⟩
    · exact (mk_image_eq hPinj).trans (hU i).2
  obtain ⟨W,hW,hWcover⟩ := hF P hP
  have hW' : ∀ i,∃ V∈U i,q ⁻¹' V=W i := hW
  choose V hV using hW'
  refine ⟨V,fun i=>(hV i).1,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := q.surjective y
  obtain ⟨i,Wi,hWi,hint,hx⟩ := hWcover x
  obtain ⟨Z,hZ,rfl⟩ := hWi
  rw [← (hV i).2] at hint
  obtain ⟨z,hzZ,hzV⟩ := hint
  exact ⟨i,Z,hZ,⟨q z,hzZ,hzV⟩,hx⟩

end Relabel

/-- The literal almost-disjoint family as a subset of the κ-sized
subsets of κ, not just its indexed representation. -/
def constructedFamily (κ : Cardinal.{0}) (hκ : κ.IsRegular) : Set (Set (KType κ)) :=
  range (family (frameFor κ hκ))

lemma constructedFamily_size (κ : Cardinal.{0}) (hκ : κ.IsRegular) :
    #(constructedFamily κ hκ)=Order.succ κ :=
  (mk_range_eq _ (family_injective (frameFor κ hκ))).trans (mk_LType κ)

lemma constructedFamily_uniform (κ : Cardinal.{0}) (hκ : κ.IsRegular) :
    ∀ A∈constructedFamily κ hκ,#A=κ := by
  rintro _ ⟨a,rfl⟩
  exact ((generalized_luzin_family (frameFor κ hκ)).1 a).trans (mk_KType κ)

lemma constructedFamily_ad (κ : Cardinal.{0}) (hκ : κ.IsRegular) :
    ∀ A∈constructedFamily κ hκ,∀ B∈constructedFamily κ hκ,A≠B →
      #(A∩B : Set (KType κ))<κ := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ hne
  exact ((generalized_luzin_family (frameFor κ hκ)).2.1 a b (fun he=>hne (congrArg _ he))).trans_le
    (mk_KType κ).le

lemma constructedFamily_star (κ : Cardinal.{0}) (hκ : κ.IsRegular) :
    StarRothberger (fun a : constructedFamily κ hκ=>a.1) := by
  let F := family (frameFor κ hκ)
  let e : LType κ ≃ constructedFamily κ hκ :=
    Equiv.ofInjective F (family_injective (frameFor κ hκ))
  exact relabel_starRothberger e (fun a=>rfl) (generalizedPsi_starRothberger (frameFor κ hκ))

/-- The exact source cardinal hypothesis and conclusion under the
slightly more general inequality-number condition. -/
theorem problem425_of_conditions (κ : Cardinal.{0}) (hκ : κ.IsRegular)
    (huncountable : ℵ₀<κ) (hpower : powerBelow κ=κ)
    (hin : inequalityNumber (KType κ)≤Order.succ κ) :
    ∃ 𝒜 : Set (Set (KType κ)), (∀ A∈𝒜,#A=κ) ∧
      (∀ A∈𝒜,∀ B∈𝒜,A≠B → #(A∩B : Set (KType κ))<κ) ∧
      #𝒜=Order.succ κ ∧ inequalityNumber (KType κ)≤#𝒜 ∧
      uniformCofinality κ (LType κ)=#𝒜 ∧
      powerBelow κ=κ ∧ ℵ₀<κ ∧ StarRothberger (fun a : 𝒜=>a.1) := by
  let 𝒜 := constructedFamily κ hκ
  have he : #𝒜=Order.succ κ := constructedFamily_size κ hκ
  have hcof : uniformCofinality κ (LType κ)=#𝒜 := by
    have hh := uniformCofinality_eq (frameFor κ hκ)
    rw [mk_KType,mk_LType] at hh
    exact hh.trans he.symm
  exact ⟨𝒜,constructedFamily_uniform κ hκ,constructedFamily_ad κ hκ,
    he,hin.trans_eq he.symm,hcof,hpower,huncountable,constructedFamily_star κ hκ⟩

/-- The full negative answer to Problem 4.25 under GCH's two *local*
instances at ω and ω₁, with genuine cardinal arithmetic, all the
original hypotheses, and a literal almost-disjoint-family Ψ-space. -/
theorem problem425 (hCH : (2 : Cardinal.{0})^ℵ₀=ℵ₁)
    (hgch : (2 : Cardinal.{0})^ℵ₁=Order.succ ℵ₁) :
    ∃ 𝒜 : Set (Set (KType (ℵ₁ : Cardinal.{0}))),
      (∀ A∈𝒜,#A=ℵ₁) ∧
      (∀ A∈𝒜,∀ B∈𝒜,A≠B → #(A∩B : Set (KType (ℵ₁ : Cardinal.{0})))<ℵ₁) ∧
      #𝒜=Order.succ ℵ₁ ∧ inequalityNumber (KType ℵ₁)≤#𝒜 ∧
      uniformCofinality ℵ₁ (LType ℵ₁)=#𝒜 ∧
      powerBelow ℵ₁=ℵ₁ ∧ (ℵ₀ : Cardinal.{0})<ℵ₁ ∧
      StarRothberger (fun a : 𝒜=>a.1) := by
  have hf := frameFor ℵ₁ isRegular_aleph_one
  have hin := inequality_eq_succ_of_gch hf (by simpa only [mk_KType] using hgch)
  rw [mk_KType] at hin
  exact problem425_of_conditions ℵ₁ isRegular_aleph_one aleph0_lt_aleph_one
    (powerBelow_alephOne_of_CH hCH) hin.le

#print axioms problem425
#print axioms generalized_luzin_family
#print axioms oneStar
#print axioms inequality_eq_succ_of_gch
#print axioms uniformCofinality_eq

end
end PsiStar
