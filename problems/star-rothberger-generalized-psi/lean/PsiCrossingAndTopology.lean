import GeneralizedLuzinFamily

namespace PsiStar
open Set Function Cardinal Order
open scoped Cardinal Topology
noncomputable section

variable {K L : Type} [LinearOrder K] [WellFoundedLT K] [LinearOrder L] [WellFoundedLT L]

lemma Frame.regularL (h : Frame K L) : (#L).IsRegular := by
  rw [h.succCard]
  exact isRegular_succ h.regularK.aleph0_le

lemma Frame.kappa_lt_lambda (h : Frame K L) : #K<#L := by
  rw [h.succCard]
  exact Order.lt_succ _

lemma Frame.regularOrderK (h : Frame K L) : IsRegularCardinalOrder K := ⟨by
  rw [← h.ordK,← Ordinal.cof_type,h.ordK,← h.ordK,h.regularK.cof_ord]⟩

lemma Frame.regularOrderL (h : Frame K L) : IsRegularCardinalOrder L := ⟨by
  rw [← h.ordL,← Ordinal.cof_type,h.ordL,← h.ordL,h.regularL.cof_ord]⟩

lemma Frame.small_boundedK (h : Frame K L) {S : Set K} (hS : #S<#K) : BddAbove S := by
  have := h.regularOrderK
  exact BddAbove.of_not_isCofinal fun h' => hS.not_ge (by simpa only [cof_eq_cardinalMk] using cof_le h')

lemma Frame.small_boundedL (h : Frame K L) {S : Set L} (hS : #S<#L) : BddAbove S := by
  have := h.regularOrderL
  exact BddAbove.of_not_isCofinal fun h' => hS.not_ge (by simpa only [cof_eq_cardinalMk] using cof_le h')

lemma Frame.large_unboundedL (h : Frame K L) {S : Set L} (hS : #L≤#S) (b : L) :
    ∃ a∈S,b<a := by
  by_contra hn
  push Not at hn
  have hsub : S⊆Iic b := hn
  have : #(Iic b)<#L := mk_Iic_lt b h.ordL h.regularL.aleph0_le
  exact this.not_ge (hS.trans (mk_le_mk_of_subset hsub))

/-- Crossing of any two λ-sized indexed subfamilies with arbitrary
assigned tail cutoffs. -/
theorem crossing_large (h : Frame K L) {F : L→Set K} (hcross : Crossing F)
    {P Q : Set L} (hP : #L≤#P) (hQ : #L≤#Q) (p q : L→K) :
    ∃ a∈P,∃ b∈Q,∃ x : K,x∈F a ∧ x∈F b ∧ p a<x ∧ q b<x := by
  obtain ⟨δ,T,hTs,hT,he⟩ := infinite_pigeonhole_set
    (s:=P) (fun a=>p a.1) (#L) hP h.regularL.aleph0_le
    (by rw [h.regularL.cof_ord]; exact h.kappa_lt_lambda)
  obtain ⟨P₀,hP₀⟩ := le_mk_iff_exists_set.1 (h.kappa_lt_lambda.le.trans hT)
  let R : Set L := Subtype.val '' P₀
  have hR : #R=#K := (mk_image_eq Subtype.val_injective).trans hP₀
  have hRP : R⊆P := by rintro _ ⟨a,ha,rfl⟩; exact hTs a.2
  have hRp : ∀ a∈R,p a=δ := by
    rintro _ ⟨a,ha,rfl⟩
    exact he a.2
  obtain ⟨b,hb⟩ := h.small_boundedL (hR.trans_lt h.kappa_lt_lambda)
  obtain ⟨β,hβQ,hβ⟩ := h.large_unboundedL hQ b
  have hRb : R⊆Iio β := fun a ha => (hb ha).trans_lt hβ
  have hbsize : #(Iio β)=#K :=
    le_antisymm (h.index_le β) (hR.symm.trans_le (mk_le_mk_of_subset hRb))
  let ε := max δ (q β)
  let Bad : Set (Iio β) := {a | F β∩F a.1 ⊆ Iic ε}
  have hBad : #Bad<#K := hcross β hbsize ε
  have hex : ∃ a∈R, ¬(F β∩F a ⊆ Iic ε) := by
    by_contra hn
    push Not at hn
    let e : R→Bad := fun a => ⟨⟨a.1,hRb a.2⟩,hn a.1 a.2⟩
    have hei : Injective e := by
      intro a b hab
      exact Subtype.ext (congrArg (fun z : Bad => z.1.1) hab)
    exact hBad.not_ge (hR.symm.trans_le (mk_le_of_injective hei))
  obtain ⟨a,ha,hbad⟩ := hex
  obtain ⟨x,hx,hxε⟩ := not_subset.1 hbad
  have hlt : ε<x := lt_of_not_ge hxε
  exact ⟨a,hRP ha,β,hβQ,x,hx.2,hx.1,
    (hRp a ha).symm ▸ (le_max_left _ _).trans_lt hlt,(le_max_right _ _).trans_lt hlt⟩

/-- The actual generalized Ψ topology, with nonisolated points indexed
by L. Injectivity identifies these with the distinct family members. -/
def psiOpen (F : L→Set K) (U : Set (K⊕L)) : Prop :=
  ∀ a : L,Sum.inr a∈U → ∃ δ : K,∀ x∈F a,δ<x → Sum.inl x∈U

@[instance_reducible] def psiTopology (F : L→Set K) [Nonempty K] : TopologicalSpace (K⊕L) where
  IsOpen := psiOpen F
  isOpen_univ := fun a _=>⟨Classical.choice ‹Nonempty K›,fun _ _ _=>mem_univ _⟩
  isOpen_inter U V hU hV := by
    intro a ha
    obtain ⟨δ,hδ⟩ := hU a ha.1
    obtain ⟨ε,hε⟩ := hV a ha.2
    exact ⟨max δ ε,fun x hx hlt=>⟨hδ x hx ((le_max_left _ _).trans_lt hlt),
      hε x hx ((le_max_right _ _).trans_lt hlt)⟩⟩
  isOpen_sUnion U hU := by
    intro a ha
    obtain ⟨V,hV,haV⟩ := ha
    obtain ⟨δ,hδ⟩ := hU V hV a haV
    exact ⟨δ,fun x hx hlt=>⟨V,hV,hδ x hx hlt⟩⟩

/-- Tail neighborhoods and deletion of arbitrary fewer-than-κ points
give exactly the same source topology. -/
lemma psiOpen_iff_smallDeletion (h : Frame K L) (F : L→Set K)
    (U : Set (K⊕L)) :
    psiOpen F U ↔ ∀ a : L,Sum.inr a∈U →
      ∃ E : Set K,#E<#K ∧ ∀ x∈F a,x∉E → Sum.inl x∈U := by
  constructor
  · intro hU a ha
    obtain ⟨δ,hδ⟩ := hU a ha
    exact ⟨Iic δ,h.initSmall δ,fun x hx hn=>hδ x hx (lt_of_not_ge hn)⟩
  · intro hU a ha
    obtain ⟨E,hE,hcut⟩ := hU a ha
    obtain ⟨δ,hδ⟩ := h.small_boundedK hE
    exact ⟨δ,fun x hx hlt=>hcut x hx (fun he=>hlt.not_ge (hδ he))⟩

end
end PsiStar
