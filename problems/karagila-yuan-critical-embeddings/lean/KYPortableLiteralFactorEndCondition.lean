import KYPortableLiteralFactorParameters
import KYSyntacticCodedGraphTransport

/-! The literal condition predicate goes upward along an end embedding.
The size bound is witnessed by the actual mapped injection graph. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF KYGroundModel ZFSyntax FiniteRowTransfer
open PortableCohen
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1100000

universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S) (E : EndExtension R S)

theorem end_tuple_value (a n i δ b : A) :
    E.map (tuple R M a n i δ b)=tuple S N (E.map a) (E.map n) (E.map i) (E.map δ) (E.map b) := by
  simp only [tuple,E.pair_map R S M N]

theorem end_valid {p D Ω C Bit : A} (hP : Valid R M p D Ω C Bit) :
    Valid S N (E.map p) (E.map D) (E.map Ω) (E.map C) (E.map Bit) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := E.lift_member p x hx
  obtain ⟨a,n,i,δ,b,rfl,ha,hn,hb,L,hL,hi,hδ⟩ := hP y hy
  exact ⟨E.map a,E.map n,E.map i,E.map δ,E.map b,end_tuple_value R M S N E a n i δ b,
    (E.mem_iff _ _).2 ha,(E.mem_iff _ _).2 hn,(E.mem_iff _ _).2 hb,E.map L,
    (end_image_edge R M S N E).2 hL,(E.mem_iff _ _).2 hi,(E.mem_iff _ _).2 hδ⟩

theorem end_lift_tuple {p D Ω C Bit : A} (hP : Valid R M p D Ω C Bit)
    {a n i δ b : B} (h : S (tuple S N a n i δ b) (E.map p)) :
    ∃ a₀ n₀ i₀ δ₀ b₀ : A,
      a=E.map a₀ ∧ n=E.map n₀ ∧ i=E.map i₀ ∧ δ=E.map δ₀ ∧ b=E.map b₀ ∧
      R (tuple R M a₀ n₀ i₀ δ₀ b₀) p := by
  obtain ⟨w,hw,e⟩ := E.lift_member p _ h
  obtain ⟨a₀,n₀,i₀,δ₀,b₀,rfl,_⟩ := hP w hw
  have e' := e.symm.trans (end_tuple_value R M S N E a₀ n₀ i₀ δ₀ b₀)
  obtain ⟨ea,en,ei,eδ,eb⟩ := tuple_inj S N e'
  exact ⟨a₀,n₀,i₀,δ₀,b₀,ea,en,ei,eδ,eb,hw⟩

theorem end_partial {p D Ω C Bit : A} (hv : Valid R M p D Ω C Bit) (hp : Partial R M p) :
    Partial S N (E.map p) := by
  intro a n i δ b c hb hc
  obtain ⟨a₀,n₀,i₀,δ₀,b₀,rfl,rfl,rfl,rfl,rfl,hb₀⟩ := end_lift_tuple R M S N E hv hb
  obtain ⟨a₁,n₁,i₁,δ₁,c₀,ea,en,ei,eδ,rfl,hc₀⟩ := end_lift_tuple R M S N E hv hc
  have qa := E.map.injective ea
  have qn := E.map.injective en
  have qi := E.map.injective ei
  have qδ := E.map.injective eδ
  subst a₁ n₁ i₁ δ₁
  exact congrArg E.map (hp a₀ n₀ i₀ δ₀ _ _ hb₀ hc₀)

theorem end_first_iff {p D Ω C Bit w a : A} (hv : Valid R M p D Ω C Bit) (hw : R w p) :
    (∃ y, E.map w=pair S N (E.map a) y) ↔ ∃ y, w=pair R M a y := by
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨a₀,n,i,δ,b,rfl,_⟩ := hv w hw
    have ea := (pair_inj S N ((end_tuple_value R M S N E a₀ n i δ b).symm.trans h)).1
    have q := E.map.injective ea
    subst a₀
    exact ⟨_,rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨E.map y,E.pair_map R S M N a y⟩

theorem end_active_of_image {p D Ω C Bit a : A} (hv : Valid R M p D Ω C Bit)
    (ha : Active S N (E.map p) (E.map a)) : Active R M p a := by
  obtain ⟨y,hy⟩ := ha
  obtain ⟨w,hw,ew⟩ := E.lift_member p _ hy
  obtain ⟨v,rfl⟩ := (end_first_iff R M S N E hv hw).1 ⟨y,ew⟩
  exact ⟨v,hw⟩

theorem end_coordinateSlice {p D Ω C Bit a t : A} (hv : Valid R M p D Ω C Bit)
    (ht : CoordinateSlice R M p a t) : CoordinateSlice S N (E.map p) (E.map a) (E.map t) := by
  intro x
  constructor
  · intro hx
    obtain ⟨w,hw,rfl⟩ := E.lift_member t x hx
    obtain ⟨hwp,hwa⟩ := (ht w).1 hw
    exact ⟨(E.mem_iff _ _).2 hwp,(end_first_iff R M S N E hv hwp).2 hwa⟩
  · rintro ⟨hx,ha⟩
    obtain ⟨w,hw,rfl⟩ := E.lift_member p x hx
    exact (E.mem_iff _ _).2 ((ht w).2 ⟨hw,(end_first_iff R M S N E hv hw).1 ha⟩)

theorem end_condition_map {p D Ω C Bit Cuts : A} (hp : Condition R M p D Ω C Bit Cuts) :
    Condition S N (E.map p) (E.map D) (E.map Ω) (E.map C) (E.map Bit) (E.map Cuts) where
  valid := end_valid R M S N E hp.valid
  single := end_partial R M S N E hp.valid hp.single
  support δ hδ := by
    obtain ⟨d,hd,rfl⟩ := E.lift_member Cuts δ hδ
    obtain ⟨β,hβ,hB⟩ := hp.support d hd
    refine ⟨E.map β,(E.mem_iff _ _).2 hβ,fun a ha had hAct => ?_⟩
    obtain ⟨a₀,ha₀,rfl⟩ := E.lift_member D a ha
    rcases hB a₀ ha₀ ((E.mem_iff _ _).1 had) (end_active_of_image R M S N E hp.valid hAct) with h|h
    · exact .inl ((E.mem_iff _ _).2 h)
    · exact .inr (congrArg E.map h)
  small a ha := by
    obtain ⟨a₀,ha₀,rfl⟩ := E.lift_member D a ha
    obtain ⟨L,T,F,β,hβ,hL,hT,hF⟩ := hp.small a₀ ha₀
    exact ⟨E.map L,E.map T,E.map F,E.map β,(E.mem_iff _ _).2 hβ,
      (end_image_edge R M S N E).2 hL,end_coordinateSlice R M S N E hp.valid hT,
      E.codedInjection_map R M S N hF⟩

#print axioms end_condition_map
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
