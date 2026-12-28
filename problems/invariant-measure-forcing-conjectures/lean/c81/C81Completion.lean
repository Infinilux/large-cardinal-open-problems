import C81Forcing
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.CompleteBooleanAlgebra

open Set
open scoped Classical
namespace FraisseForcingSeparation
noncomputable section
universe u v
variable {I S T X : Type} {pat : S → I → Prop} {pat' : T → I → Prop}

/-- Any Boolean completion of source Cohen forcing supplies a map of its
conditions to the nonzero elements, reflecting the source order, with
order-dense image. This applies in particular to the source RO algebra. -/
structure DensePresentation (pat : S → I → Prop) (X : Type) (B : Type u) [BooleanAlgebra B] where
  map : Condition pat X → B
  nonzero : ∀ p, map p ≠ ⊥
  order : ∀ p q, map p ≤ map q ↔ Extends p q
  dense : ∀ b, b ≠ ⊥ → ∃ p, map p ≤ b

variable {B : Type u} [BooleanAlgebra B]

theorem DensePresentation.compatible_iff (d : DensePresentation pat X B) (p q : Condition pat X) :
    Compatible p q ↔ d.map p ⊓ d.map q ≠ ⊥ := by
  constructor
  · rintro ⟨t,htp,htq⟩ he
    have hl := le_inf ((d.order t p).mpr htp) ((d.order t q).mpr htq)
    rw [he] at hl
    exact d.nonzero t (le_bot_iff.mp hl)
  · intro h
    obtain ⟨t,ht⟩ := d.dense _ h
    exact ⟨t,(d.order t p).mp (ht.trans inf_le_left),(d.order t q).mp (ht.trans inf_le_right)⟩

/-- The ccc of the actual conditions is invariant under a common Boolean
completion. No unverified forcing equivalence/collapse assertion is used. -/
theorem common_completion_ccc (d : DensePresentation pat X B) (e : DensePresentation pat' X B)
    (hccc : CCC pat X) : CCC pat' X := by
  intro A ha
  let f (a : ↥A) : Condition pat X := (d.dense (e.map a.val) (e.nonzero a.val)).choose
  have hf (a : ↥A) : d.map (f a) ≤ e.map a.val := (d.dense (e.map a.val) (e.nonzero a.val)).choose_spec
  have hdis (a b : ↥A) (hne : a≠b) : e.map a.val ⊓ e.map b.val = ⊥ := by
    by_contra h
    exact ha a.property b.property (fun he => hne (Subtype.ext he)) ((e.compatible_iff _ _).mpr h)
  have hfi : Function.Injective f := by
    intro a b he
    by_contra hne
    have hle : d.map (f a) ≤ e.map a.val ⊓ e.map b.val := le_inf (hf a) (he ▸ hf b)
    rw [hdis a b hne] at hle
    exact d.nonzero _ (le_bot_iff.mp hle)
  have hpair : (Set.range f).Pairwise (fun p q => ¬Compatible p q) := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ hne hcomp
    have hne' : a≠b := fun h => hne (congrArg f h)
    have hb : d.map (f a) ⊓ d.map (f b) ≤ e.map a.val ⊓ e.map b.val := inf_le_inf (hf a) (hf b)
    rw [hdis a b hne'] at hb
    exact ((d.compatible_iff _ _).mp hcomp) (le_bot_iff.mp hb)
  let _ : Countable ↥(Set.range f) := hccc _ hpair
  have hinj : Function.Injective (fun a => (⟨f a,Set.mem_range_self a⟩ : ↥(Set.range f))) :=
    fun a b h => hfi (congrArg Subtype.val h)
  exact hinj.countable

/-- Transport between Boolean completions along the assumed order
isomorphism (a Boolean isomorphism is in particular an order isomorphism). -/
def DensePresentation.transport {B' : Type v} [BooleanAlgebra B']
    (d : DensePresentation pat X B) (e : B ≃o B') : DensePresentation pat X B' where
  map := e ∘ d.map
  nonzero := by
    intro p h
    apply d.nonzero p
    apply e.injective
    simpa only [Function.comp_apply,e.map_bot] using h
  order := by intro p q; exact e.le_iff_le.trans (d.order p q)
  dense := by
    intro b hb
    have hn : e.symm b≠⊥ := by intro h; apply hb; simpa using congrArg e h
    obtain ⟨p,hp⟩ := d.dense (e.symm b) hn
    exact ⟨p,by simpa using e.monotone hp⟩

/-- If the first source class is ccc and the second is not, even their
Boolean completions cannot be order-isomorphic. -/
theorem no_isomorphic_completions (hccc : CCC pat X) (hnc : ¬CCC pat' X)
    {B₀ : Type u} {B₁ : Type v} [BooleanAlgebra B₀] [BooleanAlgebra B₁]
    (d₀ : DensePresentation pat X B₀) (d₁ : DensePresentation pat' X B₁) : ¬Nonempty (B₀ ≃o B₁) := by
  rintro ⟨e⟩
  exact hnc (common_completion_ccc (d₀.transport e) d₁ hccc)

#print axioms DensePresentation.compatible_iff
#print axioms no_isomorphic_completions
end
end FraisseForcingSeparation
