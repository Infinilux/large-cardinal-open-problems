import KYPortableActualProductGeneric
import KYPortableReindexedRootReader
import KYPortableSameHeadNativeReindex
import KYPortableNativeImageContext
import KYPortableActualSourceModel

/-! The native target frame is the literal actual factor, reindexed
by the existing head and tail filters. The target ordinary generic,
all target dense reads, and the elementary lifting interface refer to
exactly this product. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax
open PortableEaston
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
attribute [local instance] memOrder
set_option Elab.async false
set_option maxHeartbeats 2500000
noncomputable section
universe u v
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S) (e : EndExtension S R)
variable (J : A → B)
variable {D C Cuts K : A} (X : ActualSource R M D C Cuts K)
variable (Head Tail : B) (headEq : e.map Head=X.Q)
local notation "ω" => InternalOmega.omega R M
local notation "zero" => InternalOmega.zero R M
local notation "d" => nativeValues R M X.Q X.G ω X.Inc X.Act
local notation "t" => nativeValues S N (J X.Q) (J X.G) (J ω) (J X.Inc) (J X.Act)
local notation "L" => nativeLanguage
local notation "Laws" => native_code_laws R M X.Q X.G ω X.Inc X.Act
local notation "TL" => native_code_laws S N (J X.Q) (J X.G) (J ω) (J X.Inc) (J X.Act)
local notation "P" => Cond R L d
local notation "Ct" => LiteralCond S Tail
local notation "Tq" => Cond S L t
local notation "BP" => codeFrame R L d Laws
local notation "BT" => codeFrame S L t TL
local instance : Preorder P := codePreorder R L d Laws
local instance : Preorder Tq := codePreorder S L t TL
local instance : Fact (CodeLaws R L d) := ⟨Laws⟩
local instance : Fact (CodeLaws S L t) := ⟨TL⟩
local notation "ix" =>
  sourceOldHeadOrderIso R M S e Head X.Q X.G ω X.Inc X.Act headEq

def actualNativeFactor (i : LiteralCond S Head × Ct ≃o Tq) : P × Ct ≃o Tq :=
  (OrderIso.prodCongr ix (OrderIso.refl Ct)).trans i

theorem actualNativeFactor_read (i : LiteralCond S Head × Ct ≃o Tq)
    (p : P) (t₀ : Ct) :
    actualNativeFactor R M S N e J X Head Tail headEq i (p,t₀)=i (ix p,t₀) := rfl

theorem actual_product_image_eq (i : LiteralCond S Head × Ct ≃o Tq)
    (F : Set P) (H : Set Ct) :
    actualNativeFactor R M S N e J X Head Tail headEq i '' (F ×ˢ H) =
      i '' ((ix '' F) ×ˢ H) := by
  ext q
  constructor
  · rintro ⟨⟨p,t₀⟩,⟨hp,ht⟩,rfl⟩
    exact ⟨(ix p,t₀),⟨⟨p,hp,rfl⟩,ht⟩,rfl⟩
  · rintro ⟨⟨_,t₀⟩,⟨⟨p,hp,rfl⟩,ht⟩,rfl⟩
    exact ⟨(p,t₀),⟨hp,ht⟩,rfl⟩

theorem imageCondition_is_first_factor
    (elem : Elementary R S J) (i : LiteralCond S Head × Ct ≃o Tq)
    (literal : ∀ (p : LiteralCond S Head) (t₀ : Ct),
      (i (p,t₀)).val=union S N p.val t₀.val)
    (fixHead : ∀ p, R p X.Q → e.map (J p)=p) (top : Ct)
    (hTop : top.val=InternalOmega.zero S N) :
    ∀ p : P, imageCondition R S J L d t
      (native_context_image R M S N J elem X.Q X.G ω X.Inc X.Act) elem p =
      actualNativeFactor R M S N e J X Head Tail headEq i (p,top) := by
  intro p
  apply Subtype.ext
  change J p.val=(i (ix p,top)).val
  have un : union S N (ix p).val top.val=(ix p).val := by
    apply ext S N
    intro x
    rw [mem_union S N,hTop]
    exact ⟨fun h => h.elim id (fun h => (InternalOmega.not_mem_zero S N x h).elim),Or.inl⟩
  have val : e.map (ix p).val=p.val :=
    sourceOldHeadOrderIso_val R M S e Head X.Q X.G ω X.Inc X.Act headEq p
  rw [literal,un]
  exact e.map.injective ((fixHead p.val p.property).trans val.symm)

theorem actual_paired_setup
    (elem : Elementary R S J) (i : LiteralCond S Head × Ct ≃o Tq)
    (literal : ∀ (p : LiteralCond S Head) (t₀ : Ct),
      (i (p,t₀)).val=union S N p.val t₀.val)
    (fixHead : ∀ p, R p X.Q → e.map (J p)=p)
    (F : Set P) (f : GenericOver (obligations BP) F)
    (meet : ∀ E : A, (∀ p : P, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E)
    (H : A) (hH : OwnedForcingFilter R (e.map Tail) H)
    (tailMeet : ∀ E, CodedDenseSubset S Tail E → ∃ t₀, R t₀ H ∧ R t₀ (e.map E))
    (top : Ct) (hTop : top.val=InternalOmega.zero S N) (topIn : R (e.map top.val) H) :
    let i' := actualNativeFactor R M S N e J X Head Tail headEq i
    let Ht : Set Ct := {p | R (e.map p.val) H}
    let BQ := reindexFrame BT i'
    ∃ (g : GenericOver (obligations BQ) (F ×ˢ Ht)) (lift : SameHeadLift BP BQ F Ht),
      RootReader S N BQ (F ×ˢ Ht) g (Subtype.val ∘ i') Subtype.val ∧
      (∀ a, (lift.names a).val=J a.val) := by
  let i' := actualNativeFactor R M S N e J X Head Tail headEq i
  let Ht : Set Ct := {p | R (e.map p.val) H}
  let BQ := reindexFrame BT i'
  have im := actual_product_image_eq R M S N e J X Head Tail headEq i F Ht
  obtain ⟨g₀,hmeets₀⟩ := literal_target_product_generic_and_meet R M S N e Head Tail
    (J X.Q) (J X.G) (J ω) (J X.Inc) (J X.Act) i literal (ix '' F) H
    (old_head_filter_structure R M S e Head X.Q X.G ω X.Inc X.Act headEq F f) hH
    (old_head_meets_every_old_dense R M S e Head X.Q X.G ω X.Inc X.Act headEq F meet) tailMeet
  have ga : GenericOver (obligations BT) (i' '' (F ×ˢ Ht)) := im.symm ▸ g₀
  have hm : ∀ E : B, (∀ p : Tq, ∃ q≤p, S q.val E) → ∃ q∈i' '' (F ×ˢ Ht), S q.val E := by
    rw [im]
    exact hmeets₀
  let g : GenericOver (obligations BQ) (F ×ˢ Ht) := generic_reindex_same_filter BT i' _ ga
  let lift := pairedCompiledLift R S J L d t
    (native_context_image R M S N J elem X.Q X.G ω X.Inc X.Act) elem F Ht top topIn i'
    (imageCondition_is_first_factor R M S N e J X Head Tail headEq elem i literal fixHead top hTop)
  exact ⟨g,lift,reindexed_native_rootReader S N (J X.Q) (J X.G) (J ω) (J X.Inc) (J X.Act)
    i' _ ga hm,fun _ => rfl⟩

#print axioms actual_paired_setup
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
