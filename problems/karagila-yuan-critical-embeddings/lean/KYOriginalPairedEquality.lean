import KYOriginalNativePairing
import KYPortableNativeImageProductRead
import KYPortableEndLiteralOrder
import KYPortableSameHeadEqualityInput
import KYPortableActualTargetSlice

/-! Apply the verified same-head atomic comparison to the actual
native product with arbitrary exact support-incidence tables. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail.OriginalPair
open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax
open PortableEaston
open scoped Classical
attribute [local instance] memOrder
set_option Elab.async false
set_option maxHeartbeats 2200000
noncomputable section
universe u v
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S) (e : EndExtension S R)
variable (J : A → B) (Q G I Inc Act : A)
variable (Head Tail : B) (headEq : e.map Head=Q)
local notation "zero" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "t" => nativeValues S N (J Q) (J G) (J I) (J Inc) (J Act)
local notation "L" => nativeLanguage
local notation "Laws" => native_code_laws R M Q G I Inc Act
local notation "TL" => native_code_laws S N (J Q) (J G) (J I) (J Inc) (J Act)
local notation "P" => Cond R L d
local notation "Ct" => LiteralCond S Tail
local notation "Tq" => Cond S L t
local notation "BP" => codeFrame R L d Laws
local notation "BT" => codeFrame S L t TL
local notation "HP" => HSCode R L d
local notation "HQ" => HSCode S L t
local instance : Preorder P := codePreorder R L d Laws
local instance : Preorder Tq := codePreorder S L t TL
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,Inc,Act,zero])) := ⟨Laws⟩
local instance : Fact (CodeLaws S (codeLanguage nativeHSGuard)
    (codeValues (J Q) (canonicalTags S N)
      ![J G,J I,J Inc,J Act,InternalOmega.zero S N])) := ⟨TL⟩
local notation "ix" =>
  sourceOldHeadOrderIso R M S e Head Q G I Inc Act headEq

theorem actual_paired_eventual_equality
    (i : LiteralCond S Head × Ct ≃o Tq)
    (literal : ∀ (p : LiteralCond S Head) (t₀ : Ct),
      (i (p,t₀)).val=union S N p.val t₀.val)
    (fac : LiteralPresentation R (e.map (J Q))
      (LiteralCond R (e.map Head) × LiteralCond R (e.map Tail)))
    (outerLiteral : ∀ p t₀, fac.code (p,t₀)=union R M p.val t₀.val)
    (H projection : A)
    (proj : ∀ (q : LiteralCond R (e.map Head) × LiteralCond R (e.map Tail)) p,
      R (pair R M (fac.code q) p) projection ↔ R q.2.val H ∧ p=q.1.val)
    (F : Set P) (hH : OwnedForcingFilter R (e.map Tail) H)
    (tailMeet : ∀ E, CodedDenseSubset S Tail E → ∃ t₀, R t₀ H ∧ R t₀ (e.map E))
    (slice : HQ → HP)
    (sRead : ∀ a, Slice R M (e.map (J Q)) projection (e.map a.val) (slice a).val) :
    let i' := actualNativeFactor R M S N e J Q G I Inc Act Head Tail headEq i
    let Ht : Set Ct := {p | R (e.map p.val) H}
    let BQ := reindexFrame BT i'
    ∀ a b, eventualEq BQ (F ×ˢ Ht) a b ↔ eventualEq BP F (slice a) (slice b) := by
  let i' := actualNativeFactor R M S N e J Q G I Inc Act Head Tail headEq i
  let Ht : Set Ct := {p | R (e.map p.val) H}
  let BQ := reindexFrame BT i'
  let tailIso := literal_end_orderIso S R e Tail
  let headIso := OrderIso.trans ix (literal_end_orderIso S R e Head)
  have headVal (p : P) : (headIso p).val=p.val :=
    sourceOldHeadOrderIso_val R M S e Head Q G I Inc Act headEq p
  have tailExact : tailIso '' Ht=highTrace R (e.map Tail) H := by
    ext x
    constructor
    · rintro ⟨t₀,ht,rfl⟩
      exact ht
    · intro hx
      refine ⟨tailIso.symm x,?_,tailIso.apply_symm_apply _⟩
      change R (tailIso (tailIso.symm x)).val H
      rw [tailIso.apply_symm_apply]
      exact hx
  have generic (E : B)
      (hd : ∀ t₀, S t₀ Tail → ∃ s, S s Tail ∧ le S s t₀ ∧ S s E) :
      ∃ t₀, S t₀ Tail ∧ R (e.map t₀) H ∧ S t₀ E := by
    let code : Def S (fun s => S s E) := ⟨1,.mem 0 1,fun _ => E,fun _ => Iff.rfl⟩
    let D' := sep S N Tail code
    have read (x : B) : S x D' ↔ S x Tail ∧ S x E := mem_sep S N Tail code x
    have hD : CodedDenseSubset S Tail D' := by
      refine ⟨fun x hx => ((read x).1 hx).1,?_⟩
      intro x hx
      obtain ⟨y,hy,he,hYE⟩ := hd x hx
      exact ⟨y,hy,(read y).2 ⟨hy,hYE⟩,he⟩
    obtain ⟨u,hU,hu⟩ := tailMeet D' hD
    obtain ⟨u',hu',rfl⟩ := e.lift_member D' u hu
    exact ⟨u',(read u').1 hu' |>.1,hU,(read u').1 hu' |>.2⟩
  have dir : ∀ {a b}, a∈highTrace R (e.map Tail) H → b∈highTrace R (e.map Tail) H →
      ∃ c∈highTrace R (e.map Tail) H, c≤a ∧ c≤b := by
    intro a b ha hb
    obtain ⟨c,hc,hca,hcb⟩ := hH.directed a.val b.val ha hb
    exact ⟨⟨c,hH.typed c hc⟩,hc,hca,hcb⟩
  have up : ∀ {a b}, a∈highTrace R (e.map Tail) H → a≤b → b∈highTrace R (e.map Tail) H :=
    fun {a b} ha h => hH.up a.val b.val ha b.property h
  apply product_frame_eq_from_target_generic S R N M e Head (J Q) Tail H projection
    (canonicalTags S N) fac outerLiteral proj generic dir up headIso tailIso F Ht tailExact BP BQ
    Subtype.val Subtype.val slice sRead
  · intro q a b
    have literalRead : fac.code (headIso q.1,tailIso q.2)=e.map (i' q).val := by
      rw [outerLiteral]
      have hi := literal (ix q.1) q.2
      change union R M (e.map (ix q.1).val) (e.map q.2.val) = e.map (i' q).val
      rw [← end_union_map S R N M e]
      exact congrArg e.map hi.symm
    have pEq : (targetCondition S R e (J Q)
      ⟨fac.code (headIso q.1,tailIso q.2),fac.typed R _⟩).val=(i' q).val :=
      e.map.injective ((targetCondition_map S R e (J Q) _).trans literalRead)
    rw [pEq]
    exact code_eq S N nativeHSGuard (J Q) (canonicalTags S N)
      ![J G,J I,J Inc,J Act,InternalOmega.zero S N] (i' q) a b
  · intro p a b
    let zt := endTags S R e (canonicalTags S N)
    change Frame.eqF BP p a b ↔ Atom R M (e.map Head) zt (headIso p).val a.val b.val zt.eq
    have hz : zt=canonicalTags R M := end_canonical_tags S R N M e
    rw [headVal,headEq,hz]
    exact code_eq R M nativeHSGuard Q (canonicalTags R M) ![G,I,Inc,Act,zero] p a b

theorem paired_projection_read
    (i : LiteralCond S Head × LiteralCond S Tail ≃o Tq)
    (literal : ∀ p t₀, (i (p,t₀)).val=union S N p.val t₀.val)
    (H : A) (Y : NativeImageProduct R M (e.map (J Q)) Q (e.map Tail) H) :
    ∀ q : P × LiteralCond S Tail, ∀ p : A,
      R (pair R M (e.map (actualNativeFactor R M S N e J Q G I Inc Act Head Tail headEq i q).val) p) Y.projection ↔
        R (e.map q.2.val) H ∧ p=q.1.val := by
  intro q p
  let a := (literal_end_orderIso S R e Head) (ix q.1)
  let b := (literal_end_orderIso S R e Tail) q.2
  have ha : a.val=q.1.val :=
    sourceOldHeadOrderIso_val R M S e Head Q G I Inc Act headEq q.1
  have hb : b.val=e.map q.2.val := rfl
  have eq : (Y.outerPresentation R M headEq).code (a,b)=
      e.map (actualNativeFactor R M S N e J Q G I Inc Act Head Tail headEq i q).val := by
    rw [Y.outerLiteral R M headEq]
    change union R M (e.map (ix q.1).val) (e.map q.2.val)=e.map (i (ix q.1,q.2)).val
    rw [← end_union_map S R N M e]
    exact congrArg e.map (literal (ix q.1) q.2).symm
  rw [← eq,Y.outerProj R M headEq]
  change R b.val H ∧ p=a.val ↔ R (e.map q.2.val) H ∧ p=q.1.val
  rw [ha,hb]

#print axioms paired_projection_read
#print axioms actual_paired_eventual_equality
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail.OriginalPair
