import KYSimplifiedLiftGraphFrame
import KYSimplifiedLiftElementary
import KYPortableEndLiteralOrder
import KYSimplifiedLiftProjection

/-! Pair the abstract graph comparison with the actual native forcing
frames of the simplified lifting theorem. No Easton or ultrapower
condition encoding is used. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax
open scoped Classical
attribute [local instance] memOrder
set_option Elab.async false
set_option maxHeartbeats 1850000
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
local notation "Ch" => LiteralCond S Head
local notation "Ct" => LiteralCond S Tail
local notation "Tq" => Cond S L t
local notation "BP" => codeFrame R L d Laws
local notation "BT" => codeFrame S L t TL
local notation "HP" => HSCode R L d
local notation "HQ" => HSCode S L t
local instance : Preorder P := codePreorder R L d Laws
local instance : Preorder Tq := codePreorder S L t TL
local instance : Fact (CodeLaws R L d) := ⟨Laws⟩
local instance : Fact (CodeLaws S L t) := ⟨TL⟩
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,Inc,Act,zero])) := ⟨Laws⟩
local instance : Fact (CodeLaws S (codeLanguage nativeHSGuard)
    (codeValues (J Q) (canonicalTags S N)
      ![J G,J I,J Inc,J Act,InternalOmega.zero S N])) := ⟨TL⟩
local notation "ix" => sourceOldHeadOrderIso R M S e Head Q G I Inc Act headEq

def nativeOuterFactor (i : Ch × Ct ≃o Tq) :
    LiteralPresentation R (e.map (J Q))
      (LiteralCond R (e.map Head) × LiteralCond R (e.map Tail)) where
  code pt := e.map (i ((literal_end_orderIso S R e Head).symm pt.1,
    (literal_end_orderIso S R e Tail).symm pt.2)).val
  exactCode r := by
    constructor
    · intro hr
      obtain ⟨q,hq,rfl⟩ := e.lift_member (J Q) r hr
      let b := i.symm ⟨q,hq⟩
      refine ⟨((literal_end_orderIso S R e Head) b.1,(literal_end_orderIso S R e Tail) b.2),?_⟩
      simp only [OrderIso.symm_apply_apply]
      change e.map (i b).val=e.map q
      exact congrArg (fun z : Tq => e.map z.val) (i.apply_symm_apply ⟨q,hq⟩)
    · rintro ⟨b,rfl⟩
      exact (e.mem_iff _ _).2 (i _).property
  order p q := by
    let h := (literal_end_orderIso S R e Head).symm.prodCongr (literal_end_orderIso S R e Tail).symm
    change p≤q ↔ sub R (e.map (i (h q)).val) (e.map (i (h p)).val)
    rw [e.sub_iff S R,← native_head_le S N (J Q) (J G) (J I) (J Inc) (J Act), i.le_iff_le,h.le_iff_le]

theorem nativeOuterFactor_read (i : Ch × Ct ≃o Tq) (C : B)
    (bound : sub S C (product S N (product S N Head Tail) (J Q)))
    (hC : ∀ (p : Ch) (t₀ : Ct) r, factorEdge S N C p.val t₀.val r ↔ r=(i (p,t₀)).val)
    (p : LiteralCond R (e.map Head)) (t₀ : LiteralCond R (e.map Tail)) (r : A) :
    factorEdge R M (e.map C) p.val t₀.val r ↔
      r=(nativeOuterFactor R S N e J Q G I Inc Act Head Tail i).code (p,t₀) := by
  let p' := (literal_end_orderIso S R e Head).symm p
  let t' := (literal_end_orderIso S R e Tail).symm t₀
  have hp : e.map p'.val=p.val := congrArg Subtype.val ((literal_end_orderIso S R e Head).apply_symm_apply p)
  have ht : e.map t'.val=t₀.val := congrArg Subtype.val ((literal_end_orderIso S R e Tail).apply_symm_apply t₀)
  change factorEdge R M (e.map C) p.val t₀.val r ↔ r=e.map (i (p',t')).val
  constructor
  · intro h
    have hq : R r (e.map (J Q)) := by
      have out := (e.sub_iff S R _ _).2 bound _ h
      have ep := e.product_map S R N M (product S N Head Tail) (J Q)
      rw [ep] at out
      exact ((pair_mem_product R M _ _ _ _).1 out).2
    obtain ⟨q,_,rfl⟩ := e.lift_member (J Q) r hq
    exact congrArg e.map ((hC p' t' q).1 ((end_factorEdge_iff S N R M e C p'.val t'.val q).1
      (by simpa only [hp,ht] using h)))
  · rintro rfl
    simpa only [hp,ht] using (end_factorEdge_iff S N R M e C p'.val t'.val (i (p',t')).val).2
      ((hC p' t' _).2 rfl)


include headEq in
theorem simplified_native_eventual_equality
    (i : Ch × Ct ≃o Tq) (C : B)
    (bound : sub S C (product S N (product S N Head Tail) (J Q)))
    (factorRead : ∀ (p : Ch) (t₀ : Ct) r,
      factorEdge S N C p.val t₀.val r ↔ r=(i (p,t₀)).val)
    (factor : CodedBijection R M (product R M Q (e.map Tail)) (e.map (J Q)) (e.map C))
    (H projection : A) (proj : SplitProjection R M (e.map (J Q)) Q H (e.map C) projection)
    (F : Set P) (hH : OwnedForcingFilter R (e.map Tail) H)
    (tailMeet : ∀ E, CodedDenseSubset S Tail E → ∃ t₀, R t₀ H ∧ R t₀ (e.map E))
    (slice : HQ → HP)
    (sRead : ∀ a, Slice R M (e.map (J Q)) projection (e.map a.val) (slice a).val) :
    let i' := simplifiedNativeFactor R M S N e J Q G I Inc Act Head Tail headEq i
    let Ht : Set Ct := {p | R (e.map p.val) H}
    let BQ := reindexFrame BT i'
    ∀ a b, eventualEq BQ (F ×ˢ Ht) a b ↔ eventualEq BP F (slice a) (slice b) := by
  let i' := simplifiedNativeFactor R M S N e J Q G I Inc Act Head Tail headEq i
  let Ht : Set Ct := {p | R (e.map p.val) H}
  let BQ := reindexFrame BT i'
  let fac := nativeOuterFactor R S N e J Q G I Inc Act Head Tail i
  let tailIso := literal_end_orderIso S R e Tail
  let headIso := OrderIso.trans ix (literal_end_orderIso S R e Head)
  have hC := nativeOuterFactor_read R M S N e J Q G I Inc Act Head Tail i C bound factorRead
  have exactProj (q : LiteralCond R (e.map Head) × LiteralCond R (e.map Tail)) p :
      R (pair R M (fac.code q) p) projection ↔ R q.2.val H ∧ p=q.1.val := by
    have hp : R q.1.val Q := headEq ▸ q.1.property
    have eC : factorEdge R M (e.map C) q.1.val q.2.val (fac.code q) := (hC q.1 q.2 _).2 rfl
    constructor
    · intro h
      obtain ⟨_,_,t₀,ht,hr⟩ := (proj _ _).1 h
      obtain ⟨eqP,eqT⟩ := pair_inj R M (factor.one _ _ _ hr eC)
      exact ⟨eqT ▸ ht,eqP⟩
    · rintro ⟨ht,rfl⟩
      exact (proj _ _).2 ⟨fac.typed R q,hp,q.2.val,ht,eC⟩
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
    exact ⟨u',((read u').1 hu').1,hU,((read u').1 hu').2⟩
  have dir : ∀ {a b}, a∈highTrace R (e.map Tail) H → b∈highTrace R (e.map Tail) H →
      ∃ c∈highTrace R (e.map Tail) H, c≤a ∧ c≤b := by
    intro a b ha hb
    obtain ⟨c,hc,hca,hcb⟩ := hH.directed a.val b.val ha hb
    exact ⟨⟨c,hH.typed c hc⟩,hc,hca,hcb⟩
  have up : ∀ {a b}, a∈highTrace R (e.map Tail) H → a≤b → b∈highTrace R (e.map Tail) H :=
    fun {a b} ha h => hH.up a.val b.val ha b.property h
  apply product_frame_eq_from_graph_target_generic S R N M e Head (J Q) Tail C H projection
    (canonicalTags S N) fac hC exactProj generic dir up headIso tailIso F Ht tailExact BP BQ
    Subtype.val Subtype.val slice sRead
  · intro q a b
    have codeRead : fac.code (headIso q.1,tailIso q.2)=e.map (i' q).val := by
      change e.map (i ((literal_end_orderIso S R e Head).symm
        ((literal_end_orderIso S R e Head) (ix q.1)),(literal_end_orderIso S R e Tail).symm
        ((literal_end_orderIso S R e Tail) q.2))).val=e.map (i' q).val
      simp only [OrderIso.symm_apply_apply]
      rfl
    have pEq : (targetCondition S R e (J Q)
      ⟨fac.code (headIso q.1,tailIso q.2),fac.typed R _⟩).val=(i' q).val :=
      e.map.injective ((targetCondition_map S R e (J Q) _).trans codeRead)
    rw [pEq]
    exact code_eq S N nativeHSGuard (J Q) (canonicalTags S N)
      ![J G,J I,J Inc,J Act,InternalOmega.zero S N] (i' q) a b
  · intro p a b
    let zt := endTags S R e (canonicalTags S N)
    change Frame.eqF BP p a b ↔ Atom R M (e.map Head) zt (headIso p).val a.val b.val zt.eq
    have hz : zt=canonicalTags R M := end_canonical_tags S R N M e
    rw [headVal,headEq,hz]
    exact code_eq R M nativeHSGuard Q (canonicalTags R M) ![G,I,Inc,Act,zero] p a b

#print axioms nativeOuterFactor_read
#print axioms simplified_native_eventual_equality
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
