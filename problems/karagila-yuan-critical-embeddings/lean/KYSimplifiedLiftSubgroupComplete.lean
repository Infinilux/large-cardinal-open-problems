import KYSimplifiedLiftNativeComplete
import KYSimplifiedLiftNameAdapter

/-! Compose the elementary lift, hereditary slicing, the target end copy,
and owned restrictions for an arbitrary native split symmetric system. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax
open KYForcingNames.Atomic (GenericOver)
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

theorem simplified_lift_of_coded_subgroup_split
    (elem : Elementary R S J) (owned : GroundOwnsRestrictions R M (e.map ∘ J))
    (i : Ch × Ct ≃o Tq) (C : B)
    (factorRead : ∀ (p : Ch) (t₀ : Ct) r,
      factorEdge S N C p.val t₀.val r ↔ r=(i (p,t₀)).val)
    (factor : CodedBijection S N (product S N Head Tail) (J Q) C)
    (GG ActTail one : A)
    (action : ProductActionRead R M (e.map (J Q)) (e.map C) GG (e.map (J Act)) Act ActTail)
    (diagGroup : ∀ g, R g G → ordEdge R M GG (pair R M g one) (e.map (J g)))
    (idAction : ∀ x y, PortableMove.CondMove R M ActTail one x y → x=y)
    (sourceInc : SubgroupIncidence R M I G Inc)
    (targetInc : SubgroupIncidence S N (J I) (J G) (J Inc))
    (pullback : ∀ i, R i (e.map (J I)) → ∃ k, R k I ∧
      ∀ g, R g G → R g k → R (e.map (J g)) i)
    (F : Set P) (f : GenericOver (obligations BP) F)
    (meet : ∀ D : A, (∀ p : P, ∃ q≤p, R q.val D) → ∃ q∈F, R q.val D)
    (W : WModelOfZF (genericMem BP F f))
    (H : A) (hH : OwnedForcingFilter R (e.map Tail) H)
    (tailMeet : ∀ D, CodedDenseSubset S Tail D → ∃ t₀, R t₀ H ∧ R t₀ (e.map D))
    (top : Ct) (topLargest : ∀ t₀ : Ct, t₀≤top)
    (first : ∀ p : P, J p.val=(i (ix p,top)).val)
    (pTop : A) (ht : R pTop Q) (htop : ∀ p, R p Q → le R p pTop)
    (fixedTop : ∀ g, R g G → PortableMove.CondMove R M Act g pTop pTop)
    (inter : ∀ i k, R i I → R k I →
      ∃ b, R b I ∧ ∀ g, R g b → R g i ∧ R g k) :
    let fct := simplifiedNativeFactor R M S N e J Q G I Inc Act Head Tail headEq i
    let Ht : Set Ct := {t₀ | R (e.map t₀.val) H}
    let BT' := reindexFrame BT fct
    ∃ (g : GenericOver (obligations BT') (F ×ˢ Ht))
      (lift : GenericModel BP F f → GenericModel BT' (F ×ˢ Ht) g)
      (ext : EndExtension (genericMem BT' (F ×ˢ Ht) g) (genericMem BP F f)),
      WModelOfZF (genericMem BT' (F ×ˢ Ht) g) ∧
      Elementary (genericMem BP F f) (genericMem BT' (F ×ˢ Ht) g) lift ∧
      (∀ a : HP, lift (classOf BP F f a) =
        classOf BT' (F ×ˢ Ht) g
          (imageHS R S J L d t (native_context_image R M S N J elem Q G I Inc Act) elem a)) ∧
      ∀ D, ∃ w, ∀ x y, InternalSeed.Edge (genericMem BP F f) W w x y ↔
        genericMem BP F f x D ∧ y=ext.map (lift x) := by
  have cfg := SimplifiedNameFactor.of_target_codes R M S N e J elem headEq factor action diagGroup
    idAction sourceInc targetInc pullback
  have meetSupp : PortableSlice.MeetSupports R M G I Inc := by
    intro i k hi hk
    obtain ⟨b,hb,h⟩ := inter i k hi hk
    refine ⟨b,hb,fun g hg he => ?_⟩
    obtain ⟨hgi,hgk⟩ := h g ((sourceInc b g).1 he).2.2
    exact ⟨(sourceInc i g).2 ⟨hi,hg,hgi⟩,(sourceInc k g).2 ⟨hk,hg,hgk⟩⟩
  exact simplified_lift_of_native_split R M S N e J Q G I Inc Act Head Tail headEq elem owned i C
    factorRead cfg F f meet W H hH tailMeet top topLargest first pTop ht htop fixedTop meetSupp

#print axioms simplified_lift_of_coded_subgroup_split
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
