import KYSimplifiedLiftNativeEquality
import KYSimplifiedLiftNames
import KYSimplifiedLiftAmenablePaired
import KYPortableNativeTargetChecks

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

theorem simplified_lift_of_native_split
    (elem : Elementary R S J) (owned : GroundOwnsRestrictions R M (e.map ∘ J))
    (i : Ch × Ct ≃o Tq) (C : B)
    (factorRead : ∀ (p : Ch) (t₀ : Ct) r,
      factorEdge S N C p.val t₀.val r ↔ r=(i (p,t₀)).val)
    (Cfg : SimplifiedNameFactor R M S e J Q G I Inc Act (e.map Tail) (e.map C))
    (F : Set P) (f : GenericOver (obligations BP) F)
    (meet : ∀ D : A, (∀ p : P, ∃ q≤p, R q.val D) → ∃ q∈F, R q.val D)
    (W : WModelOfZF (genericMem BP F f))
    (H : A) (hH : OwnedForcingFilter R (e.map Tail) H)
    (tailMeet : ∀ D, CodedDenseSubset S Tail D → ∃ t₀, R t₀ H ∧ R t₀ (e.map D))
    (top : Ct) (topLargest : ∀ t₀ : Ct, t₀≤top)
    (first : ∀ p : P, J p.val=(i (ix p,top)).val)
    (pTop : A) (ht : R pTop Q) (htop : ∀ p, R p Q → le R p pTop)
    (fixedTop : ∀ g, R g G → PortableMove.CondMove R M Act g pTop pTop)
    (hSupp : PortableSlice.MeetSupports R M G I Inc) :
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
  dsimp only
  let fct := simplifiedNativeFactor R M S N e J Q G I Inc Act Head Tail headEq i
  let Ht : Set Ct := {t₀ | R (e.map t₀.val) H}
  let BT' := reindexFrame BT fct
  let code (q : P × Ct) := (fct q).val
  obtain ⟨g,data,read,names⟩ := simplified_native_paired_setup R M S N e J Q G I Inc Act
    Head Tail headEq elem i C factorRead F f meet H hH tailMeet top topLargest first
  obtain ⟨π,slice,hπ,exactSlice,_⟩ := exists_simplified_slice_map R M S N e J Q G I Inc Act (e.map Tail)
    H (e.map C) Cfg
  have diag (g₀ : A) (hg : R g₀ G) :
      DiagonalProjection R M (e.map (J Q)) Q π (e.map (J Act)) Act (e.map (J g₀)) g₀ :=
    split_diagonal_projection R M Cfg.factor hπ (Cfg.diagonal g₀ hg)
  have support := supportProjection_of_pullback R M (e.map ∘ J) Cfg.factor hπ Cfg.diagonal Cfg.pullback
  have typed : TypedProjection R M (e.map (J Q)) Q π :=
    fun q p _ hh => ((hπ q p).1 hh).2.1
  have bound : sub S C (product S N (product S N Head Tail) (J Q)) := by
    apply (e.sub_iff S R _ _).1
    rw [e.product_map S R N M, e.product_map S R N M, headEq]
    intro w hw
    obtain ⟨x,y,hx,hy,rfl⟩ := Cfg.factor.entries w hw
    exact (pair_mem_product R M _ _ _ _).2 ⟨hx,hy⟩
  have eq := simplified_native_eventual_equality R M S N e J Q G I Inc Act Head Tail headEq i C
    bound factorRead Cfg.factor H π hπ F hH tailMeet slice exactSlice
  have condition := native_target_condition S N R e (J Q) (J G) (J I) (J Inc) (J Act) fct.toEquiv
  have exactProj (q : P × Ct) (p : P) :
      R (pair R M (e.map (code q)) p.val) π ↔ q.2∈Ht ∧ p=q.1 := by
    have headVal : e.map (ix q.1).val=q.1.val :=
      sourceOldHeadOrderIso_val R M S e Head Q G I Inc Act headEq q.1
    have edge : ordEdge R M (e.map C) (pair R M q.1.val (e.map q.2.val)) (e.map (code q)) := by
      have eh := (factorRead (ix q.1) q.2 _).2 rfl
      have hh := (end_factorEdge_iff S N R M e C (ix q.1).val q.2.val (code q)).2 eh
      change R (pair R M (pair R M (e.map (ix q.1).val) (e.map q.2.val)) (e.map (code q))) (e.map C) at hh
      change R (pair R M (pair R M q.1.val (e.map q.2.val)) (e.map (code q))) (e.map C)
      simpa only [headVal] using hh
    constructor
    · intro h
      obtain ⟨_,_,r,hr,he⟩ := (hπ _ _).1 h
      obtain ⟨ep,et⟩ := pair_inj R M (Cfg.factor.one _ _ _ he edge)
      exact ⟨(show R (e.map q.2.val) H from et ▸ hr),Subtype.ext ep⟩
    · rintro ⟨hq,rfl⟩
      exact (hπ _ _).2 ⟨(e.mem_iff _ _).2 (fct q).property,q.1.property,_,hq,edge⟩
  have survives (q : P × Ct) (p : P) (hp : R (pair R M (e.map (code q)) p.val) π) :
      q∈F ×ˢ Ht ↔ p∈F := by
    obtain ⟨h,rfl⟩ := (exactProj q p).1 hp
    exact ⟨fun hq => hq.1,fun hp => ⟨hp,h⟩⟩
  have projTotal (q : P × Ct) (hq : q∈F ×ˢ Ht) :
      ∃ p : P, R (pair R M (e.map (code q)) p.val) π :=
    ⟨q.1,(exactProj q q.1).2 ⟨hq.2,rfl⟩⟩
  have children (q : P × Ct) (a : A) (b : HQ)
      (he : R (pair R M (e.map (code q)) a) (e.map b.val)) : ∃ c : HQ, e.map c.val=a :=
    native_target_child_of_pair S N R M e (J Q) (J G) (J I) (J Inc) (J Act) (fct q) b a he
  have nread (a : HP) : (data.names a).val=J a.val := congrArg Subtype.val (names a)
  obtain ⟨elem',ext,own⟩ := paired_end_and_owned_restrictions R M S N e J elem Q G I Inc Act pTop
    owned ht htop fixedTop hSupp BT' F Ht f g meet W data code Subtype.val read π typed support diag
    condition survives projTotal children slice exactSlice eq nread
  refine ⟨g,actualLiftQuotient BP BT' F Ht f g data,ext,
    sameHead_target_ZF BP BT' F Ht f g data W,elem',?_,own⟩
  intro a
  change classOf BT' (F ×ˢ Ht) g (data.names a)=_
  rw [names a]

#print axioms simplified_lift_of_native_split
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
