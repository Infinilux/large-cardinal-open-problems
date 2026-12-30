import KYSimplifiedLiftGeneric
import KYPortableSameHeadNativeReindex
import KYPortableSameHeadCompiled
import KYPortableNativeImageContext
import KYPortableReindexedRootReader
import KYPortableSameHeadTargetBasics

/-! The elementary-map part of the simplified lifting theorem. The
compiled forcing language transports along the given ground embedding,
and the target quotient is computed over the actual product of the
given filters. There is no slice or amenability assumption here. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
attribute [local instance] memOrder
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
universe u v w

section Compiled
variable {A : Type u} {B : Type v} {T : Type w} [Preorder T]
variable (R : A → A → Prop) (S : B → B → Prop) (j : A → B)
variable {k : ℕ} (L : CodeLanguage k) (d : Fin k → A) (e : Fin k → B)
variable (jd : j ∘ d = e) (elem : Elementary R S j)
variable [hD : Fact (CodeLaws R L d)] [hE : Fact (CodeLaws S L e)]
local notation "P" => Cond R L d
local notation "Q" => Cond S L e
local notation "BP" => codeFrame R L d hD.out
local notation "BT" => codeFrame S L e hE.out
local instance : Preorder P := codePreorder R L d hD.out
local instance : Preorder Q := codePreorder S L e hE.out

/-- Genericity and first-factor agreement are sufficient for the
canonical map on evaluated names, for any existing compiled code
language. The elementary map is constructed, not a premise. -/
theorem simplified_compiled_elementary_lift (F : Set P) (H : Set T)
    (top : T) (topIn : top∈H) (factor : P × T ≃o Q)
    (first : ∀ p, imageCondition R S j L d e jd elem p=factor (p,top))
    (f : GenericOver (obligations BP) F)
    (g : GenericOver (obligations (reindexFrame BT factor)) (F ×ˢ H)) :
    let BQ := reindexFrame BT factor
    ∃ lift : GenericModel BP F f → GenericModel BQ (F ×ˢ H) g,
      Elementary (genericMem BP F f) (genericMem BQ (F ×ˢ H) g) lift ∧
      ∀ a, lift (classOf BP F f a)=classOf BQ (F ×ˢ H) g
        (imageHS R S j L d e jd elem a) := by
  let BQ := reindexFrame BT factor
  let data := pairedCompiledLift R S j L d e jd elem F H top topIn factor first
  exact ⟨actualLiftQuotient BP BQ F H f g data,exact_elementary_lift BP BQ F H f g data,
    fun _ => rfl⟩
end Compiled

section Native
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S) (e : EndExtension S R)
variable (j : A → B) (Q G I Inc Act : A)
variable (Head Tail : B) (headEq : e.map Head=Q)
local notation "ds" => nativeValues R M Q G I Inc Act
local notation "dt" => nativeValues S N (j Q) (j G) (j I) (j Inc) (j Act)
local notation "L" => nativeLanguage
local notation "Ls" => native_code_laws R M Q G I Inc Act
local notation "Lt" => native_code_laws S N (j Q) (j G) (j I) (j Inc) (j Act)
local notation "P" => Cond R L ds
local notation "Tq" => Cond S L dt
local notation "HP" => HSCode R L ds
local notation "Ct" => LiteralCond S Tail
local notation "Ch" => LiteralCond S Head
local notation "BP" => codeFrame R L ds Ls
local notation "BT" => codeFrame S L dt Lt
local instance : Preorder P := codePreorder R L ds Ls
local instance : Preorder Tq := codePreorder S L dt Lt
local instance : Fact (CodeLaws R L ds) := ⟨Ls⟩
local instance : Fact (CodeLaws S L dt) := ⟨Lt⟩
local notation "ix" => sourceOldHeadOrderIso R M S e Head Q G I Inc Act headEq

/-- Reindex from the exact same source-head condition to the target
factor. The target's first coordinate stays the old head. -/
def simplifiedNativeFactor (i : Ch × Ct ≃o Tq) : P × Ct ≃o Tq :=
  (OrderIso.prodCongr ix (OrderIso.refl Ct)).trans i

theorem simplifiedNativeFactor_image (i : Ch × Ct ≃o Tq)
    (F : Set P) (Hₜ : Set Ct) :
    simplifiedNativeFactor R M S N e j Q G I Inc Act Head Tail headEq i '' (F ×ˢ Hₜ) =
      i '' ((ix '' F) ×ˢ Hₜ) := by
  ext q
  constructor
  · rintro ⟨⟨p,t⟩,⟨hp,ht⟩,rfl⟩
    exact ⟨(ix p,t),⟨⟨p,hp,rfl⟩,ht⟩,rfl⟩
  · rintro ⟨⟨_,t⟩,⟨⟨p,hp,rfl⟩,ht⟩,rfl⟩
    exact ⟨(p,t),⟨hp,ht⟩,rfl⟩

/-- Construct the prequotient lift data and generic reader on the
actual product, retaining the literal image of every name. -/
theorem simplified_native_paired_setup
    (elem : Elementary R S j) (i : Ch × Ct ≃o Tq) (factorCode : B)
    (factorRead : ∀ (p : Ch) (t : Ct) (q : B),
      ordEdge S N factorCode (pair S N p.val t.val) q ↔ q=(i (p,t)).val)
    (F : Set P) (f : GenericOver (obligations BP) F)
    (headMeet : ∀ D : A, (∀ p : P, ∃ q≤p, R q.val D) → ∃ q∈F, R q.val D)
    (H : A) (hH : OwnedForcingFilter R (e.map Tail) H)
    (tailMeet : ∀ D, CodedDenseSubset S Tail D → ∃ t, R t H ∧ R t (e.map D))
    (top : Ct) (topLargest : ∀ t : Ct, t≤top)
    (first : ∀ p : P, j p.val=(i (ix p,top)).val)
    :
    let fct := simplifiedNativeFactor R M S N e j Q G I Inc Act Head Tail headEq i
    let Ht : Set Ct := {t | R (e.map t.val) H}
    let BT' := reindexFrame BT fct
    ∃ (g : GenericOver (obligations BT') (F ×ˢ Ht))
      (data : SameHeadLift BP BT' F Ht),
      RootReader S N BT' (F ×ˢ Ht) g (Subtype.val ∘ fct) Subtype.val ∧
      ∀ a : HP, data.names a =
        (imageHS R S j L ds dt (native_context_image R M S N j elem Q G I Inc Act) elem a) := by
  let fct := simplifiedNativeFactor R M S N e j Q G I Inc Act Head Tail headEq i
  let Ht : Set Ct := {t | R (e.map t.val) H}
  let BT' := reindexFrame BT fct
  have eq := simplifiedNativeFactor_image R M S N e j Q G I Inc Act Head Tail headEq i F Ht
  obtain ⟨g₀,hm₀⟩ := coded_factor_target_generic_and_meet R M S N e Head Tail
    (j Q) (j G) (j I) (j Inc) (j Act) i factorCode factorRead (ix '' F) H
    (old_head_filter_structure R M S e Head Q G I Inc Act headEq F f) hH
    (old_head_meets_every_old_dense R M S e Head Q G I Inc Act headEq F headMeet) tailMeet
  let ga : GenericOver (obligations BT) (fct '' (F ×ˢ Ht)) := eq.symm ▸ g₀
  have hm : ∀ D : B, (∀ p : Tq, ∃ q≤p, S q.val D) → ∃ q∈fct '' (F ×ˢ Ht), S q.val D := by
    rw [eq]
    exact hm₀
  let g : GenericOver (obligations BT') (F ×ˢ Ht) := generic_reindex_same_filter BT fct _ ga
  have topIn : top∈Ht := by
    obtain ⟨x,hx⟩ := hH.nonempty
    obtain ⟨t,ht,rfl⟩ := e.lift_member Tail x (hH.typed _ hx)
    exact hH.up _ _ hx ((e.mem_iff _ _).2 top.property)
      ((e.sub_iff S R top.val t).2 (topLargest ⟨t,ht⟩))
  let jd := native_context_image R M S N j elem Q G I Inc Act
  let data := pairedCompiledLift R S j L ds dt jd elem F Ht top topIn fct
    (fun p => Subtype.ext (first p))
  exact ⟨g,data,
    reindexed_native_rootReader S N (j Q) (j G) (j I) (j Inc) (j Act) fct _ ga hm,
    fun _ => rfl⟩

/-- Product-generic setup and the evaluated elementary lift through
an arbitrary target-owned factor, preserving native name values.
There is no assumption of a ground ultrapower or of Easton forcing. -/
theorem simplified_native_elementary_lift
    (elem : Elementary R S j) (i : Ch × Ct ≃o Tq) (factorCode : B)
    (factorRead : ∀ (p : Ch) (t : Ct) (q : B),
      ordEdge S N factorCode (pair S N p.val t.val) q ↔ q=(i (p,t)).val)
    (F : Set P) (f : GenericOver (obligations BP) F)
    (headMeet : ∀ D : A, (∀ p : P, ∃ q≤p, R q.val D) → ∃ q∈F, R q.val D)
    (H : A) (hH : OwnedForcingFilter R (e.map Tail) H)
    (tailMeet : ∀ D, CodedDenseSubset S Tail D → ∃ t, R t H ∧ R t (e.map D))
    (top : Ct) (topLargest : ∀ t : Ct, t≤top)
    (first : ∀ p : P, j p.val=(i (ix p,top)).val)
    (W : WModelOfZF (genericMem BP F f)) :
    let fct := simplifiedNativeFactor R M S N e j Q G I Inc Act Head Tail headEq i
    let Ht : Set Ct := {t | R (e.map t.val) H}
    let BT' := reindexFrame BT fct
    ∃ (g : GenericOver (obligations BT') (F ×ˢ Ht))
      (lift : GenericModel BP F f → GenericModel BT' (F ×ˢ Ht) g),
      WModelOfZF (genericMem BT' (F ×ˢ Ht) g) ∧
      Elementary (genericMem BP F f) (genericMem BT' (F ×ˢ Ht) g) lift ∧
      RootReader S N BT' (F ×ˢ Ht) g (Subtype.val ∘ fct) Subtype.val ∧
      ∀ a : HP, lift (classOf BP F f a)=classOf BT' (F ×ˢ Ht) g
        (imageHS R S j L ds dt (native_context_image R M S N j elem Q G I Inc Act) elem a) := by
  let fct := simplifiedNativeFactor R M S N e j Q G I Inc Act Head Tail headEq i
  let Ht : Set Ct := {t | R (e.map t.val) H}
  let BT' := reindexFrame BT fct
  obtain ⟨g,data,reader,names⟩ := simplified_native_paired_setup
    R M S N e j Q G I Inc Act Head Tail headEq elem i factorCode factorRead
    F f headMeet H hH tailMeet top topLargest first
  refine ⟨g,actualLiftQuotient BP BT' F Ht f g data,sameHead_target_ZF BP BT' F Ht f g data W,
    exact_elementary_lift BP BT' F Ht f g data,reader,?_⟩
  intro a
  rw [actualLiftQuotient_class,names a]
end Native

#print axioms simplified_compiled_elementary_lift
#print axioms simplified_native_paired_setup
#print axioms simplified_native_elementary_lift
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
