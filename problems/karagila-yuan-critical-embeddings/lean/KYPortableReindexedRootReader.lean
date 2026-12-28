import KYPortableSliceRootEval
import KYPortableSameHeadReindex
import KYPortableTailQuotient
import KYPortableNativeGeneric

/-! Transport literal root reads to the actual paired frame without
changing its filter or replacing its target names. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF KYGroundModel ZFSyntax
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u v w x
variable {A : Type u} {P : Type v} {Q : Type w} {Y : Type x} [Preorder P] [Preorder Q]
variable (R : A → A → Prop) (M : WModelOfZF R)

theorem reindexed_rootReader (B : Frame Q Y) (i : P ≃o Q) (F : Set P)
    (g : GenericOver (obligations B) (i '' F))
    (g' : GenericOver (obligations (reindexFrame B i)) F)
    (p : Q → A) (a : Y → A) (rr : RootReader R M B (i '' F) g p a) :
    RootReader R M (reindexFrame B i) F g' (p ∘ i) a := by
  have eq (b c : Y) : eventualEq (reindexFrame B i) F b c ↔ eventualEq B (i '' F) b c := by
    constructor
    · rintro ⟨q,hq,he⟩
      exact ⟨i q,⟨q,hq,rfl⟩,he⟩
    · rintro ⟨_,⟨q,hq,rfl⟩,he⟩
      exact ⟨q,hq,he⟩
  have mem (b c : Y) : eventualMem (reindexFrame B i) F b c ↔ eventualMem B (i '' F) b c := by
    constructor
    · rintro ⟨q,hq,he⟩
      exact ⟨i q,⟨q,hq,rfl⟩,he⟩
    · rintro ⟨_,⟨q,hq,rfl⟩,he⟩
      exact ⟨q,hq,he⟩
  let Rq := classOf B (i '' F) g
  let Rp := classOf (reindexFrame B i) F g'
  refine ⟨fun z c => ?_⟩
  induction z using Quotient.inductionOn with | _ b =>
  have hmem : genericMem (reindexFrame B i) F g' (Rp b) (Rp c) ↔
      genericMem B (i '' F) g (Rq b) (Rq c) :=
    (class_mem (reindexFrame B i) F g' b c).trans
      ((mem b c).trans (class_mem B (i '' F) g b c).symm)
  have heq (x y : Y) : Rp x = Rp y ↔ Rq x = Rq y :=
    (classOf_eq (reindexFrame B i) F g' x y).trans
      ((eq x y).trans (classOf_eq B (i '' F) g x y).symm)
  refine hmem.trans ((rr.mem (Rq b) c).trans ⟨?_,?_⟩)
  · rintro ⟨_,⟨q,hq,rfl⟩,t,hqt,hr⟩
    exact ⟨q,hq,t,hqt,(heq _ _).2 hr⟩
  · rintro ⟨q,hq,t,hqt,hr⟩
    exact ⟨i q,⟨q,hq,rfl⟩,t,hqt,(heq _ _).1 hr⟩

section Native
variable (Q₀ G I C Act : A)
local notation "d" => nativeValues R M Q₀ G I C Act
local notation "Laws" => native_code_laws R M Q₀ G I C Act
local notation "P₀" => Cond R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d Laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q₀ (canonicalTags R M) ![G,I,C,Act,InternalOmega.zero R M])) := ⟨Laws⟩

theorem native_rootReader (F : Set P₀) (g : GenericOver (obligations B₀) F)
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E) :
    RootReader R M B₀ F g Subtype.val Subtype.val := by
  refine ⟨fun x a => ?_⟩
  exact root_eval_atomic_ground R M nativeHSGuard Q₀ (canonicalTags R M)
    ![G,I,C,Act,InternalOmega.zero R M] a
    (fun q b h => native_HSCode_child R M Q₀ G I C Act a b ⟨q.val,q.property,h⟩) F g meet x

theorem reindexed_native_rootReader (i : P ≃o P₀) (F : Set P)
    (h : GenericOver (obligations B₀) (i '' F))
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈i '' F, R q.val E) :
    RootReader R M (reindexFrame B₀ i) F (generic_reindex_same_filter B₀ i F h)
      (Subtype.val ∘ i) Subtype.val :=
  reindexed_rootReader R M B₀ i F h (generic_reindex_same_filter B₀ i F h)
    Subtype.val Subtype.val (native_rootReader R M Q₀ G I C Act (i '' F) h meet)

#print axioms reindexed_native_rootReader
end Native
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
