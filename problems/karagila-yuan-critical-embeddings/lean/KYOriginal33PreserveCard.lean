import KYOriginal33GroundDecider
import KYPortableCheckOmega
import KYSyntacticSeedMeasure

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundDischarge GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option quotPrecheck false
universe u
noncomputable section
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I Inc Act top : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "Laws" => native_code_laws R M Q G I Inc Act
local notation "B₀" => codeFrame R nativeLanguage d Laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,Inc,Act,z₀])) := ⟨Laws⟩
variable (ht : R top Q) (j₀ : A) (hj₀ : R j₀ I)
variable (fixedTop : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
local notation "ck" => literalCheck R M Q G I Inc Act top ht j₀ hj₀ fixedTop
open KYForcingNames.Atomic (GenericOver)
open CriticalSentenceParts (arrowAt)
variable (htop : ∀ p, R p Q → le R p top)
def GroundDenseMeeting (F : Set P₀) : Prop :=
  ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y

include htop in
/-- A forcing notion with a ground-owned injection into K cannot add a
surjection between the checks of K and of a larger ground initial ordinal.
This uses native symmetric forcing truth, not the existence of a larger
ordinary extension or a well-founded ambient model. -/
theorem no_small_native_check_surjection
    (through : ∀ q : P₀, ∃ F : Set P₀, q∈F ∧ ∃ f : GenericOver (obligations B₀) F,
      WModelOfZF (genericMem B₀ F f))
    (F : Set P₀) (f : GenericOver (obligations B₀) F)
    (meet : GroundDenseMeeting R M Q G I Inc Act F)
    (N : WModelOfZF (genericMem B₀ F f))
    {K B H Sq : A}
    (hK : CodedOrdinal R K) (hB : CodedInitial R M B) (hKB : R K B)
    (hQ : CodedInjection R M Q K H)
    (hSq : CodedInjection R M (product R M K K) K Sq)
    (a : A₀)
    (hFn : InternalSeed.FunctionCode (genericMem B₀ F f) N
      (classOf B₀ F f a) (classOf B₀ F f (ck K)) (classOf B₀ F f (ck B)))
    (hOnto : ∀ y, genericMem B₀ F f y (classOf B₀ F f (ck B)) →
      ∃ x, genericMem B₀ F f x (classOf B₀ F f (ck K)) ∧
        InternalSeed.Edge (genericMem B₀ F f) N (classOf B₀ F f a) x y) : False := by
  let Φ := arrowAt (0 : Fin 3) 1 2
  let φ := pairMemAt (0 : Fin 3) 1 2
  let ρ : Fin 3 → A₀ := ![a,ck K,ck B]
  let γ (i b : A) : Fin 3 → A₀ := ![a,ck i,ck b]
  let W := genericMem B₀ F f
  let j := classOf B₀ F f
  obtain ⟨p₀,hp₀,hp⟩ := (truth B₀ F f Φ ρ).2
    ((InternalSeed.realize_arrowAt_any W N 0 1 2 (j ∘ ρ)).2 hFn)
  obtain ⟨E,hE,hShape⟩ := exists_ground_decision_graph R M Q G I Inc Act top ht j₀ hj₀ fixedTop K B p₀ a
  obtain ⟨KI,hKI⟩ := coded_inclusion R M (show sub R K K from fun _ h => h)
  obtain ⟨QKI,hQKI⟩ := coded_product R M hQ hKI
  obtain ⟨J,hJ⟩ := coded_compose R M hQKI hSq
  refine no_small_decider_cover R M hK hB hKB hJ (H:=E) ?_ ?_
  · intro u b c h₁ h₂
    obtain ⟨q,i,hu⟩ := hShape u b h₁
    subst u
    obtain ⟨_,_,hq,hqb⟩ := (hE q i b).1 h₁
    obtain ⟨_,_,_,hqc⟩ := (hE q i c).1 h₂
    obtain ⟨F',hq',f',N'⟩ := through q
    let W' := genericMem B₀ F' f'
    let j' := classOf B₀ F' f'
    have hfun : InternalSeed.FunctionCode W' N' (j' a) (j' (ck K)) (j' (ck B)) :=
      (InternalSeed.realize_arrowAt_any W' N' 0 1 2 (j' ∘ ρ)).1
        ((truth B₀ F' f' Φ ρ).1 ⟨q,hq',force_mono B₀ Φ ρ hq hp⟩)
    have hEdge (β : A) (hh : Force B₀ φ q (γ i β)) :
        InternalSeed.Edge W' N' (j' a) (j' (ck i)) (j' (ck β)) :=
      (realize_pairMemAt_any W' N' 0 1 2 (j' ∘ γ i β)).1
        ((truth B₀ F' f' φ (γ i β)).1 ⟨q,hq',hh⟩)
    exact literalCheck_eval_injective R M Q G I Inc Act top ht htop j₀ hj₀ fixedTop F' f'
      (hfun.single _ _ _ (hEdge b hqb) (hEdge c hqc))
  · intro b hb
    have hcover := literalCheck_eval_members R M Q G I Inc Act top ht htop j₀ hj₀ fixedTop F f meet
    obtain ⟨x,hx,hEdge⟩ := hOnto (j (ck b)) ((hcover B _).2 ⟨b,hb,rfl⟩)
    obtain ⟨i,hi,he⟩ := (hcover K x).1 hx
    subst x
    obtain ⟨p,hpF,hpb⟩ := (truth B₀ F f φ (γ i b)).2
      ((realize_pairMemAt_any W N 0 1 2 (j ∘ γ i b)).2 hEdge)
    obtain ⟨q,_,hq,hqp⟩ := f.directed hp₀ hpF
    exact ⟨_,(pair_mem_product R M Q K q.val i).2 ⟨q.property,hi⟩,
      (hE q i b).2 ⟨hi,hb,hq,force_mono B₀ φ (γ i b) hqp hpb⟩⟩

#print axioms no_small_native_check_surjection
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
