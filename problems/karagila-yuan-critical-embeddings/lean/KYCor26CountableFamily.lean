import KYCodedInternalFinitePigeonhole
import KYSyntacticInitialNoninjection
import KYOriginalUChoiceSyntax

/-! The model-owned relation of all finite injective lists in a set. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos InternalOmega KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYGroundModel.PortableMeasure
open KYGroundModel.UltrapowerChoiceSentence (relationTotalAt)
open KYGroundModel.CriticalSentenceParts (arrowAt subsetAt)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 950000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "Ω" => omega R M

def ChoiceOn (K : A) : Prop := ∀ L, (∀ i, R i K → ∃ x, ordEdge R M L i x) →
  ∃ t g, Graph R M g K t ∧ sub R g L

def fullChoiceAt {n} (K : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (relationTotalAt K.succ 0)
    (.ex (.ex ((arrowAt 0 K.succ.succ.succ 1).and (subsetAt 0 2)))))

theorem realize_fullChoiceAt {n} (K : Fin n) (ρ : Fin n → A) :
    realize R (fullChoiceAt K) ρ ↔ ChoiceOn R M (ρ K) := by
  simp only [fullChoiceAt,ChoiceOn,Axioms.realize_all,Axioms.realize_imp,realize,
    PortableGroundUltrapower.realizes_relationTotal R M,realize_arrow R M,subsetAt,sub]
  rfl

def NoFiniteEnumeration (B : A) : Prop :=
  ∀ n, R n Ω → ¬ ∃ f, CodedBijection R M n B f


private theorem grow_coded_injection {n B F x : A}
    (hf : CodedInjection R M n B F) (hx : R x B) (fresh : ∀ i, ¬ordEdge R M F i x) :
    ∃ G, CodedInjection R M (succ R M n) B G := by
  let G := union R M (single R M (pair R M n x)) F
  have rd (i y : A) : ordEdge R M G i y ↔ (i=n ∧ y=x) ∨ ordEdge R M F i y := by
    have ee : R (pair R M i y) (single R M (pair R M n x)) ↔ i=n ∧ y=x :=
      (mem_single R M _ _).trans ⟨pair_inj R M,fun h => congrArg₂ (pair R M) h.1 h.2⟩
    exact (mem_union R M _ _ _).trans (ee.or Iff.rfl)
  exact ⟨G,⟨fun i hi => by
    rcases (mem_succ R M _ _).1 hi with rfl|hi
    · exact ⟨x,hx,(rd _ _).2 (.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨y,hy,e⟩ := hf.total i hi
      exact ⟨y,hy,(rd _ _).2 (.inr e)⟩,
    fun p hp => by
      rcases (mem_union R M _ _ _).1 hp with h|h
      · exact ⟨n,x,(mem_succ R M _ _).2 (.inl rfl),hx,(mem_single R M _ _).1 h⟩
      · obtain ⟨i,y,hi,hy,e⟩ := hf.entries p h
        exact ⟨i,y,(mem_succ R M _ _).2 (.inr hi),hy,e⟩,
    fun i y z hy hz => by
      rcases (rd i y).1 hy with ⟨rfl,rfl⟩|h <;> rcases (rd _ _).1 hz with ⟨e,e'⟩|h'
      · exact e'.symm
      · exact (not_self R M _ (hf.read R M h').1).elim
      · exact (not_self R M n (e ▸ (hf.read R M h).1)).elim
      · exact hf.single _ _ _ h h',
    fun i j y hi hj => by
      rcases (rd i y).1 hi with ⟨rfl,rfl⟩|h <;> rcases (rd _ _).1 hj with ⟨e,e'⟩|h'
      · exact e.symm
      · exact (fresh _ h').elim
      · exact (fresh _ (e' ▸ h)).elim
      · exact hf.one _ _ _ h h'⟩⟩

theorem all_internal_finite_lists {B : A} (infB : NoFiniteEnumeration R M B) :
    ∀ n, R n Ω → ∃ f, CodedInjection R M n B f := by
  let ψ : Def R (fun n => ∃ f, CodedInjection R M n B f) :=
    ⟨1,.ex (injectionAt 1 2 0),![B],fun n => by
      simp only [realize,realize_injectionAt R M]; rfl⟩
  apply induction_def R M ψ
  · exact coded_inclusion R M (by intro x hx; exact (not_mem_zero R M _ hx).elim)
  · rintro n hn ⟨F,hF⟩
    by_cases hf : ∃ x, R x B ∧ ∀ i, ¬ ordEdge R M F i x
    · obtain ⟨x,hx,fr⟩ := hf
      exact grow_coded_injection R M hF hx fr
    · exact (infB n hn ⟨F,⟨hF,fun x hx => by
        by_contra! notHit
        exact hf ⟨x,hx,fun i hi => notHit i (hF.read R M hi).1 hi⟩⟩⟩).elim

/-- One actual ground set of all allowable finite lists, not a meta family.
A choice graph through it picks one arbitrarily long injective list. -/
theorem finite_lists_relation {B : A} (infB : NoFiniteEnumeration R M B) :
    ∃ L, (∀ n, R n Ω → ∃ f, ordEdge R M L n f) ∧
      ∀ n f, ordEdge R M L n f → CodedInjection R M n B f := by
  let ψ : Def R (fun p => ∃ n f, p=pair R M n f ∧ CodedInjection R M n B f) :=
    ⟨1,.ex (.ex ((pairAt 2 1 0).and (injectionAt 1 3 0))),![B],fun p => by
      simp only [realize,realize_pairAt_any R M,realize_injectionAt R M]; rfl⟩
  let X := power R M (product R M Ω B)
  let L := sep R M (product R M Ω X) ψ
  have hL (n f : A) : ordEdge R M L n f ↔
      (R n Ω ∧ R f X) ∧ ∃ a g, pair R M n f=pair R M a g ∧ CodedInjection R M a B g := by
    change R (pair R M n f) L ↔ _
    rw [mem_sep R M,pair_mem_product R M]
  refine ⟨L,?_,?_⟩
  · intro n hn
    obtain ⟨f,hf⟩ := all_internal_finite_lists R M infB n hn
    have hX : R f X := (mem_power R M _ _).2 (fun p hp => by
      obtain ⟨i,x,hi,hx,rfl⟩ := hf.entries p hp
      exact (pair_mem_product R M _ _ _ _).2
        ⟨(NativeTarski.coded_omega R M).1 _ _ hi hn,hx⟩)
    exact ⟨f,(hL _ _).2 ⟨⟨hn,hX⟩,n,f,rfl,hf⟩⟩
  · intro n f h
    obtain ⟨_,a,g,e,hf⟩ := (hL n f).1 h
    obtain ⟨rfl,rfl⟩ := pair_inj R M e
    exact hf

#print axioms realize_fullChoiceAt
#print axioms finite_lists_relation
end KaragilaYuan.SyntacticForcingModel.InternalZF
