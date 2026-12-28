import KYOriginal33MinimumHighSurjection
import KYOriginal33RowDFTransfer

/-! The full row set at an original stage belongs to the source rank
segment. This is the owned existential witness for the bounded test
which is transferred to arbitrary stages in the target. -/
namespace KYGroundModel.FiniteRowTransfer
open KaragilaYuan.InternalLos KaragilaYuan.SyntacticForcingModel
open InternalZF InternalOmega ZFSyntax
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 500000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem coded_of_fragmentInj {f a b : A} (h : FragmentInj R f a b) :
    CodedInjection R M a b f := by
  have read (i x : A) : Edge R f i x ↔ ordEdge R M f i x := by
    constructor
    · rintro ⟨p,hp,he⟩
      change R (pair R M i x) f
      rw [←(InternalAtomic.PortableCheck.nativePair_iff_pair R M p i x).1 he]
      exact hp
    · intro he
      exact ⟨_,he,(InternalAtomic.PortableCheck.nativePair_iff_pair R M _ _ _).2 rfl⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,he⟩ := h.total x hx
    exact ⟨y,hy,(read x y).1 he⟩
  · intro p hp
    obtain ⟨x,hx,y,hy,he⟩ := h.entries p hp
    exact ⟨x,y,hx,hy,(InternalAtomic.PortableCheck.nativePair_iff_pair R M _ _ _).1 he⟩
  · intro x y z hy hz
    exact h.single _ _ _ ((read x y).2 hy) ((read x z).2 hz)
  · intro x y z hx hy
    exact h.one _ _ _ ((read x z).2 hx) ((read y z).2 hy)

theorem source_row_fibers_owned_at_rank {κ D C a : A}
    (hκ : CodedOrdinal R κ)
    (next : ∀ i, R i κ → R (succ R M i) κ)
    (hD : HierarchyStage R M (succ R M κ) D)
    (ha : R a κ)
    (hRows : ∀ w, R w C → ∃ b x, w=pair R M b x ∧ R b κ ∧ sub R x b) :
    ∃ B, R B D ∧ IsRowFiber R C a B := by
  obtain ⟨B,_,hB⟩ := PortableGroundUltrapower.exists_spector_fiber R M C a
  have fb : IsRowFiber R C a B := by
    intro y
    refine (hB y).trans ⟨fun he => ⟨_,he,(InternalAtomic.PortableCheck.nativePair_iff_pair R M _ _ _).2 rfl⟩,?_⟩
    rintro ⟨p,hp,e⟩
    change R (pair R M a y) C
    rw [←(InternalAtomic.PortableCheck.nativePair_iff_pair R M p a y).1 e]
    exact hp
  have aOrd := CodedOrdinal.member R M hκ ha
  have a1 := next a ha
  have a2 := next (succ R M a) a1
  have oa1 := CodedOrdinal.succ R M aOrd
  have oa2 := CodedOrdinal.succ R M oa1
  obtain ⟨V₀,h₀⟩ := hierarchy_stage_exists R M aOrd
  obtain ⟨V₁,h₁⟩ := hierarchy_stage_exists R M oa1
  obtain ⟨V₂,h₂⟩ := hierarchy_stage_exists R M oa2
  have h₄ : R B V₂ := hierarchy_stage_succ_contains_subset R M oa1 h₁ h₂ (by
    intro y hY
    have hY' : R (pair R M a y) C := (hB y).1 hY
    obtain ⟨s,x,he,_,subX⟩ := hRows _ hY'
    obtain ⟨rfl,rfl⟩ := pair_inj R M he
    exact hierarchy_stage_succ_contains_subset R M aOrd h₀ h₁
      (fun j hj => ordinal_sub_hierarchy_stage R M aOrd h₀ j (subX j hj)))
  have a2succ := (mem_succ R M κ (succ R M (succ R M a))).2 (.inr a2)
  exact ⟨B,hierarchy_stage_monotone R M (CodedOrdinal.succ R M hκ) a2succ h₂ hD B h₄,fb⟩

#print axioms source_row_fibers_owned_at_rank
end KYGroundModel.FiniteRowTransfer
