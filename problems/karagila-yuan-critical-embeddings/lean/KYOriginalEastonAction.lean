import KYOriginalEastonMerge
import KYSyntacticLiteralEastonGroup

/-! The actual condition, small-permutation, and action pools for the
single-block Add(α,α) system. The original finite-row support filter is
separate, rather than inherited from the Q4.2 initial-block chain. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open PortableMove
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 950000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => InternalOmega.zero R M
local notation "z₁" => InternalOmega.succ R M z₀
local notation "Bit" => upair R M z₀ z₁

structure OriginalAction (D Cuts : A) where
  Q : A
  L : A
  G : A
  Act : A
  width : WidthIdentity R D L
  widths : GraphOn R D L
  conditions : ∀ p, R p Q ↔ AddEastonCondition R M p D Cuts
  groups : GroupPool R M G Q D (single R M z₀) L z₀
  actions : ActionTable R M Act G Q z₀

theorem exists_original_action (D Cuts : A) : Nonempty (OriginalAction R M D Cuts) := by
  obtain ⟨Q,L,width,widths,conds⟩ := exists_original_condition_pool R M D Cuts
  obtain ⟨G,groups⟩ := exists_groupPool R M Q D (single R M z₀) L z₀
  obtain ⟨Act,actions⟩ := exists_actionTable R M G Q z₀
  exact ⟨⟨Q,L,G,Act,width,widths,conds,groups,actions⟩⟩

variable {D Cuts : A} (X : OriginalAction R M D Cuts)

theorem OriginalAction.pool : Pool R M X.Q D (single R M z₀) X.L Bit Cuts :=
  fun p => (X.conditions p).trans (condition_iff_add R M p D X.L Cuts X.width).symm

theorem OriginalAction.iso {g : A} (hg : R g X.G) :
    ConditionIso R M X.Q X.Act g := by
  obtain ⟨h,hh,inv⟩ := literal_exists_action_inverse R M
    (X.pool R M) X.groups X.actions X.widths g hg
  exact ⟨literal_action_total R M (X.pool R M) X.groups X.actions X.widths hg,
    fun p hp => by
      obtain ⟨q,hq,e⟩ := literal_action_total R M (X.pool R M) X.groups X.actions X.widths hh p hp
      exact ⟨q,hq,(inv q p hq hp).mpr e⟩,
    fun _ _ _ _ _ _ _ _ hP hQ => literal_action_order R M
      (X.pool R M) X.groups X.actions X.widths hP hQ⟩

theorem OriginalAction.literalLaws (I Inc : A)
    (conj : ∀ g, R g X.G → ConjugatesSupports R M X.Q X.G I Inc X.Act g) :
    PortableCohen.LiteralGroupLaws R M X.Q X.G I Inc X.Act :=
  ⟨fun _ hg => X.iso R M hg,
    fun g hg => literal_exists_action_inverse R M (X.pool R M) X.groups X.actions X.widths g hg,
    fun _ _ => literal_action_unique R M X.actions,conj⟩

theorem OriginalAction.orbit (I Inc : A) (nonempty : ∃ i, R i I)
    (cut : ∀ δ, R δ Cuts → CodedOrdinal R δ) (cutPos : ∀ δ, R δ Cuts → R z₀ δ)
    (active : ∀ a, R a D → R (InternalOmega.omega R M) a ∧
      CodedInitial R M a ∧ CodedStrongLimit R M a)
    (conj : ∀ g, R g X.G → ConjugatesSupports R M X.Q X.G I Inc X.Act g) :
    OrbitAction R M X.Q X.G I Inc X.Act z₀ := by
  have hC (a : A) (ha : R a D) : ∃ L, Edge R X.L a L ∧ R z₀ L := by
    have hi := active a ha
    exact ⟨a,(X.width a a).2 ⟨ha,rfl⟩,hi.2.1.1.1 _ _ (InternalOmega.omega_inductive R M).1 hi.1⟩
  have top := pool_top R M (X.pool R M) cutPos hC
  have merge := original_add_compatible_merge R M X.width X.widths X.conditions active cut
  exact ⟨top.1,top.2,nonempty,
    fun g hg => literal_action_topFixed R M X.actions top.1 hg,
    fun g hg => literal_action_total R M (X.pool R M) X.groups X.actions X.widths hg,
    fun _ _ => literal_action_unique R M X.actions,conj,
    fun h hh g hg => literal_forward R M (X.pool R M) X.groups X.actions X.widths merge hg hh,
    fun h hh k hk => literal_backward R M (X.pool R M) X.groups X.actions X.widths merge hh hk⟩

#print axioms exists_original_action
#print axioms OriginalAction.orbit
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
