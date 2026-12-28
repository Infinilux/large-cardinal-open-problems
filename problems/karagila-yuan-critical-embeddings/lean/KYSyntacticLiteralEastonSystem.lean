import KYSyntacticLiteralEastonGroup

set_option Elab.async false
set_option maxHeartbeats 4100000

/-! The source's literal Easton forcing, group, action and support
incidence are all constructed in that same arbitrary ZF model.
No abstract forcing representation has to be supplied. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer
open PortableMove
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "Ω₀" => InternalOmega.omega R M
local notation "z₀" => InternalOmega.zero R M
local notation "z₁" => InternalOmega.succ R M z₀
local notation "z₂" => InternalOmega.succ R M z₁
local notation "Bit" => upair R M z₀ z₁

structure SourceGeometry (D C Cuts κ : A) : Prop where
  cutoffs : GraphOn R D C
  stage : ∀ a L, Edge R C a L → ∃ B, R Ω₀ a ∧ CodedInitial R M a ∧
    CodedStrongLimit R M a ∧ CodedSuccessorCard R M B a L
  omegaOrdinal : CodedOrdinal R Ω₀
  cutsOrdinal : ∀ δ, R δ Cuts → CodedOrdinal R δ
  cutsNonzero : ∀ δ, R δ Cuts → R z₀ δ
  kappaCut : R κ Cuts
  kappaInitial : CodedInitial R M κ
  omegaKappa : R Ω₀ κ
  below : FiniteRowTransfer.Subset R D κ
  cofinal : Cofinal R D κ

structure ActualSource (D C Cuts κ : A) where
  geometry : SourceGeometry R M D C Cuts κ
  Q : A
  G : A
  Act : A
  Inc : A
  conditions : Pool R M Q D Ω₀ C Bit Cuts
  groups : GroupPool R M G Q D Ω₀ C z₀
  actions : ActionTable R M Act G Q z₀
  supports : Incidence R M Inc G Ω₀

theorem exists_actualSource (D C Cuts κ : A) (S : SourceGeometry R M D C Cuts κ) :
    Nonempty (ActualSource R M D C Cuts κ) := by
  obtain ⟨Q,hQ⟩ := exists_pool R M D Ω₀ C Bit Cuts
  obtain ⟨G,hG⟩ := exists_groupPool R M Q D Ω₀ C z₀
  obtain ⟨Act,hAct⟩ := exists_actionTable R M G Q z₀
  obtain ⟨Inc,hInc⟩ := exists_incidence R M G Ω₀
  exact ⟨⟨S,Q,G,Act,Inc,hQ,hG,hAct,hInc⟩⟩

variable {D C Cuts κ : A} (S : ActualSource R M D C Cuts κ)

include S in
theorem ActualSource.cutoffInitial {a L : A} (hL : Edge R C a L) : CodedInitial R M L := by
  obtain ⟨_,_,_,_,h⟩ := S.geometry.stage a L hL
  exact h.2.1

include S in
theorem ActualSource.omega_cutoff {a L : A} (hL : Edge R C a L) : R Ω₀ L := by
  obtain ⟨_,hΩ,_,_,h⟩ := S.geometry.stage a L hL
  exact h.2.1.1.1 Ω₀ a hΩ h.2.2.1

include S in
theorem ActualSource.nat_in_cutoff {a L k : A} (hL : Edge R C a L) (hk : R k Ω₀) : R k L :=
  ((ActualSource.cutoffInitial R M S) hL).1.1 k Ω₀ hk ((ActualSource.omega_cutoff R M S) hL)

include S in
theorem ActualSource.zeroCutoff (a : A) (ha : R a D) :
    ∃ L, Edge R C a L ∧ R z₀ L := by
  obtain ⟨L,hL⟩ := S.geometry.cutoffs.total a ha
  exact ⟨L,hL,(ActualSource.nat_in_cutoff R M S) hL (InternalOmega.omega_inductive R M).1⟩

include S in
theorem ActualSource.twoCutoff (a : A) (ha : R a D) :
    ∃ L, Edge R C a L ∧ R z₂ L := by
  obtain ⟨L,hL⟩ := S.geometry.cutoffs.total a ha
  have nat := InternalOmega.omega_inductive R M
  exact ⟨L,hL,(ActualSource.nat_in_cutoff R M S) hL (nat.2 z₁ (nat.2 z₀ nat.1))⟩

theorem ActualSource.merge : PortableCohen.CompatibleMerge R M S.Q :=
  pool_compatible_merge R M S.conditions S.geometry.cutoffs
    (fun _a _L hL => ((ActualSource.cutoffInitial R M S) hL).1) S.geometry.cutsOrdinal
    (stagePacks_of_inaccessible_successor R M S.geometry.stage)

theorem ActualSource.literalGroup : PortableCohen.LiteralGroupLaws R M S.Q S.G Ω₀ S.Inc S.Act :=
  literal_group_laws R M S.conditions S.groups S.actions S.supports S.geometry.cutoffs (ActualSource.merge R M S)

theorem ActualSource.orbitAction : OrbitAction R M S.Q S.G Ω₀ S.Inc S.Act z₀ :=
  literal_orbit_action R M S.conditions S.groups S.actions S.supports S.geometry.cutoffs
    (ActualSource.merge R M S) S.geometry.cutsNonzero (ActualSource.zeroCutoff R M S) rfl

theorem ActualSource.identity_mem : R z₀ S.G :=
  exists_literal_group_identity R M S.conditions S.groups S.geometry.cutsNonzero (ActualSource.zeroCutoff R M S)

theorem ActualSource.identity_acts : ∀ p, R p S.Q → CondMove R M S.Act z₀ p p :=
  literal_action_identity R M S.conditions S.actions (ActualSource.identity_mem R M S)

theorem ActualSource.move_bits {g p q a n L : A} (hg : R g S.G) (hL : Edge R C a L)
    (hn : R n Ω₀) (hAct : CondMove R M S.Act g p q)
    (ξ ζ : {i : A // R i L}) (he : RowValue R M g z₀ a n ξ.val ζ.val)
    (δ : A) (_hδ : R δ L) (b : A) :
    R (PortableCohen.tuple R M a n ξ.val δ b) p ↔ R (PortableCohen.tuple R M a n ζ.val δ b) q := by
  have hImg := ((S.actions g p q).mp hAct).2.2.2
  have hp := ((S.actions g p q).mp hAct).2.1
  have st := ((S.groups g).mp hg).2.permutes a (S.geometry.cutoffs.edge_index hL) n hn L hL
  constructor
  · intro h
    exact (hImg _).mpr ⟨_,h,(move_entry R M).mpr ⟨ζ.val,rfl,he⟩⟩
  · intro h
    obtain ⟨x,hx,hm⟩ := (hImg _).mp h
    obtain ⟨i,e,hR⟩ := (move_to_entry R M).mp hm
    obtain ⟨_,_,_,L',hL',hi,_⟩ := entry_key R M ((S.conditions p).mp hp).valid (e ▸ hx)
    have hi' := S.geometry.cutoffs.functional a L' L hL' hL
    have e' := st.one ζ.val ζ.property i (hi' ▸ hi) ξ.val ξ.property ⟨hR,he⟩
    exact e' ▸ (e ▸ hx)

def ActualSource.rowActions (a L n : A) (hL : Edge R C a L) (hn : R n Ω₀) :
    PortableCohen.Actions R M S.Q L z₀ S.G Ω₀ S.Inc S.Act a n z₁ (InternalOmega.succ R M n) where
  topCondition := (ActualSource.orbitAction R M S).topCondition
  topLargest := (ActualSource.orbitAction R M S).topLargest
  topFixed := (ActualSource.orbitAction R M S).topFixed
  supportIn := (InternalOmega.omega_inductive R M).2 n hn
  column g hg := decodeColumn R M (((S.groups g).mp hg).2.permutes a (S.geometry.cutoffs.edge_index hL) n hn L hL)
  moves g hg ξ := by
    let iso := (ActualSource.literalGroup R M S).iso g hg
    exact ⟨iso.send,iso.receive,fun p q δ _ _ hδ h =>
      (ActualSource.move_bits R M S) hg hL hn h ξ _ ((decodeColumn_spec R M _ _ _).mp rfl) δ hδ z₁⟩
  supportFixes g hg hInc ξ := row_succ_support R M S.supports hg _ ξ hInc

def ActualSource.familyActions :
    PortableCohen.FamilyActions R M S.Q C D z₀ S.G Ω₀ S.Inc S.Act z₁ Ω₀ z₀ where
  cutoff := S.geometry.cutoffs
  topCondition := (ActualSource.orbitAction R M S).topCondition
  topLargest := (ActualSource.orbitAction R M S).topLargest
  topFixed := (ActualSource.orbitAction R M S).topFixed
  seedIn := (InternalOmega.omega_inductive R M).1
  combine := incidence_meet R M S.supports S.geometry.omegaOrdinal
  rows a L hL n hn := ⟨InternalOmega.succ R M n,(ActualSource.rowActions R M S) a L n hL hn⟩

def ActualSource.selectorActions (n : A) (hn : R n Ω₀) :
    PortableCohen.SelectorActions R M S.Q C D z₀ S.G Ω₀ S.Inc S.Act n z₀ z₁ (InternalOmega.succ R M n) where
  cutoff := S.geometry.cutoffs
  topCondition := (ActualSource.orbitAction R M S).topCondition
  topLargest := (ActualSource.orbitAction R M S).topLargest
  topFixed := (ActualSource.orbitAction R M S).topFixed
  supportIn := (InternalOmega.omega_inductive R M).2 n hn
  combine := incidence_meet R M S.supports S.geometry.omegaOrdinal
  zeroIn _ _ hL := (ActualSource.nat_in_cutoff R M S) hL (InternalOmega.omega_inductive R M).1
  rows a L hL := (ActualSource.rowActions R M S) a L n hL hn

#print axioms exists_actualSource
#print axioms ActualSource.familyActions
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
