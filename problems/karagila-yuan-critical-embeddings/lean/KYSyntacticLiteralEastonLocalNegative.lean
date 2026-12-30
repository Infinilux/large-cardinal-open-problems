import KYSyntacticLiteralEastonSystem
import KYPortableCohenDisjoint

set_option Elab.async false
set_option maxHeartbeats 550000

/-! The actual source condition pool discharges every local sparse
no-choice and disjointness premise. The resulting original negative
endpoint needs only source geometry and the same W/candidate chart. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GlobalUltrapowerSentence
open PortableMove PortableCheck
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "Ω₀" => InternalOmega.omega R M
local notation "zz₀" => InternalOmega.zero R M
local notation "z₁" => InternalOmega.succ R M zz₀
local notation "Bit₀" => upair R M zz₀ z₁

variable {D C Cuts κ : A} (S : ActualSource R M D C Cuts κ)

def ActualSource.stageSize {a L p : A} (hL : Edge R C a L) (hp : R p S.Q) :
    PortableCohen.StageSize R M p a L :=
  Classical.choice (actual_stage_size R M (Q:=S.Q) (D:=D) (Ω:=Ω₀) (C:=C)
    (Bit:=Bit₀) (Cuts:=Cuts) (p:=p) (a:=a) (L:=L) S.conditions S.geometry.cutoffs hp hL)

theorem ActualSource.zero_bit : R zz₀ Bit₀ := (mem_upair R M zz₀ z₁ zz₀).mpr (.inl rfl)
theorem ActualSource.one_bit : R z₁ Bit₀ := (mem_upair R M zz₀ z₁ z₁).mpr (.inr rfl)

theorem ActualSource.column_eq_iff {a L n g : A} (hL : Edge R C a L) (hn : R n Ω₀)
    (hg : R g S.G) (x y : {i : A // R i L}) :
    ((ActualSource.rowActions R M S) a L n hL hn).column g hg x = y ↔
      RowValue R M g zz₀ a n x.val y.val :=
  decodeColumn_spec R M (((S.groups g).mp hg).2.permutes a
    (S.geometry.cutoffs.edge_index hL) n hn L hL) x y

theorem ActualSource.localSwapPool (a L : A) (hL : Edge R C a L) :
    PortableCohen.SwapPool R M S.Q C D zz₀ S.G Ω₀ S.Inc S.Act z₁ zz₀ Ω₀ zz₀ (ActualSource.familyActions R M S) a L hL where
  fn := actual_pool_functional R M S.conditions
  merge := (ActualSource.merge R M S)
  bitDiff := (zero_ne_one R M).symm
  rowFresh p hp n i _ _ :=
    PortableCohen.StageSize.fresh_other_row R M ((ActualSource.stageSize R M S) hL hp) ((ActualSource.cutoffInitial R M S) hL) ((ActualSource.omega_cutoff R M S) hL) n i
  columnFresh p hp :=
    PortableCohen.StageSize.fresh_column R M ((ActualSource.stageSize R M S) hL hp) ((ActualSource.cutoffInitial R M S) hL)
  writes := by
    intro n ξ ζ δ hn hξ hζ hδ hne
    have h₁ : Key R D Ω₀ C Bit₀ a n ξ δ z₁ :=
      ⟨S.geometry.cutoffs.edge_index hL,hn,(ActualSource.one_bit R M),L,hL,hξ,hδ⟩
    have h₂ : Key R D Ω₀ C Bit₀ a n ζ δ zz₀ :=
      ⟨S.geometry.cutoffs.edge_index hL,hn,(ActualSource.zero_bit R M),L,hL,hζ,hδ⟩
    exact pool_two_writes R M S.conditions S.geometry.cutsNonzero (ActualSource.twoCutoff R M S)
      h₁ h₂ (.inr (.inl hne))
  supportStage := by
    intro m hm
    refine ⟨m,hm,fun ξ ζ hξ hζ hne => ?_⟩
    let g := PortableCohen.literalSwap R M a m ξ ζ zz₀
    have hg : R g S.G := literalSwap_in_pool R M S.conditions S.groups S.geometry.cutsNonzero
      (ActualSource.twoCutoff R M S) S.geometry.cutoffs hL hξ hζ hm (ActualSource.zero_bit R M) hne
    have hBelow : FixesBelow R M g m := literalSwap_fixesBelow R M (a:=a) (n:=m) (ξ:=ξ)
      (ζ:=ζ) (z₀:=zz₀) (InternalOmega.not_self R M m)
    refine ⟨hg,(S.supports m g).mpr ⟨hm,hg,hBelow⟩,?_⟩
    have hr : RowValue R M g zz₀ a m ξ ζ :=
      (rowValue_literalSwap R M (a:=a) (n:=m) (z₀:=zz₀) hne a m ξ ζ).mpr
        (by simp [PortableCohen.swappedRow])
    exact ((ActualSource.column_eq_iff R M S) hL hm hg ⟨ξ,hξ⟩ ⟨ζ,hζ⟩).mpr hr
  conditionImage := by
    intro p n ξ ζ hp hn hξ hζ hne
    let g := PortableCohen.literalSwap R M a n ξ ζ zz₀
    have hg : R g S.G := literalSwap_in_pool R M S.conditions S.groups S.geometry.cutsNonzero
      (ActualSource.twoCutoff R M S) S.geometry.cutoffs hL hξ hζ hn (ActualSource.zero_bit R M) hne
    obtain ⟨q,hq,hAct⟩ := literal_action_total R M S.conditions S.groups S.actions S.geometry.cutoffs hg p hp
    exact ⟨q,hq,hAct,literalSwap_cond_bitImage R M S.actions hne hAct⟩

def ActualSource.differentBlockPool (a L : A) (hL : Edge R C a L) :
    PortableCohen.DifferentBlockPool R M S.Q z₁ zz₀ Ω₀ a L where
  cardinal := (ActualSource.cutoffInitial R M S) hL
  size _ hp := (ActualSource.stageSize R M S) hL hp
  merge := (ActualSource.merge R M S)
  fn := actual_pool_functional R M S.conditions
  bitDiff := (zero_ne_one R M).symm
  writes := by
    intro n m ξ ζ δ hn hm hne hξ hζ hδ
    have h₁ : Key R D Ω₀ C Bit₀ a n ξ δ z₁ :=
      ⟨S.geometry.cutoffs.edge_index hL,hn,(ActualSource.one_bit R M),L,hL,hξ,hδ⟩
    have h₂ : Key R D Ω₀ C Bit₀ a m ζ δ zz₀ :=
      ⟨S.geometry.cutoffs.edge_index hL,hm,(ActualSource.zero_bit R M),L,hL,hζ,hδ⟩
    exact pool_two_writes R M S.conditions S.geometry.cutsNonzero (ActualSource.twoCutoff R M S)
      h₁ h₂ (.inl hne)

theorem ActualSource.tail_columns (n : A) (hn : R n Ω₀) (g : A) (hg : R g S.G) :
    ∃ γ, R γ κ ∧ ∀ a L (hL : Edge R C a L), R γ a ∨ γ=a →
      ((ActualSource.rowActions R M S) a L n hL hn).column zz₀ (ActualSource.identity_mem R M S)
        ⟨zz₀,(ActualSource.nat_in_cutoff R M S) hL (InternalOmega.omega_inductive R M).1⟩ =
      ((ActualSource.rowActions R M S) a L n hL hn).column g hg
        ⟨zz₀,(ActualSource.nat_in_cutoff R M S) hL (InternalOmega.omega_inductive R M).1⟩ := by
  obtain ⟨γ,hγ,tail⟩ := group_bounded_stage R M S.conditions S.groups S.geometry.kappaInitial
    S.geometry.omegaKappa S.geometry.kappaCut S.geometry.below hg
  refine ⟨γ,hγ,fun a L hL hγa => ?_⟩
  let x : {i : A // R i L} := ⟨zz₀,(ActualSource.nat_in_cutoff R M S) hL (InternalOmega.omega_inductive R M).1⟩
  have left : ((ActualSource.rowActions R M S) a L n hL hn).column zz₀ (ActualSource.identity_mem R M S) x=x :=
    ((ActualSource.column_eq_iff R M S) hL hn (ActualSource.identity_mem R M S) x x).mpr (.inr ⟨rfl,fun ⟨j,hj⟩ =>
      InternalOmega.not_mem_zero R M _ hj⟩)
  have right : ((ActualSource.rowActions R M S) a L n hL hn).column g hg x=x :=
    ((ActualSource.column_eq_iff R M S) hL hn hg x x).mpr ((rowValue_of_inactive R M (z₀:=zz₀) (n:=n)
      (g:=g) (a:=a) (i:=x.val) (j:=x.val) (tail a (S.geometry.cutoffs.edge_index hL) hγa)).mpr rfl)
  exact left.trans right.symm

#print axioms ActualSource.localSwapPool
#print axioms ActualSource.differentBlockPool
#print axioms ActualSource.tail_columns
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
