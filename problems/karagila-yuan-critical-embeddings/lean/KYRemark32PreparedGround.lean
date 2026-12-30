import KYRemark32NativeSystem
import KYOriginalPreparedProduct

/-! The actual prepared measurable ground supplies the truncated
short-support system (for any regular floor between ω and κ). -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF KYGroundModel ZFSyntax GroundHS GroundDischarge
open PortableGroundUltrapower
open Q42Composition (ActualPrepared)
set_option Elab.async false
set_option maxHeartbeats 1600000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}
variable (C : PortableCandidate.Certificate R M K U) (G : ActualEastonGeometry R M C)
local notation "z" => InternalOmega.zero R M
local notation "ω" => InternalOmega.omega R M

structure PreparedShortGround (lam : A) where
  D : A
  X : OriginalAction R M D G.cuts
  B : A
  I : A
  Inc : A
  system : ShortSystem R M X B I Inc lam
  floorBelow : R lam K
  regularFloor : LiteralRegular R M lam
  uncountableFloor : R ω lam
  read : ∀ a, R a D ↔ R a G.stages ∧ R lam a
  below : ∀ a, R a D → R a K
  cofinal : ∀ i, R i K → ∃ a, R a D ∧ R i a
  active : ∀ a, R a D → R ω a ∧ CodedInitial R M a ∧ CodedStrongLimit R M a
  cut : ∀ δ, R δ G.cuts → CodedOrdinal R δ
  cutPos : ∀ δ, R δ G.cuts → R z δ

theorem exists_prepared_short_ground {lam : A} (H₀ : ActualPrepared R M K U)
    (small : R lam K) (reg : LiteralRegular R M lam) (unc : R ω lam) :
    Nonempty (PreparedShortGround R M C G lam) := by
  obtain ⟨D,read⟩ := sepExists R M G.stages
    (⟨1,.mem 1 0,fun _ => lam,fun _ => Iff.rfl⟩ : Def R (R lam))
  obtain ⟨X⟩ := exists_original_action R M D G.cuts
  have cut (δ : A) (hδ : R δ G.cuts) : R z δ ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => δ) :=
    ⟨G.sourceExact.cutoffs.nonzero R M hδ,
      (realize_literalRegular R M 0 _).2 ((G.sourceExact.cutoffs δ).1 hδ).2.2⟩
  have lit (a : A) (ha : R a D) :=
    ((G.sourceExact.stages a).1 ((read a).1 ha).1).2
  have stage (a : A) (ha : R a D) : R ω a ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => a) ∧ CodedStrongLimit R M a := by
    obtain ⟨hω,_,hSL⟩ := literal_active_geometry R M (lit a ha)
    have r : LiteralRegular R M a :=
      (realize_literalRegular R M 0 (![a,ω] : Fin 2 → A)).1 (lit a ha).1.2.1
    exact ⟨hω,(realize_literalRegular R M 0 _).2 r,hSL⟩
  obtain ⟨B,I,Inc,system⟩ := X.exists_actual_short_system R M H₀.choice reg unc
    (fun a ha => ((read a).1 ha).2) cut stage
  have ⟨below,cofinal⟩ := restricted_stage_set_cofinal R M H₀.initial.1 small
    (fun a ha => ((G.sourceExact.stages a).1 ha).1) (G.strict_source_cofinal R M C H₀) read
  exact ⟨⟨D,X,B,I,Inc,system,small,reg,unc,read,below,cofinal,
    (fun a ha => literal_active_geometry R M (lit a ha)),
    (fun _ h => G.sourceExact.cutoffs.ordinal R M h),fun δ hδ => (cut δ hδ).1⟩⟩

theorem exists_prepared_short_floor (H₀ : ActualPrepared R M K U) :
    ∃ lam, Nonempty (PreparedShortGround R M C G lam) := by
  obtain ⟨lam,ha,_⟩ := G.strict_source_cofinal R M C H₀ ω H₀.omega_mem
  obtain ⟨below,hact⟩ := (G.sourceExact.stages lam).1 ha
  have reg : LiteralRegular R M lam :=
    (realize_literalRegular R M 0 (![lam,ω] : Fin 2 → A)).1 hact.1.2.1
  exact ⟨lam,exists_prepared_short_ground R M C G H₀ below reg
    (literal_active_geometry R M hact).1⟩

#print axioms exists_prepared_short_ground
#print axioms exists_prepared_short_floor
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
