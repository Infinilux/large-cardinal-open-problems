import KYActualForcingProduct
import KYActualDiagonalAction
import KYNameImageActionTransport

/-! Amenability of the actual elementary lift at the same source W.
The full source-ground decoder gives literal source codes for the actual
tail slices and image-graph names; no target-name admission is reused
as source admission. -/
namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
open Cardinal Ordinal Filter Set KYGroundModel KYGroundModel.GroundDischarge
open KYGroundModel.ForcingTransfer KYForcingNames KYForcingNames.Atomic
open KaragilaYuan.GroundUltrapower
open GroundConditions GroundRows LiftedFactorization RowActionTables ActionPresentation
open UniformSupportChoice.ActualNameBridge (acceptable)
open scoped Classical

noncomputable section
universe u
variable {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType) (hκ : ℵ₀ < κ)
variable (hc : CompleteBelow U κ)
variable (tails : ContainsTails U) (normal : PressingDown U)
variable (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
variable (i₀ : κ.ord.ToType)

local notation "P" => GroundCondition κ
local notation "R" => TypedHigh U
local notation "A" => actualSource (κ := κ)
local notation "B" => actualProduct U hκ hc tails normal nonnull i₀
local notation "T" => actualProductTransport U hκ hc tails normal nonnull i₀
local notation "E" => typedFactor U hκ hc tails normal nonnull i₀

def actualTailName (H : Set R) (x : Name P) : Name P :=
  letI := productActualAction U hκ hc tails normal nonnull i₀
  Name.tailSlice H ((T).nameImage x)

def actualProductPool : Set (Name (P × R)) :=
  letI := productActualAction U hκ hc tails normal nonnull i₀
  (B).Pool

/-- The actual target name-image action commutes before slicing. The
source and target group codes are the transported literal row codes. -/
theorem actual_product_name_equivariance (g : Rows κ) (x : Name P) :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    (T).nameImage (g • x) = diagonal U g • (T).nameImage x := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  exact (T).nameImage_smul_full_ground rfl (diagonal U) (fun g => j_row_code U hκ hc g) g x

/-- After tail-slicing, diagonal equivariance becomes the ordinary source
action, since the high coordinate is fixed by every diagonal row permutation. -/
theorem actualTailName_comm (H : Set R) (g : Rows κ) (x : Name P) :
    actualTailName U hκ hc tails normal nonnull i₀ H (g • x) =
      g • actualTailName U hκ hc tails normal nonnull i₀ H x := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  unfold actualTailName
  rw [actual_product_name_equivariance]
  change Name.tailSlice H (Name.relabel (fun q : P × R => diagonal U g • q) ((T).nameImage x)) =
    Name.relabel (fun p : P => g • p) (Name.tailSlice H ((T).nameImage x))
  have he : (fun q : P × R => diagonal U g • q) = Prod.map (fun p : P => g • p) id :=
    funext (diagonal_product_action U hκ hc tails normal nonnull i₀ g)
  rw [he,Name.tailSlice_relabel]

/-- Pulling back each lifted block support and interpreting the pure tail
gives actual hereditary symmetry in the source group and filter. -/
theorem actualTailName_hs (H : Set R) {x : Name P} (hx : x ∈ (A).Pool) :
    Name.HS (acceptable (Blocks (κ := κ))) (actualTailName U hκ hc tails normal nonnull i₀ H x) := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  have hs : Name.HS (acceptable (liftedBlocks U)) ((T).nameImage x) := ((T).mapsPool hx).2
  exact Name.hs_tailSlice H (diagonal U) (acceptable (Blocks (κ := κ))) (acceptable (liftedBlocks U))
    (fun S hS => pullback_uniform_filter U S hS)
    (fun ⟨n,hn⟩ hST => ⟨n,hn.trans hST⟩)
    (fun g p => diagonal_product_action U hκ hc tails normal nonnull i₀ g p) hs

/-- Tail slicing produces a genuinely new P-name, admitted through its
source ZFSet code. The same code construction admits the actual graph
name in A, with no target code assumed to be in A's arena. -/
theorem actualTailName_admitted (H : Set R) (x : Name P) :
    (A).codeGround.arena.admits (actualTailName U hκ hc tails normal nonnull i₀ H x) :=
  CanonicalDecoder.Construction.admitted_in_full_ground conditionCode conditionCode_injective
    sourceTransitive _

theorem actual_imageGraphName_admitted (H : Set R) (a : Name P) :
    (A).codeGround.arena.admits
      (FirstOrder.imageGraphName sourceTop (actualTailName U hκ hc tails normal nonnull i₀ H) a) :=
  CanonicalDecoder.Construction.admitted_in_full_ground conditionCode conditionCode_injective
    sourceTransitive _

/-- In fact every admitted hereditarily symmetric target value lies in
the same source W: slice the actual product name in the ground tail
and form its independent source name code. -/
theorem actual_productValue_in_source (F : Set P) (H : Set R)
    {x : Name (P × R)} (hx : x ∈ actualProductPool U hκ hc tails normal nonnull i₀) :
    KYGroundModel.InW (A).codeGround.arena (acceptable (Blocks (κ := κ))) F
      (Name.val (F ×ˢ H) x) := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  have hHs : Name.HS (acceptable (liftedBlocks U)) x := hx.2
  have hSlice : Name.HS (acceptable (Blocks (κ := κ))) (Name.tailSlice H x) :=
    Name.hs_tailSlice H (diagonal U) (acceptable (Blocks (κ := κ))) (acceptable (liftedBlocks U))
      (fun S hS => pullback_uniform_filter U S hS)
      (fun ⟨n,hn⟩ hST => ⟨n,hn.trans hST⟩)
      (fun g p => diagonal_product_action U hκ hc tails normal nonnull i₀ g p) hHs
  exact ⟨Name.tailSlice H x,
    CanonicalDecoder.Construction.admitted_in_full_ground conditionCode conditionCode_injective
      sourceTransitive _,hSlice,Name.val_tailSlice F H x⟩

private theorem sourceTop_fixed_all (g : Rows κ) : g • sourceTop (κ := κ) = sourceTop :=
  KYCohenNames.smul_top (@sourceWidth κ) (@sourceCutoffPositive κ) (g : FullRows κ)

/-- For each source W set, the actual lifted elementary map restricted
to its elements has a graph in that very same W. The only generic inputs
are the ones of the already-proved actual product lift. -/
theorem actual_amenableOnDomain
    (F : Set P) (H : Set R) (hr : typedHighTop U ∈ H)
    (hF : GenericOver (FirstOrder.obligations (A).Pool (A).Pool) F)
    (hFH : GenericOver (FirstOrder.obligations
      (actualProductPool U hκ hc tails normal nonnull i₀)
      (actualProductPool U hκ hc tails normal nonnull i₀)) (F ×ˢ H))
    (a : Name P) (ha : a ∈ (A).Pool) :
    let d := actualProductLiftData U hκ hc tails normal nonnull i₀ F H hr hF hFH
    ∃ graph, KYGroundModel.InW (A).codeGround.arena (acceptable (Blocks (κ := κ))) F graph ∧
      ∀ v, v ∈ graph ↔
        ∃ x : FirstOrder.values (A).Pool F, x.val ∈ Name.val F a ∧
          v = ZFSet.pair x.val (d.elementaryLift x).val := by
  let d := actualProductLiftData U hκ hc tails normal nonnull i₀ F H hr hF hFH
  obtain ⟨p,hp⟩ := hF.nonempty
  have ht := hF.up hp (sourceTop_greatest p)
  exact FirstOrder.amenableOnDomain d (A).codeGround.arena (Blocks (κ := κ))
    (UniformSupportChoice.blockFix_antitone _ _) rfl sourceTop ht sourceTop_fixed_all
    (actualTailName U hκ hc tails normal nonnull i₀ H) (fun _ => rfl)
    (actualTailName_comm U hκ hc tails normal nonnull i₀ H)
    (fun x hx => actualTailName_hs U hκ hc tails normal nonnull i₀ H hx)
    a ha (actual_imageGraphName_admitted U hκ hc tails normal nonnull i₀ H a)

#print axioms actual_product_name_equivariance
#print axioms actualTailName_comm
#print axioms actualTailName_hs
#print axioms actual_productValue_in_source
#print axioms actual_amenableOnDomain

end
end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
