import KYActualProductSections
import KYActualSameWAmenability

/-! From one externally supplied ordinary source generic, obtain the
same actual elementary lift and its amenability, using the previously
chosen genuine high-tail generic. No product-generic premise remains. -/
namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation

open Cardinal Filter Set
open KaragilaYuan.GroundUltrapower
open KYGroundModel KYForcingNames KYForcingNames.Atomic KYGroundModel.ForcingTransfer
open GroundConditions GroundRows
open UniformSupportChoice.ActualNameBridge (acceptable)
open ProductSections
open scoped FirstOrder Classical

universe u
variable {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType)
    (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)
    (tails : ContainsTails U) (normal : PressingDown U)
    (hn : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (i₀ : κ.ord.ToType) (hGCH : (2 : Cardinal.{u}) ^ κ = Order.succ κ)


/-- The high choice depends only on the ground measure construction, not on F. -/
noncomputable def chosenActualHigh : Set (TypedHigh U) :=
  (actual_choose_high_product U hκ hc tails normal hn i₀ hGCH).choose

theorem chosenActualHigh_spec :
    typedHighTop U ∈ chosenActualHigh U hκ hc tails normal hn i₀ hGCH ∧
      ∀ F : Set (GroundCondition κ), OrdinaryGeneric (actualSource (κ := κ)) F →
      letI := productActualAction U hκ hc tails normal hn i₀
      OrdinaryGeneric (actualProduct U hκ hc tails normal hn i₀) (F ×ˢ chosenActualHigh U hκ hc tails normal hn i₀ hGCH) :=
  (actual_choose_high_product U hκ hc tails normal hn i₀ hGCH).choose_spec

variable (F : Set (GroundCondition κ)) (gF : OrdinaryGeneric (actualSource (κ := κ)) F)

include κ U hκ hc tails normal hn i₀ hGCH F gF
theorem chosenActualProduct_ordinary :
    letI := productActualAction U hκ hc tails normal hn i₀
    OrdinaryGeneric (actualProduct U hκ hc tails normal hn i₀) (F ×ˢ (chosenActualHigh U hκ hc tails normal hn i₀ hGCH)) :=
  (chosenActualHigh_spec U hκ hc tails normal hn i₀ hGCH).2 F gF

/-- The raw lift data used by subsequent seed and bounded-ultrapower modules. -/
noncomputable def chosenActualLiftData : FirstOrder.LiftData (P := (GroundCondition κ)) (R := (TypedHigh U)) :=
  actualLiftData_of_ordinary U hκ hc tails normal hn i₀ F (chosenActualHigh U hκ hc tails normal hn i₀ hGCH) gF
    (chosenActualProduct_ordinary U hκ hc tails normal hn i₀ hGCH F gF)


/-- Full Mathlib elementary embedding with a single externally supplied
ordinary source generic. The actual target and action are unchanged. -/
noncomputable def chosenActualW_elementary :
    letI := productActualAction U hκ hc tails normal hn i₀
    actualWSet (actualSource (κ := κ)) F ↪ₑ[KYFinalRank.memLanguage] actualWSet (actualProduct U hκ hc tails normal hn i₀) (F ×ˢ (chosenActualHigh U hκ hc tails normal hn i₀ hGCH)) :=
  actual_W_elementary U hκ hc tails normal hn i₀ F (chosenActualHigh U hκ hc tails normal hn i₀ hGCH) gF
    (chosenActualProduct_ordinary U hκ hc tails normal hn i₀ hGCH F gF)

theorem chosenActualWorlds_ZF :
    letI := productActualAction U hκ hc tails normal hn i₀
    ZFSyntax.WModelOfZF (WMem (V := (actualSource (κ := κ)).codeGround.arena) (S := Generated (actualSource (κ := κ)).chain) (F := F)) ∧
    ZFSyntax.WModelOfZF (WMem (V := (actualProduct U hκ hc tails normal hn i₀).codeGround.arena) (S := Generated (actualProduct U hκ hc tails normal hn i₀).chain) (F := F ×ˢ (chosenActualHigh U hκ hc tails normal hn i₀ hGCH))) := by
  let _ := productActualAction U hκ hc tails normal hn i₀
  exact ⟨actualSource_W_modelOfZF F gF,actualProduct_W_modelOfZF U hκ hc tails normal hn i₀
    (F ×ˢ (chosenActualHigh U hκ hc tails normal hn i₀ hGCH)) (chosenActualProduct_ordinary U hκ hc tails normal hn i₀ hGCH F gF)⟩

/-- Raw same-source-W amenability for the very same chosen lift data. -/
theorem chosenActualLift_amenableOnName (a : Name (GroundCondition κ)) (ha : a ∈ (actualSource (κ := κ)).Pool) :
    ∃ graph, KYGroundModel.InW (actualSource (κ := κ)).codeGround.arena (acceptable (Blocks (κ := κ))) F graph ∧
      ∀ v, v ∈ graph ↔
        ∃ x : FirstOrder.values (actualSource (κ := κ)).Pool F, x.val ∈ Name.val F a ∧
          v = ZFSet.pair x.val ((chosenActualLiftData U hκ hc tails normal hn i₀ hGCH F gF).elementaryLift x).val := by
  let _ := productActualAction U hκ hc tails normal hn i₀
  have htop := (chosenActualHigh_spec U hκ hc tails normal hn i₀ hGCH).1
  have hprod := chosenActualProduct_ordinary U hκ hc tails normal hn i₀ hGCH F gF
  exact actual_amenableOnDomain U hκ hc tails normal hn i₀ F (chosenActualHigh U hκ hc tails normal hn i₀ hGCH) htop gF.truthGeneric hprod.truthGeneric a ha

/-- The public-facing elementary embedding is exactly the map on raw
lift values, not a separately chosen elementary embedding. -/
theorem chosenActualW_val_eq
    (x : actualWSet (actualSource (κ := κ)) F) (y : FirstOrder.values (actualSource (κ := κ)).Pool F) (hy : y.val = x.val) :
    letI := productActualAction U hκ hc tails normal hn i₀
    ((chosenActualW_elementary U hκ hc tails normal hn i₀ hGCH F gF) x).val =
      ((chosenActualLiftData U hκ hc tails normal hn i₀ hGCH F gF).elementaryLift y).val := by
  let _ := productActualAction U hκ hc tails normal hn i₀
  let y' : FirstOrder.values (actualSource (κ := κ)).Pool F :=
    ⟨x.val,(Eq.to_iff (congrArg (fun S : Set ZFSet.{u} => x.val ∈ S)
        (admittedHS_values (actualSource (κ := κ)).codeGround.arena (Generated (actualSource (κ := κ)).chain) F))).2 x.property⟩
  have he : y' = y := Subtype.ext hy.symm
  change ((chosenActualLiftData U hκ hc tails normal hn i₀ hGCH F gF).elementaryLift y').val = ((chosenActualLiftData U hκ hc tails normal hn i₀ hGCH F gF).elementaryLift y).val
  rw [he]

/-- Amenability stated directly for the actual public-facing embedding
between the W subclasses. The graph is a member of the source W. -/
theorem chosenActualW_amenableOnSet (d : actualWSet (actualSource (κ := κ)) F) :
    letI := productActualAction U hκ hc tails normal hn i₀
    ∃ graph : actualWSet (actualSource (κ := κ)) F, ∀ v : ZFSet.{u}, v ∈ graph.val ↔
      ∃ x : actualWSet (actualSource (κ := κ)) F, x.val ∈ d.val ∧
        v = ZFSet.pair x.val ((chosenActualW_elementary U hκ hc tails normal hn i₀ hGCH F gF) x).val := by
  let _ := productActualAction U hκ hc tails normal hn i₀
  obtain ⟨a,hAdm,hHs,hd⟩ := d.property
  have ha : a ∈ (actualSource (κ := κ)).Pool := ⟨hAdm,hHs⟩
  obtain ⟨graph,hgraph,hCode⟩ := chosenActualLift_amenableOnName U hκ hc tails normal hn i₀ hGCH F gF a ha
  refine ⟨⟨graph,hgraph⟩,fun v => (hCode v).trans ?_⟩
  constructor
  · rintro ⟨y,hy,hv⟩
    let x : actualWSet (actualSource (κ := κ)) F :=
      ⟨y.val,(Eq.to_iff (congrArg (fun S : Set ZFSet.{u} => y.val ∈ S)
        (admittedHS_values (actualSource (κ := κ)).codeGround.arena (Generated (actualSource (κ := κ)).chain) F))).1 y.property⟩
    have he := chosenActualW_val_eq U hκ hc tails normal hn i₀ hGCH F gF x y rfl
    exact ⟨x,hd ▸ hy,hv.trans (congrArg (ZFSet.pair x.val) he.symm)⟩
  · rintro ⟨x,hx,hv⟩
    let y : FirstOrder.values (actualSource (κ := κ)).Pool F :=
      ⟨x.val,(Eq.to_iff (congrArg (fun S : Set ZFSet.{u} => x.val ∈ S)
        (admittedHS_values (actualSource (κ := κ)).codeGround.arena (Generated (actualSource (κ := κ)).chain) F))).2 x.property⟩
    have he := chosenActualW_val_eq U hκ hc tails normal hn i₀ hGCH F gF x y rfl
    exact ⟨y,hd.symm ▸ hx,hv.trans (congrArg (ZFSet.pair x.val) he)⟩

omit gF in
/-- The chosen target is a subclass of the same evaluated source W.
This is pointwise membership, not a claim that the target class is a set of W. -/
theorem chosenActualTarget_in_source :
    letI := productActualAction U hκ hc tails normal hn i₀
    actualWSet (actualProduct U hκ hc tails normal hn i₀)
        (F ×ˢ (chosenActualHigh U hκ hc tails normal hn i₀ hGCH)) ⊆
      actualWSet (actualSource (κ := κ)) F := by
  let _ := productActualAction U hκ hc tails normal hn i₀
  intro z hz
  obtain ⟨a,hAdm,hHs,he⟩ := hz
  have ha : a ∈ actualProductPool U hκ hc tails normal hn i₀ := ⟨hAdm,hHs⟩
  exact he ▸ actual_productValue_in_source U hκ hc tails normal hn i₀ F
    (chosenActualHigh U hκ hc tails normal hn i₀ hGCH) ha

#print axioms chosenActualProduct_ordinary
#print axioms chosenActualW_elementary
#print axioms chosenActualWorlds_ZF
#print axioms chosenActualLift_amenableOnName
#print axioms chosenActualW_amenableOnSet
#print axioms chosenActualTarget_in_source

end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
