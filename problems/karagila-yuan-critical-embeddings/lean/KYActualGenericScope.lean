import KYActualSymmetricModels

/-! Scope of the ordinary-generic premise when the advertised source
carrier is all ambient ZFSets. The actual lift theorem is relative to
forcing genericity, not an internal existence claim for the head generic. -/
namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation

open KYGroundModel.GroundForcing KYGroundModel.ForcingTransfer
open scoped Classical

universe u v
variable {P : Type u} {G : Type v} [Preorder P] [Group G] [MulAction G P]

/-- In the all-ambient source, every actual subset of the typed poset
has a condition-set code, by the literal range of the coding injection. -/
theorem all_condition_sets_when_ambient (A : Presentation P G)
    (h : A.carrier = Set.univ) (E : Set P) :
    E ∈ GroundConditionSets A.codeGround A.enc := by
  let D := ZFSet.range (fun p : E ↦ A.enc p.1)
  have hD : D ∈ A.codeGround.ground := by
    change D ∈ A.carrier
    rw [h]
    exact Set.mem_univ D
  refine ⟨D,hD,?_⟩
  intro p
  rw [show A.enc p ∈ D ↔ ∃ q : E, A.enc q.1 = A.enc p from ZFSet.mem_range]
  constructor
  · rintro ⟨q,he⟩
    exact A.injective he ▸ q.2
  · intro hp
    exact ⟨⟨p,hp⟩,rfl⟩

/-- An atomless poset cannot have a generic over the entire ambient
source while its filter is itself an ambient subset. The standard
obstruction is the dense complement of that directed filter. -/
theorem no_internal_generic_for_ambient_atomless (A : Presentation P G)
    (h : A.carrier = Set.univ)
    (split : ∀ p : P, ∃ q r, q ≤ p ∧ r ≤ p ∧ ¬ ∃ s, s ≤ q ∧ s ≤ r)
    (F : Set P) (g : OrdinaryGeneric A F) : False := by
  have hD : ∀ p : P, ∃ q ≤ p, q ∈ Fᶜ := by
    intro p
    obtain ⟨q,r,hqp,hrp,hincomp⟩ := split p
    by_cases hq : q ∈ F
    · refine ⟨r,hrp,?_⟩
      intro hr
      obtain ⟨s,_,hsq,hsr⟩ := g.directed hq hr
      exact hincomp ⟨s,hsq,hsr⟩
    · exact ⟨q,hqp,hq⟩
  obtain ⟨q,hq,hq'⟩ := g.meet (Fᶜ) (all_condition_sets_when_ambient A h _) hD
  exact hq' hq

#print axioms no_internal_generic_for_ambient_atomless


section Actual
open GroundConditions GroundRows
open Cardinal Filter
open KaragilaYuan.GroundUltrapower KaragilaYuan.MahloStages KaragilaYuan.NormalMeasureMahlo

variable {κ : Cardinal.{u}}

/-- A single actual Cohen coordinate makes the typed ground Easton order
atomless, using a fresh column and conflicting one-bit writes. -/
theorem actual_source_split (a : Active κ) (p : GroundCondition κ) :
    ∃ q r, q ≤ p ∧ r ≤ p ∧ ¬ ∃ s, s ≤ q ∧ s ≤ r := by
  let v := (p.localCondition a).1
  have hcard : Order.succ (stageCard a) ≤ #(LocalIx a) := by
    simp only [LocalIx,Cardinal.mk_ord_toType,le_refl]
  obtain ⟨d,hd⟩ := KYLocalCohen.exists_fresh_image
    (fun x : KYLocalCohen.Key (LocalIx a) (LocalIx a) ↦ x.2.2)
    (p.localCondition a).2 hcard
  let key : KYLocalCohen.Key (LocalIx a) (LocalIx a) := (0,d,d)
  have hn : v key = none := KYLocalCohen.column_none hd 0 d
  let w (b : Bool) : KYLocalCohen.Condition (Order.succ (stageCard a)) (LocalIx a) (LocalIx a) :=
    ⟨KYLocalCohen.write v key b,KYLocalCohen.write_small (sourceWidth a) (p.localCondition a).2 key b⟩
  let q (b : Bool) := KYEastonCohen.setLocal p a (w b)
  have hq (b : Bool) : q b ≤ p := by
    intro c
    by_cases h : c = a
    · subst c
      rw [show (q b).localCondition a = w b from KYEastonCohen.setLocal_same p a _]
      exact KYLocalCohen.write_extends hn b
    · rw [show (q b).localCondition c = p.localCondition c from KYEastonCohen.setLocal_other p h _]
      exact KYLocalCohen.Extends.refl _
  have hval (b : Bool) : ((q b).localCondition a).1 key = some b := by
    rw [show (q b).localCondition a = w b from KYEastonCohen.setLocal_same p a _]
    simp [w,KYLocalCohen.write]
  refine ⟨q false,q true,hq false,hq true,?_⟩
  rintro ⟨s,hs,ht⟩
  have h0 := hs a (hval false)
  have h1 := ht a (hval true)
  rw [h0] at h1
  cases h1

/-- In the actual normal-measure source there is a Cohen coordinate.
Thus no ordinary complete head generic lives in the all-ambient version
of this source itself. This is a scope caveat, not an inconsistency of
the external symmetric forcing construction. -/
theorem no_ambient_actual_head_generic (U : Ultrafilter κ.ord.ToType) (hκ : ℵ₀ < κ)
    (hc : CompleteBelow U κ)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (normal : PressingDown U) (F : Set (GroundCondition κ))
    (g : OrdinaryGeneric (actualSource (κ := κ)) F) : False := by
  have h := stationaryInaccessibleMahlo_of_normal_measure U hκ hc nonnull normal
  have hz : (0 : Cardinal.{u}) < κ := Cardinal.aleph0_pos.trans hκ
  obtain ⟨α,hα,_⟩ := activeStages_unbounded_of_mahlo h 0 hz
  exact no_internal_generic_for_ambient_atomless _ rfl
    (actual_source_split (equivShrink.{u} ↥(activeStages κ) ⟨α,hα⟩)) F g

#print axioms no_ambient_actual_head_generic

end Actual

end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
