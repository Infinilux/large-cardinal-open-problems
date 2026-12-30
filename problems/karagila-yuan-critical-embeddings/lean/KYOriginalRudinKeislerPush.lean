import KYOriginalRudinKeislerZF
import KYPortableMeasureNormal

/-! Connect the factor and the transfer of U-choice to the actual
model-owned pushforward measure of the paper. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos KYGroundModel ZFSyntax
open KYGroundModel.PortableMeasure
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 450000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) (K : A)
local notation "Ix" => Index R K

noncomputable def indexMap {F : A} (hF : Graph R M F K K) (i : Ix) : Ix :=
  ⟨(hF.total i.val i.property).choose,(hF.total i.val i.property).choose_spec.1⟩

theorem indexMap_edge {F : A} (hF : Graph R M F K K) (i : Ix) (y : A) :
    ordEdge R M F i.val y ↔ y=(indexMap R M K hF i).val := by
  have e := (hF.total i.val i.property).choose_spec.2
  exact ⟨fun h => hF.single i.val _ _ h e,fun h => h.symm ▸ e⟩

include M in
theorem largeTrace_iff_owning {U s : A} {P : Ix → Prop} (hs : SetCode R K P s)
    :
    LargeTrace R K U P ↔ R s U := by
  constructor
  · rintro ⟨b,hb,hB,hP⟩
    have e : b=s := ext R M _ _ (fun i => by
      constructor
      · intro hi
        let j : Ix := ⟨i,hB i hi⟩
        exact (hs.2 j).2 ((hP j).1 hi)
      · intro hi
        let j : Ix := ⟨i,hs.1 i hi⟩
        exact (hP j).2 ((hs.2 j).1 hi))
    exact e ▸ hb
  · intro h
    exact ⟨s,h,hs⟩

theorem rk_law_of_push {F U V : A} (hF : Graph R M F K K)
    (mU : CompleteMeasure R M K U) (mV : SpectorUltrafilter R K V)
    (hV : IsPush R M K U F V) :
    Spector.RKLaw (r:=indexMap R M K hF)
      (properOwnedMeasure R M K mV)
      (properOwnedMeasure R M K (SpectorUltrafilter.ofComplete R M K mU)) := by
  rintro P ⟨s,hs⟩
  let r := indexMap R M K hF
  have pre (i : Ix) : Preimage R M F s i.val ↔ P (r i) :=
    (preimage_read R M hF ((indexMap_edge R M K hF i _).2 rfl)).trans (hs.2 (r i))
  change LargeTrace R K V P ↔ LargeTrace R K U (P ∘ r)
  rw [largeTrace_iff_owning R M K hs, hV s]
  have he : (fun i : Ix => Preimage R M F s i.val) = P ∘ r :=
    funext (fun i => propext (pre i))
  rw [← he, measure_trace R M K mU]
  exact and_iff_right hs.1

/-- Corollary 2.8 for the pushforward along the representative of κ;
the representative is specified by the caller, not chosen by AC. -/
theorem corollary_2_8_push {F U V : A} (hK : CodedOrdinal R K)
    (hF : Graph R M F K K) (mU : CompleteMeasure R M K U)
    (mV : CompleteMeasure R M K V) (hV : IsPush R M K U F V)
    (uc : UChoice (properOwnedMeasure R M K (SpectorUltrafilter.ofComplete R M K mU))) :
    UChoice (properOwnedMeasure R M K (SpectorUltrafilter.ofComplete R M K mV)) :=
  theorem_2_7_owned R M K _ F (indexMap_edge R M K hF) hK _ _
    (rk_law_of_push R M K hF mU _ hV) uc

/-- Corollary 2.9 for the pushforward along the representative of κ:
the factor is the actual quotient map [g] ↦ [g ∘ r]. -/
theorem corollary_2_9_push {F U V : A} (hK : CodedOrdinal R K)
    (hF : Graph R M F K K) (mU : CompleteMeasure R M K U)
    (mV : CompleteMeasure R M K V) (hV : IsPush R M K U F V)
    :
    let C := sourceClosure R M K (actual_internal_rank_bounds R M)
    let U' := properOwnedMeasure R M K (SpectorUltrafilter.ofComplete R M K mU)
    let V' := properOwnedMeasure R M K (SpectorUltrafilter.ofComplete R M K mV)
    Spector.DiagonalElementary C U' →
    Spector.DiagonalElementary C V' ∧
    ∃ k : InternalUltrapower C V' → InternalUltrapower C U',
      (∀ a, k (InternalLos.classOf C V' (IFun.constant _ a)) = InternalLos.classOf C U' (IFun.constant _ a)) ∧
      (∀ n (φ : Formula n) (env : Fin n → InternalUltrapower C V'),
        realize (ultraMem C U') φ (k ∘ env) ↔ realize (ultraMem C V') φ env) := by
  intro C U' V' he
  let codec := rkCodec_of_owned R M K _ F (indexMap_edge R M K hF) hK
  let h := rk_law_of_push R M K hF mU (SpectorUltrafilter.ofComplete R M K mV) hV
  have cu : UChoice U' := (spector_theorem_2_5 R M K U').1.1 he
  have cv : UChoice V' := Spector.choice_of_rk V' U' codec h cu
  let k := Spector.quotientFactor V' U' C codec h
  refine ⟨(spector_theorem_2_5 R M K V').1.2 cv,k,fun a => Spector.factor_constants V' U' C codec h a,?_⟩
  intro n φ env
  choose reps hr using fun i => Quotient.exists_rep (env i)
  have envEq : env = fun i => InternalLos.classOf C V' (reps i) := funext (fun i => (hr i).symm)
  rw [envEq]
  exact Spector.factor_elementary V' U' C codec h cu (InternalOmega.zero R M) φ reps

#print axioms corollary_2_8_push
#print axioms corollary_2_9_push
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
