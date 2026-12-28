import KYOriginalRudinKeislerPush

/-! The normal measure derived using the κ-seed of the original
ultrapower, and its elementary factor. The seed is specified by its
literal lower cut. Its existence is not assumed when proving §2.7. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos KYGroundModel ZFSyntax
open KYGroundModel.PortableMeasure
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 550000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) (K : A)
local notation "Ix" => Index R K
local notation "C" => sourceClosure R M K (actual_internal_rank_bounds R M)

noncomputable def representativeOfIndexMap {F : A} (hF : Graph R M F K K) :
    Representative R M K := by
  refine ⟨fun i => (indexMap R M K hF i).val,F,fun z => ⟨?_,?_⟩⟩
  · intro hz
    obtain ⟨i,y,hi,_,he⟩ := hF.entries z hz
    let i' : Ix := ⟨i,hi⟩
    have ed : ordEdge R M F i y := by
      change R (pair R M i y) F
      rw [←he]
      exact hz
    exact ⟨i',y,he,(indexMap_edge R M K hF i' y).1 ed⟩
  · rintro ⟨i,y,rfl,hy⟩
    exact (indexMap_edge R M K hF i y).2 hy

variable {U F : A} (mU : CompleteMeasure R M K U) (hF : Graph R M F K K)
local notation "MU" => properOwnedMeasure R M K (SpectorUltrafilter.ofComplete R M K mU)
local notation "q" => InternalLos.classOf C MU
local notation "f" => representativeOfIndexMap R M K hF

theorem above_iff_const_member (b : A) :
    Large R K U (Above R M F b) ↔ ultraMem C MU (q (IFun.constant _ b)) (q f) := by
  change Large R K U (Above R M F b) ↔ LargeTrace R K U (fun i => R b ((f).val i))
  rw [←measure_trace R M K mU]
  have eq : (fun i : Ix => Above R M F b i.val) = fun i => R b ((f).val i) := by
    funext i
    apply propext
    change Above R M F b i.val ↔ R b (indexMap R M K hF i).val
    exact ⟨fun ⟨y,hy,h⟩ => (indexMap_edge R M K hF i y).1 hy ▸ h,fun h =>
      ⟨_,(indexMap_edge R M K hF i _).2 rfl,h⟩⟩
  rw [eq]

theorem largeMem_iff_quotient_mem {G : A} (hG : Graph R M G K K) :
    LargeMem R M K U G F ↔ ultraMem C MU (q (representativeOfIndexMap R M K hG)) (q f) := by
  change Large R K U (fun i => PointMem R M i G F) ↔
    LargeTrace R K U (fun i => R ((representativeOfIndexMap R M K hG).val i) ((f).val i))
  rw [←measure_trace R M K mU]
  have eq : (fun i : Ix => PointMem R M i.val G F) =
      fun i => R ((representativeOfIndexMap R M K hG).val i) ((f).val i) := by
    funext i
    apply propext
    change PointMem R M i.val G F ↔ R (indexMap R M K hG i).val (indexMap R M K hF i).val
    exact ⟨fun ⟨x,y,hx,hy,h⟩ =>
      (indexMap_edge R M K hG i x).1 hx ▸ (indexMap_edge R M K hF i y).1 hy ▸ h,
      fun h => ⟨_,_,(indexMap_edge R M K hG i _).2 rfl,
        (indexMap_edge R M K hF i _).2 rfl,h⟩⟩
  rw [eq]

def ExactOrdinalSeed : Prop :=
  ∀ t : InternalUltrapower C MU, ultraMem C MU t (q f) ↔
    ∃ b, R b K ∧ t=q (IFun.constant _ b)

theorem normal_measure_of_exact_seed (hK : CodedOrdinal R K)
    (seed : ExactOrdinalSeed R M K mU hF) :
    ∃ V, IsPush R M K U F V ∧ CompleteMeasure R M K V ∧ PressesDown R M K V := by
  have hu : Unbounded R M K U F := fun b hb =>
    (above_iff_const_member R M K mU hF b).2 ((seed _).2 ⟨b,hb,rfl⟩)
  have least : ∀ G, Graph R M G K K → LargeMem R M K U G F → ¬Unbounded R M K U G := by
    intro G hG hGF hUnb
    obtain ⟨b,hb,hbEq⟩ := (seed _).1 ((largeMem_iff_quotient_mem R M K mU hF hG).1 hGF)
    have bad := (above_iff_const_member R M K mU hG b).1 (hUnb b hb)
    rw [hbEq] at bad
    change (MU).Large (fun _ => R b b) at bad
    exact (MU).proper ((MU).upwards
      ((C).relatedOK (IFun.constant _ b) (IFun.constant _ b)) (data R M K).emptyOK
      (fun _ h => InternalOmega.not_self R M b h) bad)
  obtain ⟨V,hV⟩ := actual_push R M K U F
  exact ⟨V,hV,push_measure R M mU hF hu hV,push_pressesDown R M hK mU hF least hV⟩

theorem corollary_2_8_of_exact_seed (hK : CodedOrdinal R K)
    (seed : ExactOrdinalSeed R M K mU hF) (uc : UChoice MU) :
    ∃ V, ∃ hV : CompleteMeasure R M K V,
      IsPush R M K U F V ∧ PressesDown R M K V ∧
      UChoice (properOwnedMeasure R M K (SpectorUltrafilter.ofComplete R M K hV)) := by
  obtain ⟨V,hPush,hV,hNormal⟩ := normal_measure_of_exact_seed R M K mU hF hK seed
  exact ⟨V,hV,hPush,hNormal,corollary_2_8_push R M K hK hF mU hV hPush uc⟩

theorem seed_measure_read {V s : A} (hV : IsPush R M K U F V) (hs : sub R s K) :
    R s V ↔ ultraMem C MU (q f) (q (IFun.constant _ s)) := by
  rw [hV s, and_iff_right hs]
  change Large R K U (Preimage R M F s) ↔
    LargeTrace R K U (fun i => R ((indexMap R M K hF i).val) s)
  rw [←measure_trace R M K mU]
  have eq : (fun i : Ix => Preimage R M F s i.val) =
      fun i => R ((indexMap R M K hF i).val) s :=
    funext (fun i => propext (preimage_read R M hF ((indexMap_edge R M K hF i _).2 rfl)))
  rw [eq]

theorem corollary_2_9_of_exact_seed (hK : CodedOrdinal R K)
    (seed : ExactOrdinalSeed R M K mU hF) (he : Spector.DiagonalElementary C MU) :
    ∃ V, ∃ hV : CompleteMeasure R M K V,
      let MV := properOwnedMeasure R M K (SpectorUltrafilter.ofComplete R M K hV)
      (∀ s, sub R s K → (R s V ↔ ultraMem C MU (q f) (q (IFun.constant _ s)))) ∧
      PressesDown R M K V ∧ Spector.DiagonalElementary C MV ∧
      ∃ k : InternalUltrapower C MV → InternalUltrapower C MU,
        (∀ a, k (InternalLos.classOf C MV (IFun.constant _ a)) = q (IFun.constant _ a)) ∧
        (∀ n (φ : Formula n) (env : Fin n → InternalUltrapower C MV),
          realize (ultraMem C MU) φ (k ∘ env) ↔ realize (ultraMem C MV) φ env) := by
  obtain ⟨V,hPush,hV,hNormal⟩ := normal_measure_of_exact_seed R M K mU hF hK seed
  exact ⟨V,hV,fun s hs => seed_measure_read R M K mU hF hPush hs,hNormal,
    corollary_2_9_push R M K hK hF mU hV hPush he⟩

#print axioms normal_measure_of_exact_seed
#print axioms corollary_2_8_of_exact_seed
#print axioms corollary_2_9_of_exact_seed
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
