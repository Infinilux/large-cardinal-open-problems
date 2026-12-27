import KYGlobalTypedMeasure
import KYMembershipLanguage

/-! A realized pure candidate gives the genuine native elementary
ultrapower of the actual source, including the transitive collapse of
all admitted graph representatives and the literal diagonal. -/
namespace KYGroundModel.GlobalCollapseFromPure

open KYForcingNames UniformSupportChoice.ActualNameBridge
open GroundDischarge UltrapowerSentence GlobalUltrapowerSentence GlobalNativeCharts
  GlobalMeasureAlignment GlobalTypedMeasure UltrapowerChoiceSentence
  KaragilaYuan.InternalLos KYFinalRank
open scoped FirstOrder Classical
noncomputable section
universe u v

variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]
variable {V : GroundArena P} {H : ℕ → Subgroup G} {F : Set P}
variable {idx : I → ZFSet.{u}} {O : WCodeOperations V H F idx}
local notation "W" => groundData O
local notation "BaseW" => carrier V H F
local notation "X" => WType V (acceptable H) F

variable (M : GroundModelZF (carrier V H F))
variable (K U : WType V (acceptable H) F)
variable (indexExact : ∀ z : ZFSet.{u}, z∈K.val ↔ ∃ i : I, idx i=z)
variable (C : BaseClosure (groundData O) (fun a b : WType V (acceptable H) F => a.val∈b.val))
variable (Hc : GlobalCertificates (carrier V H F) K U)
local notation "μ" => internalMeasure (O:=O) M K U indexExact Hc.ultrafilter
local notation "Q" => InternalUltrapower C μ

def repr (f : IFun W) : Representative BaseW K :=
  Classical.choose (asIFun_surjective (O:=O) M K indexExact f)

theorem repr_asIFun (f : IFun W) : asIFun (O:=O) K indexExact (repr M K indexExact f)=f :=
  Classical.choose_spec (asIFun_surjective (O:=O) M K indexExact f)

def applyRep (f : IFun W) : Target BaseW K U :=
  collapseMap BaseW M Hc (repr M K indexExact f)

theorem equal_iff (f g : IFun W) : applyRep (O:=O) M K U indexExact Hc f=applyRep (O:=O) M K U indexExact Hc g ↔
    (μ).Large (agree f g) := by
  have hl := large_iff_index BaseW M idx indexExact μ
    (internalMeasure_same M K U indexExact Hc.ultrafilter) false
    (asIFun (O:=O) K indexExact (repr M K indexExact f)).val
    (asIFun (O:=O) K indexExact (repr M K indexExact g)).val
    (asIFun_spec (O:=O) K indexExact (repr M K indexExact f))
    (asIFun_spec (O:=O) K indexExact (repr M K indexExact g))
  have hl' :
      LargeComparison BaseW false K U (repr M K indexExact f).val (repr M K indexExact g).val ↔
        (μ).Large (fun i => Comparison BaseW false (f.val i) (g.val i)) := by
    rw [repr_asIFun M K indexExact f,repr_asIFun M K indexExact g] at hl
    exact hl
  exact (collapseMap_eq_iff BaseW M Hc _ _).trans hl'

theorem mem_iff (f g : IFun W) : (applyRep (O:=O) M K U indexExact Hc f).val.val∈
    (applyRep (O:=O) M K U indexExact Hc g).val.val ↔ (μ).Large (related WMem f g) := by
  have hl := large_iff_index BaseW M idx indexExact μ
    (internalMeasure_same M K U indexExact Hc.ultrafilter) true
    (asIFun (O:=O) K indexExact (repr M K indexExact f)).val
    (asIFun (O:=O) K indexExact (repr M K indexExact g)).val
    (asIFun_spec (O:=O) K indexExact (repr M K indexExact f))
    (asIFun_spec (O:=O) K indexExact (repr M K indexExact g))
  have hl' :
      LargeComparison BaseW true K U (repr M K indexExact f).val (repr M K indexExact g).val ↔
        (μ).Large (fun i => Comparison BaseW true (f.val i) (g.val i)) := by
    rw [repr_asIFun M K indexExact f,repr_asIFun M K indexExact g] at hl
    exact hl
  exact (collapseMap_mem_iff BaseW M Hc _ _).trans hl'

def collapse : Q → Target BaseW K U :=
  Quotient.lift (applyRep (O:=O) M K U indexExact Hc) (fun f g h =>
    (equal_iff M K U indexExact Hc f g).mpr h)

theorem collapse_mk (f : IFun W) :
    collapse M K U indexExact C Hc (classOf C μ f)=applyRep (O:=O) M K U indexExact Hc f := rfl

theorem collapse_of_owned (f : Representative BaseW K) :
    collapse M K U indexExact C Hc (classOf C μ (asIFun (O:=O) K indexExact f))=collapseMap BaseW M Hc f := by
  let raw := asIFun (O:=O) K indexExact f
  have ht := congrArg Subtype.val (repr_asIFun M K indexExact raw)
  change collapseMap BaseW M Hc (repr M K indexExact raw)=collapseMap BaseW M Hc f
  apply (collapseMap_eq_iff BaseW M Hc _ _).mpr
  have hm := large_iff_index BaseW M idx indexExact μ
    (internalMeasure_same M K U indexExact Hc.ultrafilter) false
    (asIFun (O:=O) K indexExact (repr M K indexExact raw)).val raw.val
    (asIFun_spec (O:=O) K indexExact (repr M K indexExact raw)) (asIFun_spec (O:=O) K indexExact f)
  apply hm.mpr
  have p : (fun i => Comparison BaseW false ((asIFun (O:=O) K indexExact (repr M K indexExact raw)).val i)
      (raw.val i)) = fun _ => True := by
    funext i
    exact propext ⟨fun _ => True.intro,fun _ => congrFun ht i⟩
  exact p.symm ▸ (μ).whole

theorem collapse_bijective : Function.Bijective (collapse M K U indexExact C Hc) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g =>
        intro h
        exact Quotient.sound ((equal_iff M K U indexExact Hc f g).mp h)
  · intro y
    obtain ⟨f,hf⟩ := (range_iff_value BaseW Hc.ultrafilter.proper.1).mp y.property
    let f' : Representative BaseW K := ⟨f,value_owned BaseW hf⟩
    refine ⟨classOf C μ (asIFun (O:=O) K indexExact f'),?_⟩
    rw [collapse_of_owned M K U indexExact C Hc f']
    exact Subtype.ext (value_unique BaseW Hc.ultrafilter.proper.1 Hc.consistent
      (collapseMap_value BaseW M Hc f') hf)

theorem collapse_relation (x y : Q) :
    (collapse M K U indexExact C Hc x).val.val∈(collapse M K U indexExact C Hc y).val.val ↔
      ultraMem C μ x y := by
  induction x using Quotient.inductionOn with
  | h f =>
    induction y using Quotient.inductionOn with
    | h g => exact mem_iff M K U indexExact Hc f g

def diagonal (a : WType V (acceptable H) F) : Target BaseW K U :=
  collapse M K U indexExact C Hc (classOf C μ (IFun.constant W a))

theorem diagonal_spec (a y : WType V (acceptable H) F) :
    GlobalDiagonal BaseW K U a y ↔ (diagonal M K U indexExact C Hc a).val=y := by
  obtain ⟨f,hf,hf'⟩ := exists_constant_graph BaseW M K a
  let r : Representative BaseW K := ⟨f,hf'⟩
  have he : asIFun (O:=O) K indexExact r=IFun.constant W a := by
    apply Subtype.ext
    funext i
    have hi := (indexExact _).mpr ⟨i,rfl⟩
    exact ((asIFun_spec (O:=O) K indexExact r i a).mp
      (hf ⟨idx i,(carrier V H F).transitive hi K.property⟩ hi)).symm
  have hEq := collapse_of_owned M K U indexExact C Hc r
  rw [he] at hEq
  have he' : (collapseMap BaseW M Hc r).val=(diagonal M K U indexExact C Hc a).val :=
    congrArg Subtype.val hEq.symm
  have hx : GlobalDiagonal BaseW K U a (diagonal M K U indexExact C Hc a).val :=
    ⟨f,hf,he' ▸ collapseMap_value BaseW M Hc r⟩
  obtain ⟨b,hb,hu⟩ := exists_unique_diagonal BaseW M Hc a
  exact ⟨fun hh => (hu _ hx).trans (hu y hh).symm,fun he => he ▸ hx⟩

theorem diagonal_elementary_of_relationChoice (hChoice : RelationalChoice BaseW K U)
    {n} (φ : KaragilaYuan.InternalLos.Formula n) (env : Fin n → WType V (acceptable H) F) :
    realize (fun a b : Target BaseW K U => a.val.val∈b.val.val) φ
      (diagonal M K U indexExact C Hc ∘ env) ↔ realize WMem φ env := by
  let v (x : Q) := collapse M K U indexExact C Hc x
  have hm := realize_of_bijective_mem_map (R:=ultraMem C μ)
    (S:=fun a b : Target BaseW K U => a.val.val∈b.val.val) v (collapse_bijective M K U indexExact C Hc)
    (fun a b => collapse_relation M K U indexExact C Hc a b) φ
    (fun i => classOf C μ (IFun.constant W (env i)))
  apply hm.trans
  exact KaragilaYuan.InternalLos.diagonal_elementary C μ
    (uChoice_of_relational (O:=O) M K U indexExact Hc.ultrafilter hChoice)
    ⟨∅,empty_ground BaseW M⟩ φ env

#print axioms KYGroundModel.GlobalCollapseFromPure.diagonal_elementary_of_relationChoice
#print axioms KYGroundModel.GlobalCollapseFromPure.diagonal_spec


def forgetTarget (x : Target BaseW K U) : globalCarrier BaseW K U :=
  ⟨x.val.val,⟨x.val,rfl,x.property⟩⟩

theorem forgetTarget_bijective : Function.Bijective (forgetTarget (V:=V) (H:=H) (F:=F) K U) := by
  constructor
  · intro a b h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : globalCarrier BaseW K U => z.val) h))
  · rintro ⟨z,y,he,hy⟩
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩

def actualCollapseMap (q : Q) : ZFSet.{u} := (collapse M K U indexExact C Hc q).val.val

theorem actualCollapseMap_injective : Function.Injective (actualCollapseMap M K U indexExact C Hc) := by
  intro a b h
  exact (collapse_bijective M K U indexExact C Hc).1 (Subtype.ext (Subtype.ext h))

theorem actualCollapseMap_range :
    Set.range (actualCollapseMap M K U indexExact C Hc)=globalCarrier BaseW K U := by
  ext z
  constructor
  · rintro ⟨q,rfl⟩
    exact (forgetTarget K U (collapse M K U indexExact C Hc q)).property
  · intro hz
    obtain ⟨y,hy⟩ := (forgetTarget_bijective (V:=V) (H:=H) (F:=F) K U).2 ⟨z,hz⟩
    obtain ⟨q,hq⟩ := (collapse_bijective M K U indexExact C Hc).2 y
    exact ⟨q,(congrArg (fun t : Target BaseW K U => t.val.val) hq).trans (congrArg Subtype.val hy)⟩

theorem actualCollapseMap_predecessor (q : Q) (z : ZFSet.{u})
    (hz : z∈actualCollapseMap M K U indexExact C Hc q) :
    ∃ p : Q, actualCollapseMap M K U indexExact C Hc p=z := by
  have hq : actualCollapseMap M K U indexExact C Hc q∈globalCarrier BaseW K U :=
    (forgetTarget K U (collapse M K U indexExact C Hc q)).property
  have hm := globalCarrier_transitive BaseW hz hq
  rw [←actualCollapseMap_range M K U indexExact C Hc] at hm
  exact hm

def nativeEmbedding (hChoice : RelationalChoice BaseW K U) :
    ↥((carrier V H F).ground) ↪ₑ[memLanguage] (globalCarrier BaseW K U) :=
  MembershipLanguage.elementaryEmbedding
    (fun a => forgetTarget K U (diagonal M K U indexExact C Hc a))
    (fun φ env =>
      (realize_of_bijective_mem_map (R:=fun a b : Target BaseW K U => a.val.val∈b.val.val)
        (S:=PartMem) (forgetTarget (V:=V) (H:=H) (F:=F) K U)
        (forgetTarget_bijective (V:=V) (H:=H) (F:=F) K U)
        (fun _ _ => Iff.rfl) φ (diagonal M K U indexExact C Hc ∘ env)).trans
        (diagonal_elementary_of_relationChoice M K U indexExact C Hc hChoice φ env))

theorem nativeEmbedding_literal (hChoice : RelationalChoice BaseW K U) (a y : X) :
    GlobalDiagonal BaseW K U a y ↔ (nativeEmbedding M K U indexExact C Hc hChoice a).val=y.val :=
  (diagonal_spec M K U indexExact C Hc a y).trans
    ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem nativeEmbedding_constant (hChoice : RelationalChoice BaseW K U) (a : X) :
    (nativeEmbedding M K U indexExact C Hc hChoice a).val =
      actualCollapseMap M K U indexExact C Hc (classOf C μ (IFun.constant W a)) := rfl

#print axioms KYGroundModel.GlobalCollapseFromPure.nativeEmbedding
#print axioms KYGroundModel.GlobalCollapseFromPure.actualCollapseMap_predecessor

end
end KYGroundModel.GlobalCollapseFromPure
