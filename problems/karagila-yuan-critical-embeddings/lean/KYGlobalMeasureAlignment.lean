import KYGlobalMeasureChoice

/-! Exact measure alignment between a literal W-owned graph and an
index presentation. It allows arbitrary actual index sets and does
not require the external enumeration to be injective. -/
namespace KYGroundModel.GlobalMeasureAlignment

open GroundDischarge GroundHS GroundOrbit CriticalSentenceParts UltrapowerSentence
  GlobalUltrapowerSentence KaragilaYuan.InternalLos
open scoped Classical
universe u v
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
variable {K U f g : GroundType C} {I : Type v} (idx : I → ZFSet.{u})
variable (indexExact : ∀ z, z∈K.val ↔ ∃ i, idx i=z)

theorem graphFunction_iff_isFunc {f K t : ZFSet.{u}} :
    GraphFunction f K t ↔ ZFSet.IsFunc K t f := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro p hp
      obtain ⟨i,hi,y,hy,rfl⟩ := h.entries p hp
      exact ZFSet.pair_mem_prod.mpr ⟨hi,hy⟩
    · intro i hi
      obtain ⟨y,_,hy⟩ := h.total i hi
      exact ⟨y,hy,fun z hz => h.single _ _ _ hz hy⟩
  · intro h
    refine ⟨?_,fun p hp => ZFSet.mem_prod.mp (h.1 hp),?_⟩
    · intro i hi
      obtain ⟨y,hy,_⟩ := h.2 i hi
      exact ⟨y,(ZFSet.pair_mem_prod.mp (h.1 hy)).2,hy⟩
    · intro i y z hy hz
      have hi := (ZFSet.pair_mem_prod.mp (h.1 hy)).1
      obtain ⟨a,_,ha⟩ := h.2 i hi
      exact (ha y hy).trans (ha z hz).symm

def Comparison (kind : Bool) (x y : GroundType C) : Prop :=
  if kind then x.val∈y.val else x=y

theorem point_iff_values {i f g x y : GroundType C} (kind : Bool)
    (hf : ∀ a : GroundType C, ZFSet.pair i.val a.val∈f.val ↔ a=x)
    (hg : ∀ b : GroundType C, ZFSet.pair i.val b.val∈g.val ↔ b=y) :
    Point C kind i f g ↔ Comparison C kind x y := by
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    have ea := (hf a).mp ha
    have eb := (hg b).mp hb
    exact ea ▸ eb ▸ h
  · intro h
    exact ⟨x,y,(hf x).mpr rfl,(hg y).mpr rfl,h⟩

include M in
theorem exists_trace (kind : Bool) (K f g : GroundType C) :
    ∃ s : GroundType C, s.val⊆K.val ∧ ∀ i : GroundType C,
      i.val∈s.val ↔ i.val∈K.val ∧ Point C kind i f g := by
  let test (z : ZFSet.{u}) := ∃ i : GroundType C, i.val=z ∧ Point C kind i f g
  have hs := sep_ground_of_definable C M K.property (R:=test)
    ⟨2,pointAt kind 0 1 2,vec2 f g,?_⟩
  · refine ⟨⟨_,hs⟩,fun _ h => (ZFSet.mem_sep.mp h).1,fun i => ?_⟩
    rw [ZFSet.mem_sep]
    exact and_congr_right' ⟨fun ⟨j,he,h⟩ => (Subtype.ext he : j=i) ▸ h,
      fun h => ⟨i,rfl,h⟩⟩
  · intro z _
    rw [realize_pointAt C M]
    change test z.val ↔ Point C kind z f g
    exact ⟨fun ⟨i,he,h⟩ => (Subtype.ext he : i=z) ▸ h,fun h => ⟨z,rfl,h⟩⟩

variable {D : InternalData I (GroundType C)} (μ : InternalU D)
variable (same : ∀ s : GroundType C, s.val∈U.val ↔ μ.Large (fun i => idx i∈s.val) ∧ s.val⊆K.val)

include M indexExact same in
theorem large_iff_index (kind : Bool) (fv gv : I → GroundType C)
    (hf : ∀ i a, ZFSet.pair (idx i) a.val∈f.val ↔ a=fv i)
    (hg : ∀ i a, ZFSet.pair (idx i) a.val∈g.val ↔ a=gv i) :
    LargeComparison C kind K U f g ↔ μ.Large (fun i => Comparison C kind (fv i) (gv i)) := by
  have trace (s : GroundType C)
      (hs : ∀ i : GroundType C, i.val∈s.val ↔ i.val∈K.val ∧ Point C kind i f g) :
      (fun i => idx i∈s.val) = fun i => Comparison C kind (fv i) (gv i) := by
    funext i
    apply propext
    have hi : idx i∈K.val := (indexExact _).mpr ⟨i,rfl⟩
    let i' : GroundType C := ⟨idx i,C.transitive hi K.property⟩
    exact (hs i').trans ((and_iff_right hi).trans
      (point_iff_values C kind (hf i) (hg i)))
  constructor
  · rintro ⟨s,hs,hr⟩
    have he := trace s hr
    exact he ▸ ((same s).mp hs).1
  · intro h
    obtain ⟨s,hs,hr⟩ := exists_trace C M kind K f g
    exact ⟨s,(same s).mpr ⟨(trace s hr).symm ▸ h,hs⟩,hr⟩

#print axioms KYGroundModel.GlobalMeasureAlignment.large_iff_index

end KYGroundModel.GlobalMeasureAlignment
