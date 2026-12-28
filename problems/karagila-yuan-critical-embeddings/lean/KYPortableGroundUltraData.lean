import KYPortableGroundUltraSyntax
import KYPortableMeasureSyntax
import KYSyntacticInternalOrderSyntax
import KYSyntacticInternalOmega

/-! The arbitrary-model reduced power is restricted to actual
model-owned index subsets and graph codes. All representative rows
are Kuratowski pairs in the model's own membership relation. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure (CompleteMeasure IsTrace Large)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1000000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) (K : A)

abbrev Index := {i : A // R i K}

def SetCode (P : Index R K → Prop) (b : A) : Prop :=
  sub R b K ∧ ∀ i : Index R K, R i.val b ↔ P i

def GraphCode (P : Index R K → A → Prop) (g : A) : Prop :=
  ∀ z, R z g ↔ ∃ (i : Index R K) (y : A), z=pair R M i.val y ∧ P i y

theorem graphCode_edges {P : Index R K → A → Prop} {g : A} (h : GraphCode R M K P g)
    (i : Index R K) (y : A) : ordEdge R M g i.val y ↔ P i y := by
  change R (pair R M i.val y) g ↔ P i y
  rw [h]
  constructor
  · rintro ⟨j,w,e,hP⟩
    obtain ⟨ha,rfl⟩ := pair_inj R M e
    obtain rfl : i=j := Subtype.ext ha
    exact hP
  · intro hP
    exact ⟨i,y,rfl,hP⟩

def data : InternalData (Index R K) A where
  SetOK P := ∃ b, SetCode R K P b
  GraphOK P := ∃ g, GraphCode R M K P g
  wholeOK := ⟨K,fun _ h => h,fun i => ⟨fun _ => trivial,fun _ => i.property⟩⟩
  emptyOK :=
    ⟨InternalOmega.zero R M,fun z hz => (InternalOmega.not_mem_zero R M z hz).elim,
      fun i => ⟨InternalOmega.not_mem_zero R M i.val,False.elim⟩⟩
  interOK := by
    rintro P Q ⟨b,hb,rB⟩ ⟨c,_,rC⟩
    let ψ : Def R (fun x => R x c) := ⟨1,.mem 0 1,fun _ => c,fun _ => Iff.rfl⟩
    let d := sep R M b ψ
    have hd (z : A) : R z d ↔ R z b ∧ R z c := mem_sep R M b ψ z
    exact ⟨d,fun z hz => hb z ((hd z).1 hz).1,
      fun i => (hd i.val).trans ((rB i).and (rC i))⟩
  complOK := by
    rintro P ⟨b,_,rB⟩
    let ψ : Def R (fun x => ¬ R x b) := ⟨1,.not (.mem 0 1),fun _ => b,fun _ => Iff.rfl⟩
    let d := sep R M K ψ
    have hd (z : A) : R z d ↔ R z K ∧ ¬ R z b := mem_sep R M K ψ z
    exact ⟨d,fun z hz => ((hd z).1 hz).1,
      fun i => (hd i.val).trans ⟨fun h => (not_congr (rB i)).1 h.2,
        fun h => ⟨i.property,(not_congr (rB i)).2 h⟩⟩⟩
  constantOnOK := by
    rintro P ⟨b,hb,rB⟩ a
    refine ⟨product R M b (single R M a),fun z => (mem_product R M _ _ z).trans ?_⟩
    constructor
    · rintro ⟨i,y,hi,hy,hz⟩
      let i' : Index R K := ⟨i,hb i hi⟩
      exact ⟨i',y,hz,(rB i').1 hi,(mem_single R M _ _).1 hy⟩
    · rintro ⟨i,y,hz,hi,hy⟩
      exact ⟨i.val,y,(rB i).2 hi,(mem_single R M _ _).2 hy,hz⟩
  unionGraphOK := by
    rintro P Q ⟨g,hg⟩ ⟨h,hh⟩
    refine ⟨union R M g h,fun z => (mem_union R M _ _ z).trans ?_⟩
    constructor
    · rintro (hz|hz)
      · obtain ⟨i,y,he,v⟩ := (hg z).1 hz
        exact ⟨i,y,he,.inl v⟩
      · obtain ⟨i,y,he,v⟩ := (hh z).1 hz
        exact ⟨i,y,he,.inr v⟩
    · rintro ⟨i,y,he,v|v⟩
      · exact .inl ((hg z).2 ⟨i,y,he,v⟩)
      · exact .inr ((hh z).2 ⟨i,y,he,v⟩)

/-- This is a subtype of functions with an actual model-owned graph.
Every member of that graph is precisely a pair from the function. -/
abbrev Representative := IFun (data R M K)

theorem representative_graph (f : Representative R M K) :
    ∃ g, ∀ z, R z g ↔ ∃ i : Index R K, z=pair R M i.val (f.val i) := by
  obtain ⟨g,hg⟩ := f.property
  refine ⟨g,fun z => (hg z).trans ?_⟩
  exact ⟨fun ⟨i,y,he,h⟩ => ⟨i,he.trans (congrArg (pair R M i.val) h)⟩,
    fun ⟨i,he⟩ => ⟨i,f.val i,he,rfl⟩⟩

theorem graph_reads {n} (ρ : Fin n → Representative R M K) :
    ∃ gs : Fin n → A, ∀ j (i : Index R K) y, ordEdge R M (gs j) i.val y ↔ y = (ρ j).val i := by
  choose gs hgs using fun j => (ρ j).property
  exact ⟨gs,fun j i y => graphCode_edges R M K (hgs j) i y⟩

def LargeTrace (U : A) (P : Index R K → Prop) : Prop :=
  ∃ b, R b U ∧ SetCode R K P b

theorem measure_trace {U : A} (hU : CompleteMeasure R M K U) {p : A → Prop} :
    LargeTrace R K U (fun i => p i.val) ↔ Large R K U p := by
  constructor
  · rintro ⟨b,hb,hsub,hread⟩
    refine ⟨b,hb,fun i => ⟨?_,?_⟩⟩
    · intro hi
      have hk := hsub i hi
      exact ⟨hk,(hread ⟨i,hk⟩).1 hi⟩
    · rintro ⟨hk,hp⟩
      exact (hread ⟨i,hk⟩).2 hp
  · rintro ⟨b,hb,hread⟩
    exact ⟨b,hb,(hU.proper.2 _ hb).1,fun i => (hread i.val).trans ⟨And.right,
      fun h => ⟨i.property,h⟩⟩⟩

def measure {U : A} (hU : CompleteMeasure R M K U) : InternalU (data R M K) where
  Large := LargeTrace R K U
  whole := ⟨K,hU.proper.1,fun _ h => h,fun i => ⟨fun _ => trivial,fun _ => i.property⟩⟩
  proper := by
    rintro ⟨b,hb,hsub,hread⟩
    obtain ⟨z,hz⟩ := (hU.proper.2 _ hb).2
    exact (hread ⟨z,hsub z hz⟩).1 hz
  upwards := by
    rintro P Q _ ⟨c,hc,hQc⟩ hPQ ⟨b,hb,hbK,hPb⟩
    have hbc : sub R b c := fun z hz => (hQc ⟨z,hbK z hz⟩).2 (hPQ _ ((hPb ⟨z,hbK z hz⟩).1 hz))
    exact ⟨c,hU.upward b hb c ⟨hc,hbc⟩,hc,hQc⟩
  intersection := by
    rintro P Q _ _ ⟨b,hb,_,hPb⟩ ⟨c,hc,_,hQc⟩
    obtain ⟨d,hd,hread⟩ := hU.inter b hb c hc
    refine ⟨d,hd,fun z hz => ((hread z).1 hz).1,fun i => ?_⟩
    exact (hread i.val).trans ⟨fun h => ⟨(hPb i).1 h.2.1,(hQc i).1 h.2.2⟩,
      fun h => ⟨i.property,(hPb i).2 h.1,(hQc i).2 h.2⟩⟩
  complement := by
    rintro P ⟨b,hb,hread⟩
    constructor
    · rintro ⟨c,hc,_,hneg⟩ ⟨d,hd,_,hpos⟩
      obtain ⟨v,hv,he⟩ := hU.inter c hc d hd
      obtain ⟨i,hi⟩ := (hU.proper.2 v hv).2
      obtain ⟨hik,hic,hid⟩ := (he i).1 hi
      exact (hneg ⟨i,hik⟩).1 hic ((hpos ⟨i,hik⟩).1 hid)
    · intro hNP
      rcases hU.ultra b hb with h|⟨c,hc,hC⟩
      · exact (hNP ⟨b,h,hb,hread⟩).elim
      · exact ⟨c,hc,fun z hz => ((hC z).1 hz).1,
          fun i => (hC i.val).trans ⟨fun h => (not_congr (hread i)).1 h.2,
            fun h => ⟨i.property,(not_congr (hread i)).2 h⟩⟩⟩

#print axioms representative_graph
#print axioms measure
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

