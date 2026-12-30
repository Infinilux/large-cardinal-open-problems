import KYPortableCandidateCharts
import KYPortableGroundUltraLos
import KYSyntacticInternalRankBounds
import KYFactorZFSetBridge

/-! Łoś for the actual arbitrary-model candidate, with its own literal
partial U-choice. The native range is the collapse of all owned
functions, compared by the candidate's certified chart compatibility. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableCandidate

open InternalLos KYGroundModel ZFSyntax
open KYGroundModel.PortableMeasure (Graph edge edge_read Large)
open PortableGroundUltrapower (Index SetCode GraphCode graphCode_edges data Representative representative_graph
  LargeTrace sourceClosure second_mem_doubleUnion)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false
noncomputable section

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}

def measure (hU : ProperMeasure R K U) : InternalU (data R M K) where
  Large := LargeTrace R K U
  whole := ⟨K,hU.1.1,fun _ h => h,fun i => ⟨fun _ => trivial,fun _ => i.property⟩⟩
  proper := by
    rintro ⟨b,hb,hsub,hread⟩
    obtain ⟨z,hz⟩ := (hU.1.2 _ hb).2
    exact (hread ⟨z,hsub z hz⟩).1 hz
  upwards := by
    rintro P Q _ ⟨c,hc,hQc⟩ hPQ ⟨b,hb,hbK,hPb⟩
    have hbc : sub R b c := fun z hz => (hQc ⟨z,hbK z hz⟩).2 (hPQ _ ((hPb ⟨z,hbK z hz⟩).1 hz))
    exact ⟨c,hU.2.1 b hb c ⟨hc,hbc⟩,hc,hQc⟩
  intersection := by
    rintro P Q _ _ ⟨b,hb,_,hPb⟩ ⟨c,hc,_,hQc⟩
    obtain ⟨d,hd,hread⟩ := hU.2.2.1 b hb c hc
    refine ⟨d,hd,fun z hz => ((hread z).1 hz).1,fun i => ?_⟩
    exact (hread i.val).trans ⟨fun h => ⟨(hPb i).1 h.2.1,(hQc i).1 h.2.2⟩,
      fun h => ⟨i.property,(hPb i).2 h.1,(hQc i).2 h.2⟩⟩
  complement := by
    rintro P ⟨b,hb,hread⟩
    constructor
    · rintro ⟨c,hc,_,hneg⟩ ⟨d,hd,_,hpos⟩
      obtain ⟨v,hv,he⟩ := hU.2.2.1 c hc d hd
      obtain ⟨i,hi⟩ := (hU.1.2 v hv).2
      obtain ⟨hik,hic,hid⟩ := (he i).1 hi
      exact (hneg ⟨i,hik⟩).1 hic ((hpos ⟨i,hik⟩).1 hid)
    · intro hNP
      rcases hU.2.2.2 b hb with h|⟨c,hc,hC⟩
      · exact (hNP ⟨b,h,hb,hread⟩).elim
      · exact ⟨c,hc,fun z hz => ((hC z).1 hz).1,
          fun i => (hC i.val).trans ⟨fun h => (not_congr (hread i)).1 h.2,
            fun h => ⟨i.property,(not_congr (hread i)).2 h⟩⟩⟩

theorem literal_uChoice (H : Certificate R M K U) : UChoice (measure R M H.proper) := by
  rintro X ⟨L,hL⟩ hT
  have h (i : A) (hi : R i K) : ∃ x, edge R M L i x := by
    obtain ⟨x,hx⟩ := hT ⟨i,hi⟩
    exact ⟨x,(graphCode_edges R M K hL ⟨i,hi⟩ x).2 hx⟩
  obtain ⟨s,hs,T,g,hg,hgL⟩ := H.chooser L h
  have subS := (H.proper.1.2 s hs).1
  let P (i : Index R K) := R i.val s
  let G (i : Index R K) (y : A) := edge R M g i.val y
  have code : SetCode R K P s := ⟨subS,fun _ => Iff.rfl⟩
  refine ⟨P,G,⟨s,code⟩,⟨s,hs,code⟩,⟨g,?_⟩,?_,?_⟩
  · intro p
    constructor
    · intro hp
      obtain ⟨i,y,hi,_,rfl⟩ := hg.entries p hp
      exact ⟨⟨i,subS i hi⟩,y,rfl,hp⟩
    · rintro ⟨i,y,rfl,h⟩
      exact h
  · intro i hi
    obtain ⟨y,_,hy⟩ := hg.total i.val hi
    exact ⟨y,hy,fun y' hy' => hg.single i.val y' y hy' hy⟩
  · intro i y hy
    exact ⟨(edge_read R M hg hy).1,(graphCode_edges R M K hL i y).1 (hgL _ hy)⟩

def repCode (f : Representative R M K) : A := (representative_graph R M K f).choose

theorem repCode_exact (f : Representative R M K) (p : A) :
    R p (repCode R M f) ↔ ∃ i : Index R K, p=pair R M i.val (f.val i) :=
  (representative_graph R M K f).choose_spec p

theorem repCode_edge (f : Representative R M K) (i : Index R K) (y : A) :
    edge R M (repCode R M f) i.val y ↔ y=f.val i := by
  constructor
  · intro hy
    obtain ⟨j,he⟩ := (repCode_exact R M f _).1 hy
    obtain ⟨h₁,h₂⟩ := pair_inj R M he
    have e : i=j := Subtype.ext h₁
    exact e.symm ▸ h₂
  · rintro rfl
    exact (repCode_exact R M f _).2 ⟨i,rfl⟩

theorem repCode_owned (f : Representative R M K) : Owned R M K (repCode R M f) := by
  let g := repCode R M f
  let B := sUnion R M (sUnion R M g)
  refine ⟨B,?_⟩
  have range (i : Index R K) : R (f.val i) B :=
    second_mem_doubleUnion R M ((repCode_edge R M f i (f.val i)).2 rfl)
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact ⟨f.val ⟨i,hi⟩,range ⟨i,hi⟩,(repCode_edge R M f ⟨i,hi⟩ _).2 rfl⟩
  · intro p hp
    obtain ⟨i,he⟩ := (repCode_exact R M f p).1 hp
    exact ⟨i.val,f.val i,i.property,range i,he⟩
  · intro i y z hy hz
    obtain ⟨j,he⟩ := (repCode_exact R M f _).1 hy
    obtain ⟨k,he'⟩ := (repCode_exact R M f _).1 hz
    obtain ⟨hj,hY⟩ := pair_inj R M he
    obtain ⟨hk,hZ⟩ := pair_inj R M he'
    have e : j=k := Subtype.ext (hj.symm.trans hk)
    exact hY.trans (e.symm ▸ hZ.symm)

theorem owned_is_repCode {g : A} (hg : Owned R M K g) :
    ∃ f : Representative R M K, repCode R M f=g := by
  obtain ⟨t,hg⟩ := hg
  let val (i : Index R K) := (hg.total i.val i.property).choose
  have hit (i : Index R K) : edge R M g i.val (val i) := (hg.total i.val i.property).choose_spec.2
  have hCode : GraphCode R M K (fun i y => y=val i) g := by
    intro p
    constructor
    · intro hp
      obtain ⟨i,y,hi,_,rfl⟩ := hg.entries p hp
      exact ⟨⟨i,hi⟩,y,rfl,hg.single i y (val ⟨i,hi⟩) hp (hit ⟨i,hi⟩)⟩
    · rintro ⟨i,y,rfl,rfl⟩
      exact hit i
  let f : Representative R M K := ⟨val,⟨g,hCode⟩⟩
  refine ⟨f,ext R M _ _ (fun p => ?_)⟩
  exact (repCode_exact R M f p).trans ⟨fun ⟨i,he⟩ => (hCode p).2 ⟨i,val i,he,rfl⟩,
    fun h => by obtain ⟨i,y,he,hy⟩ := (hCode p).1 h; exact ⟨i,he.trans (congrArg (pair R M i.val) hy)⟩⟩

theorem compare_trace (mem : Bool) (f g : Representative R M K) :
    Compare R M mem K U (repCode R M f) (repCode R M g) ↔
      LargeTrace R K U (fun i => if mem then R (f.val i) (g.val i) else f.val i=g.val i) := by
  have test (i : Index R K) :
      PointFor R M mem i.val (repCode R M f) (repCode R M g) ↔
        if mem then R (f.val i) (g.val i) else f.val i=g.val i := by
    unfold PointFor
    constructor
    · rintro ⟨x,y,hx,hy,h⟩
      exact (repCode_edge R M f i x).1 hx ▸ (repCode_edge R M g i y).1 hy ▸ h
    · intro h
      exact ⟨f.val i,g.val i,(repCode_edge R M f i _).2 rfl,(repCode_edge R M g i _).2 rfl,h⟩
  constructor
  · rintro ⟨b,hb,h⟩
    exact ⟨b,hb,fun x hx => ((h x).1 hx).1,fun i => (h i.val).trans
      ⟨fun h => (test i).1 h.2,fun h => ⟨i.property,(test i).2 h⟩⟩⟩
  · rintro ⟨b,hb,subB,h⟩
    exact ⟨b,hb,fun x => ⟨fun hx => ⟨subB x hx,(test ⟨x,subB x hx⟩).2 ((h ⟨x,subB x hx⟩).1 hx)⟩,
      fun ⟨hx,he⟩ => (h ⟨x,hx⟩).2 ((test ⟨x,hx⟩).1 he)⟩⟩

variable (C : Certificate R M K U)
local notation "BC" => sourceClosure R M K (actual_internal_rank_bounds R M)
local notation "UF" => measure R M C.proper
local notation "Src" => InternalUltrapower BC UF
local notation "Tgt" => Subtype (FiniteRowTransfer.Range R K U)

def repCollapse (f : Representative R M K) : Tgt :=
  let h := value_exists R M C (repCode_owned R M f)
  ⟨h.choose,value_in_range R M h.choose_spec⟩

theorem repCollapse_value (f : Representative R M K) :
    Value R M K U (repCode R M f) (repCollapse R M C f).val :=
  (value_exists R M C (repCode_owned R M f)).choose_spec

theorem repCollapse_eq (f g : Representative R M K) :
    (repCollapse R M C f = repCollapse R M C g) ↔ (UF).Large (agree f g) := by
  exact (⟨congrArg Subtype.val,Subtype.ext⟩ :
    (repCollapse R M C f = repCollapse R M C g) ↔
      (repCollapse R M C f).val = (repCollapse R M C g).val).trans
    (((C.compatible _ _ _ _ (repCollapse_value R M C f) (repCollapse_value R M C g)).1.symm).trans
      (compare_trace R M false f g))

theorem repCollapse_mem (f g : Representative R M K) :
    R (repCollapse R M C f).val (repCollapse R M C g).val ↔ (UF).Large (related R f g) :=
  ((C.compatible _ _ _ _ (repCollapse_value R M C f) (repCollapse_value R M C g)).2.symm).trans
    (compare_trace R M true f g)

def collapseMap : Src → Tgt :=
  Quotient.lift (repCollapse R M C) (fun f g h => (repCollapse_eq R M C f g).2 h)

theorem collapseMap_bijective : Function.Bijective (collapseMap R M C) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y (fun f g e => ?_)
    exact Quotient.sound ((repCollapse_eq R M C f g).1 e)
  · intro y
    obtain ⟨g,hg⟩ := range_has_rep R M C.proper.1.1 y.property
    obtain ⟨f,hf⟩ := owned_is_repCode R M (value_owned R M hg)
    refine ⟨InternalLos.classOf BC UF f,Subtype.ext ?_⟩
    exact value_unique R M C (repCollapse_value R M C f) (hf.symm ▸ hg)

theorem collapseMap_mem (x y : Src) :
    FiniteRowTransfer.On R (collapseMap R M C x) (collapseMap R M C y) ↔ ultraMem BC UF x y :=
  Quotient.inductionOn₂ x y (fun f g => repCollapse_mem R M C f g)

theorem collapseMap_diagonal (a : A) :
    collapseMap R M C (InternalLos.classOf BC UF (IFun.constant (data R M K) a)) = diagonalMap R M C a := by
  let f := IFun.constant (data R M K) a
  have hConst : Constant R M K a (repCode R M f) := fun i hi =>
    (repCode_edge R M f ⟨i,hi⟩ a).2 rfl
  exact (Subtype.ext ((diagonalMap_exact R M C a _).1 ⟨_,hConst,repCollapse_value R M C f⟩)).symm

theorem diagonal_elementary_native {n} (φ : Formula n) (ρ : Fin n → A) :
    realize (FiniteRowTransfer.On R) φ (diagonalMap R M C ∘ ρ) ↔ realize R φ ρ := by
  have hE := realize_of_bijective_mem_map (collapseMap R M C)
    (collapseMap_bijective R M C) (collapseMap_mem R M C) φ
    (fun i => InternalLos.classOf BC UF (IFun.constant (data R M K) (ρ i)))
  have h : (fun i => collapseMap R M C (InternalLos.classOf BC UF (IFun.constant (data R M K) (ρ i)))) =
      diagonalMap R M C ∘ ρ := funext (fun i => collapseMap_diagonal R M C (ρ i))
  rw [←h]
  exact hE.trans (diagonal_elementary BC UF (literal_uChoice R M C) (InternalOmega.zero R M) φ ρ)

theorem diagonal_preserves_native :
    FiniteRowTransfer.Preserves R (FiniteRowTransfer.On R) (diagonalMap R M C) :=
  FiniteRowTransfer.of_elementary (fun φ ρ => (diagonal_elementary_native R M C φ ρ).symm)

#print axioms literal_uChoice
#print axioms collapseMap_bijective
#print axioms diagonal_elementary_native
end
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableCandidate
