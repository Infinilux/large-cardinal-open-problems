import KYPriorRepresentativeFamily

/-! A genuine prior-owned map from the literal internally coded
function pool K → B onto the actual image set j(B). The domain is
the prior set of graphs, not an ambient function type. -/
namespace KYGroundModel.ActualPriorGroundCollapse

open Set
open GroundDischarge GroundHS GroundOrbit GroundRelationRecursion
open KaragilaYuan.InternalLos
open PriorGroundUltrapower PriorEastonTransport
open UltrapowerSentence (NormalOn)
open CriticalSentenceParts (GraphFunction)
open WBaseClosure (modelSep)
open scoped Classical

universe u
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C}
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
    (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

local notation "J" => j M AC hΩ hΩK hU
local notation "c" => collapse (M:=M) AC hΩ hΩK hU

private theorem widen_graph_codomain {f A B D : ZFSet.{u}}
    (h : GraphFunction f A B) (sub : B ⊆ D) : GraphFunction f A D :=
  ⟨fun x hx => let ⟨y,hy,hf⟩ := h.total x hx; ⟨y,sub hy,hf⟩,
    fun p hp => let ⟨x,hx,y,hy,he⟩ := h.entries p hp; ⟨x,hx,y,sub hy,he⟩, h.single⟩

private theorem decodeGraph_codomain_irrel {f B D : GroundType C}
    (hB : GraphFunction f.val K.val B.val) (hD : GraphFunction f.val K.val D.val) :
    decodeGraph (M:=M) hB = decodeGraph (M:=M) hD := by
  apply Subtype.ext
  funext i
  exact (decodeGraph_read (M:=M) hD i _).mp ((decodeGraph_read (M:=M) hB i _).mpr rfl)

private theorem prior_function_value_in_image (B f : GroundType C)
    (hf : GraphFunction f.val K.val B.val) : (c) (cls hU (decodeGraph (M:=M) hf)) ∈ ((J) B).val := by
  let g := decodeGraph (M:=M) hf
  let b := IFun.constant (data C M K) B
  have he : related GroundMem g b = (fun _ => True) := by
    funext i
    apply propext
    constructor
    · intro _
      trivial
    · intro _
      exact decodeGraph_in_bound hf i
  have hm : reducedMem (M:=M) (measure M hU) (cls hU g) (cls hU b) := by
    apply (mem_cls hU g b).mpr
    rw [he,trace_whole]
    exact hU.proper.1
  exact (collapse_mem AC hΩ hΩK hU (cls hU g) (cls hU b)).mpr hm

/-- Any actual member of j(B) has a prior-owned representative graph
that takes values in B everywhere. The original function only takes
values there on a large set; the actual prior truncation makes it
total into B without changing its reduced class. -/
theorem prior_image_member_has_bounded_graph (B d : GroundType C) (hd : d.val ∈ B.val)
    {y : ZFSet.{u}} (hy : y ∈ ((J) B).val) :
    ∃ f : GroundType C, ∃ hf : GraphFunction f.val K.val B.val,
      (c) (cls hU (decodeGraph hf)) = y := by
  let b := IFun.constant (data C M K) B
  have hy' : y ∈ (c) (cls hU b) := hy
  obtain ⟨x,hx,he⟩ := (mem_priorCollapse_iff AC hΩ hΩK hU (cls hU b) y).mp hy'
  obtain ⟨g,hg⟩ := cls_surjective (M:=M) hU x
  obtain ⟨f,hf,hFix⟩ := truncate g B d hd
  have hlarge := (mem_cls hU g b).mp (hg.symm ▸ hx)
  have heq : cls hU (decodeGraph (M:=M) hf) = cls hU g := by
    apply (cls_eq_iff hU _ _).mpr
    exact (internalMeasure (M:=M) (measure M hU)).upwards
      ((baseClosure (M:=M)).relatedOK g b)
      ((baseClosure (M:=M)).agreeOK (decodeGraph hf) g)
      (fun i hi => hFix i hi) hlarge
  exact ⟨f,hf,(congrArg (c) (heq.trans hg)).trans he⟩

set_option maxHeartbeats 1300000 in
/-- A single prior bounded collapse table, trimmed by the true prior
function pool and the actual image j(B), gives an internally coded
surjection from that pool. No enumeration or cardinal bound has
been assumed to produce this map. -/
theorem prior_function_space_surjects_image (B d : GroundType C) (hd : d.val ∈ B.val) :
    ∃ E F : GroundType C,
      (∀ f : GroundType C, f.val ∈ E.val ↔ GraphFunction f.val K.val B.val) ∧
      GraphFunction F.val E.val ((J) B).val ∧
      (∀ y ∈ ((J) B).val, ∃ f ∈ E.val, ZFSet.pair f y ∈ F.val) ∧
      ∀ (f v : GroundType C) (hf : GraphFunction f.val K.val B.val),
        ZFSet.pair f.val v.val ∈ F.val ↔ (c) (cls hU (decodeGraph hf)) = v.val := by
  obtain ⟨E,hE⟩ := ActualBoundedGroundUltrapower.pool C M K B
  obtain ⟨T,hT⟩ := GroundRank.exists_least_ground_transitive C M B
  have sub : B.val ⊆ T.val := hT.2.1.subset_of_mem hT.1
  obtain ⟨E',R,G,hE',hR,hG,hWF⟩ :=
    ActualBoundedGroundUltrapower.actual_bounded_rank C M AC Ω K U T hΩ hΩK hU
  let jB : GroundType C := ⟨((J) B).val,lifted_ground_subset_prior (M:=M) AC hΩ hΩK hU ((J) B).property⟩
  let prod : GroundType C := ⟨ZFSet.prod E.val jB.val,prod_ground C M E.property jB.property⟩
  obtain ⟨F,hF⟩ := modelSep (n:=1) C M (.mem 0 1) (fun _ => G) prod
  have spec (f v : GroundType C) : ZFSet.pair f.val v.val ∈ F.val ↔
      (f.val ∈ E.val ∧ v.val ∈ jB.val) ∧ Edge C G f v := by
    let pair : GroundType C := ⟨_,rawPair_ground C M f.property v.property⟩
    exact (hF pair).trans (ZFSet.pair_mem_prod.and Iff.rfl)
  have value (f v : GroundType C) (hf : GraphFunction f.val K.val B.val) (hv : Edge C G f v) :
      (c) (cls hU (decodeGraph (M:=M) hf)) = v.val := by
    have hw := widen_graph_codomain hf sub
    have hc := bounded_prior_table_value (M:=M) AC hΩ hΩK hU T d E' R G (sub hd)
      hT.2.1 hE' hR hG hWF f v ((hE' f).mpr hw) hv
    exact (congrArg (fun u => (c) (cls hU u)) (decodeGraph_codomain_irrel hf hw)).trans hc
  have pick (f : GroundType C) (hf : GraphFunction f.val K.val B.val) :
      ∃ v : GroundType C, v.val ∈ jB.val ∧ Edge C G f v ∧ (c) (cls hU (decodeGraph hf)) = v.val := by
    obtain ⟨v,hv⟩ := hG.total f ((hE' f).mpr (widen_graph_codomain hf sub))
    have eq := value f v hf hv
    exact ⟨v,eq ▸ prior_function_value_in_image AC hΩ hΩK hU B f hf,hv,eq⟩
  have exactEdges (f v : GroundType C) (hf : GraphFunction f.val K.val B.val) :
      ZFSet.pair f.val v.val ∈ F.val ↔ (c) (cls hU (decodeGraph (M:=M) hf)) = v.val := by
    constructor
    · intro hv
      exact value f v hf ((spec f v).mp hv).2
    · intro he
      obtain ⟨v',hv',edge,eq⟩ := pick f hf
      have eq' : v' = v := Subtype.ext (eq.symm.trans he)
      exact eq' ▸ (spec f v').mpr ⟨⟨(hE f).mpr hf,hv'⟩,edge⟩
  refine ⟨E,F,hE,⟨?_,?_,?_⟩,?_,exactEdges⟩
  · intro f hf
    let f' : GroundType C := ⟨f,C.transitive hf E.property⟩
    have h := (hE f').mp hf
    obtain ⟨v,hv,edge,eq⟩ := pick f' h
    exact ⟨v.val,hv,(exactEdges f' v h).mpr eq⟩
  · intro p hp
    let p' : GroundType C := ⟨p,C.transitive hp F.property⟩
    exact ZFSet.mem_prod.mp ((hF p').mp hp).1
  · intro f v w hv hw
    have hpf := pair_components_ground C F.property hv
    have hpw := pair_components_ground C F.property hw
    let f' : GroundType C := ⟨f,hpf.1⟩
    let v' : GroundType C := ⟨v,hpf.2⟩
    let w' : GroundType C := ⟨w,hpw.2⟩
    have hf := (hE f').mp ((spec f' v').mp hv).1.1
    exact ((exactEdges f' v' hf).mp hv).symm.trans ((exactEdges f' w' hf).mp hw)
  · intro y hy
    obtain ⟨f,hf,eq⟩ := prior_image_member_has_bounded_graph (M:=M) AC hΩ hΩK hU B d hd hy
    let y' : GroundType C := ⟨y,C.transitive hy jB.property⟩
    exact ⟨f.val,(hE f).mpr hf,(exactEdges f y' hf).mpr eq⟩

#print axioms prior_image_member_has_bounded_graph
#print axioms prior_function_space_surjects_image
end KYGroundModel.ActualPriorGroundCollapse
