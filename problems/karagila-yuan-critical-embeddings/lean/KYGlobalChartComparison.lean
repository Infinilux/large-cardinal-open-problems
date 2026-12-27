import KYGlobalUltrapowerSentence

/-! Comparison with a supplied genuine global collapse, using only
its equality/membership agreement on owned graphs and the bounded
representative argument for predecessors. The proof works for every
certified chart, not merely a chosen chart. -/

namespace KYGroundModel.GlobalChartComparison

open GroundDischarge GroundHS GroundOrbit CriticalSentenceParts UltrapowerSentence
  GlobalUltrapowerSentence KaragilaYuan.InternalLos
open scoped Classical
noncomputable section
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
variable {K U : GroundType C}

structure AmbientValues (K U : GroundType C) where
  value : Representative C K → ZFSet.{u}
  equality : ∀ f g, LargeComparison C false K U f.val g.val ↔ value f=value g
  membership : ∀ f g, LargeComparison C true K U f.val g.val ↔ value f∈value g
  predecessor_bound : ∀ t : GroundType C, t.val.IsTransitive →
    ∀ g : Representative C K, GraphFunction g.val.val K.val t.val →
      ∀ z∈value g, ∃ f : Representative C K, GraphFunction f.val.val K.val t.val ∧ value f=z


structure Shape (K U t B Q R : GroundType C) : Prop where
  carrier : t.val.IsTransitive
  pool : ∀ f : GroundType C, f.val∈B.val ↔ GraphFunction f.val K.val t.val
  quotient : ∀ q : GroundType C, q.val∈Q.val ↔ ∃ f : GroundType C, f.val∈B.val ∧
    ClassOf C K U B q f
  relation : QuotientRelation C K U Q R

theorem shapeOfChart {t B Q R F T : GroundType C} (H : Chart C K U t B Q R F T) :
    Shape C K U t B Q R :=
  ⟨H.carrier,H.pool,H.quotient,H.relation⟩


variable (A : AmbientValues C K U) (hU : K.val∈U.val)
variable {t B Q R F T : GroundType C} (H : Shape C K U t B Q R)

abbrev Node (Q : GroundType C) := {q : GroundType C // q.val∈Q.val}

def chosenRep (q : Node C Q) : Representative C K := by
  let e := (H.quotient q.val).mp q.property
  exact ⟨Classical.choose e,⟨t,(H.pool _).mp (Classical.choose_spec e).1⟩⟩

theorem chosenRep_in_pool (q : Node C Q) : (chosenRep C H q).val.val∈B.val :=
  (Classical.choose_spec ((H.quotient q.val).mp q.property)).1

theorem chosenRep_class (q : Node C Q) :
    ClassOf C K U B q.val (chosenRep C H q).val :=
  (Classical.choose_spec ((H.quotient q.val).mp q.property)).2

def qValue (q : Node C Q) : ZFSet.{u} :=
  A.value (chosenRep C H q)

theorem mem_class_value (q : Node C Q) (f : Representative C K) (hf : f.val.val∈q.val.val) :
    A.value f=qValue C A H q :=
  (A.equality f (chosenRep C H q)).mp (((chosenRep_class C H q) f.val).mp hf).2

include hU in
theorem chosenRep_mem_class (q : Node C Q) :
    (chosenRep C H q).val.val∈q.val.val :=
  ((chosenRep_class C H q) _).mpr
    ⟨chosenRep_in_pool C H q,large_eq_refl C hU (chosenRep C H q).property⟩

theorem qValue_injective : Function.Injective (qValue C A H) := by
  intro q r he
  apply Subtype.ext
  apply Subtype.ext
  ext f
  have sub (q r : Node C Q) (he : qValue C A H q=qValue C A H r)
      (hf : f∈q.val.val) : f∈r.val.val := by
    let f' : GroundType C := ⟨f,C.transitive hf q.val.property⟩
    have hB := (((chosenRep_class C H q) f').mp hf).1
    let r' : Representative C K := ⟨f',⟨t,(H.pool f').mp hB⟩⟩
    have eq := (mem_class_value C A H q r' hf).trans he
    exact ((chosenRep_class C H r) f').mpr
      ⟨hB,(A.equality r' (chosenRep C H r)).mpr eq⟩
  exact ⟨sub q r he,sub r q he.symm⟩

include M hU in
theorem qValue_edge (q r : Node C Q) :
    ZFSet.pair q.val.val r.val.val∈R.val ↔ qValue C A H q∈qValue C A H r := by
  let p : GroundType C := ⟨_,rawPair_ground C M q.val.property r.val.property⟩
  change p.val∈R.val ↔ _
  rw [H.relation]
  constructor
  · rintro ⟨q',_,r',_,he,f,hf,g,hg,hm⟩
    obtain ⟨hq,hr⟩ := ZFSet.pair_injective he
    have hf' : f.val∈q.val.val := hq.symm ▸ hf
    have hg' : g.val∈r.val.val := hr.symm ▸ hg
    let fi : Representative C K := ⟨f,⟨t,(H.pool f).mp (((chosenRep_class C H q) f).mp hf').1⟩⟩
    let gi : Representative C K := ⟨g,⟨t,(H.pool g).mp (((chosenRep_class C H r) g).mp hg').1⟩⟩
    rw [←mem_class_value C A H q fi hf',←mem_class_value C A H r gi hg']
    exact (A.membership fi gi).mp hm
  · intro h
    exact ⟨q.val,q.property,r.val,r.property,rfl,(chosenRep C H q).val,
      chosenRep_mem_class C hU H q,(chosenRep C H r).val,chosenRep_mem_class C hU H r,
      (A.membership _ _).mpr h⟩

include M hU in
theorem qValue_downwards (q : Node C Q) (z : ZFSet.{u}) (hz : z∈qValue C A H q) :
    ∃ r : Node C Q, qValue C A H r=z := by
  obtain ⟨f,hf,he⟩ := A.predecessor_bound t H.carrier (chosenRep C H q)
    ((H.pool _).mp (chosenRep_in_pool C H q)) z hz
  have hB := (H.pool f.val).mpr hf
  obtain ⟨r,hr⟩ := exists_class C M K U B f.val
  let r' : Node C Q := ⟨r,(H.quotient r).mpr ⟨f.val,hB,hr⟩⟩
  have hm : f.val.val∈r.val := (hr f.val).mpr ⟨hB,large_eq_refl C hU f.property⟩
  exact ⟨r',(mem_class_value C A H r' f hm).symm.trans he⟩

variable (J : Collapse C F Q T R)

def internalValue (q : Node C Q) : GroundType C := by
  let e := J.graph.total q.val.val q.property
  exact ⟨Classical.choose e,C.transitive (Classical.choose_spec e).1 T.property⟩

theorem internalValue_mem (q : Node C Q) : (internalValue C J q).val∈T.val :=
  (Classical.choose_spec (J.graph.total q.val.val q.property)).1

theorem internalValue_graph (q : Node C Q) :
    ZFSet.pair q.val.val (internalValue C J q).val∈F.val :=
  (Classical.choose_spec (J.graph.total q.val.val q.property)).2

theorem internalValue_rec (q : Node C Q) (z : ZFSet.{u}) :
    z∈(internalValue C J q).val ↔
      ∃ r : Node C Q, ZFSet.pair r.val.val q.val.val∈R.val ∧ (internalValue C J r).val=z := by
  constructor
  · intro hz
    have hzT := J.transitive _ (internalValue_mem C J q) hz
    let z' : GroundType C := ⟨z,C.transitive hzT T.property⟩
    obtain ⟨r,hr,he⟩ := J.onto z' hzT
    let rr : Node C Q := ⟨r,hr⟩
    have hE := J.graph.single _ _ _ (internalValue_graph C J rr) he
    refine ⟨rr,?_,hE⟩
    exact (J.iso r hr q.val q.property z' hzT (internalValue C J q)
      (internalValue_mem C J q) ⟨he,internalValue_graph C J q⟩).mpr hz
  · rintro ⟨r,hr,rfl⟩
    exact (J.iso r.val r.property q.val q.property
      (internalValue C J r) (internalValue_mem C J r) (internalValue C J q)
      (internalValue_mem C J q) ⟨internalValue_graph C J r,internalValue_graph C J q⟩).mp hr

include M hU in
theorem qValue_rec (q : Node C Q) (z : ZFSet.{u}) :
    z∈qValue C A H q ↔ ∃ r : Node C Q,
      ZFSet.pair r.val.val q.val.val∈R.val ∧ qValue C A H r=z := by
  constructor
  · intro hz
    obtain ⟨r,he⟩ := qValue_downwards C M A hU H q z hz
    exact ⟨r,(qValue_edge C M A hU H r q).mpr (he.symm ▸ hz),he⟩
  · rintro ⟨r,he,rfl⟩
    exact (qValue_edge C M A hU H r q).mp he

include M hU in
theorem internalValue_eq_ambient (q : Node C Q) : (internalValue C J q).val=qValue C A H q := by
  induction q using (collapse_wellFounded C J).induction with
  | h q ih =>
    ext z
    rw [internalValue_rec C J,qValue_rec C M A hU H]
    apply exists_congr
    intro r
    exact and_congr_right (fun h => by rw [ih r h])

include M hU in
theorem chart_value_exact {f : Representative C K} {y : GroundType C}
    (Hc : Chart C K U t B Q R F T) (h : Represents C Q F f.val y) : y.val=A.value f := by
  let H := shapeOfChart C Hc
  let J := Hc.collapse
  obtain ⟨q,hq,hf,hy⟩ := h
  let q' : Node C Q := ⟨q,hq⟩
  have he := J.graph.single _ _ _ hy (internalValue_graph C J q')
  exact he.trans ((internalValue_eq_ambient C M A hU H J q').trans
    (mem_class_value C A H q' f hf).symm)

include M A hU in
theorem compatible_of_ambient : Compatible C K U := by
  intro f g x y fx gy
  let fi : Representative C K := ⟨f,value_owned C fx⟩
  let gi : Representative C K := ⟨g,value_owned C gy⟩
  obtain ⟨t₁,B₁,Q₁,R₁,F₁,T₁,h₁,v₁⟩ := fx
  obtain ⟨t₂,B₂,Q₂,R₂,F₂,T₂,h₂,v₂⟩ := gy
  have hx := chart_value_exact C M A hU h₁ (f:=fi) v₁
  have hy := chart_value_exact C M A hU h₂ (f:=gi) v₂
  exact ⟨(A.equality fi gi).trans ⟨fun h => Subtype.ext (hx.trans (h.trans hy.symm)),
    fun h => hx.symm.trans ((congrArg Subtype.val h).trans hy)⟩,
    (A.membership fi gi).trans (by rw [hx,hy])⟩

#print axioms KYGroundModel.GlobalChartComparison.compatible_of_ambient

end
end KYGroundModel.GlobalChartComparison
