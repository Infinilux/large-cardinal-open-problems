import KYUltrapowerSentence

/-! A single pure-membership sentence for the internal partial-choice
property used by Łoś. There is no schema indexed by predicates here:
internally coded relations are first-order quantified as sets. -/

namespace KYGroundModel.UltrapowerChoiceSentence

open GroundDischarge GroundHS CriticalSentenceParts UltrapowerSentence
  KaragilaYuan.InternalLos
open scoped Classical
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

def relationTotalAt {n} (K R : Fin n) : Formula n :=
  boundedAll K (.ex (pairMemAt R.succ.succ 1 0))

def partialChoiceAt {n} (U R : Fin n) : Formula n :=
  boundedEx U (.ex (.ex (.and (arrowAt 0 2 1) (subsetAt 0 R.succ.succ.succ))))

def choiceAt {n} (K U : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (relationTotalAt K.succ 0) (partialChoiceAt U.succ 0))

def RelationalChoice (K U : GroundType C) : Prop :=
  ∀ R : GroundType C, (∀ i : GroundType C, i.val∈K.val → ∃ x : GroundType C,
    ZFSet.pair i.val x.val∈R.val) →
    ∃ A : GroundType C, A.val∈U.val ∧ ∃ T f : GroundType C,
      GraphFunction f.val A.val T.val ∧ f.val⊆R.val

include M in
theorem realize_choiceAt {n} (K U : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (choiceAt K U) ρ ↔ RelationalChoice C (ρ K) (ρ U) := by
  simp only [choiceAt,relationTotalAt,partialChoiceAt,RelationalChoice,
    realize_boundedAll C,realize_boundedEx C,realize_arrowAt C M,realize_pairMemAt C M,
    realize_subsetAt C,Axioms.realize_all,Axioms.realize_imp,realize]
  rfl

/-- Every internally coded relation has the partial graph required by
the abstract Łoś engine, using only the literal certificate plus normal
measure properness. Extra raw nonpair elements in the input relation
code are harmless. -/
theorem partial_choice_for_coded_relation {K U : GroundType C}
    (hU : NormalOn C K U) (hC : RelationalChoice C K U)
    (R : GroundType C) (ht : ∀ i : GroundType C, i.val∈K.val → ∃ x : GroundType C,
      ZFSet.pair i.val x.val∈R.val) :
    ∃ A f : GroundType C, A.val∈U.val ∧ A.val⊆K.val ∧
      (∀ i : GroundType C, i.val∈A.val → ∃ x : GroundType C,
        ZFSet.pair i.val x.val∈f.val ∧ ∀ y : GroundType C,
          ZFSet.pair i.val y.val∈f.val → y=x) ∧
      ∀ i x : GroundType C, ZFSet.pair i.val x.val∈f.val →
        i.val∈A.val ∧ ZFSet.pair i.val x.val∈R.val := by
  obtain ⟨A,hA,T,f,hf,hsub⟩ := hC R ht
  refine ⟨A,f,hA,(hU.proper.2 A hA).1,?_,?_⟩
  · intro i hi
    obtain ⟨x,hx,hp⟩ := hf.total i.val hi
    exact ⟨⟨x,C.transitive hx T.property⟩,hp,fun y hy =>
      Subtype.ext (hf.single _ _ _ hy hp)⟩
  · intro i x hp
    obtain ⟨a,ha,b,_,he⟩ := hf.entries _ hp
    exact ⟨(ZFSet.pair_injective he).1.symm ▸ ha,hsub hp⟩

#print axioms KYGroundModel.UltrapowerChoiceSentence.realize_choiceAt
#print axioms KYGroundModel.UltrapowerChoiceSentence.partial_choice_for_coded_relation


abbrev Index (K : GroundType C) := {i : GroundType C // i.val∈K.val}

def SetTrace {K : GroundType C} (A : GroundType C) (i : Index C K) : Prop :=
  i.val.val∈A.val

def GraphTrace {K : GroundType C} (g : GroundType C) (i : Index C K) (x : GroundType C) : Prop :=
  ZFSet.pair i.val.val x.val∈g.val

/-- Only graph and set coding are assumptions. Closure is already
supplied by InternalData and no choice assumption occurs here. -/
structure TracePresentation {K : GroundType C} (U : GroundType C)
    (D : InternalData (Index C K) (GroundType C)) (U₀ : InternalU D) : Prop where
  setCode : ∀ A : GroundType C, A.val⊆K.val → D.SetOK (SetTrace C A)
  graphCode : ∀ g : GroundType C, D.GraphOK (GraphTrace C g)
  graphDecode : ∀ R : Index C K → GroundType C → Prop, D.GraphOK R →
    ∃ r : GroundType C, ∀ i x, GraphTrace C r i x ↔ R i x
  measure : ∀ A : GroundType C, A.val∈U.val → U₀.Large (SetTrace C A)

/-- Exact derivation of the abstract Łoś engine's U-choice input from
the realized pure formula and the literal coding interface, not another
proof assuming UChoice. -/
theorem uChoice_of_relationalChoice {K U : GroundType C}
    {D : InternalData (Index C K) (GroundType C)} {U₀ : InternalU D}
    (hp : TracePresentation C U D U₀) (hU : NormalOn C K U)
    (h : RelationalChoice C K U) : UChoice U₀ := by
  intro R hR ht
  obtain ⟨r,hr⟩ := hp.graphDecode R hR
  have ht' (i : GroundType C) (hi : i.val∈K.val) : ∃ x : GroundType C,
      ZFSet.pair i.val x.val∈r.val := by
    obtain ⟨x,hx⟩ := ht ⟨i,hi⟩
    exact ⟨x,(hr ⟨i,hi⟩ x).mpr hx⟩
  obtain ⟨A,f,hA,hsub,huniq,hmem⟩ := partial_choice_for_coded_relation C hU h r ht'
  refine ⟨SetTrace C A,GraphTrace C f,hp.setCode A hsub,hp.measure A hA,hp.graphCode f,?_,?_⟩
  · intro i hi
    exact huniq i.val hi
  · intro i x hx
    exact ⟨(hmem i.val x hx).1,(hr i x).mp (hmem i.val x hx).2⟩

include M in
theorem uChoice_of_realizeChoiceAt {n} (K U : Fin n) (ρ : Fin n → GroundType C)
    {D : InternalData (Index C (ρ K)) (GroundType C)} {U₀ : InternalU D}
    (hp : TracePresentation C (ρ U) D U₀)
    (hU : realize GroundMem (normalMeasureAt K U) ρ)
    (h : realize GroundMem (choiceAt K U) ρ) : UChoice U₀ :=
  uChoice_of_relationalChoice C hp ((realize_normalMeasureAt C M K U ρ).mp hU)
    ((realize_choiceAt C M K U ρ).mp h)

#print axioms KYGroundModel.UltrapowerChoiceSentence.uChoice_of_realizeChoiceAt

end KYGroundModel.UltrapowerChoiceSentence
