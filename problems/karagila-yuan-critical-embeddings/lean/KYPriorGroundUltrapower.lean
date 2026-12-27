import KYWBaseClosure

set_option maxHeartbeats 350000
set_option Elab.async false

/-! The ground ultrapower uses only set-coded functions in the supplied prior
transitive model. No external sequence-closure or ambient representatives. -/
namespace KYGroundModel.PriorGroundUltrapower

open KYForcingNames GroundDischarge GroundHS GroundCollection
open KaragilaYuan.InternalLos
open KYGroundModel.WBaseClosure
open scoped Classical

universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

abbrev Index (K : GroundType C) := {i : ZFSet.{u} // i ∈ K.val}

def idx (K : GroundType C) (i : Index C K) : GroundType C :=
  ⟨i.val, C.transitive i.property K.property⟩

def SetCode (K : GroundType C) (S : Index C K → Prop) : Prop :=
  ∃ A : GroundType C, S = fun i => i.val ∈ A.val

def GraphCode (K : GroundType C) (R : Index C K → GroundType C → Prop) : Prop :=
  ∃ B : GroundType C, R = fun i y => ZFSet.pair i.val y.val ∈ B.val

include M in
theorem codeCut {K A : GroundType C} :
    ZFSet.sep (fun z => z ∈ A.val) K.val ∈ C.ground :=
  GroundDischarge.sep_ground_of_definable C M K.property
    ⟨1,.mem 0 1,(fun _ => A),fun _ _ => Iff.rfl⟩

/-- Internal index subsets and graphs are traces of actual sets in C. All
index elements occur, so there is a unique subset of K representing a trace. -/
def data (K : GroundType C) : InternalData (Index C K) (GroundType C) where
  SetOK := SetCode C K
  GraphOK := GraphCode C K
  wholeOK := ⟨K, funext (fun i => propext ⟨fun _ => i.property, fun _ => trivial⟩)⟩
  emptyOK :=
    ⟨⟨∅,empty_ground C M⟩, funext (fun i => propext ⟨False.elim,ZFSet.notMem_empty _⟩)⟩
  interOK := by
    rintro S T ⟨A,hA⟩ ⟨B,hB⟩
    have hc := GroundDischarge.sep_ground_of_definable C M K.property
      (R := fun z => z ∈ A.val ∧ z ∈ B.val)
      ⟨2,.and (.mem 0 1) (.mem 0 2),![A,B],fun _ _ => Iff.rfl⟩
    refine ⟨⟨_,hc⟩,?_⟩
    rw [hA,hB]
    funext i
    apply propext
    change (i.val ∈ A.val ∧ i.val ∈ B.val) ↔
      i.val ∈ ZFSet.sep (fun z => z ∈ A.val ∧ z ∈ B.val) K.val
    rw [ZFSet.mem_sep]
    exact ⟨fun h => ⟨i.property,h⟩,And.right⟩
  complOK := by
    rintro S ⟨A,hA⟩
    have hc := GroundDischarge.sep_ground_of_definable C M K.property
      (R := fun z => z ∉ A.val) ⟨1,.not (.mem 0 1),(fun _ => A),fun _ _ => Iff.rfl⟩
    refine ⟨⟨_,hc⟩,?_⟩
    rw [hA]
    funext i
    apply propext
    change i.val ∉ A.val ↔ i.val ∈ ZFSet.sep (fun z => z ∉ A.val) K.val
    rw [ZFSet.mem_sep]
    exact ⟨fun h => ⟨i.property,h⟩,And.right⟩
  constantOnOK := by
    rintro S ⟨A,hA⟩ a
    let B : GroundType C := ⟨_,codeCut C M (K:=K) (A:=A)⟩
    have hp := prod_ground C M B.property (singleton_ground C M a.property)
    refine ⟨⟨_,hp⟩,?_⟩
    rw [hA]
    funext i y
    apply propext
    change (i.val ∈ A.val ∧ y = a) ↔
      ZFSet.pair i.val y.val ∈ ZFSet.prod B.val ({a.val} : ZFSet.{u})
    rw [ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨hi,rfl⟩
      exact ⟨ZFSet.mem_sep.2 ⟨i.property,hi⟩,ZFSet.mem_singleton.2 rfl⟩
    · rintro ⟨hi,hy⟩
      exact ⟨(ZFSet.mem_sep.1 hi).2,Subtype.ext (ZFSet.mem_singleton.1 hy)⟩
  unionGraphOK := by
    rintro R S ⟨A,hA⟩ ⟨B,hB⟩
    have hU := sUnion_ground C M (pair_ground C M A.property B.property)
    refine ⟨⟨_,hU⟩,?_⟩
    rw [hA,hB]
    funext i y
    apply propext
    change (_ ∈ A.val ∨ _ ∈ B.val) ↔
      ZFSet.pair i.val y.val ∈ ZFSet.sUnion ({A.val,B.val} : ZFSet.{u})
    constructor
    · rintro (ha|hb)
      · exact ZFSet.mem_sUnion.2 ⟨A.val,ZFSet.mem_pair.2 (.inl rfl),ha⟩
      · exact ZFSet.mem_sUnion.2 ⟨B.val,ZFSet.mem_pair.2 (.inr rfl),hb⟩
    · intro h
      obtain ⟨b,hb,hm⟩ := ZFSet.mem_sUnion.1 h
      rcases ZFSet.mem_pair.1 hb with rfl|rfl
      · exact .inl hm
      · exact .inr hm

variable {C} {M} {K : GroundType C}

abbrev CodedFunction := IFun (data C M K)

theorem graph_reads {n} (env : Fin n → CodedFunction (C:=C) (M:=M) (K:=K)) :
    ∃ gs : Fin n → GroundType C, ∀ j i y,
      ZFSet.pair i.val y.val ∈ (gs j).val ↔ y = (env j).val i := by
  choose gs hg using fun j => (env j).property
  exact ⟨gs,fun j i y => (Iff.of_eq (congrFun (congrFun (hg j) i) y)).symm⟩

theorem separation {n} (φ : Formula n) (env : Fin n → CodedFunction (C:=C) (M:=M) (K:=K)) :
    (data C M K).SetOK (evSet GroundMem φ env) := by
  obtain ⟨gs,hgs⟩ := graph_reads env
  obtain ⟨A,hA⟩ := modelSep (n:=n) C M (traceF φ) gs K
  refine ⟨A,?_⟩
  funext i
  apply propext
  let a := idx C K i
  have h := traceAt_correct C M φ 0 Fin.succ (extend a gs) (atIndex env i)
    (fun j y => hgs j i y)
  exact ⟨fun hp => (hA a).2 ⟨i.property,h.2 hp⟩,fun ha => h.1 ((hA a).1 ha).2⟩

theorem collection {n} (φ : Formula (n+1))
    (env : Fin n → CodedFunction (C:=C) (M:=M) (K:=K)) :
    ∃ R : Index C K → GroundType C → Prop, (data C M K).GraphOK R ∧
      (∀ i, ∃ x, R i x) ∧
      ∀ i x, R i x → evSet GroundMem (.ex φ) env i →
        realize GroundMem φ (extend x (atIndex env i)) := by
  obtain ⟨gs,hgs⟩ := graph_reads env
  let a₀ : GroundType C := ⟨∅,empty_ground C M⟩
  obtain ⟨B,hB⟩ := ranked_collection C M (witnessF φ) gs K
  have hBplus : ZFSet.sUnion ({B.val,{a₀.val}} : ZFSet.{u}) ∈ C.ground :=
    sUnion_ground C M (pair_ground C M B.property (singleton_ground C M a₀.property))
  let Bplus : GroundType C := ⟨_,hBplus⟩
  have hVa : a₀.val ∈ Bplus.val := by
    change a₀.val ∈ ZFSet.sUnion ({B.val,{a₀.val}} : ZFSet.{u})
    exact ZFSet.mem_sUnion.2 ⟨{a₀.val},ZFSet.mem_pair.2 (.inr rfl),ZFSet.mem_singleton.2 rfl⟩
  have hVB (x : GroundType C) (hx : x.val ∈ B.val) : x.val ∈ Bplus.val := by
    change x.val ∈ ZFSet.sUnion ({B.val,{a₀.val}} : ZFSet.{u})
    exact ZFSet.mem_sUnion.2 ⟨B.val,ZFSet.mem_pair.2 (.inl rfl),hx⟩
  let bound : GroundType C := ⟨ZFSet.prod K.val Bplus.val,prod_ground C M K.property Bplus.property⟩
  let props : Fin (n+1) → GroundType C := extend a₀ gs
  obtain ⟨L,hL⟩ := modelSep (n:=n+1) C M (familyF φ) props bound
  let R (i : Index C K) (y : GroundType C) := ZFSet.pair i.val y.val ∈ L.val
  have read (i : Index C K) (y : GroundType C) :
      R i y ↔ y.val ∈ Bplus.val ∧
        (realize GroundMem φ (extend y (atIndex env i)) ∨
          (¬ evSet GroundMem (.ex φ) env i) ∧ y = a₀) := by
    let a := idx C K i
    constructor
    · intro h
      let p : GroundType C := ⟨_,C.transitive h L.property⟩
      obtain ⟨hbound,hprop⟩ := (hL p).1 h
      exact ⟨(ZFSet.pair_mem_prod.1 hbound).2,
        (realize_familyF C M φ p a y a₀ gs (atIndex env i) rfl (fun j z => hgs j i z)).1 hprop⟩
    · rintro ⟨hy,h⟩
      have hp : ZFSet.pair i.val y.val ∈ bound.val := ZFSet.pair_mem_prod.2 ⟨i.property,hy⟩
      let p : GroundType C := ⟨_,C.transitive hp bound.property⟩
      exact (hL p).2 ⟨hp,(realize_familyF C M φ p a y a₀ gs (atIndex env i) rfl
        (fun j z => hgs j i z)).2 h⟩
  refine ⟨R,⟨L,rfl⟩,?_,?_⟩
  · intro i
    let a := idx C K i
    by_cases hx : evSet GroundMem (.ex φ) env i
    · change (∃ y : GroundType C, realize GroundMem φ (extend y (atIndex env i))) at hx
      have correct (y : GroundType C) :
          realize (GroundMem (C:=C)) (witnessF φ) (extend y (extend a gs)) ↔
          realize GroundMem φ (extend y (atIndex env i)) :=
        witnessAt_correct C M φ 1 0 (fun j => j.succ.succ) (extend y (extend a gs))
          (atIndex env i) (fun j z => hgs j i z)
      obtain ⟨y,hy,hs⟩ := hB a i.property (hx.imp fun y hy => (correct y).2 hy)
      exact ⟨y,(read i y).2 ⟨hVB y hy,.inl ((correct y).1 hs)⟩⟩
    · exact ⟨a₀,(read i a₀).2 ⟨hVa,.inr ⟨hx,rfl⟩⟩⟩
  · intro i y hy hi
    rcases ((read i y).1 hy).2 with h|⟨hn,_⟩
    · exact h
    · exact (hn hi).elim

theorem baseClosure : BaseClosure (data C M K) GroundMem :=
  ⟨separation,collection⟩

#print axioms baseClosure

/-- The unambiguous set of all ordinals in K satisfying a given trace. -/
noncomputable def traceSet (K : GroundType C) (S : Index C K → Prop) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ i : Index C K, i.val = z ∧ S i) K.val

theorem mem_traceSet (S : Index C K → Prop) (i : Index C K) :
    i.val ∈ traceSet K S ↔ S i := by
  simp only [traceSet,ZFSet.mem_sep]
  constructor
  · rintro ⟨_,j,he,hj⟩
    exact (Subtype.ext he : j = i) ▸ hj
  · exact fun h => ⟨i.property,i,rfl,h⟩

theorem trace_subset (S : Index C K → Prop) : traceSet K S ⊆ K.val :=
  fun _ h => (ZFSet.mem_sep.1 h).1

theorem trace_ext {A B : ZFSet.{u}} (ha : A ⊆ K.val) (hb : B ⊆ K.val)
    (h : ∀ i : Index C K, i.val ∈ A ↔ i.val ∈ B) : A = B := by
  ext z
  exact ⟨fun hx => (h ⟨z,ha hx⟩).1 hx,fun hx => (h ⟨z,hb hx⟩).2 hx⟩

include M in
theorem traceSet_ground {S : Index C K → Prop} (h : SetCode C K S) :
    traceSet K S ∈ C.ground := by
  obtain ⟨A,rfl⟩ := h
  have ht : traceSet K (fun i => i.val ∈ A.val) = ZFSet.sep (fun z => z ∈ A.val) K.val := by
    apply trace_ext (trace_subset _) (fun _ hz => (ZFSet.mem_sep.1 hz).1)
    intro i
    rw [mem_traceSet,ZFSet.mem_sep]
    exact ⟨fun h => ⟨i.property,h⟩,And.right⟩
  exact ht ▸ codeCut C M (K:=K) (A:=A)

@[simp] theorem trace_whole : traceSet K (fun _ => True) = K.val := by
  apply trace_ext (trace_subset _) (fun _ h => h)
  intro i
  simp only [mem_traceSet,i.property]

@[simp] theorem trace_empty : traceSet K (fun _ => False) = ∅ := by
  apply trace_ext (trace_subset _) (fun _ h => (ZFSet.notMem_empty _ h).elim)
  intro i
  simp only [mem_traceSet,ZFSet.notMem_empty]

theorem trace_inter (S T : Index C K → Prop) :
    traceSet K (fun i => S i ∧ T i) = traceSet K S ∩ traceSet K T := by
  apply trace_ext (trace_subset _) (fun _ h => trace_subset S (ZFSet.mem_inter.1 h).1)
  intro i
  simp only [mem_traceSet,ZFSet.mem_inter]

theorem trace_compl (S : Index C K → Prop) :
    traceSet K (fun i => ¬ S i) = K.val \ traceSet K S := by
  apply trace_ext (trace_subset _) (fun _ h => (ZFSet.mem_sdiff.1 h).1)
  intro i
  simp only [mem_traceSet,ZFSet.mem_sdiff,i.property,true_and]

/-- Measurability interface uses one actual ground ultrafilter object, and
quantifies only over its ground's subsets of the actual K. The finite
ultrafilter axioms below do not imply external countable completeness. -/
structure GroundMeasure (K : GroundType C) where
  object : GroundType C
  whole : K.val ∈ object.val
  proper : (∅ : ZFSet.{u}) ∉ object.val
  upward : ∀ {A B : GroundType C}, A.val ⊆ B.val → B.val ⊆ K.val →
    A.val ∈ object.val → B.val ∈ object.val
  inter : ∀ {A B : GroundType C}, A.val ⊆ K.val → B.val ⊆ K.val →
    A.val ∈ object.val → B.val ∈ object.val → A.val ∩ B.val ∈ object.val
  complement : ∀ {A : GroundType C}, A.val ⊆ K.val →
    (K.val \ A.val ∈ object.val ↔ A.val ∉ object.val)

def internalMeasure (U : GroundMeasure K) : InternalU (data C M K) where
  Large S := traceSet K S ∈ U.object.val
  whole := by simpa only [trace_whole] using U.whole
  proper := by simpa only [trace_empty] using U.proper
  upwards := by
    intro S T hS hT hST hU
    let A : GroundType C := ⟨traceSet K S, traceSet_ground (M:=M) hS⟩
    let B : GroundType C := ⟨traceSet K T, traceSet_ground (M:=M) hT⟩
    refine U.upward (A:=A) (B:=B) ?_ (trace_subset _) hU
    intro z hz
    let i : Index C K := ⟨z,trace_subset S hz⟩
    exact (mem_traceSet T i).2 (hST i ((mem_traceSet S i).1 hz))
  intersection := by
    intro S T hS hT hUS hUT
    rw [trace_inter]
    exact U.inter (A:=⟨_,traceSet_ground (M:=M) hS⟩)
      (B:=⟨_,traceSet_ground (M:=M) hT⟩) (trace_subset _) (trace_subset _) hUS hUT
  complement := by
    intro S hS
    rw [trace_compl]
    exact U.complement (A:=⟨_,traceSet_ground (M:=M) hS⟩) (trace_subset _)

#print axioms internalMeasure

/-- Every actual ground set has a ground-coded relation giving a unique least
member for each nonempty internal subset. This is the well-ordering form of
internal Choice; it does not say all external subsets are in the ground. -/
def GroundWellOrdering (C : CodedGround P) : Prop :=
  ∀ B : GroundType C, ∃ r : GroundType C,
    ∀ A : GroundType C, A.val ⊆ B.val → (∃ x : GroundType C, x.val ∈ A.val) →
      ∃! x : GroundType C, x.val ∈ A.val ∧
        ∀ y : GroundType C, y.val ∈ A.val → y = x ∨ ZFSet.pair x.val y.val ∈ r.val

/-- Two unions of the relation bound all components of its Kuratowski pairs. -/
theorem second_mem_sUnion_twice {a b L : ZFSet.{u}} (h : ZFSet.pair a b ∈ L) :
    b ∈ ZFSet.sUnion (ZFSet.sUnion L) :=
  ZFSet.mem_sUnion.2 ⟨{a,b},ZFSet.mem_sUnion.2
    ⟨ZFSet.pair a b,h,ZFSet.mem_pair.2 (.inr rfl)⟩,ZFSet.mem_pair.2 (.inr rfl)⟩

def leastRowAt {n} (L r i x : Fin n) : Formula n :=
  .and (pairMemAt L i x)
    (Axioms.all (Axioms.imp (pairMemAt L.succ i.succ 0)
      (Axioms.disj (.eq 0 x.succ) (pairMemAt r.succ x.succ 0))))

include M in
theorem realize_leastRowAt {n} (L r i x : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (leastRowAt L r i x) ρ ↔
      ZFSet.pair (ρ i).val (ρ x).val ∈ (ρ L).val ∧
        ∀ y : GroundType C, ZFSet.pair (ρ i).val y.val ∈ (ρ L).val →
          y = ρ x ∨ ZFSet.pair (ρ x).val y.val ∈ (ρ r).val := by
  simp only [leastRowAt,Axioms.realize_all,Axioms.realize_imp,Axioms.realize_disj,realize,
    realize_pairMemAt C M]
  rfl

def leastPairF : Formula 3 :=
  .ex (.ex ((pairAt 2 1 0).and (leastRowAt 3 4 1 0)))

include M in
theorem realize_leastPairF (p L r i x : GroundType C) (hp : p.val = ZFSet.pair i.val x.val) :
    realize GroundMem leastPairF ![p,L,r] ↔
      ZFSet.pair i.val x.val ∈ L.val ∧
        ∀ y : GroundType C, ZFSet.pair i.val y.val ∈ L.val →
          y = x ∨ ZFSet.pair x.val y.val ∈ r.val := by
  simp only [leastPairF,realize,ground_realize_pairAt C M,realize_leastRowAt (M:=M)]
  change (∃ i' x' : GroundType C, p.val = ZFSet.pair i'.val x'.val ∧
    (ZFSet.pair i'.val x'.val ∈ L.val ∧ ∀ y : GroundType C,
      ZFSet.pair i'.val y.val ∈ L.val → y = x' ∨ ZFSet.pair x'.val y.val ∈ r.val)) ↔ _
  constructor
  · rintro ⟨i',x',h,hL⟩
    obtain ⟨hi,hx⟩ := ZFSet.pair_inj.1 (h.symm.trans hp)
    rwa [show i' = i from Subtype.ext hi,show x' = x from Subtype.ext hx] at hL
  · exact fun h => ⟨i,x,hp,h⟩

include M in
/-- Choose one value in every coded nonempty relation fiber using the *same
ground-owned* well-order relation for the actual bounded range. The resulting
selector is a ground Separation of the original bounded pair set. -/
theorem choiceGraph (AC : GroundWellOrdering C) (L : GroundType C)
    (hne : ∀ i : Index C K, ∃ x : GroundType C, ZFSet.pair i.val x.val ∈ L.val) :
    ∃ S : GroundType C,
      (∀ i : Index C K, ∃! x : GroundType C, ZFSet.pair i.val x.val ∈ S.val) ∧
      (∀ (i : Index C K) (x : GroundType C), ZFSet.pair i.val x.val ∈ S.val →
        ZFSet.pair i.val x.val ∈ L.val) := by
  let B : GroundType C :=
    ⟨ZFSet.sUnion (ZFSet.sUnion L.val), sUnion_ground C M (sUnion_ground C M L.property)⟩
  obtain ⟨r,hr⟩ := AC B
  let bound : GroundType C := ⟨ZFSet.prod K.val B.val,prod_ground C M K.property B.property⟩
  obtain ⟨S,hS⟩ := modelSep (n:=2) C M leastPairF ![L,r] bound
  let chosen (i : Index C K) (x : GroundType C) :=
    ZFSet.pair i.val x.val ∈ L.val ∧
       ∀ y : GroundType C, ZFSet.pair i.val y.val ∈ L.val →
         y = x ∨ ZFSet.pair x.val y.val ∈ r.val
  have hcut (i : Index C K) (x : GroundType C) :
      ZFSet.pair i.val x.val ∈ S.val ↔ chosen i x := by
    constructor
    · intro h
      let p : GroundType C := ⟨_,C.transitive h S.property⟩
      have hφ := ((hS p).1 h).2
      exact (realize_leastPairF (M:=M) p L r (idx C K i) x rfl).1 hφ
    · intro h
      have hp : ZFSet.pair i.val x.val ∈ bound.val :=
        ZFSet.pair_mem_prod.2 ⟨i.property,second_mem_sUnion_twice h.1⟩
      let p : GroundType C := ⟨_,C.transitive hp bound.property⟩
      exact (hS p).2 ⟨hp,(realize_leastPairF (M:=M) p L r (idx C K i) x rfl).2 h⟩
  refine ⟨S,?_,fun i x hx => ((hcut i x).1 hx).1⟩
  intro i
  let a := idx C K i
  obtain ⟨A,hA⟩ := modelSep (n:=2) C M (pairMemAt 1 2 0) ![L,a] B
  have hrow (y : GroundType C) : y.val ∈ A.val ↔ ZFSet.pair i.val y.val ∈ L.val := by
    have h := (hA y).trans ((Iff.rfl).and (realize_pairMemAt C M 1 2 0 (extend y ![L,a])))
    exact h.trans ⟨And.right,fun hy => ⟨second_mem_sUnion_twice hy,hy⟩⟩
  have hsub : A.val ⊆ B.val := by
    intro z hz
    exact ((hA ⟨z,C.transitive hz A.property⟩).1 hz).1
  have hAne : ∃ x : GroundType C, x.val ∈ A.val :=
    (hne i).imp fun y => (hrow y).2
  obtain ⟨x,hx,huniq⟩ := hr A hsub hAne
  have hchoice (y : GroundType C) :
      chosen i y ↔ y.val ∈ A.val ∧ ∀ z : GroundType C, z.val ∈ A.val →
        z = y ∨ ZFSet.pair y.val z.val ∈ r.val := by
    simp only [chosen,hrow]
  exact ⟨x,(hcut i x).2 ((hchoice x).2 hx),
    fun y hy => huniq y ((hchoice y).1 ((hcut i y).1 hy))⟩

theorem uChoice_of_groundWellOrdering (AC : GroundWellOrdering C) (U : GroundMeasure K) :
    UChoice (internalMeasure (M:=M) U) := by
  rintro R ⟨L,hL⟩ hNonempty
  obtain ⟨S,hS,hSub⟩ := choiceGraph (M:=M) AC L (fun i => by simpa only [hL] using hNonempty i)
  let G (i : Index C K) (x : GroundType C) := ZFSet.pair i.val x.val ∈ S.val
  exact ⟨fun _ => True,G,(data C M K).wholeOK,(internalMeasure (M:=M) U).whole,⟨S,rfl⟩,
    fun i _ => hS i,fun i x h => ⟨trivial,by simpa only [hL] using hSub i x h⟩⟩

abbrev Reduced (U : GroundMeasure K) :=
  InternalUltrapower (baseClosure (M:=M)) (internalMeasure (M:=M) U)

def diagonal (U : GroundMeasure K) (a : GroundType C) : Reduced (M:=M) U :=
  classOf baseClosure (internalMeasure U) (IFun.constant (data C M K) a)

def reducedMem (U : GroundMeasure K) : Reduced (M:=M) U → Reduced (M:=M) U → Prop :=
  ultraMem baseClosure (internalMeasure U)

theorem source_relative_los (AC : GroundWellOrdering C) (U : GroundMeasure K)
    {n} (φ : Formula n) (env : Fin n → CodedFunction (C:=C) (M:=M) (K:=K)) :
    realize (reducedMem (M:=M) U) φ
      (fun i => classOf baseClosure (internalMeasure U) (env i)) ↔
      traceSet K (evSet GroundMem φ env) ∈ U.object.val :=
  los baseClosure (internalMeasure U) (uChoice_of_groundWellOrdering AC U)
    ⟨∅,empty_ground C M⟩ φ env

/-- Full membership-language elementarity into the source-relative reduced
power using the supplied ground model's own Choice and ultrafilter object. -/
theorem source_relative_diagonal_elementary (AC : GroundWellOrdering C) (U : GroundMeasure K)
    {n} (φ : Formula n) (env : Fin n → GroundType C) :
    realize (reducedMem (M:=M) U) φ (fun i => diagonal (M:=M) U (env i)) ↔
      realize GroundMem φ env :=
  diagonal_elementary baseClosure (internalMeasure U) (uChoice_of_groundWellOrdering AC U)
    ⟨∅,empty_ground C M⟩ φ env

#print axioms source_relative_los
#print axioms source_relative_diagonal_elementary

end KYGroundModel.PriorGroundUltrapower
