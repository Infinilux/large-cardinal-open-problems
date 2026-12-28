import KYPortableGroundUltraActual
import KYPortableMeasuredRegular

/-! Exact first moves of the actual normal reduced ground ultrapower.
The identity and constant representatives have actual old graphs.
No external well-foundedness or target transitivity is used here. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1450000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) (K : A) {U : A}
variable (hU : CompleteMeasure R M K U)

def actualIdentityRep : Representative R M K := by
  refine ⟨fun i => i.val,?_⟩
  let φ : Formula 1 := .ex (.ex ((pairAt 2 1 0).and (.eq 0 1)))
  have hφ : Def R (fun p => ∃ x y, p=pair R M x y ∧ y=x) :=
    ⟨0,φ,Fin.elim0,by intro p; simp only [φ,realize,realize_pairAt_any R M]; rfl⟩
  obtain ⟨F,hF,hEnt⟩ := owned_graph_trace R M K K _ hφ
  refine ⟨F,fun p => ⟨?_,?_⟩⟩
  · intro hp
    obtain ⟨x,y,hx,_,rfl⟩ := hEnt p hp
    have e := ((hF x y).1 hp).2.2
    exact ⟨⟨x,hx⟩,y, rfl,e⟩
  · rintro ⟨i,y,rfl,rfl⟩
    exact (hF _ _).2 ⟨i.property,i.property,rfl⟩

def actualSeed : ActualReduced R M K hU :=
  actualClass R M K hU (actualIdentityRep R M K)

theorem actualClass_eq_iff (f g : Representative R M K) :
    actualClass R M K hU f = actualClass R M K hU g ↔
      LargeTrace R K U (fun i => f.val i=g.val i) := Quotient.eq

theorem actualClass_mem_iff (f g : Representative R M K) :
    actualMem R M K hU (actualClass R M K hU f) (actualClass R M K hU g) ↔
      LargeTrace R K U (fun i => R (f.val i) (g.val i)) := Iff.rfl

theorem actual_diagonal_mem_iff (a b : A) :
    actualMem R M K hU (actualDiagonal R M K hU a) (actualDiagonal R M K hU b) ↔ R a b := by
  change LargeTrace R K U (fun _ => R a b) ↔ R a b
  constructor
  · rintro ⟨s,hs,hsK,hS⟩
    obtain ⟨i,hi⟩ := (hU.proper.2 s hs).2
    exact (hS ⟨i,hsK i hi⟩).1 hi
  · intro h
    exact ⟨K,hU.proper.1,fun _ hz => hz,fun i => ⟨fun _ => h,fun _ => i.property⟩⟩

theorem actual_diagonal_injective : Function.Injective (actualDiagonal R M K hU) := by
  intro a b h
  have h' := (actualClass_eq_iff R M K hU (IFun.constant (data R M K) a)
    (IFun.constant (data R M K) b)).1 h
  change LargeTrace R K U (fun _ => a=b) at h'
  obtain ⟨s,hs,hsK,hS⟩ := h'
  obtain ⟨i,hi⟩ := (hU.proper.2 s hs).2
  exact (hS ⟨i,hsK i hi⟩).1 hi

include hU in
private theorem largeTrace_mono {p q : Index R K → Prop}
    (hp : LargeTrace R K U p) (hQ : (data R M K).SetOK q) (h : ∀ i, p i → q i) :
    LargeTrace R K U q :=
  (measure R M K hU).upwards
    (by obtain ⟨s,_,hS⟩ := hp; exact ⟨s,hS⟩) hQ h hp

private theorem class_eq_const_of_large {f : Representative R M K} {a : A}
    {p : Index R K → Prop} (hp : LargeTrace R K U p) (h : ∀ i, p i → f.val i=a) :
    actualClass R M K hU f = actualDiagonal R M K hU a := by
  apply (actualClass_eq_iff R M K hU f (IFun.constant (data R M K) a)).2
  exact largeTrace_mono R M K hU hp
    ((sourceClosure R M K (actual_internal_rank_bounds R M)).agreeOK f
      (IFun.constant (data R M K) a)) h

private theorem exists_clipped_ordinal_graph {F : A} (f : Representative R M K)
    (hF : GraphCode R M K (fun i v => v=f.val i) F) {a₀ : A} (ha₀ : R a₀ K) :
    ∃ G, Graph R M G K K ∧ ∀ i : Index R K, R (f.val i) K → ordEdge R M G i.val (f.val i) := by
  let P i y := ∃ v, ordEdge R M F i v ∧
    ((R v K ∧ y=v) ∨ (¬ R v K ∧ y=a₀))
  let φ : Formula 4 := .ex (.ex ((pairAt 2 1 0).and (.ex ((pairMemAt 4 2 0).and
    (Axioms.disj ((Formula.mem 0 5).and (.eq 1 0))
      ((Formula.not (.mem 0 5)).and (.eq 1 6)))))))
  have hφ : Def R (fun z => ∃ i y, z=pair R M i y ∧ P i y) :=
    ⟨3,φ,![F,K,a₀],by
      intro z
      simp only [φ,P,ordEdge,realize,realize_pairAt_any R M,realize_pairMemAt_any R M,Axioms.realize_disj]
      rfl⟩
  obtain ⟨G,hG,hEntries⟩ := owned_graph_trace R M K K P hφ
  refine ⟨G,⟨?_,hEntries,?_⟩,?_⟩
  · intro i hi
    let j : Index R K := ⟨i,hi⟩
    have hFv := (graphCode_edges R M K hF j (f.val j)).2 rfl
    by_cases h : R (f.val j) K
    · exact ⟨_,h,(hG _ _).2 ⟨hi,h,_,hFv,Or.inl ⟨h,rfl⟩⟩⟩
    · exact ⟨_,ha₀,(hG _ _).2 ⟨hi,ha₀,_,hFv,Or.inr ⟨h,rfl⟩⟩⟩
  · intro i y z hy hz
    obtain ⟨hi,_,v,hFv,ey⟩ := (hG _ _).1 hy
    obtain ⟨_,_,w,hFw,ez⟩ := (hG _ _).1 hz
    let j : Index R K := ⟨i,hi⟩
    have e : v=w := ((graphCode_edges R M K hF j v).1 hFv).trans
      ((graphCode_edges R M K hF j w).1 hFw).symm
    subst w
    rcases ey with ⟨h,ey⟩|⟨h,ey⟩ <;> rcases ez with ⟨h',ez⟩|⟨h',ez⟩
    · exact ey.trans ez.symm
    · exact (h' h).elim
    · exact (h h').elim
    · exact ey.trans ez.symm
  · intro i hi
    exact (hG _ _).2 ⟨i.property,hi,_,(graphCode_edges R M K hF i _).2 rfl,Or.inl ⟨hi,rfl⟩⟩

theorem actual_member_of_seed_is_constant (hK : CodedOrdinal R K)
    (hN : PressesDown R M K U) {z : ActualReduced R M K hU}
    (hz : actualMem R M K hU z (actualSeed R M K hU)) :
    ∃ β, R β K ∧ z=actualDiagonal R M K hU β := by
  revert hz
  refine Quotient.inductionOn z (fun f hz => ?_)
  change LargeTrace R K U (fun i => R (f.val i) i.val) at hz
  obtain ⟨s,hs,hsK,hS⟩ := hz
  obtain ⟨a₀,ha₀⟩ := (hU.proper.2 K hU.proper.1).2
  obtain ⟨F,hF⟩ := f.property
  obtain ⟨G,hG,hEq⟩ := exists_clipped_ordinal_graph R M K f hF ha₀
  have hReg (i : A) (hi : R i s) (y : A) (e : ordEdge R M G i y) : R y i := by
    let j : Index R K := ⟨i,hsK i hi⟩
    have hv : R (f.val j) i := (hS j).1 hi
    have hvK := hK.1 _ _ hv j.property
    exact hG.single i (f.val j) y (hEq j hvK) e ▸ hv
  obtain ⟨β,hβ,t,ht,hT⟩ := hN G hG s hs hReg
  have large := (measure_trace R M K hU (p:=fun i => R i s ∧ R i t)).2 (hU.inter s hs t ht)
  refine ⟨β,hβ,class_eq_const_of_large R M K hU large (fun i hi => ?_)⟩
  have hFi := (hS i).1 hi.1
  exact hG.single i.val (f.val i) β (hEq i (hK.1 _ _ hFi i.property)) ((hT i.val).1 hi.2).2

theorem actual_member_of_small_constant_is_constant {β : A} (hβ : R β K)
    {z : ActualReduced R M K hU} (hz : actualMem R M K hU z (actualDiagonal R M K hU β)) :
    ∃ γ, R γ β ∧ z=actualDiagonal R M K hU γ := by
  revert hz
  refine Quotient.inductionOn z (fun f hz => ?_)
  change LargeTrace R K U (fun i => R (f.val i) β) at hz
  obtain ⟨s,hs,hsK,hS⟩ := hz
  obtain ⟨F,hF⟩ := f.property
  let φ : Formula 3 := pairMemAt 2 0 1
  have read (i γ : A) : realize R φ (extend i (extend γ ![F])) ↔ ordEdge R M F i γ :=
    realize_pairMemAt_any R M 2 0 1 (extend i (extend γ ![F]))
  have hThere : ∃ γ, R γ β ∧ Large R K U (fun i => realize R φ (extend i (extend γ ![F]))) := by
    classical
    by_contra hNo
    have hAll := large_bounded_all R M hU hβ (.not φ) ![F] (fun b hb => by
      obtain ⟨T,hT⟩ := exists_trace R M K φ (extend b ![F])
      exact large_not R M hU hT (fun h => hNo ⟨b,hb,h⟩))
    obtain ⟨T,ht,hT⟩ := hAll
    obtain ⟨B,hB,hInter⟩ := hU.inter s hs T ht
    obtain ⟨i,hi⟩ := (hU.proper.2 B hB).2
    obtain ⟨hiK,his,hiT⟩ := (hInter i).1 hi
    let j : Index R K := ⟨i,hiK⟩
    have hjβ : R (f.val j) β := (hS j).1 his
    exact ((hT i).1 hiT).2 (f.val j) hjβ ((read i _).2
      ((graphCode_edges R M K hF j _).2 rfl))
  obtain ⟨γ,hγ,hLarge⟩ := hThere
  have large := (measure_trace R M K hU
    (p:=fun i => realize R φ (extend i (extend γ ![F])))).2 hLarge
  refine ⟨γ,hγ,class_eq_const_of_large R M K hU large (fun i hi => ?_)⟩
  exact ((graphCode_edges R M K hF i γ).1 ((read i.val γ).1 hi)).symm

theorem actual_member_of_small_constant_iff {β : A} (hβ : R β K)
    (z : ActualReduced R M K hU) :
    actualMem R M K hU z (actualDiagonal R M K hU β) ↔
      ∃ γ, R γ β ∧ z=actualDiagonal R M K hU γ := by
  constructor
  · exact actual_member_of_small_constant_is_constant R M K hU hβ
  · rintro ⟨γ,hγ,rfl⟩
    exact (actual_diagonal_mem_iff R M K hU γ β).2 hγ

theorem actual_member_of_seed_iff (hK : CodedInitial R M K)
    (hω : R (InternalOmega.omega R M) K) (hN : PressesDown R M K U)
    (z : ActualReduced R M K hU) :
    actualMem R M K hU z (actualSeed R M K hU) ↔
      ∃ β, R β K ∧ z=actualDiagonal R M K hU β := by
  constructor
  · exact actual_member_of_seed_is_constant R M K hU hK.1 hN
  · rintro ⟨β,hβ,rfl⟩
    exact (measure_trace R M K hU (p:=R β)).2
      (InternalAtomic.PortableEaston.measured_large_tail R M hU hK hω hβ)

theorem actual_seed_mem_diagonal_index :
    actualMem R M K hU (actualSeed R M K hU) (actualDiagonal R M K hU K) := by
  change LargeTrace R K U (fun i => R i.val K)
  exact ⟨K,hU.proper.1,fun _ h => h,fun _ => Iff.rfl⟩

#print axioms actual_member_of_small_constant_iff
#print axioms actual_member_of_seed_iff
#print axioms actual_seed_mem_diagonal_index
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
