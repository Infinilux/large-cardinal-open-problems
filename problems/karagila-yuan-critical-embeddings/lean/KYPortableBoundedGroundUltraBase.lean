import KYPortableGroundUltraActual

/-! Exact function pool and comparison codes for a bounded slice of
the portable ground ultrapower. Every code is an actual object of the
possibly externally ill-founded source membership model. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax UltrapowerSentence
open KYGroundModel.PortableMeasure (Graph edge edge_read CompleteMeasure Large LargeMem PointMem
  realize_arrow realize_large_mem realize_bEx realize_trace)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1300000
noncomputable section

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def BoundPool (K B D : A) : Prop := ∀ f, R f D ↔ Graph R M f K B

theorem actual_bounded_pool (K B : A) : ∃ D, BoundPool R M K B D := by
  let P := power R M (product R M K B)
  let D := sep R M P (show Def R (fun f => Graph R M f K B) from
    ⟨2,CriticalSentenceParts.arrowAt 0 1 2,![K,B],fun f =>
      realize_arrow R M 0 1 2 (extend f ![K,B])⟩)
  refine ⟨D,fun f => (mem_sep R M _ _ _).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  exact (mem_power R M _ _).2 (fun p hp => (mem_product R M _ _ _).2 (h.entries p hp))

def pointComparison (test : Bool) (i f g : A) : Prop :=
  ∃ x y, ordEdge R M f i x ∧ ordEdge R M g i y ∧ (if test then R x y else x=y)

def largeComparison (test : Bool) (K U f g : A) : Prop :=
  Large R K U (fun i => pointComparison R M test i f g)

theorem realize_pointComparison {n} (test : Bool) (i f g : Fin n) (ρ : Fin n → A) :
    realize R (pointAt test i f g) ρ ↔ pointComparison R M test (ρ i) (ρ f) (ρ g) := by
  cases test <;> simp only [pointAt,pointComparison,realize,realize_pairMemAt_any R M,
    Bool.false_eq_true,↓reduceIte] <;> rfl

theorem realize_largeComparison {n} (test : Bool) (K U f g : Fin n) (ρ : Fin n → A) :
    realize R (largeAt test K U f g) ρ ↔ largeComparison R M test (ρ K) (ρ U) (ρ f) (ρ g) := by
  simp only [largeAt,largeComparison,Large,realize_bEx,realize_trace,realize_pointComparison R M]
  rfl

def compPairF (test : Bool) : Formula 3 :=
  .ex (.ex ((pairAt 2 1 0).and (largeAt test 3 4 1 0)))

theorem realize_compPairF (test : Bool) (K U f g : A) :
    realize R (compPairF test) (extend (pair R M f g) ![K,U]) ↔ largeComparison R M test K U f g := by
  simp only [compPairF,realize,realize_pairAt_any R M,realize_largeComparison R M]
  change (∃ a b, pair R M f g=pair R M a b ∧ largeComparison R M test K U a b) ↔ _
  exact ⟨by rintro ⟨a,b,he,h⟩; obtain ⟨rfl,rfl⟩ := pair_inj R M he; exact h,
    fun h => ⟨f,g,rfl,h⟩⟩

def RawCmpCode (test : Bool) (K U D C : A) : Prop :=
  ∀ f g, ordEdge R M C f g ↔ (R f D ∧ R g D) ∧ largeComparison R M test K U f g

theorem exists_rawCmpCode (test : Bool) (K U D : A) :
    ∃ C, RawCmpCode R M test K U D C := by
  let ψ : Def R (fun z => realize R (compPairF test) (extend z ![K,U])) :=
    ⟨2,compPairF test,![K,U],fun _ => Iff.rfl⟩
  exact ⟨sep R M (product R M D D) ψ,fun f g =>
    (mem_sep R M _ _ _).trans ((pair_mem_product R M D D f g).and
      (realize_compPairF R M test K U f g))⟩

variable {K B : A}
def representativeOfGraph {f : A} (hf : Graph R M f K B) : Representative R M K := by
  let v (i : Index R K) := (hf.total i.val i.property).choose
  refine ⟨v,f,fun z => ⟨?_,?_⟩⟩
  · intro hz
    obtain ⟨i,y,hi,_,e⟩ := hf.entries z hz
    have he : edge R M f i y := by
      change R (pair R M i y) f
      rwa [← e]
    let j : Index R K := ⟨i,hi⟩
    have eq : y = v j := hf.single i y (v j) he (hf.total i hi).choose_spec.2
    exact ⟨j,y,e,eq⟩
  · rintro ⟨j,y,rfl,ey⟩
    exact ey.symm ▸ (hf.total j.val j.property).choose_spec.2

theorem representativeOfGraph_reads {f : A} (hf : Graph R M f K B) (i : Index R K) (y : A) :
    ordEdge R M f i.val y ↔ y=(representativeOfGraph R M hf).val i := by
  have h := (hf.total i.val i.property).choose_spec.2
  exact ⟨fun he => hf.single i.val y _ he h,fun he => he.symm ▸ h⟩

theorem representativeOfGraph_bound {f : A} (hf : Graph R M f K B) (i : Index R K) :
    R ((representativeOfGraph R M hf).val i) B := (hf.total i.val i.property).choose_spec.1

theorem graphOf_boundedRepresentative {B : A} (K : A) (F : Representative R M K)
    (hB : ∀ i, R (F.val i) B) :
    ∃ g, Graph R M g K B ∧ ∀ z, R z g ↔ ∃ i : Index R K, z=pair R M i.val (F.val i) := by
  obtain ⟨g,hg⟩ := representative_graph R M K F
  have read (i : A) (y : A) (h : ordEdge R M g i y) :
      ∃ hi : R i K, y=F.val ⟨i,hi⟩ := by
    obtain ⟨j,he⟩ := (hg _).1 h
    obtain ⟨e,f⟩ := pair_inj R M he
    exact ⟨e.symm ▸ j.property,by cases e; exact f⟩
  refine ⟨g,⟨?_,?_,?_⟩,hg⟩
  · intro i hi
    exact ⟨F.val ⟨i,hi⟩,hB _,(hg _).2 ⟨⟨i,hi⟩,rfl⟩⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := (hg z).1 hz
    exact ⟨i.val,F.val i,i.property,hB i,rfl⟩
  · intro i y z hy hz
    obtain ⟨_,ey⟩ := read i y hy
    obtain ⟨_,ez⟩ := read i z hz
    exact ey.trans ez.symm

variable {U : A} (hU : CompleteMeasure R M K U)

theorem bounded_graph_eq {f g : A} {B C : A}
    (hf : Graph R M f K B) (hg : Graph R M g K C) :
    actualClass R M K hU (representativeOfGraph R M hf) =
      actualClass R M K hU (representativeOfGraph R M hg) ↔ largeComparison R M false K U f g := by
  let x := representativeOfGraph R M hf
  let y := representativeOfGraph R M hg
  change _ ↔ Large R K U (fun i => pointComparison R M false i f g)
  have same (i : Index R K) : agree x y i ↔ pointComparison R M false i.val f g := by
    change x.val i=y.val i ↔ ∃ a b, ordEdge R M f i.val a ∧ ordEdge R M g i.val b ∧ a=b
    simp only [representativeOfGraph_reads R M hf i,representativeOfGraph_reads R M hg i]
    exact ⟨fun h => ⟨_,_,rfl,rfl,h⟩,fun ⟨_,_,rfl,rfl,h⟩ => h⟩
  have eq : agree x y = fun i => pointComparison R M false i.val f g := funext (fun i => propext (same i))
  refine (Quotient.eq).trans ?_
  change LargeTrace R K U (agree x y) ↔ _
  rw [eq]
  exact measure_trace R M K hU (p:=fun i => pointComparison R M false i f g)

theorem bounded_graph_mem {f g : A} {B C : A}
    (hf : Graph R M f K B) (hg : Graph R M g K C) :
    actualMem R M K hU (actualClass R M K hU (representativeOfGraph R M hf))
      (actualClass R M K hU (representativeOfGraph R M hg)) ↔ largeComparison R M true K U f g := by
  let x := representativeOfGraph R M hf
  let y := representativeOfGraph R M hg
  change LargeTrace R K U (related R x y) ↔ Large R K U (fun i => pointComparison R M true i f g)
  have same (i : Index R K) : related R x y i ↔ pointComparison R M true i.val f g := by
    change R (x.val i) (y.val i) ↔ ∃ a b, ordEdge R M f i.val a ∧ ordEdge R M g i.val b ∧ R a b
    simp only [representativeOfGraph_reads R M hf i,representativeOfGraph_reads R M hg i]
    exact ⟨fun h => ⟨_,_,rfl,rfl,h⟩,fun ⟨_,_,rfl,rfl,h⟩ => h⟩
  have eq : related R x y = fun i => pointComparison R M true i.val f g := funext (fun i => propext (same i))
  rw [eq]
  exact measure_trace R M K hU (p:=fun i => pointComparison R M true i f g)

#print axioms actual_bounded_pool
#print axioms bounded_graph_eq
#print axioms bounded_graph_mem
end
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

