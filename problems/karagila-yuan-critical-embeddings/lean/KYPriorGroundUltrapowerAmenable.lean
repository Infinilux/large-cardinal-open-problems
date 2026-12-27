import KYPriorLiteralSeed
import KYSetRecursion

/-! Every set restriction of the prior-model ultrapower diagonal has its
exact graph in the very prior ground. No amenability input is postulated. -/
namespace KYGroundModel.ActualPriorGroundCollapse
open KYGroundModel.GroundDischarge KYGroundModel.GroundHS
open KYGroundModel.GroundOrbit
open KYGroundModel.PriorGroundUltrapower
open KYGroundModel.UltrapowerSentence
open KYGroundModel.CriticalSentenceParts
open KYGroundModel.BoundedUltrapower (unique_on_downwards_slice vec5)
open KaragilaYuan.InternalLos
open KYFinalRank (ωSet)
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C}
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = ωSet)
variable (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)
local notation "c" => collapse (M:=M) AC hΩ hΩK hU
local notation "j" => relativeJ (M:=M) AC hΩ hΩK hU
local notation "T" => GroundType C

/-- Note: the pool consists of literal representative graphs, so no
quotient construction in the prior ground is required. A recursion on the
possibly nonextensional relation already gives the correct collapsed
value on each original representative. -/
def diagonalPairF : Formula 5 :=
  .ex (.ex ((Formula.mem 1 4).and
    ((Formula.all ((Formula.mem 0 6).imp (pairMemAt 2 0 4))).and
      ((pairMemAt 6 1 0).and (pairAt 2 3 0)))))

include M in
theorem realize_diagonalPairF (p a D k G : T) :
    realize GroundMem diagonalPairF (vec5 p a D k G) ↔
      ∃ f z : T, f.val ∈ D.val ∧
        (∀ i : T, i.val ∈ k.val → ZFSet.pair i.val a.val ∈ f.val) ∧
        ZFSet.pair f.val z.val ∈ G.val ∧ p.val = ZFSet.pair a.val z.val := by
  simp only [diagonalPairF,realize,realize_all,realize_imp,realize_pairMemAt C M,ground_realize_pairAt C M]
  rfl

set_option maxHeartbeats 1250000 in
theorem relativeJ_admitted_restriction (d : T) :
    ∃ image graph : T, image.val = (j d).val ∧
      ∀ z, z ∈ graph.val ↔ ∃ a : T, a.val ∈ d.val ∧ z = ZFSet.pair a.val (j a).val := by
  let z₀ : T := ⟨∅,empty_ground C M⟩
  let a : T := ⟨{z₀.val,d.val},pair_ground C M z₀.property d.property⟩
  obtain ⟨B,hRoot⟩ := GroundRank.exists_least_ground_transitive C M a
  have hB := hRoot.2.1
  have hd₀ : z₀.val ∈ B.val := hB.mem_trans (ZFSet.mem_pair.2 (.inl rfl) : z₀.val ∈ a.val) hRoot.1
  have hdB : d.val ∈ B.val := hB.mem_trans (ZFSet.mem_pair.2 (.inr rfl) : d.val ∈ a.val) hRoot.1
  obtain ⟨D,R,_,hD,hR,_,wfD⟩ :=
    ActualBoundedGroundUltrapower.actual_bounded_rank C M AC Ω K U B hΩ hΩK hU
  let Q := SetRecursion.Carrier C D
  have wf : WellFounded (SetRecursion.Rel C D R) := wfD
  obtain ⟨G,hG⟩ := SetRecursion.exists_ground_graph C M wf
  let localValue : Q → ZFSet.{u} := SetRecursion.value C wf
  let dec (b : Q) : FunCode K M := decodeGraph ((hD b.val).1 b.property)
  let f (b : Q) : Ult K M U hU := cls hU (dec b)
  have hmem (x y : Q) : SetRecursion.Rel C D R x y ↔
      reducedMem (M:=M) (measure M hU) (f x) (f y) :=
    ((hR x.val y.val).trans
      ⟨fun h => h.2.2,fun h => ⟨x.property,y.property,h⟩⟩).trans
    (cls_mem_iff_LargeComparison hU (dec x) (dec y) x.val y.val
      (decodeGraph_read ((hD _).1 x.property)) (decodeGraph_read ((hD _).1 y.property))).symm
  have down {u : Ult K M U hU} {b : Q}
      (hu : reducedMem (M:=M) (measure M hU) u (f b)) : ∃ x : Q, f x = u := by
    obtain ⟨g,hg,h⟩ := predecessor_inBound hU u B z₀ b.val hd₀ hB ((hD _).1 b.property) hu
    exact ⟨⟨g,(hD g).2 hg⟩,h⟩
  have eqLocal := unique_on_downwards_slice f c localValue
    (actual_relative_wf (M:=M) AC hΩ hΩK hU) (fun {_ _} => down)
    (mem_priorCollapse_iff (M:=M) AC hΩ hΩK hU)
    (fun a z => (SetRecursion.mem_value C wf a z).trans (exists_congr fun b => (hmem b a).and Iff.rfl))
  let diag (x : T) : Ult K M U hU := diagonal (measure M hU) x
  have diagVal (x : T) : (j x).val = (c) (diag x) := rfl
  have graphVal (a : Q) (z : ZFSet.{u}) :
      ZFSet.pair a.val.val z ∈ G.val ↔ z = localValue a := by
    rw [hG]
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨h₁,h₂⟩ := ZFSet.pair_inj.1 hb
      have hEq : a = b := Subtype.ext (Subtype.ext h₁)
      exact hEq.symm ▸ h₂
    · rintro rfl
      exact ⟨a,rfl⟩
  have localOwned (a : Q) : localValue a ∈ C.ground :=
    (pair_components_ground C G.property ((graphVal a _).2 rfl)).2
  have fc (x : T) (hx : x.val ∈ B.val) :
      ∃ a : Q, (∀ i : T, i.val ∈ K.val → ZFSet.pair i.val x.val ∈ a.val.val) ∧ f a = diag x := by
    let u := IFun.constant (data C M K) x
    obtain ⟨g,hg,hf⟩ := truncate u B z₀ hd₀
    let b : Q := ⟨g,(hD g).2 hg⟩
    have ha (i : Index C K) : (dec b).val i = u.val i := hf i hx
    have hc : f b = diag x := by
      apply (cls_eq_iff hU _ _).2
      have he : agree (dec b) u = (fun _ => True) :=
        funext fun i => propext ⟨fun _ => trivial,fun _ => ha i⟩
      change traceSet K (agree (dec b) u) ∈ U.val
      rw [he,trace_whole]
      exact hU.proper.1
    refine ⟨b,?_,hc⟩
    intro i hi
    exact (decodeGraph_read (M:=M) ((hD _).1 b.property) ⟨i.val,hi⟩ x).2 (ha ⟨i.val,hi⟩).symm
  have graphSpec (p x : T) (hx : x.val ∈ B.val) :
      realize GroundMem diagonalPairF (vec5 p x D K G) ↔ p.val = ZFSet.pair x.val (j x).val := by
    rw [realize_diagonalPairF (M:=M)]
    constructor
    · rintro ⟨g,z,hg,hgConst,hz,hp⟩
      let a' : Q := ⟨g,hg⟩
      have hgCode : dec a' = IFun.constant (data C M K) x := by
        apply Subtype.ext
        funext i
        exact ((decodeGraph_read ((hD _).1 hg) i x).1 (hgConst (idx C K i) i.property)).symm
      have hClass : f a' = diag x := congrArg (cls hU) hgCode
      have hz' := (graphVal a' _).1 hz
      rw [hz',eqLocal a',hClass,← diagVal] at hp
      exact hp
    · intro hp
      obtain ⟨a',ha',hClass⟩ := fc x hx
      let z : T := ⟨localValue a',localOwned a'⟩
      exact ⟨a'.val,z,a'.property,ha',(graphVal a' _).2 rfl,
        hp.trans (congrArg (ZFSet.pair x.val) ((diagVal x).trans ((eqLocal a').trans (congrArg c hClass)).symm))⟩
  have total (x : T) (hx : x.val ∈ d.val) :
      ∃ p : T, realize GroundMem diagonalPairF (extend p (extend x (vec3 D K G))) ∧
        ∀ q : T, realize GroundMem diagonalPairF (extend q (extend x (vec3 D K G))) → q = p := by
    have hxb := hB.mem_trans hx hdB
    obtain ⟨a',_,hClass⟩ := fc x hxb
    have he : localValue a' = (j x).val := ((eqLocal a').trans (congrArg c hClass)).trans (diagVal x).symm
    have hz : (j x).val ∈ C.ground := he ▸ localOwned a'
    let p : T := ⟨_,rawPair_ground C M x.property hz⟩
    exact ⟨p,(graphSpec p x hxb).2 rfl,fun q hq => Subtype.ext ((graphSpec q x hxb).1 hq)⟩
  obtain ⟨Qgraph,hQgraph,hQg⟩ := replace_ground_range C M d diagonalPairF (vec3 D K G) total
  obtain ⟨a',_,ha'⟩ := fc d hdB
  let img : T := ⟨localValue a',localOwned a'⟩
  refine ⟨img,⟨Qgraph,hQgraph⟩,(eqLocal a').trans (congrArg c ha'),?_⟩
  intro z
  constructor
  · intro hz
    let p : T := ⟨z,C.transitive hz hQgraph⟩
    obtain ⟨x,hx,hy⟩ := (hQg p).1 hz
    exact ⟨x,hx,(graphSpec p x (hB.mem_trans hx hdB)).1 hy⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨p,hp,_⟩ := total x hx
    exact ((graphSpec p x (hB.mem_trans hx hdB)).1 hp) ▸ (hQg p).2 ⟨x,hx,hp⟩

#print axioms relativeJ_admitted_restriction

theorem relativeJ_value_in_prior (a : T) : (j a).val ∈ C.ground := by
  obtain ⟨image,_,he,_⟩ := relativeJ_admitted_restriction (M:=M) AC hΩ hΩK hU a
  exact he ▸ image.property

/-- The whole collapsed prior ultrapower is a transitive subclass of
the prior ground, not just a class in the external Mathlib universe. -/
theorem relativeCollapse_subset_prior : Set.range c ⊆ C.ground := by
  rintro z ⟨x,rfl⟩
  obtain ⟨f,rfl⟩ := cls_surjective (M:=M) hU x
  let d : T := ⟨∅,empty_ground C M⟩
  obtain ⟨a,_,_,ha⟩ := bound_range f d
  have h : reducedMem (M:=M) (measure M hU) (cls hU f) (diagonal (measure M hU) a) := by
    let u := IFun.constant (data C M K) a
    let U' := internalMeasure (M:=M) (measure M hU)
    change U'.Large (related GroundMem f u)
    exact U'.upwards (data C M K).wholeOK (baseClosure.relatedOK f u) (fun i _ => ha i) U'.whole
  exact C.transitive ((collapse_mem (M:=M) AC hΩ hΩK hU _ _).2 h)
    (relativeJ_value_in_prior (M:=M) AC hΩ hΩK hU a)

#print axioms relativeCollapse_subset_prior


/-- Layer for actual name transport: take a bounded set containing
the canonical codes of every descendant of one admitted source name.
The source-owned image table is the literal restriction of relativeJ
to that actual set, not a table of ambient choices. -/
theorem relativeJ_nameCode_table {root : T} {τ : KYForcingNames.Name P}
    (hRoot : C.decode root.val = some τ) :
    ∃ D table : T, root.val ∈ D.val ∧
      (∀ a b : T, ZFSet.pair a.val b.val ∈ table.val ↔
        a.val ∈ D.val ∧ b.val = (j a).val) ∧
      (∀ σ ∈ KYForcingNames.Name.descendants τ, ∃ a : T,
        a.val ∈ D.val ∧ C.decode a.val = some σ) := by
  obtain ⟨D,hD⟩ := GroundRank.exists_least_ground_transitive C M root
  obtain ⟨_,table,_,hTable⟩ := relativeJ_admitted_restriction (M:=M) AC hΩ hΩK hU D
  refine ⟨D,table,hD.1,?_,?_⟩
  · intro a b
    rw [hTable]
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨ha,hb⟩ := ZFSet.pair_inj.1 h
      have ex : a = x := Subtype.ext ha
      exact ⟨ex.symm ▸ hx,ex.symm ▸ hb⟩
    · rintro ⟨ha,hb⟩
      exact ⟨a,ha,congrArg (ZFSet.pair a.val) hb⟩
  · intro σ hσ
    obtain ⟨a,ha,hr⟩ := reach_code C hRoot (Relation.reflTransGen_swap.2 hσ)
    have haD := reach_mem_transitive_bound C hD.2.1 hD.1 hr
    exact ⟨⟨a,C.transitive haD D.property⟩,haD,ha⟩

#print axioms relativeJ_nameCode_table

end KYGroundModel.ActualPriorGroundCollapse
