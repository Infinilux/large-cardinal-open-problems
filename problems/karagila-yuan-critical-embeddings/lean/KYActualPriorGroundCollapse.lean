import KYActualBoundedGroundUltrapower
import KYGroundGermClosure

set_option maxHeartbeats 500000
set_option Elab.async false

namespace KYGroundModel.ActualPriorGroundCollapse
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence (NormalOn LargeComparison Point)
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open KYGroundModel.PriorGroundUltrapower
open KYGroundModel.WBaseClosure (modelSep)
open KYFinalRank (ωSet)
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C}
variable {K : GroundType C} {Ω U : GroundType C}

/-- Recover the literal finite ultrafilter laws from the same internally
normal κ-measure object, including its actual relative complements. -/
def measure (M : GroundModelZF C) (h : NormalOn C K U) : GroundMeasure K where
  object := U
  whole := h.proper.1
  proper := fun h0 => (h.proper.2 ⟨∅,empty_ground C M⟩ h0).2 rfl
  upward := fun {A B} hab hb hA => h.upward A hA B ⟨hb,hab⟩
  inter := by
    intro A B hAK _ hA hB
    obtain ⟨S,hSU,hS⟩ := h.inter A hA B hB
    have he : S.val = A.val ∩ B.val := by
      ext z
      rw [ZFSet.mem_inter]
      exact ⟨fun hz => ((hS ⟨z,C.transitive hz S.property⟩).1 hz).2,
        fun hz => (hS ⟨z,C.transitive hz.1 A.property⟩).2 ⟨hAK hz.1,hz⟩⟩
    exact he ▸ hSU
  complement := by
    intro A hA
    constructor
    · intro hs ha
      have hsg := GroundDischarge.sep_ground_of_definable C M K.property
        (R:=fun z => z ∉ A.val) ⟨1,.not (.mem 0 1),(fun _ => A),fun _ _ => Iff.rfl⟩
      let S : GroundType C := ⟨K.val \ A.val,hsg⟩
      obtain ⟨B,hB,hCut⟩ := h.inter A ha S hs
      have he : B.val = ∅ := (ZFSet.eq_empty _).2 (fun z hz => by
        obtain ⟨_,hza,hzs⟩ := (hCut ⟨z,C.transitive hz B.property⟩).1 hz
        exact (ZFSet.mem_sdiff.1 hzs).2 hza)
      exact (h.proper.2 B hB).2 he
    · intro hn
      rcases h.ultra A hA with ha|⟨S,hs,hS⟩
      · exact (hn ha).elim
      · have he : S.val = K.val \ A.val := by
          ext z
          rw [ZFSet.mem_sdiff]
          exact ⟨fun hz => (hS ⟨z,C.transitive hz S.property⟩).1 hz,
            fun hz => (hS ⟨z,C.transitive hz.1 K.property⟩).2 hz⟩
        exact he ▸ hs

abbrev FunCode (K : GroundType C) (M : GroundModelZF C) := CodedFunction (C:=C) (M:=M) (K:=K)
abbrev Ult (K : GroundType C) (M : GroundModelZF C) (U : GroundType C) (hU : NormalOn C K U) :=
  Reduced (M:=M) (measure M hU)

def cls (hU : NormalOn C K U) (f : FunCode K M) : Ult K M U hU :=
  classOf baseClosure (internalMeasure (measure M hU)) f

theorem cls_surjective (hU : NormalOn C K U) : Function.Surjective (cls (M:=M) hU) := by
  intro a
  exact Quotient.inductionOn a (fun f => ⟨f,rfl⟩)

theorem cls_eq_iff (hU : NormalOn C K U) (f g : FunCode K M) :
    cls hU f = cls hU g ↔ traceSet K (agree f g) ∈ U.val := by
  exact ⟨@Quotient.exact _ (internalSetoid baseClosure (internalMeasure (measure M hU))) f g,
    @Quotient.sound _ (internalSetoid baseClosure (internalMeasure (measure M hU))) f g⟩

theorem mem_cls (hU : NormalOn C K U) (f g : FunCode K M) :
    reducedMem (measure M hU) (cls hU f) (cls hU g) ↔
      traceSet K (related GroundMem f g) ∈ U.val := Iff.rfl

/-- Convert one literal graph in the bounded ground pool to its unique
pointwise decoding; admissibility is witnessed by that same graph. -/
noncomputable def decodeGraph {B f : GroundType C}
    (h : GraphFunction f.val K.val B.val) : FunCode K M := by
  let out (i : Index C K) : GroundType C :=
    ⟨Classical.choose (h.total i.val i.property),
      C.transitive (Classical.choose_spec (h.total i.val i.property)).1 B.property⟩
  refine ⟨out,f,?_⟩
  funext i y
  apply propext
  exact ⟨fun e => e.symm ▸ (Classical.choose_spec (h.total i.val i.property)).2,
    fun hy => Subtype.ext (h.single _ _ _ hy (Classical.choose_spec (h.total i.val i.property)).2)⟩

theorem decodeGraph_read {B f : GroundType C} (h : GraphFunction f.val K.val B.val)
    (i : Index C K) (y : GroundType C) :
    ZFSet.pair i.val y.val ∈ f.val ↔ y = (decodeGraph (M:=M) h).val i := by
  exact ⟨fun hy => Subtype.ext (h.single _ _ _ hy (Classical.choose_spec (h.total i.val i.property)).2),
    fun he => he.symm ▸ (Classical.choose_spec (h.total i.val i.property)).2⟩

theorem decodeGraph_in_bound {B f : GroundType C} (h : GraphFunction f.val K.val B.val) (i : Index C K) :
    ((decodeGraph (M:=M) h).val i).val ∈ B.val :=
  (Classical.choose_spec (h.total i.val i.property)).1

theorem cls_mem_iff_LargeComparison (hU : NormalOn C K U)
    (f g : FunCode K M) (F G : GroundType C)
    (hF : ∀ i y, ZFSet.pair i.val y.val ∈ F.val ↔ y = f.val i)
    (hG : ∀ i y, ZFSet.pair i.val y.val ∈ G.val ↔ y = g.val i) :
    reducedMem (measure M hU) (cls hU f) (cls hU g) ↔ LargeComparison C true K U F G := by
  have point (i : Index C K) :
      Point C true (idx C K i) F G ↔ related GroundMem f g i := by
    constructor
    · rintro ⟨x,y,hx,hy,h⟩
      rwa [(hF i x).1 hx,(hG i y).1 hy] at h
    · intro h
      exact ⟨f.val i,g.val i,(hF i _).2 rfl,(hG i _).2 rfl,h⟩
  rw [mem_cls hU f g]
  constructor
  · intro hu
    let A : GroundType C := ⟨traceSet K (related GroundMem f g),
      traceSet_ground (M:=M) ((baseClosure (M:=M)).relatedOK f g)⟩
    refine ⟨A,hu,fun i => ?_⟩
    constructor
    · intro hi
      have hik := trace_subset (related GroundMem f g) hi
      let j : Index C K := ⟨i.val,hik⟩
      have he : idx C K j = i := Subtype.ext rfl
      exact ⟨hik,he ▸ (point j).2 ((mem_traceSet _ j).1 hi)⟩
    · rintro ⟨hi,hs⟩
      let j : Index C K := ⟨i.val,hi⟩
      have he : idx C K j = i := Subtype.ext rfl
      exact (mem_traceSet _ j).2 ((point j).1 (he.symm ▸ hs))
  · rintro ⟨A,hu,hA⟩
    have hsub : A.val ⊆ K.val := fun z hz => ((hA ⟨z,C.transitive hz A.property⟩).1 hz).1
    have he : A.val = traceSet K (related GroundMem f g) := by
      apply trace_ext hsub (trace_subset _)
      intro i
      exact (hA (idx C K i)).trans
        (⟨fun h => (mem_traceSet _ i).2 ((point i).1 h.2),
          fun h => ⟨i.property,(point i).2 ((mem_traceSet _ i).1 h)⟩⟩)
    exact he ▸ hu

def truncateF : Formula 4 :=
  .ex (.ex ((pairAt 2 1 0).and
    (Axioms.disj (pairMemAt 3 1 0)
      ((Formula.eq 0 5).and (Formula.not (.ex ((Formula.mem 0 5).and (pairMemAt 4 2 0))))))))

include M in
theorem realize_truncateF (p F B d a y : GroundType C)
    (hp : p.val = ZFSet.pair a.val y.val) :
    realize GroundMem truncateF (extend p ![F,B,d]) ↔
      ZFSet.pair a.val y.val ∈ F.val ∨
        (y = d ∧ ¬ ∃ z : GroundType C, z.val ∈ B.val ∧ ZFSet.pair a.val z.val ∈ F.val) := by
  simp only [truncateF,realize,ground_realize_pairAt C M,Axioms.realize_disj,realize_pairMemAt C M]
  change (∃ a' y' : GroundType C, p.val = ZFSet.pair a'.val y'.val ∧
    (ZFSet.pair a'.val y'.val ∈ F.val ∨ (y'=d ∧ ¬ ∃ z : GroundType C,
      z.val ∈ B.val ∧ ZFSet.pair a'.val z.val ∈ F.val))) ↔ _
  constructor
  · rintro ⟨a',y',he,h⟩
    obtain ⟨ha,hy⟩ := ZFSet.pair_inj.1 (he.symm.trans hp)
    rwa [show a'=a from Subtype.ext ha,show y'=y from Subtype.ext hy] at h
  · exact fun h => ⟨a,y,hp,h⟩

/-- Replace out-of-bound values by d via an exact ground Separation set. -/
theorem truncate (f : FunCode K M) (B d : GroundType C) (hd : d.val ∈ B.val) :
    ∃ G : GroundType C, ∃ hG : GraphFunction G.val K.val B.val,
      ∀ i, (f.val i).val ∈ B.val → (decodeGraph (M:=M) hG).val i = f.val i := by
  obtain ⟨F,hF⟩ := f.property
  have hread (i : Index C K) (y : GroundType C) :
      ZFSet.pair i.val y.val ∈ F.val ↔ y = f.val i :=
    (Iff.of_eq (congrFun (congrFun hF i) y)).symm
  let bound : GroundType C := ⟨ZFSet.prod K.val B.val,prod_ground C M K.property B.property⟩
  obtain ⟨G,hG⟩ := modelSep (n:=3) C M truncateF ![F,B,d] bound
  have edge (i : Index C K) (y : GroundType C) :
      ZFSet.pair i.val y.val ∈ G.val ↔
        y.val ∈ B.val ∧ (y = f.val i ∨ y=d ∧ (f.val i).val ∉ B.val) := by
    have hφ (p : GroundType C) (hp : p.val = ZFSet.pair i.val y.val) :
        realize GroundMem truncateF (extend p ![F,B,d]) ↔
          y = f.val i ∨ y=d ∧ (f.val i).val ∉ B.val := by
      rw [realize_truncateF (M:=M) p F B d (idx C K i) y hp]
      change (ZFSet.pair i.val y.val ∈ F.val ∨ y=d ∧ ¬ ∃ z : GroundType C,
        z.val ∈ B.val ∧ ZFSet.pair i.val z.val ∈ F.val) ↔ _
      rw [hread i y]
      suffices (∃ z : GroundType C, z.val ∈ B.val ∧ ZFSet.pair i.val z.val ∈ F.val) ↔
          (f.val i).val ∈ B.val by rw [this]
      exact ⟨fun ⟨z,hz,hz'⟩ => (hread i z).1 hz' ▸ hz,fun hz => ⟨f.val i,hz,(hread i _).2 rfl⟩⟩
    constructor
    · intro h
      let p : GroundType C := ⟨_,C.transitive h G.property⟩
      obtain ⟨hb,hp⟩ := (hG p).1 h
      have hb' : ZFSet.pair i.val y.val ∈ ZFSet.prod K.val B.val := hb
      exact ⟨(ZFSet.pair_mem_prod.1 hb').2,(hφ p rfl).1 hp⟩
    · rintro ⟨hy,h⟩
      have hp : ZFSet.pair i.val y.val ∈ bound.val := ZFSet.pair_mem_prod.2 ⟨i.property,hy⟩
      let p : GroundType C := ⟨_,C.transitive hp bound.property⟩
      exact (hG p).2 ⟨hp,(hφ p rfl).2 h⟩
  have hFun : GraphFunction G.val K.val B.val := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      let j : Index C K := ⟨i,hi⟩
      by_cases h : (f.val j).val ∈ B.val
      · exact ⟨_,h,(edge j _).2 ⟨h,.inl rfl⟩⟩
      · exact ⟨_,hd,(edge j d).2 ⟨hd,.inr ⟨rfl,h⟩⟩⟩
    · intro p hp
      exact ZFSet.mem_prod.1 (((hG ⟨p,C.transitive hp G.property⟩).1 hp).1)
    · intro i y z hy hz
      obtain ⟨hi,hyB⟩ := ZFSet.pair_mem_prod.1
        ((hG ⟨_,C.transitive hy G.property⟩).1 hy).1
      obtain ⟨_,hzB⟩ := ZFSet.pair_mem_prod.1
        ((hG ⟨_,C.transitive hz G.property⟩).1 hz).1
      let j : Index C K := ⟨i,hi⟩
      let y' : GroundType C := ⟨y,C.transitive hyB B.property⟩
      let z' : GroundType C := ⟨z,C.transitive hzB B.property⟩
      have hy' := (edge j y').1 hy
      have hz' := (edge j z').1 hz
      rcases hy'.2 with hye|⟨hye,hn⟩ <;> rcases hz'.2 with hze|⟨hze,hm⟩
      · exact congrArg Subtype.val (hye.trans hze.symm)
      · exact (hm (hye ▸ hyB)).elim
      · exact (hn (hze ▸ hzB)).elim
      · exact congrArg Subtype.val (hye.trans hze.symm)
  exact ⟨G,hFun,fun i hi => ((decodeGraph_read hFun i (f.val i)).1
    ((edge i (f.val i)).2 ⟨hi,.inl rfl⟩)).symm⟩

#print axioms measure
#print axioms cls_mem_iff_LargeComparison
#print axioms truncate

theorem bound_range (f : FunCode K M) (d : GroundType C) :
    ∃ B : GroundType C, B.val.IsTransitive ∧ d.val ∈ B.val ∧ ∀ i, (f.val i).val ∈ B.val := by
  obtain ⟨F,hF⟩ := f.property
  let a : GroundType C := ⟨{F.val,d.val},pair_ground C M F.property d.property⟩
  obtain ⟨B,hRoot⟩ := GroundRank.exists_least_ground_transitive C M a
  have hB := hRoot.2.1
  have hFB := hB.mem_trans (ZFSet.mem_pair.2 (.inl rfl) : F.val ∈ a.val) hRoot.1
  refine ⟨B,hB,hB.mem_trans (ZFSet.mem_pair.2 (.inr rfl) : d.val ∈ a.val) hRoot.1,?_⟩
  intro i
  have hpair : ZFSet.pair i.val (f.val i).val ∈ F.val :=
    (Iff.of_eq (congrFun (congrFun hF i) (f.val i))).1 rfl
  have hp := hB.mem_trans hpair hFB
  have hset : ({i.val,(f.val i).val} : ZFSet.{u}) ∈ ZFSet.pair i.val (f.val i).val :=
    ZFSet.mem_pair.2 (.inr rfl)
  exact hB.mem_trans (ZFSet.mem_pair.2 (.inr rfl)) (hB.mem_trans hset hp)

theorem all_inBound_cls (hU : NormalOn C K U) (f : FunCode K M)
    (B d : GroundType C) (hd : d.val ∈ B.val) (hB : ∀ i, (f.val i).val ∈ B.val) :
    ∃ G : GroundType C, ∃ hG : GraphFunction G.val K.val B.val,
      cls hU (decodeGraph hG) = cls hU f := by
  obtain ⟨G,hG,hfix⟩ := truncate f B d hd
  refine ⟨G,hG,(cls_eq_iff hU _ _).2 ?_⟩
  have he : agree (decodeGraph (M:=M) hG) f = (fun _ => True) :=
    funext fun i => propext ⟨fun _ => trivial,fun _ => hfix i (hB i)⟩
  rw [he,trace_whole]
  exact hU.proper.1

theorem predecessor_inBound (hU : NormalOn C K U) (x : Ult K M U hU)
    (B d F : GroundType C) (hd : d.val ∈ B.val) (hB : B.val.IsTransitive)
    (hF : GraphFunction F.val K.val B.val)
    (hx : reducedMem (M:=M) (measure M hU) x (cls hU (decodeGraph hF))) :
    ∃ G : GroundType C, ∃ hG : GraphFunction G.val K.val B.val,
      cls hU (decodeGraph hG) = x := by
  obtain ⟨f,rfl⟩ := cls_surjective (M:=M) hU x
  obtain ⟨G,hG,hfix⟩ := truncate f B d hd
  refine ⟨G,hG,(cls_eq_iff hU _ _).2 ?_⟩
  let U' := internalMeasure (M:=M) (measure M hU)
  have hsrc := (mem_cls hU f (decodeGraph hF)).1 hx
  exact U'.upwards (baseClosure.relatedOK f (decodeGraph hF))
    (baseClosure.agreeOK (decodeGraph hG) f)
    (fun i hi => hfix i (hB.mem_trans hi (decodeGraph_in_bound (M:=M) hF i))) hsrc

theorem actual_relative_wf (AC : GroundWellOrdering C) (hΩ : Ω.val = ωSet)
    (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U) :
    WellFounded (reducedMem (M:=M) (measure M hU)) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨x,hx⟩ => ?_⟩
  obtain ⟨f,hf⟩ := cls_surjective (M:=M) hU (x 0)
  let d : GroundType C := ⟨∅,empty_ground C M⟩
  obtain ⟨B,hB,hd,hBx⟩ := bound_range f d
  obtain ⟨D,R,_,hD,hR,_,hRwf⟩ := ActualBoundedGroundUltrapower.actual_bounded_rank C M AC Ω K U B hΩ hΩK hU
  let Q := {g : GroundType C // g.val ∈ D.val}
  let q (g : Q) : FunCode K M := decodeGraph ((hD g.val).1 g.property)
  have rep (n : ℕ) : ∃ g : Q, cls hU (q g) = x n := by
    induction n with
    | zero =>
      obtain ⟨G,hG,he⟩ := all_inBound_cls hU f B d hd hBx
      exact ⟨⟨G,(hD G).2 hG⟩,he.trans hf⟩
    | succ n ih =>
      obtain ⟨g,hg⟩ := ih
      have hh : reducedMem (M:=M) (measure M hU) (x (n+1)) (cls hU (q g)) := hg.symm ▸ hx n
      obtain ⟨G,hG,he⟩ := predecessor_inBound hU (x (n+1)) B d g.val hd hB
        ((hD g.val).1 g.property) hh
      exact ⟨⟨G,(hD G).2 hG⟩,he⟩
  choose g hg using rep
  have hDesc (n : ℕ) : GroundRelationRecursion.Edge C R (g (n+1)).val (g n).val := by
    have hh := hx n
    rw [← hg (n+1),← hg n] at hh
    exact (hR _ _).2 ⟨(g (n+1)).property,(g n).property,
      (cls_mem_iff_LargeComparison hU (q (g (n+1))) (q (g n)) _ _
        (decodeGraph_read ((hD _).1 (g (n+1)).property))
        (decodeGraph_read ((hD _).1 (g n).property))).1 hh⟩
  exact (wellFounded_iff_isEmpty_descending_chain.mp hRwf).false ⟨g,hDesc⟩

open KaragilaYuan.InternalLos.Ambient

theorem rel_small (hU : NormalOn C K U) (x : Ult K M U hU) :
    Nonempty (SmallPred.{u,u+1} (reducedMem (M:=M) (measure M hU)) x) := by
  obtain ⟨f,hf⟩ := cls_surjective (M:=M) hU x
  let d : GroundType C := ⟨∅,empty_ground C M⟩
  obtain ⟨B,hB,hd,hBx⟩ := bound_range f d
  obtain ⟨F,hF,he⟩ := all_inBound_cls hU f B d hd hBx
  obtain ⟨D,hD⟩ := ActualBoundedGroundUltrapower.pool C M K B
  let Q := {g : GroundType C // g.val ∈ D.val}
  have : Small.{u} Q := small_of_injective
    (f:=fun a : Q => (⟨a.val.val,a.property⟩ : D.val))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : D.val => x.val) h)))
  let q (g : Q) : Ult K M U hU := cls hU (decodeGraph ((hD g.val).1 g.property))
  let J := {g : Q // reducedMem (M:=M) (measure M hU) (q g) x}
  let e := equivShrink.{u} J
  refine ⟨⟨Shrink.{u} J,fun j => q (e.symm j).val,fun j => (e.symm j).property,?_⟩⟩
  intro y hy
  have hEq := he.trans hf
  obtain ⟨G,hG,h⟩ := predecessor_inBound hU y B d F hd hB hF (hEq.symm ▸ hy)
  let g : Q := ⟨G,(hD G).2 hG⟩
  have hq : q g = y := h
  let j : J := ⟨g,hq.symm ▸ hy⟩
  refine ⟨e j,?_⟩
  rw [e.symm_apply_apply]
  exact h

theorem rel_extensional (AC : GroundWellOrdering C) (hU : NormalOn C K U) :
    Extensional (reducedMem (M:=M) (measure M hU)) := by
  apply ultrapower_extensional baseClosure (internalMeasure (measure M hU))
    (uChoice_of_groundWellOrdering AC (measure M hU)) ⟨∅,empty_ground C M⟩
  intro x y h
  apply Subtype.ext
  ext z
  exact ⟨fun hz => (h ⟨z,C.transitive hz x.property⟩).1 hz,
    fun hz => (h ⟨z,C.transitive hz y.property⟩).2 hz⟩

/-- Relative ultrapower collapse of the prior ground itself, not an ambient
all-functions ultrapower. No externally complete measure is assumed. -/
noncomputable def collapse (AC : GroundWellOrdering C) (hΩ : Ω.val = ωSet)
    (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U) : Ult K M U hU → ZFSet.{u} :=
  toZFSet ∘ Ambient.collapse (actual_relative_wf (M:=M) AC hΩ hΩK hU) (fun x => (rel_small hU x).some)

theorem collapse_mem (AC : GroundWellOrdering C) (hΩ : Ω.val = ωSet)
    (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U) (x y : Ult K M U hU) :
    collapse AC hΩ hΩK hU x ∈ collapse AC hΩ hΩK hU y ↔ reducedMem (M:=M) (measure M hU) x y :=
  (mem_toZFSet_iff _ _).trans ((Ambient.collapse_iff _ _ (rel_extensional (M:=M) AC hU) x y).symm)

theorem collapse_injective (AC : GroundWellOrdering C) (hΩ : Ω.val = ωSet)
    (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U) :
    Function.Injective (collapse (M:=M) AC hΩ hΩK hU) :=
  toZFSet_injective.comp (Ambient.collapse_injective _ _ (rel_extensional AC hU))

theorem collapse_transitive (AC : GroundWellOrdering C) (hΩ : Ω.val = ωSet)
    (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U) :
    KYGroundModel.BoundedUltrapower.Tr (Set.range (collapse (M:=M) AC hΩ hΩK hU)) := by
  intro a b ha hb
  exact collapseRange_zf_transitive _ (fun x h => Ambient.collapse_transitive _ _ x _ h) hb ha

#print axioms actual_relative_wf
#print axioms collapse_mem
#print axioms collapse_injective
#print axioms collapse_transitive

abbrev Target (AC : GroundWellOrdering C) (hΩ : Ω.val = ωSet)
    (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U) :=
  {a : ZFSet.{u} // a ∈ Set.range (collapse (M:=M) AC hΩ hΩK hU)}

noncomputable def collapseIso (AC : GroundWellOrdering C) (hΩ : Ω.val = ωSet)
    (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U) :
    Ult K M U hU ≃ Target (M:=M) AC hΩ hΩK hU :=
  Equiv.ofBijective (fun x => ⟨collapse AC hΩ hΩK hU x,⟨x,rfl⟩⟩)
    ⟨fun _ _ h => collapse_injective AC hΩ hΩK hU (congrArg Subtype.val h),
      fun ⟨_,x,rfl⟩ => ⟨x,rfl⟩⟩

theorem realize_iso {A B : Type (u+1)} (R : A → A → Prop) (S : B → B → Prop) (e : A ≃ B)
    (he : ∀ x y, S (e x) (e y) ↔ R x y) {n} (φ : Formula n) (ρ : Fin n → A) :
    realize S φ (fun i => e (ρ i)) ↔ realize R φ ρ := by
  induction φ with
  | eq i j => exact e.injective.eq_iff
  | mem i j => exact he _ _
  | not q ih => exact not_congr (ih ρ)
  | and q r ihq ihr => exact (ihq ρ).and (ihr ρ)
  | ex q ih =>
    simp only [realize]
    have hEnv (x : A) :
        extend (e x) (fun i => e (ρ i)) = (fun i => e (extend x ρ i)) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨a,rfl⟩ := e.surjective b
      exact ⟨a,(ih (extend a ρ)).1 ((hEnv a) ▸ hb)⟩
    · rintro ⟨a,ha⟩
      exact ⟨e a,(hEnv a).symm ▸ (ih (extend a ρ)).2 ha⟩

/-- The actual diagonal map into the transitive collapsed prior ultrapower. -/
noncomputable def relativeJ (AC : GroundWellOrdering C) (hΩ : Ω.val = ωSet)
    (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U) (a : GroundType C) :
    Target (M:=M) AC hΩ hΩK hU :=
  collapseIso AC hΩ hΩK hU (diagonal (measure M hU) a)

theorem relativeJ_elementary (AC : GroundWellOrdering C) (hΩ : Ω.val = ωSet)
    (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U) {n} (φ : Formula n)
    (ρ : Fin n → GroundType C) :
    realize (fun x y : Target (M:=M) AC hΩ hΩK hU => x.val ∈ y.val)
      φ (fun i => relativeJ AC hΩ hΩK hU (ρ i)) ↔ realize GroundMem φ ρ :=
  (realize_iso _ _ (collapseIso AC hΩ hΩK hU) (collapse_mem AC hΩ hΩK hU) φ
    (fun i => diagonal (measure M hU) (ρ i))).trans
    (source_relative_diagonal_elementary AC (measure M hU) φ ρ)

#print axioms relativeJ_elementary

end KYGroundModel.ActualPriorGroundCollapse
