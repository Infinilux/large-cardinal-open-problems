import KYActualPriorGroundCollapse

set_option maxHeartbeats 1000000
set_option Elab.async false

/-! Internal completeness and normality give exact ordinal tails and
literal critical seed in the actual prior-relative ultrapower. No ambient
cardinal or external closure assumptions are used. -/

namespace KYGroundModel.ActualPriorGroundCollapse
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open KYGroundModel.PriorGroundUltrapower
open KYGroundModel.WBaseClosure (modelSep)
open KYFinalRank (ωSet)
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C}
variable {K Ω U : GroundType C}

private theorem hPartsFromGraph {g a b i j : ZFSet.{u}}
    (h : GraphFunction g a b) (he : ZFSet.pair i j ∈ g) :
    ZFSet.pair i j ∈ ZFSet.prod a b := by
  obtain ⟨x,hx,y,hy,hp⟩ := h.entries _ he
  exact hp.symm ▸ ZFSet.pair_mem_prod.2 ⟨hx,hy⟩

private def coSingletonPairF : Formula 2 :=
  .ex (.ex ((pairAt 2 1 0).and (traceAt 3 0 (.not (.eq 0 2)))))

include M in
private theorem realize_coSingletonPairF (p j s : GroundType C)
    (hp : p.val = ZFSet.pair j.val s.val) :
    realize GroundMem coSingletonPairF (vec2 p K) ↔
      ∀ i : GroundType C, i.val ∈ s.val ↔ i.val ∈ K.val ∧ i ≠ j := by
  simp only [coSingletonPairF,realize,ground_realize_pairAt C M,realize_traceAt C]
  change (∃ a b : GroundType C, p.val = ZFSet.pair a.val b.val ∧
    ∀ i : GroundType C, i.val ∈ b.val ↔ i.val ∈ K.val ∧ i ≠ a) ↔ _
  constructor
  · rintro ⟨a,b,he,h⟩
    obtain ⟨ha,hb⟩ := ZFSet.pair_inj.mp (he.symm.trans hp)
    rwa [show a = j from Subtype.ext ha,show b = s from Subtype.ext hb] at h
  · exact fun h => ⟨j,s,hp,h⟩

include M in
/-- The family of co-singletons indexed by α is an actual prior graph.
It is formed by bounded Separation from α × U; it is not an ambient
family asserted to lie in the ground. -/
theorem coSingletonGraph (hU : NormalOn C K U) (α : GroundType C)
    (hα : α.val ⊆ K.val) :
    ∃ F : GroundType C, GraphFunction F.val α.val U.val ∧
      ∀ j s : GroundType C, j.val ∈ α.val → s.val ∈ U.val →
        (ZFSet.pair j.val s.val ∈ F.val ↔
          ∀ i : GroundType C, i.val ∈ s.val ↔ i.val ∈ K.val ∧ i ≠ j) := by
  let B : GroundType C := ⟨ZFSet.prod α.val U.val,prod_ground C M α.property U.property⟩
  obtain ⟨F,hF⟩ := modelSep (n:=1) C M coSingletonPairF (extend K emptyEnv) B
  have hParts : F.val ⊆ B.val := fun z hz => ((hF ⟨z,C.transitive hz F.property⟩).1 hz).1
  have hRead (j s : GroundType C) (hj : j.val ∈ α.val) (hs : s.val ∈ U.val) :
      ZFSet.pair j.val s.val ∈ F.val ↔
        ∀ i : GroundType C, i.val ∈ s.val ↔ i.val ∈ K.val ∧ i ≠ j := by
    have hp : ZFSet.pair j.val s.val ∈ B.val := ZFSet.pair_mem_prod.2 ⟨hj,hs⟩
    let p : GroundType C := ⟨_,C.transitive hp B.property⟩
    exact (hF p).trans ((and_iff_right hp).trans (realize_coSingletonPairF (M:=M) p j s rfl))
  refine ⟨F,⟨?_,fun _ hp => ZFSet.mem_prod.1 (hParts hp),?_⟩,hRead⟩
  · intro j hj
    let a : GroundType C := ⟨j,C.transitive hj α.property⟩
    obtain ⟨s,hs,hex⟩ := hU.nonprincipal a (hα hj)
    exact ⟨s.val,hs,(hRead a s hj hs).2 hex⟩
  · intro j s t hs ht
    obtain ⟨hj,hsu⟩ := ZFSet.pair_mem_prod.1 (hParts hs)
    have htu := (ZFSet.pair_mem_prod.1 (hParts ht)).2
    let a : GroundType C := ⟨j,C.transitive hj α.property⟩
    let b : GroundType C := ⟨s,C.transitive hsu U.property⟩
    let c : GroundType C := ⟨t,C.transitive htu U.property⟩
    have hb := (hRead a b hj hsu).1 hs
    have hc := (hRead a c hj htu).1 ht
    ext z
    exact ⟨fun hz => (hc ⟨z,C.transitive hz b.property⟩).2
        ((hb ⟨z,C.transitive hz b.property⟩).1 hz),
      fun hz => (hb ⟨z,C.transitive hz c.property⟩).2
        ((hc ⟨z,C.transitive hz c.property⟩).1 hz)⟩

include M in
/-- κ-completeness of the internal co-singleton family excludes all of a
proper ordinal initial segment. -/
theorem complement_initial_large (hU : NormalOn C K U)
    (hK : K.val.IsTransitive) (α : GroundType C) (hα : α.val ∈ K.val) :
    K.val \ α.val ∈ U.val := by
  obtain ⟨F,hF,hRead⟩ := coSingletonGraph (M:=M) hU α
    (fun _ hz => hK.mem_trans hz hα)
  obtain ⟨s,hs,hS⟩ := hU.complete α hα F hF
  have he : s.val = K.val \ α.val := by
    ext z
    rw [ZFSet.mem_sdiff]
    constructor
    · intro hz
      let i : GroundType C := ⟨z,C.transitive hz s.property⟩
      obtain ⟨hKz,hf⟩ := (hS i).1 hz
      refine ⟨hKz,fun hzα => ?_⟩
      obtain ⟨b,hb,hjb⟩ := hF.total z hzα
      let t : GroundType C := ⟨b,C.transitive hb U.property⟩
      exact (((hRead i t hzα hb).1 hjb i).1 (hf i hzα t hjb)).2 rfl
    · rintro ⟨hzK,hzα⟩
      let i : GroundType C := ⟨z,C.transitive hzK K.property⟩
      refine (hS i).2 ⟨hzK,?_⟩
      intro j hj t ht
      have htu := (ZFSet.pair_mem_prod.1 (hPartsFromGraph hF ht)).2
      exact ((hRead j t hj htu).1 ht i).2
        ⟨hzK,fun he => hzα (by
          have e : z = j.val := congrArg Subtype.val he
          rwa [e])⟩
  exact he ▸ hs

include M in
theorem ordinal_tail_large (hU : NormalOn C K U) (hK : K.val.IsOrdinal)
    (β : GroundType C) (hβ : β.val ∈ K.val) :
    traceSet K (fun i => β.val ∈ i.val) ∈ U.val := by
  let A : GroundType C := ⟨K.val \ β.val,
    sep_ground_of_definable C M K.property (R:=fun z => z ∉ β.val)
      ⟨1,.not (.mem 0 1),(fun _ => β),fun _ _ => Iff.rfl⟩⟩
  have hA : A.val ∈ U.val := complement_initial_large (M:=M) hU hK.isTransitive β hβ
  obtain ⟨B,hB,heB⟩ := hU.nonprincipal β hβ
  obtain ⟨S,hS,heS⟩ := hU.inter A hA B hB
  have he : S.val = traceSet K (fun i => β.val ∈ i.val) := by
    apply trace_ext (hU.proper.2 S hS).1 (trace_subset _)
    intro i
    rw [mem_traceSet]
    have hi := heS (idx C K i)
    rw [heB] at hi
    change i.val ∈ S.val ↔ i.val ∈ K.val ∧
      (i.val ∈ K.val \ β.val ∧ (i.val ∈ K.val ∧ idx C K i ≠ β)) at hi
    rw [ZFSet.mem_sdiff] at hi
    refine hi.trans ⟨fun h => ?_,fun h => ?_⟩
    · rcases ZFSet.IsOrdinal.mem_trichotomous (hK.mem hβ) (hK.mem i.property) with hb|hb|hb
      · exact hb
      · exact (h.2.2.2 (Subtype.ext hb.symm)).elim
      · exact (h.2.1.2 hb).elim
    · refine ⟨i.property,⟨i.property,fun hn => ?_⟩,i.property,fun hn => ?_⟩
      · exact ZFSet.mem_irrefl _ ((hK.mem hβ).isTransitive.mem_trans h hn)
      · have e : i.val = β.val := congrArg Subtype.val hn
        rw [e] at h
        exact ZFSet.mem_irrefl _ h
  exact he ▸ hS

#print axioms coSingletonGraph
#print axioms ordinal_tail_large

end KYGroundModel.ActualPriorGroundCollapse
