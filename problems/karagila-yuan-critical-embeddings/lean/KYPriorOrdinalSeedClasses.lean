import KYPriorOrdinalTail

set_option maxHeartbeats 1000000
set_option Elab.async false

namespace KYGroundModel.ActualPriorGroundCollapse
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYGroundModel.PriorGroundUltrapower
open KYGroundModel.WBaseClosure (modelSep)
open KYFinalRank (ωSet)
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C}
variable {K Ω U : GroundType C}

private def diagonalPair : Formula 1 := .ex (pairAt 1 0 0)

include M in
/-- Actual prior-ground Kuratowski graph of the identity on the index. -/
theorem indexIdentity_graph :
    (data C M K).GraphOK (fun i y => y = idx C K i) := by
  let B : GroundType C := ⟨ZFSet.prod K.val K.val,prod_ground C M K.property K.property⟩
  obtain ⟨F,hF⟩ := modelSep (n:=0) C M diagonalPair emptyEnv B
  have hdiag (p : GroundType C) :
      realize GroundMem diagonalPair (extend p emptyEnv) ↔
        ∃ a : GroundType C, p.val = ZFSet.pair a.val a.val := by
    simp only [diagonalPair,realize,ground_realize_pairAt C M]
    rfl
  refine ⟨F,?_⟩
  funext i y
  apply propext
  constructor
  · rintro rfl
    have hp : ZFSet.pair i.val (idx C K i).val ∈ B.val :=
      ZFSet.pair_mem_prod.2 ⟨i.property,i.property⟩
    let p : GroundType C := ⟨_,C.transitive hp B.property⟩
    exact (hF p).2 ⟨hp,(hdiag p).2 ⟨idx C K i,rfl⟩⟩
  · intro hp
    let p : GroundType C := ⟨_,C.transitive hp F.property⟩
    obtain ⟨a,ha⟩ := (hdiag p).1 ((hF p).1 hp).2
    obtain ⟨e₁,e₂⟩ := ZFSet.pair_inj.1 ha
    exact Subtype.ext (e₂.trans e₁.symm)

def indexIdentity : FunCode K M :=
  ⟨idx C K,indexIdentity_graph (M:=M)⟩

def ordinalIdentitySeed (hU : NormalOn C K U) : Ult K M U hU := cls hU indexIdentity

/-- Internal pressing down applied to a real prior-coded representative.
The raw representative may leave the index; a genuine ground truncation
makes the exact graph to which normality applies. -/
theorem regressive_cls_eq_const (hU : NormalOn C K U) (hK : K.val.IsTransitive)
    (d : GroundType C) (hd : d.val ∈ K.val)
    (f : FunCode K M) (S : GroundType C) (hS : S.val ∈ U.val)
    (reg : ∀ i : Index C K, i.val ∈ S.val → (f.val i).val ∈ i.val) :
    ∃ a : GroundType C, a.val ∈ K.val ∧ cls hU f = diagonal (measure M hU) a := by
  obtain ⟨G,hG,hFix⟩ := truncate f K d hd
  have hReg (i y : GroundType C) (hi : i.val ∈ S.val) (hy : ZFSet.pair i.val y.val ∈ G.val) :
      y.val ∈ i.val := by
    let a : Index C K := ⟨i.val,(hU.proper.2 S hS).1 hi⟩
    have ha := reg a hi
    have hval := (decodeGraph_read (M:=M) hG a y).1 hy
    rw [hFix a (hK.mem_trans ha a.property)] at hval
    exact hval.symm ▸ ha
  obtain ⟨a,ha,T,hT,hRead⟩ := hU.normal G hG S hS (fun i hi y hy => hReg i y hi hy)
  obtain ⟨A,hA,hAR⟩ := hU.inter S hS T hT
  refine ⟨a,ha,(cls_eq_iff hU _ (IFun.constant (data C M K) a)).2 ?_⟩
  let W : GroundType C := ⟨traceSet K (agree f (IFun.constant (data C M K) a)),
    traceSet_ground (M:=M) (baseClosure.agreeOK f (IFun.constant (data C M K) a))⟩
  apply hU.upward A hA W
  refine ⟨trace_subset _,?_⟩
  intro z hz
  have hAr := (hAR ⟨z,C.transitive hz A.property⟩).1 hz
  let i : Index C K := ⟨z,hAr.1⟩
  have hf := reg i hAr.2.1
  have ht := ((hRead (idx C K i)).1 hAr.2.2).2
  have he := (decodeGraph_read (M:=M) hG i a).1 ht
  rw [hFix i (hK.mem_trans hf i.property)] at he
  exact (mem_traceSet _ i).2 he.symm

theorem predecessor_ordinalIdentitySeed (hU : NormalOn C K U) (hK : K.val.IsOrdinal)
    (d : GroundType C) (hd : d.val ∈ K.val) (x : Ult K M U hU) :
    reducedMem (measure M hU) x (ordinalIdentitySeed hU) ↔
      ∃ a : GroundType C, a.val ∈ K.val ∧ x = diagonal (measure M hU) a := by
  constructor
  · intro hx
    obtain ⟨f,rfl⟩ := cls_surjective (M:=M) hU x
    let S : GroundType C := ⟨traceSet K (related GroundMem f (indexIdentity (K:=K) (M:=M))),
      traceSet_ground (M:=M) (baseClosure.relatedOK f indexIdentity)⟩
    have hS : S.val ∈ U.val := (mem_cls hU f indexIdentity).1 hx
    exact regressive_cls_eq_const hU hK.isTransitive d hd f S hS
      (fun i hi => (mem_traceSet _ i).1 hi)
  · rintro ⟨a,ha,rfl⟩
    apply (mem_cls hU (IFun.constant (data C M K) a) indexIdentity).2
    exact ordinal_tail_large (M:=M) hU hK a ha

theorem cls_diag_mem_iff (hU : NormalOn C K U) (a b : GroundType C) :
    reducedMem (M:=M) (measure M hU) (diagonal (measure M hU) a) (diagonal (measure M hU) b) ↔
      a.val ∈ b.val := by
  rw [show diagonal (M:=M) (measure M hU) a = cls hU (IFun.constant (data C M K) a) from rfl,
    show diagonal (M:=M) (measure M hU) b = cls hU (IFun.constant (data C M K) b) from rfl,mem_cls]
  change traceSet K (fun _ => a.val ∈ b.val) ∈ U.val ↔ a.val ∈ b.val
  by_cases h : a.val ∈ b.val
  · have he : (fun _ : Index C K => a.val ∈ b.val) = (fun _ => True) :=
      funext (fun _ => propext (iff_true_intro h))
    rw [he,trace_whole]
    exact ⟨fun _ => h,fun _ => hU.proper.1⟩
  · have he : (fun _ : Index C K => a.val ∈ b.val) = (fun _ => False) :=
      funext (fun _ => propext (iff_false_intro h))
    rw [he,trace_empty]
    exact ⟨fun hz => ((measure M hU).proper hz).elim,fun hz => (h hz).elim⟩

theorem predecessor_diag_under_index (hU : NormalOn C K U) (hK : K.val.IsOrdinal)
    (d : GroundType C) (hd : d.val ∈ K.val) (b : GroundType C) (hb : b.val ∈ K.val)
    (x : Ult K M U hU) :
    reducedMem (measure M hU) x (diagonal (measure M hU) b) ↔
      ∃ a : GroundType C, a.val ∈ b.val ∧ x = diagonal (measure M hU) a := by
  constructor
  · intro hx
    obtain ⟨f,rfl⟩ := cls_surjective (M:=M) hU x
    let g := IFun.constant (data C M K) b
    let S : GroundType C := ⟨traceSet K (related GroundMem f g),
      traceSet_ground (M:=M) (baseClosure.relatedOK f g)⟩
    let T : GroundType C := ⟨traceSet K (related GroundMem g (indexIdentity (K:=K) (M:=M))),
      traceSet_ground (M:=M) (baseClosure.relatedOK g indexIdentity)⟩
    have hS : S.val ∈ U.val := (mem_cls hU f g).1 hx
    have hT : T.val ∈ U.val := ordinal_tail_large (M:=M) hU hK b hb
    obtain ⟨E,hE,hER⟩ := hU.inter S hS T hT
    have hReg (i : Index C K) (hi : i.val ∈ E.val) : (f.val i).val ∈ i.val := by
      obtain ⟨_,hs,ht⟩ := (hER (idx C K i)).1 hi
      have hfb : (f.val i).val ∈ b.val := (mem_traceSet _ i).1 hs
      have hbi : b.val ∈ i.val := (mem_traceSet _ i).1 ht
      exact (hK.mem i.property).isTransitive.mem_trans hfb hbi
    obtain ⟨a,_,he⟩ := regressive_cls_eq_const hU hK.isTransitive d hd f E hE hReg
    exact ⟨a,(cls_diag_mem_iff hU a b).1 (he ▸ hx),he⟩
  · rintro ⟨a,ha,rfl⟩
    exact (cls_diag_mem_iff hU a b).2 ha

theorem ordinalIdentitySeed_mem_diag (hU : NormalOn C K U) :
    reducedMem (M:=M) (measure M hU) (ordinalIdentitySeed hU) (diagonal (measure M hU) K) := by
  apply (mem_cls hU indexIdentity (IFun.constant (data C M K) K)).2
  have he : related GroundMem (indexIdentity (K:=K) (M:=M)) (IFun.constant (data C M K) K) =
      (fun _ => True) := funext fun i => propext ⟨fun _ => trivial,fun _ => i.property⟩
  rw [he,trace_whole]
  exact hU.proper.1

#print axioms indexIdentity_graph
#print axioms regressive_cls_eq_const
#print axioms predecessor_ordinalIdentitySeed
#print axioms predecessor_diag_under_index

end KYGroundModel.ActualPriorGroundCollapse
