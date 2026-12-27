import KYPriorTargetTraces
import KYPriorCollapseInPrior

/-! Prior-owned representative choices for a prior-coded family of
elements of one actual target set. One transitive prior bound and its
internal rank table suffice for the entire family. -/
namespace KYGroundModel.ActualPriorGroundCollapse

open Set
open GroundDischarge GroundHS GroundOrbit GroundRelationRecursion
open KaragilaYuan.InternalLos
open PriorGroundUltrapower
open PriorEastonTransport
open UltrapowerSentence (NormalOn LargeComparison)
open CriticalSentenceParts (GraphFunction)
open WBaseClosure (modelSep)
open scoped Classical

universe u
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C}
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
    (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "c" => collapse (M:=M) AC hΩ hΩK hU

set_option maxHeartbeats 600000 in
/-- On a fixed prior bounded pool, the first-order ground recursion
computes the collapse of every same-bound representative. -/
theorem bounded_prior_table_value
    (B d E R G : GroundType C) (hd : d.val ∈ B.val) (hB : B.val.IsTransitive)
    (hE : ∀ f : GroundType C, f.val ∈ E.val ↔ GraphFunction f.val K.val B.val)
    (hR : ∀ f g : GroundType C, Edge C R f g ↔ f.val ∈ E.val ∧ g.val ∈ E.val ∧
      LargeComparison C true K U f g)
    (hG : RankTable C R E G)
    (hWF : WellFounded (fun (a b : {d : GroundType C // d.val ∈ E.val}) => Edge C R a.val b.val))
    (a v : GroundType C) (ha : a.val ∈ E.val) (hv : Edge C G a v) :
    (c) (cls hU (decodeGraph ((hE a).mp ha))) = v.val := by
  let Raw := {a : GroundType C // a.val ∈ E.val}
  let read (a : Raw) : FunCode K M := decodeGraph ((hE a.val).mp a.property)
  let represent (a : Raw) : Ult K M U hU := cls hU (read a)
  have cmp (a b : Raw) : Edge C R a.val b.val ↔
      reducedMem (M:=M) (measure M hU) (represent a) (represent b) := by
    have bridge := cls_mem_iff_LargeComparison hU (read a) (read b) a.val b.val
      (decodeGraph_read ((hE a.val).mp a.property))
      (decodeGraph_read ((hE b.val).mp b.property))
    exact (hR a.val b.val).trans
      ⟨fun hr => bridge.mpr hr.2.2,fun hr => ⟨a.property,b.property,bridge.mp hr⟩⟩
  have identify (a : Raw) : ∀ v : GroundType C, Edge C G a.val v →
      (c) (represent a) = v.val := by
    induction a using hWF.induction with
    | h a ih =>
      intro v hv
      ext z
      constructor
      · intro hz
        obtain ⟨y,hya,hy⟩ := (mem_priorCollapse_iff AC hΩ hΩK hU (represent a) z).mp hz
        obtain ⟨b,hb,hby⟩ := predecessor_inBound hU y B d a.val hd hB
          ((hE a.val).mp a.property) hya
        let b' : Raw := ⟨b,(hE b).mpr hb⟩
        have eq : represent b' = y := hby
        have edge := (cmp b' a).mpr (eq.symm ▸ hya)
        obtain ⟨w,hw⟩ := hG.total b b'.property
        have ew : w.val = z := (ih b' edge w hw).symm.trans ((congrArg (c) eq).trans hy)
        exact ew ▸ (hG.step a.val v a.property hv w).mpr ⟨b,b'.property,edge,hw⟩
      · intro hz
        let z' : GroundType C := ⟨z,C.transitive hz v.property⟩
        obtain ⟨b,hb,edge,val⟩ := (hG.step a.val v a.property hv z').mp hz
        let b' : Raw := ⟨b,hb⟩
        exact (mem_priorCollapse_iff AC hΩ hΩK hU (represent a) z).mpr
          ⟨represent b',(cmp b' a).mp edge,ih b' edge z' val⟩
  exact identify ⟨a,ha⟩ v hv

/-- Join the given sequence graph and the already computed prior
collapse table. Only actual stored Kuratowski edges are used. -/
def representativePairF : Formula 3 :=
  .ex <| .ex <| .ex <|
    (pairAt 3 2 1).and ((pairMemAt 4 2 0).and (pairMemAt 5 1 0))

include M in
theorem realize_representativePairF (p S G i f : GroundType C)
    (hp : p.val = ZFSet.pair i.val f.val) :
    realize GroundMem representativePairF (vec3 p S G) ↔
      ∃ x : GroundType C, ZFSet.pair i.val x.val ∈ S.val ∧ ZFSet.pair f.val x.val ∈ G.val := by
  simp only [representativePairF,realize,ground_realize_pairAt C M,realize_pairMemAt C M]
  change (∃ a b x : GroundType C, p.val = ZFSet.pair a.val b.val ∧
    ZFSet.pair a.val x.val ∈ S.val ∧ ZFSet.pair b.val x.val ∈ G.val) ↔ _
  constructor
  · rintro ⟨a,b,x,h,ha,hb⟩
    obtain ⟨ha',hb'⟩ := ZFSet.pair_inj.1 (hp.symm.trans h)
    exact ⟨x,ha'.symm ▸ ha,hb'.symm ▸ hb⟩
  · rintro ⟨x,hx,hf⟩
    exact ⟨i,f,x,hp,hx,hf⟩

set_option maxHeartbeats 850000 in
/-- Select the entire row of representatives *internally*: one bounded
ground table supplies all candidate classes; its exact joined relation
is prior-owned, and ground Choice chooses a literal function graph. -/
theorem prior_representative_family (b : GroundType V₁) (I S : GroundType C)
    (hS : GraphFunction S.val I.val b.val) :
    ∃ B E F : GroundType C, GraphFunction F.val I.val E.val ∧
      (∀ i f x : GroundType C, i.val ∈ I.val → ZFSet.pair i.val f.val ∈ F.val →
        ZFSet.pair i.val x.val ∈ S.val → ∃ hf : GraphFunction f.val K.val B.val,
          (c) (cls hU (decodeGraph hf)) = x.val) := by
  obtain ⟨q,hq⟩ := b.property
  obtain ⟨a,ha⟩ := cls_surjective (M:=M) hU q
  let d : GroundType C := ⟨∅,empty_ground C M⟩
  obtain ⟨B,hB,hd,hBq⟩ := bound_range a d
  obtain ⟨a',ha',haEq⟩ := all_inBound_cls hU a B d hd hBq
  have ha'Q : cls hU (decodeGraph (M:=M) ha') = q := haEq.trans ha
  obtain ⟨E,R,G,hE,hR,hG,hWF⟩ :=
    ActualBoundedGroundUltrapower.actual_bounded_rank C M AC Ω K U B hΩ hΩK hU
  let product : GroundType C := ⟨ZFSet.prod I.val E.val,prod_ground C M I.property E.property⟩
  obtain ⟨L,hL⟩ := modelSep (n:=2) C M representativePairF (vec2 S G) product
  have cand (i f : GroundType C) :
      ZFSet.pair i.val f.val ∈ L.val ↔ (i.val ∈ I.val ∧ f.val ∈ E.val) ∧
        ∃ x : GroundType C, ZFSet.pair i.val x.val ∈ S.val ∧ ZFSet.pair f.val x.val ∈ G.val := by
    let pair : GroundType C := ⟨_,rawPair_ground C M i.property f.property⟩
    exact (hL pair).trans ((ZFSet.pair_mem_prod).and (realize_representativePairF (M:=M) pair S G i f rfl))
  have all (i : Index C I) : ∃ f : GroundType C, ZFSet.pair i.val f.val ∈ L.val := by
    obtain ⟨x,hx,hpair⟩ := hS.total i.val i.property
    have hx' : x ∈ (c) q := hq.symm ▸ hx
    obtain ⟨y,hy,ey⟩ := (mem_priorCollapse_iff AC hΩ hΩK hU q x).mp hx'
    have hy' : reducedMem (M:=M) (measure M hU) y (cls hU (decodeGraph ha')) := ha'Q.symm ▸ hy
    obtain ⟨g,hg,hgy⟩ := predecessor_inBound hU y B d a' hd hB ha' hy'
    have gE := (hE g).mpr hg
    obtain ⟨v,hv⟩ := hG.total g gE
    have ev := bounded_prior_table_value (M:=M) AC hΩ hΩK hU B d E R G hd hB hE hR hG hWF g v gE hv
    have eq : v.val = x := ev.symm.trans ((congrArg (c) hgy).trans ey)
    refine ⟨g,(cand (idx C I i) g).mpr ⟨⟨i.property,gE⟩,v,?_ ,hv⟩⟩
    exact eq.symm ▸ hpair
  obtain ⟨S',hS',subset⟩ := choiceGraph (M:=M) (K:=I) AC L all
  obtain ⟨F,hF⟩ := modelSep (n:=1) C M (.mem 0 1) (fun _ => S') product
  have trim (i f : GroundType C) : ZFSet.pair i.val f.val ∈ F.val ↔
      (i.val ∈ I.val ∧ f.val ∈ E.val) ∧ ZFSet.pair i.val f.val ∈ S'.val := by
    let pair : GroundType C := ⟨_,rawPair_ground C M i.property f.property⟩
    exact (hF pair).trans (ZFSet.pair_mem_prod.and Iff.rfl)
  have full : GraphFunction F.val I.val E.val := by
    refine ⟨?_,?_ ,?_⟩
    · intro i hi
      let j : Index C I := ⟨i,hi⟩
      obtain ⟨f,hf,_⟩ := hS' j
      have hfE := ((cand (idx C I j) f).mp (subset j f hf)).1.2
      exact ⟨f.val,hfE,(trim (idx C I j) f).mpr ⟨⟨hi,hfE⟩,hf⟩⟩
    · intro p hp
      let p' : GroundType C := ⟨p,C.transitive hp F.property⟩
      exact ZFSet.mem_prod.mp ((hF p').mp hp).1
    · intro i y z hy hz
      have componentsY := pair_components_ground C F.property hy
      have componentsZ := pair_components_ground C F.property hz
      let i' : GroundType C := ⟨i,componentsY.1⟩
      let y' : GroundType C := ⟨y,componentsY.2⟩
      let z' : GroundType C := ⟨z,componentsZ.2⟩
      let j : Index C I := ⟨i,((trim i' y').mp hy).1.1⟩
      obtain ⟨f,_,hf⟩ := hS' j
      have yEq : y' = f := hf y' ((trim i' y').mp hy).2
      have zEq : z' = f := hf z' ((trim i' z').mp hz).2
      exact congrArg Subtype.val (yEq.trans zEq.symm)
  refine ⟨B,E,F,full,?_⟩
  intro i f x hi hf hx
  let j : Index C I := ⟨i.val,hi⟩
  have hf' := ((trim i f).mp hf).2
  obtain ⟨⟨_,hfE⟩,y,hy,hGf⟩ := (cand i f).mp (subset j f hf')
  have hEq : y.val = x.val := hS.single i.val y.val x.val hy hx
  exact ⟨(hE f).mp hfE,
    (bounded_prior_table_value (M:=M) AC hΩ hΩK hU B d E R G hd hB hE hR hG hWF f y hfE hGf).trans hEq⟩

#print axioms bounded_prior_table_value
#print axioms prior_representative_family
end KYGroundModel.ActualPriorGroundCollapse
