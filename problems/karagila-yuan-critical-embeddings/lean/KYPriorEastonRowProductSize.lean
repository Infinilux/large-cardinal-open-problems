import KYPriorEastonMerge
import KYPriorEastonRowProduct

set_option maxHeartbeats 800000
set_option Elab.async false

/-! Local moved-row size under composition. A composed move either starts
with an old h-move (its h-source uniquely determines the composed result),
or h fixes its input and the result itself is an old g-move. Both source
assignments and local size witnesses are admitted in the prior model. -/
namespace KYGroundModel.PriorEastonRowProduct
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open KYGroundModel.PriorEastonConditions
open KYGroundModel.PriorEastonRows
open KYGroundModel.PriorEastonAction
open KYGroundModel.PriorEastonFiniteJoin
open KYGroundModel.WBaseClosure (modelSep)
open scoped Classical
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

def LeftLink (g Zero a y x : T) : Prop :=
  ∃ n i t j : T, x.val = tuple a.val n.val i.val t.val Zero.val ∧
    y.val = tuple a.val n.val i.val j.val Zero.val ∧ RowValue C g Zero a n t j

def leftLinkAt {k} (g Zero a y x : Fin k) : Formula k :=
  .ex (.ex (.ex (.ex ((tupleAt (up4 x) (up4 a) 3 2 1 (up4 Zero)).and
    ((tupleAt (up4 y) (up4 a) 3 2 0 (up4 Zero)).and
      (rowValueAt (up4 g) (up4 Zero) (up4 a) 3 1 0))))))

include M in
theorem realize_leftLinkAt {k} (g Zero a y x : Fin k) (η : Fin k → T) :
    realize GroundMem (leftLinkAt g Zero a y x) η ↔
      LeftLink C (η g) (η Zero) (η a) (η y) (η x) := by
  simp only [leftLinkAt,LeftLink,realize,realize_tupleAt (M:=M),realize_rowValueAt (M:=M),up4]
  rfl

def leftValueF : Formula 6 :=
  .ex (.ex ((pairAt 2 1 0).and (boundedEx 6
    ((leftLinkAt 4 5 6 2 0).and (pairMemAt 8 0 1)))))

include M in
theorem realize_leftValueF (p g Zero a D I y z : T) (hp : p.val=ZFSet.pair y.val z.val) :
    realize GroundMem leftValueF (extend p ![g,Zero,a,D,I]) ↔
      ∃ x : T, x.val∈D.val ∧ LeftLink C g Zero a y x ∧ ZFSet.pair x.val z.val∈I.val := by
  simp only [leftValueF,realize,ground_realize_pairAt C M,realize_boundedEx C,
    realize_leftLinkAt C (M:=M),realize_pairMemAt C M]
  change (∃ y' z' : T, p.val=ZFSet.pair y'.val z'.val ∧
    ∃ x : T, x.val∈D.val ∧ LeftLink C g Zero a y' x ∧ ZFSet.pair x.val z'.val∈I.val) ↔ _
  constructor
  · rintro ⟨y',z',he,h⟩
    obtain ⟨hy,hz⟩ := ZFSet.pair_inj.1 (he.symm.trans hp)
    rwa [show y'=y from Subtype.ext hy,show z'=z from Subtype.ext hz] at h
  · exact fun h => ⟨y,z,hp,h⟩

def graphCutF : Formula 2 := .mem 0 1

include M in
theorem product_local_size {Ω K A L Bit R q g h Zero : T}
    (hS : KYGroundModel.PriorEastonAssembly.StageData C Ω K A L R)
    (hG : Condition C g A Ω L Bit R) (hH : Condition C h A Ω L Bit R)
    (hRowsG : Rows C g A Ω L Zero) (hRowsH : Rows C h A Ω L Zero)
    (hq : ∀ z : T, z.val∈q.val ↔ ProductEntry C g h Zero A Ω L z)
    (joinSmall : ∀ α D E I J β₁ β₂ : T,
      Ω.val ∈ α.val → PriorEastonStages.Cardinal C α → β₁.val∈α.val → β₂.val∈α.val →
      InjectiveGraph C I D β₁ → InjectiveGraph C J E β₂ →
      ∃ Γ F : T, Γ.val∈α.val ∧ InjectiveGraph C F (union C M D E) Γ) :
    SmallAt C q A L := by
  intro a ha
  obtain ⟨α,H,IH,βh,hβh,hα,hHExact,hIH,hIHone⟩ := hH.size a ha
  obtain ⟨α',G,IG,βg,hβg,hα',hGExact,hIG,hIGone⟩ := hG.size a ha
  have hαEq : α'=α := Subtype.ext (hS.graph.single _ _ _ hα' hα)
  subst α'
  let hGraph := extensional_injection C hIH hIHone
  let gGraph := extensional_injection C hIG hIGone
  obtain ⟨D,hDpr⟩ := modelSep (n:=1) C M (.ex (pairAt 1 2 0)) (fun _ => a) q
  have hD (z : T) : z.val∈D.val ↔ z.val∈q.val ∧ First C a z := by
    have hh := hDpr z
    simp only [realize,ground_realize_pairAt C M] at hh
    exact hh
  obtain ⟨D₁,hD₁r⟩ := modelSep (n:=4) C M
    (boundedEx 4 (leftLinkAt 2 3 4 1 0)) ![g,Zero,a,H] D
  have hD₁ (y : T) : y.val∈D₁.val ↔ y.val∈D.val ∧ ∃ x : T, x.val∈H.val ∧ LeftLink C g Zero a y x := by
    have h := hD₁r y
    simp only [realize_boundedEx C,realize_leftLinkAt C (M:=M)] at h
    exact h
  obtain ⟨D₂,hD₂r⟩ := modelSep (n:=1) C M (.not (.mem 0 1)) (fun _ => D₁) D
  have hD₂ (y : T) : y.val∈D₂.val ↔ y.val∈D.val ∧ y.val∉D₁.val := hD₂r y
  have inH {x : T} (hx : x.val∈H.val) : x.val∈h.val := ((hHExact x).1 hx).1
  have left_keys {y x : T} (hx : x.val∈H.val) (hl : LeftLink C g Zero a y x) :
      ∃ n i t j : T, x.val=tuple a.val n.val i.val t.val Zero.val ∧
        y.val=tuple a.val n.val i.val j.val Zero.val ∧ n.val∈Ω.val ∧
        i.val∈α.val ∧ t.val∈α.val ∧ j.val∈α.val ∧ RowValue C g Zero a n t j := by
    obtain ⟨n,i,t,j,hx',hy',hr⟩ := hl
    obtain ⟨_,hn,_,b,hb,hi,ht⟩ := legal_of_tuple C hH (hx' ▸ inH hx)
    have he : b=α := Subtype.ext (hS.graph.single _ _ _ hb hα)
    subst b
    exact ⟨n,i,t,j,hx',hy',hn,hi,ht,value_in_bound C hG hS.graph hα ht hr,hr⟩
  have left_fn {y x x' : T} (hx : x.val∈H.val) (hx' : x'.val∈H.val)
      (hl : LeftLink C g Zero a y x) (hl' : LeftLink C g Zero a y x') : x=x' := by
    obtain ⟨n,i,t,j,hxE,hyE,hn,hi,ht,hj,hr⟩ := left_keys hx hl
    obtain ⟨n',i',t',j',hxE',hyE',_,_,ht',_,hr'⟩ := left_keys hx' hl'
    obtain ⟨_,hn',hi',hj',_⟩ := tuple_inj C (hyE.symm.trans hyE')
    subst n'; subst i'; subst j'
    have he := (hRowsH.permutation a ha n hn α hα).single i hi t ht t' ht'
      ⟨.inl (hxE ▸ inH hx),.inl (hxE' ▸ inH hx')⟩
    exact Subtype.ext (hxE.trans (he.symm ▸ hxE'.symm))
  have left_inj {y y' x : T} (hx : x.val∈H.val)
      (hl : LeftLink C g Zero a y x) (hl' : LeftLink C g Zero a y' x) : y=y' := by
    obtain ⟨n,i,t,j,hxE,hyE,hn,_,ht,hj,hr⟩ := left_keys hx hl
    obtain ⟨n',i',t',j',hxE',hyE',_,_,_,hj',hr'⟩ := left_keys hx hl'
    obtain ⟨_,hn',hi',ht',_⟩ := tuple_inj C (hxE.symm.trans hxE')
    subst n'; subst i'; subst t'
    have he := (hRowsG.permutation a ha n hn α hα).single t ht j hj j' hj' ⟨hr,hr'⟩
    exact Subtype.ext (hyE.trans (he.symm ▸ hyE'.symm))
  have right_old (y : T) (hy : y.val∈D₂.val) : y.val∈G.val := by
    obtain ⟨hyD,hy₁⟩ := (hD₂ y).1 hy
    obtain ⟨hyq,t,ht⟩ := (hD y).1 hyD
    obtain ⟨a',n,i,j,he,_,_,hne,_,_,_,_,m,_,hh,hg⟩ := (hq y).1 hyq
    have hae : a=a' := Subtype.ext (ZFSet.pair_inj.1 (ht.symm.trans he)).1
    subst a'
    rcases hh with hh|⟨him,_⟩
    · let p : T := ⟨_,C.transitive hh h.property⟩
      have ht' := (pair_components_ground C h.property hh).2
      have hpH := (hHExact p).2 ⟨hh,⟨_,ht'⟩,rfl⟩
      exact (hy₁ ((hD₁ y).2 ⟨hyD,p,hpH,n,i,m,j,rfl,he,hg⟩)).elim
    · subst m
      rcases hg with hg|⟨hh,_⟩
      · have htg := (pair_components_ground C g.property hg).2
        exact (hGExact y).2 ⟨he.symm ▸ hg,⟨_,htg⟩,he⟩
      · exact (hne hh).elim
  let U₁ : T := ⟨ZFSet.prod D₁.val βh.val,prod_ground C M D₁.property βh.property⟩
  obtain ⟨I₁,hI₁⟩ := modelSep (n:=5) C M leftValueF ![g,Zero,a,H,IH] U₁
  have leftEdge (y z : T) : ZFSet.pair y.val z.val∈I₁.val ↔
      y.val∈D₁.val ∧ z.val∈βh.val ∧ ∃ x : T, x.val∈H.val ∧
        LeftLink C g Zero a y x ∧ ZFSet.pair x.val z.val∈IH.val := by
    constructor
    · intro hx
      let t : T := ⟨_,C.transitive hx I₁.property⟩
      obtain ⟨hb,hφ⟩ := (hI₁ t).1 hx
      have hprod : ZFSet.pair y.val z.val∈ZFSet.prod D₁.val βh.val := hb
      exact ⟨(ZFSet.pair_mem_prod.1 hprod).1,(ZFSet.pair_mem_prod.1 hprod).2,
        (realize_leftValueF C (M:=M) t g Zero a H IH y z rfl).1 hφ⟩
    · rintro ⟨hy,hz,hx⟩
      have hp : ZFSet.pair y.val z.val ∈ U₁.val := ZFSet.pair_mem_prod.2 ⟨hy,hz⟩
      let t : T := ⟨_,C.transitive hp U₁.property⟩
      exact (hI₁ t).2 ⟨hp,(realize_leftValueF C (M:=M) t g Zero a H IH y z rfl).2 hx⟩
  have hJ₁ : InjectiveGraph C I₁ D₁ βh := by
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro y hy
      let y' : T := ⟨y,C.transitive hy D₁.property⟩
      obtain ⟨_,x,hx,hl⟩ := (hD₁ y').1 hy
      obtain ⟨z,hz,hxz⟩ := hGraph.fn.total x.val hx
      let z' : T := ⟨z,C.transitive hz βh.property⟩
      exact ⟨z,hz,(leftEdge y' z').2 ⟨hy,hz,x,hx,hl,hxz⟩⟩
    · intro t ht
      exact ZFSet.mem_prod.1 (((hI₁ ⟨t,C.transitive ht I₁.property⟩).1 ht).1)
    · intro y z z' hza hzb
      have hba : ZFSet.pair y z∈ZFSet.prod D₁.val βh.val :=
        ((hI₁ ⟨_,C.transitive hza I₁.property⟩).1 hza).1
      have hbb : ZFSet.pair y z'∈ZFSet.prod D₁.val βh.val :=
        ((hI₁ ⟨_,C.transitive hzb I₁.property⟩).1 hzb).1
      let y' : T := ⟨y,C.transitive (ZFSet.pair_mem_prod.1 hba).1 D₁.property⟩
      let za : T := ⟨z,C.transitive (ZFSet.pair_mem_prod.1 hba).2 βh.property⟩
      let zb : T := ⟨z',C.transitive (ZFSet.pair_mem_prod.1 hbb).2 βh.property⟩
      obtain ⟨_,_,x,hx,hl,hxp⟩ := (leftEdge y' za).1 hza
      obtain ⟨_,_,x',hx',hl',hxp'⟩ := (leftEdge y' zb).1 hzb
      exact hGraph.fn.single _ _ _ hxp ((left_fn hx hx' hl hl').symm ▸ hxp')
    · intro y y' z hy hy'
      have hba : ZFSet.pair y z∈ZFSet.prod D₁.val βh.val :=
        ((hI₁ ⟨_,C.transitive hy I₁.property⟩).1 hy).1
      have hbb : ZFSet.pair y' z∈ZFSet.prod D₁.val βh.val :=
        ((hI₁ ⟨_,C.transitive hy' I₁.property⟩).1 hy').1
      let ya : T := ⟨y,C.transitive (ZFSet.pair_mem_prod.1 hba).1 D₁.property⟩
      let yb : T := ⟨y',C.transitive (ZFSet.pair_mem_prod.1 hbb).1 D₁.property⟩
      let z' : T := ⟨z,C.transitive (ZFSet.pair_mem_prod.1 hba).2 βh.property⟩
      obtain ⟨_,_,x,hx,hl,hxp⟩ := (leftEdge ya z').1 hy
      obtain ⟨_,_,x',hx',hl',hxp'⟩ := (leftEdge yb z').1 hy'
      have he : x=x' := Subtype.ext (hGraph.one _ _ _ hxp hxp')
      exact congrArg Subtype.val (left_inj hx hl (he.symm ▸ hl'))
  let U₂ : T := ⟨ZFSet.prod D₂.val βg.val,prod_ground C M D₂.property βg.property⟩
  obtain ⟨I₂,hI₂⟩ := modelSep (n:=1) C M graphCutF (fun _ => IG) U₂
  have rightEdge (y z : T) : ZFSet.pair y.val z.val∈I₂.val ↔
      y.val∈D₂.val ∧ z.val∈βg.val ∧ ZFSet.pair y.val z.val∈IG.val := by
    constructor
    · intro hp
      let t : T := ⟨_,C.transitive hp I₂.property⟩
      obtain ⟨hb,h⟩ := (hI₂ t).1 hp
      have hb' : ZFSet.pair y.val z.val∈ZFSet.prod D₂.val βg.val := hb
      exact ⟨(ZFSet.pair_mem_prod.1 hb').1,(ZFSet.pair_mem_prod.1 hb').2,h⟩
    · rintro ⟨hy,hz,h⟩
      have hp : ZFSet.pair y.val z.val∈U₂.val := ZFSet.pair_mem_prod.2 ⟨hy,hz⟩
      exact (hI₂ ⟨_,C.transitive hp U₂.property⟩).2 ⟨hp,h⟩
  have hJ₂ : InjectiveGraph C I₂ D₂ βg := by
    have included {p : ZFSet.{u}} (hp : p∈I₂.val) : p∈IG.val :=
      ((hI₂ ⟨p,C.transitive hp I₂.property⟩).1 hp).2
    refine ⟨⟨?_,?_,fun _ _ _ h₁ h₂ => gGraph.fn.single _ _ _ (included h₁) (included h₂)⟩,
      fun _ _ _ h₁ h₂ => gGraph.one _ _ _ (included h₁) (included h₂)⟩
    · intro y hy
      let y' : T := ⟨y,C.transitive hy D₂.property⟩
      obtain ⟨z,hz,he⟩ := gGraph.fn.total y (right_old y' hy)
      let z' : T := ⟨z,C.transitive hz βg.property⟩
      exact ⟨z,hz,(rightEdge y' z').2 ⟨hy,hz,he⟩⟩
    · intro p hp
      exact ZFSet.mem_prod.1 (((hI₂ ⟨p,C.transitive hp I₂.property⟩).1 hp).1)
  have hαc := ((hS.successor a α).1 hα).2.2.1
  have hΩα := hαc.1.isTransitive.mem_trans ((hS.active a).1 ha).2.1.1
    ((hS.successor a α).1 hα).2.2.2.1
  obtain ⟨Γ,F,hΓ,hF⟩ := joinSmall α D₁ D₂ I₁ I₂ βh βg hΩα hαc hβh hβg hJ₁ hJ₂
  have hUnion : union C M D₁ D₂ = D :=
    PriorEastonTransport.exact_set_unique C (fun y => by
      change y.val∈D₁.val∪D₂.val ↔ y.val∈D.val
      rw [ZFSet.mem_union,hD₁,hD₂]
      exact ⟨fun h => h.elim And.left And.left,fun h => by
        by_cases hx : ∃ x : T, x.val∈H.val ∧ LeftLink C g Zero a y x
        · exact .inl ⟨h,hx⟩
        · exact .inr ⟨h,fun h' => hx ((hD₁ y).1 h').2⟩⟩)
  rw [hUnion] at hF
  exact ⟨α,D,F,Γ,hΓ,hα,hD,hF.fn,fun _ _ _ _ _ _ h => Subtype.ext (hF.one _ _ _ h.1 h.2)⟩

#print axioms product_local_size
include M in
/-- The actual prior-ground pool is closed under literal row composition. -/
theorem product_closed {Ω K A L Bit R g h Zero : T}
    (hΩ : Ω.val=KYFinalRank.ωSet) (hK : K.val.IsOrdinal)
    (hS : KYGroundModel.PriorEastonAssembly.StageData C Ω K A L R)
    (hZ : Zero.val∈Bit.val)
    (hG : Condition C g A Ω L Bit R) (hH : Condition C h A Ω L Bit R)
    (hRowsG : Rows C g A Ω L Zero) (hRowsH : Rows C h A Ω L Zero) :
    ∃ q : T, Condition C q A Ω L Bit R ∧ Rows C q A Ω L Zero ∧
      ∀ z : T, z.val∈q.val ↔ ProductEntry C g h Zero A Ω L z := by
  obtain ⟨q,hq⟩ := exists_product_code C (M:=M) A Ω L K Bit Zero g h hZ hK hS.graph
  obtain ⟨hRows,hVal,hPart⟩ := product_rows_and_valid C (M:=M) hZ hS.graph hRowsG hRowsH hq
  have hBd := product_bounded_support C
    (fun δ hδ => ((hS.cutoff δ).1 hδ).2.2.1.1) hG hH hq
  have hSmall := product_local_size C (M:=M) hS hG hH hRowsG hRowsH hq
    (fun α D E I J β₁ β₂ hΩα hα hβ₁ hβ₂ hI hJ =>
      actual_local_join C (M:=M) Ω α D E I J β₁ β₂ hΩ hΩα hα hβ₁ hβ₂ hI hJ)
  exact ⟨q,⟨hVal,hPart,hBd,hSmall⟩,hRows,hq⟩

#print axioms product_closed

end KYGroundModel.PriorEastonRowProduct
