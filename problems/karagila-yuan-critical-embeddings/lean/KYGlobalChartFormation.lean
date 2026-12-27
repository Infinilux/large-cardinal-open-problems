import KYGlobalChartComparison
import KYCodedPositiveZF
import KYTarskiAssignmentBook

/-! Formation of all pure-membership charts from an actual ambient
global collapse with the exact bounded-predecessor property. -/

namespace KYGroundModel.GlobalChartFormation

open GroundDischarge GroundHS GroundOrbit CriticalSentenceParts
  UltrapowerSentence GlobalUltrapowerSentence GlobalChartComparison
  KaragilaYuan.InternalLos
open scoped Classical
noncomputable section
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
variable {K U : GroundType C}

def relationEntryAt {n} (p K U Q : Fin n) : Formula n :=
  boundedEx Q (boundedEx Q.succ (.and (pairAt p.succ.succ 1 0)
    (boundedEx 1 (boundedEx 1 (largeAt true K.succ.succ.succ.succ
      U.succ.succ.succ.succ 1 0)))))

def RelationEntry (K U Q : GroundType C) (p : ZFSet.{u}) : Prop :=
  ∃ q : GroundType C, q.val∈Q.val ∧ ∃ r : GroundType C, r.val∈Q.val ∧
    p=ZFSet.pair q.val r.val ∧
      ∃ f : GroundType C, f.val∈q.val ∧ ∃ g : GroundType C, g.val∈r.val ∧
        LargeComparison C true K U f g

include M in
theorem realize_relationEntryAt {n} (p K U Q : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (relationEntryAt p K U Q) ρ ↔
      RelationEntry C (ρ K) (ρ U) (ρ Q) (ρ p).val := by
  simp only [relationEntryAt,RelationEntry,realize_boundedEx C,ground_realize_pairAt C M,
    realize_largeAt C M,realize]
  rfl

include M in
theorem exists_shape (K U t : GroundType C) (ht : t.val.IsTransitive) :
    ∃ B Q R : GroundType C, Shape C K U t B Q R := by
  obtain ⟨B,hB⟩ := TarskiAssignment.exists_pool C M K t
  let E : Formula 4 := largeAt false 2 3 0 1
  obtain ⟨Q,hQ⟩ := BoundedUltrapower.quotient_object (X:=C.ground)
    (fun {_ _} hab hb => C.transitive hab hb) (BoundedUltrapower.sep_of_zf M) (BoundedUltrapower.repl_of_zf M) E B K U
  have hclass (q f : GroundType C) :
      realize GroundMem (BoundedUltrapower.classF E) (BoundedUltrapower.vec5 q f B K U) ↔
        ClassOf C K U B q f := by
    change realize BoundedUltrapower.Mem (BoundedUltrapower.classF E)
      (BoundedUltrapower.vec5 q f B K U) ↔ _
    rw [BoundedUltrapower.realize_classF]
    unfold ClassOf
    apply forall_congr'
    intro g
    rw [show realize BoundedUltrapower.Mem E (vec4 g f K U) ↔ LargeComparison C false K U g f from
      realize_largeAt C M false 2 3 0 1 (vec4 g f K U)]
    rfl
  have hp := prod_ground C M Q.property Q.property
  obtain ⟨R,hR⟩ := TarskiAssignment.form_separated_table C M hp (RelationEntry C K U Q)
    ⟨3,relationEntryAt 0 1 2 3,vec3 K U Q,fun p _ =>
      (realize_relationEntryAt C M 0 1 2 3 (extend p (vec3 K U Q))).symm⟩ (by
      rintro p ⟨q,hq,r,hr,rfl,_⟩
      exact ZFSet.pair_mem_prod.mpr ⟨hq,hr⟩)
  refine ⟨B,Q,R,ht,hB,?_,fun p => hR p.val⟩
  intro q
  exact (hQ q).trans (exists_congr fun f => (Iff.rfl.and (hclass q f)))

include M in
theorem shape_relation_wellFounded {t B Q R : GroundType C} (A : AmbientValues C K U)
    (hU : K.val∈U.val) (H : Shape C K U t B Q R) :
    WellFounded (SetRecursion.Rel C Q R) := by
  apply Subrelation.wf (r:=InvImage (fun x y : ZFSet.{u} => x∈y) (qValue C A H)) ?_
    (InvImage.wf (qValue C A H) ZFSet.mem_wf)
  intro a b h
  exact (qValue_edge C M A hU H a b).mp h

include M in
theorem shape_relation_extensional {t B Q R : GroundType C} (A : AmbientValues C K U)
    (hU : K.val∈U.val) (H : Shape C K U t B Q R) :
    ∀ a b : Node C Q,
      (∀ p : Node C Q, SetRecursion.Rel C Q R p a ↔ SetRecursion.Rel C Q R p b) → a=b := by
  intro a b h
  apply qValue_injective C A H
  ext z
  have sub (a b : Node C Q) (h : ∀ p : Node C Q,
      SetRecursion.Rel C Q R p a → SetRecursion.Rel C Q R p b) :
      z∈qValue C A H a → z∈qValue C A H b := by
    intro hz
    obtain ⟨p,hp⟩ := qValue_downwards C M A hU H a z hz
    have ha : SetRecursion.Rel C Q R p a := (qValue_edge C M A hU H p a).mpr (hp.symm ▸ hz)
    exact hp ▸ (qValue_edge C M A hU H p b).mp (h p ha)
  exact ⟨sub a b (fun p => (h p).mp),sub b a (fun p => (h p).mpr)⟩

include M in
theorem collapse_of_shape {t B Q R : GroundType C} (A : AmbientValues C K U)
    (hU : K.val∈U.val) (H : Shape C K U t B Q R) :
    ∃ F T : GroundType C, Collapse C F Q T R := by
  obtain ⟨T,F,e,hT,hmem,hF⟩ := SetRecursion.exists_ground_mostowski C M
    (shape_relation_wellFounded C M A hU H) (shape_relation_extensional C M A hU H)
  have spec (a : Node C Q) (y : ZFSet.{u}) :
      ZFSet.pair a.val.val y∈F.val ↔ (e a).val=y := by
    constructor
    · intro h
      obtain ⟨b,hb⟩ := (hF _).mp h
      obtain ⟨he₁,he₂⟩ := ZFSet.pair_injective hb
      have he : a=b := Subtype.ext (Subtype.ext he₁)
      exact he.symm ▸ he₂.symm
    · intro h
      exact (hF _).mpr ⟨a,congrArg (ZFSet.pair a.val.val) h.symm⟩
  have hGraph : GraphFunction F.val Q.val T.val := by
    refine ⟨?_,?_,?_⟩
    · intro a ha
      let a' : Node C Q := ⟨⟨a,C.transitive ha Q.property⟩,ha⟩
      exact ⟨(e a').val,(e a').property,(spec a' _).mpr rfl⟩
    · intro p hp
      obtain ⟨a,rfl⟩ := (hF p).mp hp
      exact ⟨a.val.val,a.property,(e a).val,(e a).property,rfl⟩
    · intro a x y hx hy
      obtain ⟨a',he⟩ := (hF _).mp hx
      have ha := (ZFSet.pair_injective he).1
      have hx' := (spec a' x).mp (ha ▸ hx)
      have hy' := (spec a' y).mp (ha ▸ hy)
      exact hx'.symm.trans hy'
  refine ⟨F,T,⟨hT,hGraph,?_,?_,?_⟩⟩
  · intro y hy
    let a := e.symm ⟨y.val,hy⟩
    exact ⟨a.val,a.property,(spec a y.val).mpr
      (congrArg Subtype.val (e.apply_symm_apply _))⟩
  · intro a ha b hb y _ hp
    let a' : Node C Q := ⟨a,ha⟩
    let b' : Node C Q := ⟨b,hb⟩
    have he : e a'=e b' := Subtype.ext (((spec a' _).mp hp.1).trans ((spec b' _).mp hp.2).symm)
    exact congrArg Subtype.val (e.injective he)
  · intro a ha b hb x _ y _ hp
    let a' : Node C Q := ⟨a,ha⟩
    let b' : Node C Q := ⟨b,hb⟩
    rw [←(spec a' _).mp hp.1,←(spec b' _).mp hp.2]
    exact (hmem a' b').symm

include M in
theorem allCharts_of_ambient (A : AmbientValues C K U) (hU : K.val∈U.val) :
    AllCharts C K U := by
  intro t ht
  obtain ⟨B,Q,R,H⟩ := exists_shape C M K U t ht
  obtain ⟨F,T,h⟩ := collapse_of_shape C M A hU H
  exact ⟨B,Q,R,F,T,H.carrier,H.pool,H.quotient,H.relation,h⟩

include M in
theorem certificates_of_ambient (A : AmbientValues C K U) (hU : ProperUltrafilterOn C K U) :
    GlobalCertificates C K U :=
  ⟨hU,allCharts_of_ambient C M A hU.proper.1,compatible_of_ambient C M A hU.proper.1⟩

#print axioms KYGroundModel.GlobalChartFormation.certificates_of_ambient

end
end KYGroundModel.GlobalChartFormation
