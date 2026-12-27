import KYPriorHighUnionAtSmallOrdinal
import KYPriorDenseGeneric
import KYPriorSequenceCover
import KYPriorInternalInjectionArithmetic

set_option maxHeartbeats 1350000
set_option Elab.async false

namespace KYGroundModel.PriorDenseDescent

open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open UltrapowerSentence (boundedAll boundedEx realize_boundedAll realize_boundedEx NormalOn)
open GroundRelationRecursion (subsetsAt realize_subsetsAt)
open PriorGroundUltrapower (GroundWellOrdering)
open PriorDenseCandidates (DenseSubset)
open CriticalSentenceParts (GraphFunction)
open PriorEastonForcingCodes (Typed code code_mem code_surjective le_iff_code ExternalF)
open PriorEastonStages (Cardinal Regular SuccCard)
open PriorInternalInjection (Injection no_injection_to_member)
open WBaseClosure (modelSep)
open scoped Classical

universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

private def coverPairF : Formula 4 :=
  .ex (.ex ((pairAt 2 1 0).and
    (Axioms.disj (pairMemAt 3 0 1)
      ((Formula.eq 0 5).and (.not (boundedEx 4 (pairMemAt 4 0 2)))))))

include M in
private theorem realize_coverPairF (z F A d x y : T) (hz : z.val = ZFSet.pair x.val y.val) :
    realize GroundMem coverPairF (Fin.cons z ![F,A,d]) ↔
      ZFSet.pair y.val x.val ∈ F.val ∨ y=d ∧
        ¬ ∃ a : T, a.val ∈ A.val ∧ ZFSet.pair a.val x.val ∈ F.val := by
  simp only [coverPairF,realize,Axioms.realize_disj,ground_realize_pairAt C M,realize_pairMemAt C M,
    realize_boundedEx C]
  change (∃ x' y' : T, z.val = ZFSet.pair x'.val y'.val ∧
    (ZFSet.pair y'.val x'.val ∈ F.val ∨ y'=d ∧
      ¬ ∃ a : T, a.val ∈ A.val ∧ ZFSet.pair a.val x'.val ∈ F.val)) ↔ _
  constructor
  · rintro ⟨x',y',e,h⟩
    obtain ⟨ex,ey⟩ := ZFSet.pair_inj.mp (e.symm.trans hz)
    rwa [show x'=x from Subtype.ext ex,show y'=y from Subtype.ext ey] at h
  · exact fun h => ⟨x,y,hz,h⟩

include M in
/-- A nonempty internally small domain has an actual prior cover, from
the padded inverse of an actual internally owned injection. -/
theorem cover_of_injection {F A B d : T} (hd : d.val ∈ A.val) (hF : Injection C F A B) :
    ∃ S : T, GraphFunction S.val B.val A.val ∧
      ∀ a ∈ A.val, ∃ b ∈ B.val, ZFSet.pair b a ∈ S.val := by
  let E : T := ⟨ZFSet.prod B.val A.val,prod_ground C M B.property A.property⟩
  obtain ⟨S,hS⟩ := modelSep (n:=3) C M coverPairF ![F,A,d] E
  have sub {z : ZFSet.{u}} (h : z ∈ S.val) : z ∈ E.val := ((hS ⟨z,C.transitive h S.property⟩).mp h).1
  have row (x y : T) (hx : x.val ∈ B.val) (hy : y.val ∈ A.val) :
      ZFSet.pair x.val y.val ∈ S.val ↔ ZFSet.pair y.val x.val ∈ F.val ∨ y=d ∧
        ¬∃ a : T, a.val ∈ A.val ∧ ZFSet.pair a.val x.val ∈ F.val := by
    let z : T := ⟨ZFSet.pair x.val y.val,rawPair_ground C M x.property y.property⟩
    exact (hS z).trans ((and_iff_right (ZFSet.pair_mem_prod.2 ⟨hx,hy⟩)).trans
      (realize_coverPairF C M z F A d x y rfl))
  refine ⟨S,⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    let x' : T := ⟨x,C.transitive hx B.property⟩
    by_cases h : ∃ a : T, a.val ∈ A.val ∧ ZFSet.pair a.val x ∈ F.val
    · obtain ⟨a,ha,he⟩ := h
      exact ⟨a.val,ha,(row x' a hx ha).mpr (.inl he)⟩
    · exact ⟨d.val,hd,(row x' d hx hd).mpr (.inr ⟨rfl,h⟩)⟩
  · intro x hx
    exact ZFSet.mem_prod.mp (sub hx)
  · intro x y z hy hz
    obtain ⟨hx,hy'⟩ := ZFSet.pair_mem_prod.mp (sub hy)
    obtain ⟨_,hz'⟩ := ZFSet.pair_mem_prod.mp (sub hz)
    let x' : T := ⟨x,C.transitive hx B.property⟩
    let y' : T := ⟨y,C.transitive hy' A.property⟩
    let z' : T := ⟨z,C.transitive hz' A.property⟩
    rcases (row x' y' hx hy').mp hy with hyF|⟨ey,hyF⟩ <;>
      rcases (row x' z' hx hz').mp hz with hzF|⟨ez,hzF⟩
    · exact congrArg Subtype.val (hF.2 y' hy' z' hz' x' hx ⟨hyF,hzF⟩)
    · exact (hzF ⟨y',hy',hyF⟩).elim
    · exact (hyF ⟨z',hz',hzF⟩).elim
    · exact congrArg Subtype.val (ey.trans ez.symm)
  · intro a ha
    let a' : T := ⟨a,C.transitive ha A.property⟩
    obtain ⟨b,hb,hab⟩ := hF.1.total a ha
    let b' : T := ⟨b,C.transitive hb B.property⟩
    exact ⟨b,hb,(row b' a' hb ha).mpr (.inl hab)⟩

include M in
theorem small_ordinal_below_cardinal {a κ δ F : T} (ha : a.val.IsOrdinal)
    (hc : Cardinal C δ) (hκδ : κ.val ∈ δ.val) (hF : Injection C F a κ) :
    a.val ∈ δ.val := by
  rcases ZFSet.IsOrdinal.mem_trichotomous ha hc.1 with h|h|h
  · exact h
  · have eq : a=δ := Subtype.ext h
    exact (no_injection_to_member C M hc hκδ (eq ▸ hF)).elim
  · obtain ⟨G,hG⟩ := PriorHighFamily.injection_shrink_domain C M (A':=δ) (ha.subset_of_mem h) hF
    exact (no_injection_to_member C M hc hκδ hG).elim

section ActualPrior

open PriorEastonTransport
open PriorEastonAssembly (StageData bits)
open PriorEastonConditions (Condition)
open PriorHighFamily (UnionRows internalSmallUnion_of_square)
open PriorInternalInjection (inject_ordinal_below_successor)
open PriorGroundWellOrderTransfer (lifted_groundWellOrdering)
open ActualPriorGroundCollapse (prior_ordinal_in_target prior_coded_covered_sequence_in_target lifted_ground_subset_prior)

variable {C}
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
variable (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "Z₁" => liftedZF M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU

/-- Internal κ⁺-indexed recursion is supported by genuine lower
bounds. The sequence and its injection are transported using an
actual κ-cover, while the lower bound uses the original ordinal-indexed
sequence; the cover itself need not be increasing. -/
theorem actual_prior_high_prefix_closure (hK : Regular C K)
    {A L R Q Θ B : GroundType C} (hStages : StageData C Ω K A L R)
    (hQ : ∀ p : GroundType C, p.val ∈ Q.val ↔ Condition C p A Ω L (bits C M) R)
    (hΘ : SuccCard C B K Θ)
    (square : ∀ a : GroundType V₁, a.val ∈ (J A).val → K.val ∈ a.val →
      ∃ Gf : GroundType V₁, Injection V₁ Gf
        ⟨ZFSet.prod a.val a.val,prod_ground V₁ Z₁ a.property a.property⟩ a) :
    let H := actualHighPool M AC hΩ hΩK hU hK.1.1 Q
    KYGroundModel.PriorDenseDescent.PrefixClosure C Θ ⟨H.val,lifted_ground_subset_prior (M:=M) AC hΩ hΩK hU H.property⟩ := by
  let H := actualHighPool M AC hΩ hΩK hU hK.1.1 Q
  have sub := lifted_ground_subset_prior (M:=M) AC hΩ hΩK hU
  change KYGroundModel.PriorDenseDescent.PrefixClosure C Θ ⟨H.val,sub H.property⟩
  intro a F ha hF hd
  by_cases he : a.val = ∅
  · let p : GroundType C := ⟨∅,empty_ground C M⟩
    refine ⟨p,actual_high_pool_top M AC hΩ hΩK hU hK hStages hQ,?_⟩
    intro i hi
    exact (ZFSet.notMem_empty i (he ▸ hi)).elim
  have hne : ∃ z, z ∈ a.val := by
    by_contra hn
    apply he
    ext z
    exact ⟨fun h => (hn ⟨z,h⟩).elim,fun h => (ZFSet.notMem_empty z h).elim⟩
  obtain ⟨z,hz⟩ := hne
  let d : GroundType C := ⟨z,C.transitive hz a.property⟩
  have hao : a.val.IsOrdinal := hΘ.2.1.1.mem ha
  obtain ⟨I,hI⟩ := inject_ordinal_below_successor C M hK.1.1 hΘ ha
  obtain ⟨S,hS,hSurj⟩ := cover_of_injection C M (d:=d) hz hI
  let a' : GroundType V₁ := ⟨a.val,prior_ordinal_in_target (M:=M) AC hΩ hΩK hU a hao⟩
  let κ' := literalIndexInTarget M AC hΩ hΩK hU hK.1.1
  let F' : GroundType V₁ := ⟨F.val,prior_coded_covered_sequence_in_target (M:=M) AC hΩ hΩK hU
    hK.1.1 a' H F S hF hS hSurj⟩
  let I' : GroundType V₁ := ⟨I.val,prior_coded_covered_sequence_in_target (M:=M) AC hΩ hΩK hU
    hK.1.1 a' κ' I S hI.1 hS hSurj⟩
  have hI' : Injection V₁ I' a' κ' := by
    refine ⟨hI.1,fun x hx y hy w hw h => ?_⟩
    let x₀ : GroundType C := ⟨x.val,sub x.property⟩
    let y₀ : GroundType C := ⟨y.val,sub y.property⟩
    let w₀ : GroundType C := ⟨w.val,sub w.property⟩
    exact Subtype.ext (congrArg (fun z : GroundType C => z.val) (hI.2 x₀ hx y₀ hy w₀ hw h))
  have hbound (δ : GroundType V₁) (hδ : Regular V₁ δ) (hκδ : K.val ∈ δ.val) :
      a.val ∈ δ.val :=
    small_ordinal_below_cardinal V₁ Z₁ hao hδ.1 hκδ hI'
  have desc : PriorHighFamily.Descending V₁ F' a' H :=
    fun i j p q _ _ _ _ hip hjq hij => hd i.val j.val p.val q.val hij hip hjq
  have localLaw (b c : GroundType V₁) (hbκ : K.val ∈ b.val)
      (hpair : ZFSet.pair b.val c.val ∈ (J L).val) : PriorHighFamily.InternalSmallUnion V₁ a' c := by
    have hT := PriorEastonAssembly.stage_data_transfer C M AC hΩ hΩK hU A L R hStages
    obtain ⟨hb,hs⟩ := (hT.successor b c).1 hpair
    have hbC := ((hT.active b).1 hb).2.1.2.1.1
    have haSmall := small_ordinal_below_cardinal V₁ Z₁ hao hbC hbκ hI'
    exact internalSmallUnion_of_square V₁ Z₁ (lifted_groundWellOrdering AC hΩ hΩK hU)
      hao hbC.1 (hbC.1.subset_of_mem haSmall) hs (square b hb hbκ)
  obtain ⟨q,_,hq⟩ := actual_high_tail_union_of_internal_local_at M AC hΩ hΩK hU hK hStages hQ
    a' F' hao hbound hF desc localLaw
  let p : GroundType C := ⟨code q,sub ((V₁).transitive (code_mem q) H.property)⟩
  refine ⟨p,code_mem q,?_⟩
  intro i hi x hix
  have hx : x ∈ H.val := by
    obtain ⟨_,_,_,hx,eq⟩ := hF.entries _ hix
    exact (ZFSet.pair_inj.mp eq).2.symm ▸ hx
  obtain ⟨r,er⟩ := code_surjective hx
  let i' : GroundType V₁ := ⟨i,(V₁).transitive hi a'.property⟩
  exact er ▸ ((le_iff_code q r).mp (hq i' r hi (er.symm ▸ hix)))

/-- The exact actual prior-owned tail generic from a native κ⁺
enumeration of the target's dense-subset pool. The only additional
input for forcing closure is its owned square at high active stages. -/
theorem actual_prior_owned_high_generic (hK : Regular C K)
    {A L R Q Θ B : GroundType C} (hStages : StageData C Ω K A L R)
    (hQ : ∀ p : GroundType C, p.val ∈ Q.val ↔ Condition C p A Ω L (bits C M) R)
    (hΘ : SuccCard C B K Θ)
    (square : ∀ a : GroundType V₁, a.val ∈ (J A).val → K.val ∈ a.val →
      ∃ Gf : GroundType V₁, Injection V₁ Gf
        ⟨ZFSet.prod a.val a.val,prod_ground V₁ Z₁ a.property a.property⟩ a)
    (D : GroundType V₁)
    (hD : ∀ d : GroundType V₁, d.val ∈ D.val ↔
      DenseSubset (actualHighPool M AC hΩ hΩK hU hK.1.1 Q) d)
    (E : GroundType C) (hE : GraphFunction E.val Θ.val D.val)
    (surj : ∀ d ∈ D.val, ∃ i ∈ Θ.val, ZFSet.pair i d ∈ E.val) :
    let H := actualHighPool M AC hΩ hΩK hU hK.1.1 Q
    ∃ G : Set (Typed H.val), ∃ S : GroundType C, ExternalF V₁ H G ∧
      ∀ p : Typed H.val, code p ∈ S.val ↔ p ∈ G := by
  let H := actualHighPool M AC hΩ hΩK hU hK.1.1 Q
  have sub := lifted_ground_subset_prior (M:=M) AC hΩ hΩK hU
  let H₀ : GroundType C := ⟨H.val,sub H.property⟩
  let D₀ : GroundType C := ⟨D.val,sub D.property⟩
  have hDense : EnumeratedDense C Θ H₀ E := by
    intro i hi
    obtain ⟨a,ha,he⟩ := hE.total i.val hi
    let d : GroundType V₁ := ⟨a,(V₁).transitive ha D.property⟩
    have hd := (hD d).mp ha
    refine ⟨⟨a,sub d.property⟩,he,hd.1,?_⟩
    intro p hp
    obtain ⟨q,hq,hqd,hsub⟩ := hd.2 ⟨p.val,(V₁).transitive hp H.property⟩ hp
    exact ⟨⟨q.val,sub q.property⟩,hq,hqd,hsub⟩
  have hCover : CoversTargetDense C H₀ Θ E H := by
    intro d hd
    have hdense (q : GroundType V₁) (hq : q.val ∈ H.val) :
        ∃ p : GroundType V₁, p.val ∈ H.val ∧ p.val ∈ d.val ∧ q.val ⊆ p.val := by
      obtain ⟨s,hs⟩ := code_surjective hq
      obtain ⟨r,hr,hrd⟩ := hd s
      exact ⟨⟨code r,(V₁).transitive (code_mem r) H.property⟩,code_mem r,hrd,hs ▸ (le_iff_code r s).mp hr⟩
    obtain ⟨d',hd',htrace⟩ := PriorDenseCandidates.normalize_dense_trace Z₁ H d hdense
    have hD' := (hD d').mpr hd'
    obtain ⟨i,hi,he⟩ := surj d'.val hD'
    exact ⟨i,hi,d'.val,he,fun p hp hpd =>
      (htrace ⟨p,(V₁).transitive hp H.property⟩ hp).mp hpd⟩
  exact prior_owned_generic C M AC Θ H₀ E D₀ H rfl hΘ.2.1.1
    ⟨K.val,hΘ.2.2.1⟩ hE hDense
    (actual_prior_high_prefix_closure M AC hΩ hΩK hU hK hStages hQ hΘ square) hCover

#print axioms actual_prior_high_prefix_closure
#print axioms actual_prior_owned_high_generic

end ActualPrior

#print axioms cover_of_injection
#print axioms small_ordinal_below_cardinal
end KYGroundModel.PriorDenseDescent
