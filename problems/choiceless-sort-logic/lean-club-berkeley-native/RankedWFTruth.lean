import YesMetaZFC.Model.SetTheory.DependentChoice
import YesMetaZFC.SetTheory.FunctionSpaceAlgebra
import YesMetaZFC.SetTheory.Card.FiniteFiber
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-!
Uniform native ranked Tarski truth construction with well-foundedness. Its stage recursion is
adapted from DKO's already kernel-verified WellFoundednessDC.lean
(truthstep_exists_unique through truth_exists), replacing only the local
node evaluator. At is an actual atomic truth table. Neg, Con, Ex describe
negation, conjunction over an arbitrary set, and quantification edges.
Q is an actual ternary access relation on node / old / new assignment.
The theorem does not postulate any global truth or Tarski table.
-/
namespace RankedWFTruth
open YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate ChildBelow_d / childbelow_m (N rk i q) in M using I :=
  ⟪q∈N ∧ ∃ j∈i, Formula.satisfies_orderedPairMem_iff(q,j,rk)⟫

set_predicate Syntax_d / syntax_m (N K rk Neg Con Ex WF) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(rk,N,K) ∧ ∀ p∈N, ∀ i,
    Formula.satisfies_orderedPairMem_iff(p,i,rk) →
    ((∀ q, Formula.satisfies_orderedPairMem_iff(p,q,Neg) → ChildBelow_d(N,rk,i,q)) ∧
     (∀ U, Formula.satisfies_orderedPairMem_iff(p,U,Con) → ∀ q∈U, ChildBelow_d(N,rk,i,q)) ∧
     (∀ q, Formula.satisfies_orderedPairMem_iff(p,q,Ex) → ChildBelow_d(N,rk,i,q)) ∧
     (∀ q, Formula.satisfies_orderedPairMem_iff(p,q,WF) → ChildBelow_d(N,rk,i,q)))⟫

set_predicate Access_d / access_m (Q p a b) in M using I :=
  ⟪∃ f, OrderedPairConvention.Interpretation.satisfies_code_iff(f,p,a) ∧
    Formula.satisfies_orderedPairMem_iff(f,b,Q)⟫

/-- Q stores the ordinary variant relation at ordinary quantifier nodes
and at a WF node stores the coded pair ((x,y),b) of values and the
two-variable variant of assignment a. -/
set_predicate WFedge_d / wfedge_m (As T Q p a q x y) in M using I :=
  ⟪∃ b∈As, ∃ t w, OrderedPairConvention.Interpretation.satisfies_code_iff(t,x,y) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(w,t,b) ∧
      Access_d(Q,p,a,w) ∧ Formula.satisfies_orderedPairMem_iff(q,b,T)⟫

set_predicate WFtest_d / wftest_m (As T Q p a q) in M using I :=
  ⟪∀ B, (∃ z, z∈B) → ∃ y∈B, ∀ x∈B, ¬ WFedge_d(As,T,Q,p,a,q,x,y)⟫

set_predicate Eval_d / eval_m (At As T Neg Con Ex WF Q p a) in M using I :=
  ⟪Formula.satisfies_orderedPairMem_iff(p,a,At) ∨
    (∃ q, Formula.satisfies_orderedPairMem_iff(p,q,Neg) ∧ ¬ Formula.satisfies_orderedPairMem_iff(q,a,T)) ∨
    (∃ U, Formula.satisfies_orderedPairMem_iff(p,U,Con) ∧ ∀ q∈U, Formula.satisfies_orderedPairMem_iff(q,a,T)) ∨
    (∃ q, Formula.satisfies_orderedPairMem_iff(p,q,Ex) ∧ ∃ b∈As, Access_d(Q,p,a,b) ∧
      Formula.satisfies_orderedPairMem_iff(q,b,T)) ∨
    (∃ q, Formula.satisfies_orderedPairMem_iff(p,q,WF) ∧ WFtest_d(As,T,Q,p,a,q))⟫

set_predicate Truth_d / truth_m (N At As T Neg Con Ex WF Q) in M using I :=
  ⟪∀ p∈N, ∀ a∈As, Formula.satisfies_orderedPairMem_iff(p,a,T) ↔ Eval_d(At,As,T,Neg,Con,Ex,WF,Q,p,a)⟫

set_predicate PriorTable_d / priortable_m (H T) in M using I :=
  ⟪∀ p, p∈T ↔ ∃ i U, Formula.satisfies_orderedPairMem_iff(i,U,H) ∧ p∈U⟫

theorem prior_table_exists (Z : M.Models ZF) {H i D : M.Domain}
    (hH : M.IsSetFunctionFromTo I H i D) : ∃ T, PriorTable_d I H T := by
  obtain ⟨R,hR⟩ := ZF.exists_range_of_setFunction Z I hH.1 hH.2.1
  obtainₛ T,hT := ⟪⋃R⟫
  exact ⟨T,fun p => (hT p).trans ⟨fun ⟨U,hU,hp⟩ => by
      obtain ⟨j,hjU⟩ := (hR U).mp hU
      exact ⟨j,U,hjU,hp⟩,
    fun ⟨j,U,hjU,hp⟩ => ⟨U,(hR U).mpr ⟨j,hjU⟩,hp⟩⟩⟩

theorem prior_pairs {H T p a : M.Domain} (hT : PriorTable_d I H T) :
    M.PairMember I p a T ↔ ∃ i U, M.PairMember I i U H ∧ M.PairMember I p a U := by
  constructor
  · rintro ⟨q,hq,hqT⟩
    obtain ⟨i,U,hiU,hqU⟩ := (hT q).mp hqT
    exact ⟨i,U,hiU,q,hq,hqU⟩
  · rintro ⟨i,U,hiU,q,hq,hqU⟩
    exact ⟨q,hq,(hT q).mpr ⟨i,U,hiU,hqU⟩⟩

set_predicate TruthStep_d / truthstep_m (N At As K rk Neg Con Ex WF Q H U) in M using I :=
  ⟪∃ i∈K, Formula.satisfies_isDomain_iff(i,H) ∧ ∃ T, PriorTable_d(H,T) ∧
    ∀ c, c∈U ↔ ∃ p∈N, ∃ a∈As, OrderedPairConvention.Interpretation.satisfies_code_iff(c,p,a) ∧
      Formula.satisfies_orderedPairMem_iff(p,i,rk) ∧ Eval_d(At,As,T,Neg,Con,Ex,WF,Q,p,a)⟫

theorem truthstep_exists_unique (Z : M.Models ZF)
    {N At As K rk Neg Con Ex WF Q H D P : M.Domain}
    (hP : M.IsCartesianProduct I P N As) (hD : M.IsPowerSetOf D P)
    (hH : M.IsSequenceInBelow I H K D) :
    ∃ U, M.mem U D ∧ TruthStep_d I N At As K rk Neg Con Ex WF Q H U ∧
      ∀ U', TruthStep_d I N At As K rk Neg Con Ex WF Q H U' → U'=U := by
  obtain ⟨_,i,hi,_,hH⟩ := hH
  obtain ⟨T,hT⟩ := prior_table_exists I Z hH
  obtainₛ U,hU := ⟪c∈P | ∃ p∈N, ∃ a∈As, OrderedPairConvention.Interpretation.satisfies_code_iff(c,p,a) ∧
    Formula.satisfies_orderedPairMem_iff(p,i,rk) ∧ Eval_d(At,As,T,Neg,Con,Ex,WF,Q,p,a)⟫ using I
  have hu c : M.mem c U ↔ ∃ p, M.mem p N ∧ ∃ a, M.mem a As ∧ I.Codes c p a ∧
      M.PairMember I p i rk ∧ Eval_d I At As T Neg Con Ex WF Q p a :=
    (hU c).trans ⟨And.right,fun ⟨p,hp,a,ha,hca,hpi,hev⟩ =>
      ⟨(hP c).mpr ⟨p,hp,a,ha,hca⟩,p,hp,a,ha,hca,hpi,hev⟩⟩
  refine ⟨U,(hD U).mpr (fun c hc => ((hU c).mp hc).1),⟨i,hi,hH.2.1,T,hT,hu⟩,?_⟩
  rintro U' ⟨j,hj,hdom,T',hT',hU'⟩
  have eq := hdom.eq Z.1 hH.2.1
  subst j
  have eq := Z.1.eq_of_same_members T' T (fun p => (hT' p).trans (hT p).symm)
  subst T'
  exact Z.1.eq_of_same_members U' U (fun c => (hU' c).trans (hu c).symm)

theorem truth_run (Z : M.Models ZF) {N At As K rk Neg Con Ex WF Q : M.Domain}
    (hK : M.IsOrdinal K) :
    ∃ D H, M.IsSetFunctionFromTo I H K D ∧
      ∀ i, M.mem i K → ∀ U, M.PairMember I i U H →
        ∃ F, M.IsRestrictionOf I F H i ∧ TruthStep_d I N At As K rk Neg Con Ex WF Q F U := by
  obtainₛ P,hP := ⟪N × As⟫ using I
  obtainₛ D,hD := ⟪𝒫(P)⟫
  let φ : BinarySchema 10 := {code := closedₛ (truthstep_m (𝒞:=𝒞)
    (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (((((((((⟨fun _ => N,fun _ => N⟩ : Env M 1).push At).push As).push K).push rk).push Neg).push Con).push Ex).push WF).push Q
  have sat H U : φ.denote ρ H U ↔ TruthStep_d I N At As K rk Neg Con Ex WF Q H U := readₛ truthstep_sat_l I ..
  have op : M.IsClassFunctionOnSequencesInBelow I (φ.denote ρ) K D := by
    intro H hH
    obtain ⟨U,hU,hstep,huniq⟩ := truthstep_exists_unique I Z hP hD hH
    exact ⟨U,(sat H U).mpr hstep,fun W hW => huniq W ((sat H W).mp hW)⟩
  have maps : M.MapsSequencesInBelowInto I (φ.denote ρ) K D := by
    intro H U hH hstep
    obtain ⟨W,hW,_,huniq⟩ := truthstep_exists_unique I Z hP hD hH
    exact (huniq U ((sat H U).mp hstep)).symm ▸ hW
  obtain ⟨H,hH⟩ := ZF.recursiveSequenceIn_exists Z I ρ φ hK hK (Or.inl rfl) op maps
  exact ⟨D,H,hH.1.2,fun i hi U hiU => by
    obtain ⟨F,hF,hstep⟩ := hH.2 i hi U hiU
    exact ⟨F,hF,(sat F U).mp hstep⟩⟩

theorem truth_stage_pairs {N At As rk Neg Con Ex WF Q i T U : M.Domain}
    (h : ∀ c, M.mem c U ↔ ∃ p, M.mem p N ∧ ∃ a, M.mem a As ∧ I.Codes c p a ∧
      M.PairMember I p i rk ∧ Eval_d I At As T Neg Con Ex WF Q p a) :
    ∀ p a, M.PairMember I p a U ↔ M.mem p N ∧ M.mem a As ∧ M.PairMember I p i rk ∧
      Eval_d I At As T Neg Con Ex WF Q p a := by
  intro p a
  constructor
  · rintro ⟨c,hca,hcU⟩
    obtain ⟨p',hp',a',ha',hca',hpi,hev⟩ := (h c).mp hcU
    obtain ⟨ep,ea⟩ := I.injective hca hca'
    subst p'; subst a'
    exact ⟨hp',ha',hpi,hev⟩
  · rintro ⟨hp,ha,hpi,hev⟩
    obtain ⟨c,hc⟩ := I.total p a
    exact ⟨c,hc,(h c).mpr ⟨p,hp,a,ha,hc,hpi,hev⟩⟩

theorem truth_run_stage (Z : M.Models ZF) {N At As K rk Neg Con Ex WF Q D H i U : M.Domain}
    (hK : M.IsOrdinal K) (hH : M.IsSetFunctionFromTo I H K D)
    (run : ∀ i, M.mem i K → ∀ U, M.PairMember I i U H →
      ∃ F, M.IsRestrictionOf I F H i ∧ TruthStep_d I N At As K rk Neg Con Ex WF Q F U)
    (hiU : M.PairMember I i U H) :
    ∃ F T, M.IsRestrictionOf I F H i ∧ PriorTable_d I F T ∧
      ∀ p a, M.PairMember I p a U ↔ M.mem p N ∧ M.mem a As ∧ M.PairMember I p i rk ∧
        Eval_d I At As T Neg Con Ex WF Q p a := by
  have hi := hH.input_mem_of_pairMember hiU
  obtain ⟨F,hF,j,hj,hdom,T,hT,hU⟩ := run i hi U hiU
  have hF' := hF.isSetFunctionFromTo hH (hK.transitive i hi)
  have eq := hdom.eq Z.1 hF'.2.1
  subst j
  exact ⟨F,T,hF,hT,truth_stage_pairs I hU⟩

theorem earlier_truth_iff (Z : M.Models ZF) {N At As K rk Neg Con Ex WF Q D H i F T S q b j : M.Domain}
    (hK : M.IsOrdinal K) (hRk : M.IsSetFunction I rk)
    (hH : M.IsSetFunctionFromTo I H K D)
    (run : ∀ i, M.mem i K → ∀ U, M.PairMember I i U H →
      ∃ G, M.IsRestrictionOf I G H i ∧ TruthStep_d I N At As K rk Neg Con Ex WF Q G U)
    (hF : M.IsRestrictionOf I F H i) (hT : PriorTable_d I F T) (hS : PriorTable_d I H S)
    (hqj : M.PairMember I q j rk) (hji : M.mem j i) :
    M.PairMember I q b T ↔ M.PairMember I q b S := by
  refine (prior_pairs I hT).trans ⟨?_,?_⟩
  · rintro ⟨l,U,hlU,hqb⟩
    exact (prior_pairs I hS).mpr ⟨l,U,((hF.2 l U).mp hlU).2,hqb⟩
  · intro hqb
    obtain ⟨l,U,hlU,hqbU⟩ := (prior_pairs I hS).mp hqb
    obtain ⟨G,T',hG,hT',hread⟩ := truth_run_stage I Z hK hH run hlU
    have hql := ((hread q b).mp hqbU).2.2.1
    have e := hRk.2 q l j hql hqj
    subst l
    exact ⟨j,U,(hF.2 j U).mpr ⟨hji,hlU⟩,hqbU⟩

theorem wftest_congr {As T S Q p a q : M.Domain}
    (h : ∀ b, M.mem b As → (M.PairMember I q b T ↔ M.PairMember I q b S)) :
    WFtest_d I As T Q p a q ↔ WFtest_d I As S Q p a q := by
  have edge x y : WFedge_d I As T Q p a q x y ↔ WFedge_d I As S Q p a q x y := by
    constructor <;> rintro ⟨b,hb,t,w,ht,hw,hacc,hs⟩
    · exact ⟨b,hb,t,w,ht,hw,hacc,(h b hb).mp hs⟩
    · exact ⟨b,hb,t,w,ht,hw,hacc,(h b hb).mpr hs⟩
  constructor <;> intro ht B hB
  · obtain ⟨y,hy,h⟩ := ht B hB
    exact ⟨y,hy,fun x hx he => h x hx ((edge x y).mpr he)⟩
  · obtain ⟨y,hy,h⟩ := ht B hB
    exact ⟨y,hy,fun x hx he => h x hx ((edge x y).mp he)⟩

theorem eval_congr {At As T S Neg Con Ex WF Q p a : M.Domain}
    (hneg : ∀ q, M.PairMember I p q Neg → (M.PairMember I q a T ↔ M.PairMember I q a S))
    (hconj : ∀ U q, M.PairMember I p U Con → M.mem q U → (M.PairMember I q a T ↔ M.PairMember I q a S))
    (hex : ∀ q b, M.PairMember I p q Ex → M.mem b As → (M.PairMember I q b T ↔ M.PairMember I q b S))
    (hwf : ∀ q b, M.PairMember I p q WF → M.mem b As → (M.PairMember I q b T ↔ M.PairMember I q b S)) :
    Eval_d I At As T Neg Con Ex WF Q p a ↔ Eval_d I At As S Neg Con Ex WF Q p a := by
  refine ⟨?_,?_⟩
  · rintro (h|⟨q,hpq,hq⟩|⟨U,hU,hall⟩|⟨q,hq,b,hb,hagree,hqb⟩|⟨q,hq,h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨q,hpq,fun h => hq ((hneg q hpq).mpr h)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨U,hU,fun q hq => (hconj U q hU hq).mp (hall q hq)⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q,hq,b,hb,hagree,(hex q b hq hb).mp hqb⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q,hq,(wftest_congr I (hwf q · hq)).mp h⟩)))
  · rintro (h|⟨q,hpq,hq⟩|⟨U,hU,hall⟩|⟨q,hq,b,hb,hagree,hqb⟩|⟨q,hq,h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨q,hpq,fun h => hq ((hneg q hpq).mp h)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨U,hU,fun q hq => (hconj U q hU hq).mpr (hall q hq)⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q,hq,b,hb,hagree,(hex q b hq hb).mpr hqb⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q,hq,(wftest_congr I (hwf q · hq)).mpr h⟩)))

/-- The actual Tarski table exists by ZF transfinite recursion over the
model's formula ranks. No external recursively-defined truth predicate is
substituted for the internal semantics. -/
theorem truth_exists (Z : M.Models ZF) {N At As K rk Neg Con Ex WF Q : M.Domain}
    (hK : M.IsOrdinal K) (hSyn : Syntax_d I N K rk Neg Con Ex WF) :
    ∃ S, Truth_d I N At As S Neg Con Ex WF Q := by
  obtain ⟨D,H,hH,run⟩ := truth_run I Z (N:=N) (At:=At) (As:=As)
    (rk:=rk) (Neg:=Neg) (Con:=Con) (Ex:=Ex) (WF:=WF) (Q:=Q) hK
  obtain ⟨S,hS⟩ := prior_table_exists I Z hH
  refine ⟨S,?_⟩
  intro p hp a ha
  obtain ⟨i,hi,hpi⟩ := hSyn.1.2.2 p hp
  obtain ⟨U,hU,hiU⟩ := hH.2.2 i hi
  obtain ⟨F,T,hF,hT,hread⟩ := truth_run_stage I Z hK hH run hiU
  have hs : M.PairMember I p a S ↔ M.PairMember I p a U := by
    refine ⟨?_,fun h => (prior_pairs I hS).mpr ⟨i,U,hiU,h⟩⟩
    intro h
    obtain ⟨j,W,hjW,hpaW⟩ := (prior_pairs I hS).mp h
    obtain ⟨G,T',hG,hT',hr⟩ := truth_run_stage I Z hK hH run hjW
    have e := hSyn.1.1.2 p j i ((hr p a).mp hpaW).2.2.1 hpi
    subst j
    exact (hH.1.2 i W U hjW hiU) ▸ hpaW
  have hdata := hSyn.2 p hp i hpi
  refine hs.trans ((hread p a).trans ⟨fun h => ?_,fun h => ⟨hp,ha,hpi,?_⟩⟩)
  · apply (eval_congr I (T:=T) (S:=S) (p:=p) (a:=a) ?_ ?_ ?_ ?_).mp h.2.2.2
    · intro q hq
      obtain ⟨_,j,hji,hqj⟩ := hdata.1 q hq
      exact earlier_truth_iff I Z hK hSyn.1.1 hH run hF hT hS hqj hji
    · intro U q hu hq
      obtain ⟨_,j,hji,hqj⟩ := hdata.2.1 U hu q hq
      exact earlier_truth_iff I Z hK hSyn.1.1 hH run hF hT hS hqj hji
    · intro q b hq hb
      obtain ⟨_,j,hji,hqj⟩ := hdata.2.2.1 q hq
      exact earlier_truth_iff I Z hK hSyn.1.1 hH run hF hT hS hqj hji
    · intro q b hq hb
      obtain ⟨_,j,hji,hqj⟩ := hdata.2.2.2 q hq
      exact earlier_truth_iff I Z hK hSyn.1.1 hH run hF hT hS hqj hji
  · apply (eval_congr I (T:=T) (S:=S) (p:=p) (a:=a) ?_ ?_ ?_ ?_).mpr h
    · intro q hq
      obtain ⟨_,j,hji,hqj⟩ := hdata.1 q hq
      exact earlier_truth_iff I Z hK hSyn.1.1 hH run hF hT hS hqj hji
    · intro U q hu hq
      obtain ⟨_,j,hji,hqj⟩ := hdata.2.1 U hu q hq
      exact earlier_truth_iff I Z hK hSyn.1.1 hH run hF hT hS hqj hji
    · intro q b hq hb
      obtain ⟨_,j,hji,hqj⟩ := hdata.2.2.1 q hq
      exact earlier_truth_iff I Z hK hSyn.1.1 hH run hF hT hS hqj hji
    · intro q b hq hb
      obtain ⟨_,j,hji,hqj⟩ := hdata.2.2.2 q hq
      exact earlier_truth_iff I Z hK hSyn.1.1 hH run hF hT hS hqj hji

#print axioms truth_exists

/-- Any first-order definable binary predicate on the formula-node and
assignment sets produces an actual atomic truth relation by separation in ZF.
In higher/sort logic the predicate can itself be the lower-level satisfaction
formula, so no set of all possible enlarged models is required. -/
theorem atom_table_relation_exists (Z : M.Models ZF) {n : Nat}
    (φ : BinarySchema n) (ρ : Env M n) (N As : M.Domain) :
    ∃ At, M.IsSetRelation I At ∧ ∀ p a, M.PairMember I p a At ↔
      M.mem p N ∧ M.mem a As ∧ φ.denote ρ p a := by
  obtainₛ P,hP := ⟪N × As⟫ using I
  obtainₛ At,hAt := ⟪c∈P | ∃ p∈N, ∃ a∈As,
    OrderedPairConvention.Interpretation.satisfies_code_iff(c,p,a) ∧ binary_pred_sat_l[φ](ρ,p,a)⟫ using I
  refine ⟨At, ?_,fun p a => ⟨?_,?_⟩⟩
  · intro c hc
    obtain ⟨_,p,_,a,_,hcode,_⟩ := (hAt c).mp hc
    exact ⟨p,a,hcode⟩
  · rintro ⟨c,hc,hcAt⟩
    obtain ⟨_,p',hp,a',ha,hcode,hev⟩ := (hAt c).mp hcAt
    obtain ⟨rfl,rfl⟩ := I.injective hc hcode
    exact ⟨hp,ha,hev⟩
  · rintro ⟨hp,ha,hev⟩
    obtain ⟨c,hc⟩ := I.total p a
    exact ⟨c,hc,(hAt c).mpr ⟨(hP c).mpr ⟨p,hp,a,ha,hc⟩,p,hp,a,ha,hc,hev⟩⟩

theorem atom_table_exists (Z : M.Models ZF) {n : Nat}
    (φ : BinarySchema n) (ρ : Env M n) (N As : M.Domain) :
    ∃ At, ∀ p a, M.PairMember I p a At ↔
      M.mem p N ∧ M.mem a As ∧ φ.denote ρ p a := by
  obtain ⟨At,_,hAt⟩ := atom_table_relation_exists I Z φ ρ N As
  exact ⟨At,hAt⟩

set_predicate AgreeAtRank_d / agreeatrank_m (N As rk T S i) in M using I :=
  ⟪∀ p∈N, ∀ a∈As, Formula.satisfies_orderedPairMem_iff(p,i,rk) →
    (Formula.satisfies_orderedPairMem_iff(p,a,T) ↔ Formula.satisfies_orderedPairMem_iff(p,a,S))⟫

/-- Satisfaction is independent of the chosen recursion witness. The induction
is over an actual internal set of bad ranks, not an externally well-founded
model assumption. -/
theorem truth_agree (Z : M.Models ZF)
    {N At As K rk Neg Con Ex WF Q T S : M.Domain}
    (hK : M.IsOrdinal K) (hSyn : Syntax_d I N K rk Neg Con Ex WF)
    (hT : Truth_d I N At As T Neg Con Ex WF Q) (hS : Truth_d I N At As S Neg Con Ex WF Q) :
    ∀ p, M.mem p N → ∀ a, M.mem a As →
      (M.PairMember I p a T ↔ M.PairMember I p a S) := by
  classical
  obtainₛ L,hL := ⟪i∈K | ¬ AgreeAtRank_d(N,As,rk,T,S,i)⟫ using I
  have agree : ∀ i, M.mem i K → AgreeAtRank_d I N As rk T S i := by
    intro i hi
    apply Classical.byContradiction
    intro hno
    have hsub : M.MemberSubset L K := fun j hj => ((hL j).mp hj).1
    obtain ⟨k,hk,hleast⟩ := hK.least_eq_l Z.1 hsub ⟨i,(hL i).mpr ⟨hi,hno⟩⟩
    have hkK := hsub k hk
    have ih : ∀ j, M.mem j k → AgreeAtRank_d I N As rk T S j := by
      intro j hj
      apply Classical.byContradiction
      intro hn
      have hjL := (hL j).mpr ⟨hK.transitive k hkK j hj,hn⟩
      obtain (e|lt) := hleast j hjL
      · exact hK.wellOrder.linear.irrefl k hkK (e ▸ hj)
      · exact hK.wellOrder.linear.irrefl k hkK (hK.wellOrder.linear.trans k hkK j (hK.transitive k hkK j hj) k hkK lt hj)
    apply ((hL k).mp hk).2
    intro p hp a ha hpk
    have hd := hSyn.2 p hp k hpk
    refine (hT p hp a ha).trans ((eval_congr I (T:=T) (S:=S) (p:=p) (a:=a) ?_ ?_ ?_ ?_).trans (hS p hp a ha).symm)
    · intro q hq
      obtain ⟨hqn,j,hj,hqj⟩ := hd.1 q hq
      exact ih j hj q hqn a ha hqj
    · intro U q hu hq
      obtain ⟨hqn,j,hj,hqj⟩ := hd.2.1 U hu q hq
      exact ih j hj q hqn a ha hqj
    · intro q b hq hb
      obtain ⟨hqn,j,hj,hqj⟩ := hd.2.2.1 q hq
      exact ih j hj q hqn b hb hqj
    · intro q b hq hb
      obtain ⟨hqn,j,hj,hqj⟩ := hd.2.2.2 q hq
      exact ih j hj q hqn b hb hqj
  intro p hp a ha
  obtain ⟨i,hi,hpi⟩ := hSyn.1.2.2 p hp
  exact agree i hi p hp a ha hpi

#print axioms atom_table_relation_exists
#print axioms atom_table_exists
#print axioms truth_agree
end RankedWFTruth
