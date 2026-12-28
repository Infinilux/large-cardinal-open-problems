import SortLogicAssignments
import RankedTruthRenaming

/-!
Actual two-variable variants and the graph used by Q_WF. The relation
whose well-foundedness is tested is the set of pairs of values realized
by such variants satisfying the child formula, exactly as in source
Definition 1.2.12(viii).
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {C : OrderedPairConvention}
variable (I : C.Interpretation M) (hE : Extensional M)

set_predicate SL_variant2_d / sl_variant2_m (P a b v w x y) in M using I, hE :=
  ⟪SL_typed_assignment_d(P,a) ∧ SL_typed_assignment_d(P,b) ∧
    Formula.satisfies_orderedPairMem_iff(v,x,b) ∧ Formula.satisfies_orderedPairMem_iff(w,y,b) ∧
    ∀ u z, ¬ Formula.satisfies_extensionalEq_iff_eq(u,v) →
      ¬ Formula.satisfies_extensionalEq_iff_eq(u,w) →
      (Formula.satisfies_orderedPairMem_iff(u,z,b) ↔ Formula.satisfies_orderedPairMem_iff(u,z,a))⟫

/-- If the two variable symbols coincide, a legitimate variant must
give them the same value. Otherwise every pair of permitted values
is realized. The resulting graph is an exact simultaneous variant. -/
theoremₛ sl_variant2_exists_l (Z : M.Models ZF) {P a v w x y}
    (hP : M.IsSetRelation I P) (ha : SL_typed_assignment_d I P a)
    (hx : M.PairMember I v x P) (hy : M.PairMember I w y P)
    (compat : v=w → x=y) :
    ∃ b, SL_variant2_d I P a b v w x y := by
  obtain_dep ⟨d,hd,read⟩ := sl_update_exists I Z hP ha hx
  obtain_dep ⟨b,hb,read'⟩ := sl_update_exists I Z hP hd hy
  refine ⟨b,ha,hb,?_,(read' w y).mpr (Or.inl ⟨rfl,rfl⟩),?_⟩
  · by_cases h : v=w
    · exact (read' v x).mpr (Or.inl ⟨h,compat h⟩)
    · exact (read' v x).mpr (Or.inr ⟨h,(read v x).mpr (Or.inl ⟨rfl,rfl⟩)⟩)
  · intro u z huv huw
    exact (read' u z).trans (Iff.trans
      ⟨fun h => h.elim (fun h => False.elim (huw h.1)) And.right,fun h => Or.inr ⟨huw,h⟩⟩
      ((read u z).trans ⟨fun h => h.elim (fun h => False.elim (huv h.1)) And.right,
        fun h => Or.inr ⟨huv,h⟩⟩))

set_predicate SL_wf_qentry_d / sl_wf_qentry_m (P As WMap e) in M using I, hE :=
  ⟪∃ p a b x y v w t q z r, a∈As ∧ b∈As ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(e,q,z) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(q,p,a) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(t,x,y) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(z,t,b) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(r,v,w) ∧
    Formula.satisfies_orderedPairMem_iff(p,r,WMap) ∧ SL_variant2_d(P,a,b,v,w,x,y)⟫

/-- The exact WF access table is a native set. Vals bounds all legal
assignment values, as supplied by the typed powerset construction;
the actual table consists precisely of the simultaneous variants. -/
theoremₛ sl_wf_access_table_l (Z : M.Models ZF) {P As N Vals WMap}
    (bound : ∀ v z, M.PairMember I v z P → M.mem z Vals) :
    ∃ Q, ∀ p a b x y, M.mem p N → M.mem a As → M.mem b As →
      (RankedWFTruth.WFaccess_d I Q p a b x y ↔
        ∃ v w r, I.Codes r v w ∧ M.PairMember I p r WMap ∧ SL_variant2_d I P a b v w x y) := by
  obtainₛ NA,hNA := ⟪N × As⟫ using I
  obtainₛ XX,hXX := ⟪Vals × Vals⟫ using I
  obtainₛ XB,hXB := ⟪XX × As⟫ using I
  obtainₛ All,hAll := ⟪NA × XB⟫ using I
  obtainₛ Q,hQ := ⟪e∈All | SL_wf_qentry_d(P,As,WMap,e)⟫ using I
  refine ⟨Q,fun p a b x y hp ha hb => ?_⟩
  constructor
  · rintro ⟨t,z,ht,hz,q,hq,e,he,heQ⟩
    obtain_dep ⟨_,p',a',b',x',y',v,w,t',q',z',r,_,_,he',hq',ht',hz',hr,hW,hv⟩ :=
      (hQ e).mp heQ
    obtain ⟨rfl,rfl⟩ := I.injective he he'
    obtain ⟨rfl,rfl⟩ := I.injective hq hq'
    obtain ⟨rfl,rfl⟩ := I.injective hz hz'
    obtain ⟨rfl,rfl⟩ := I.injective ht ht'
    exact ⟨v,w,r,hr,hW,hv⟩
  · rintro ⟨v,w,r,hr,hW,hv⟩
    obtain_dep ⟨t,ht⟩ := I.total x y
    obtain_dep ⟨z,hz⟩ := I.total t b
    obtain_dep ⟨q,hq⟩ := I.total p a
    obtain_dep ⟨e,he⟩ := I.total q z
    have vperm : M.PairMember I v x P := by
      obtain_dep ⟨c,hc,hcb⟩ := hv.2.2.1
      exact ⟨c,hc,hv.2.1.2 c hcb⟩
    have wperm : M.PairMember I w y P := by
      obtain_dep ⟨c,hc,hcb⟩ := hv.2.2.2.1
      exact ⟨c,hc,hv.2.1.2 c hcb⟩
    have htXX := (hXX t).mpr ⟨x,bound v x vperm,y,bound w y wperm,ht⟩
    have hzXB := (hXB z).mpr ⟨t,htXX,b,hb,hz⟩
    have hqNA := (hNA q).mpr ⟨p,hp,a,ha,hq⟩
    have heAll := (hAll e).mpr ⟨q,hqNA,z,hzXB,he⟩
    exact ⟨t,z,ht,hz,q,hq,e,he,(hQ e).mpr
      ⟨heAll,p,a,b,x,y,v,w,t,q,z,r,ha,hb,he,hq,ht,hz,hr,hW,hv⟩⟩

set_predicate SL_wellfounded_d / sl_wellfounded_m (Vals E) in M using I :=
  ⟪∀ U, U⊆Vals → (∃ z,z∈U) → ∃ y∈U, ∀ x∈U,
    ¬ Formula.satisfies_orderedPairMem_iff(x,y,E)⟫

/-- Build the actual relation E tested by the WF node and identify its
well-foundedness with the evaluator's intrinsic condition. -/
theoremₛ sl_wf_test_exact_l (Z : M.Models ZF) {As T Q p a q Vals}
    (bound : ∀ x y, RankedWFTruth.WFedge_d I As T Q p a q x y →
      M.mem x Vals ∧ M.mem y Vals) :
    ∃ E, (∀ x y, M.PairMember I x y E ↔ RankedWFTruth.WFedge_d I As T Q p a q x y) ∧
      (RankedWFTruth.WFtest_d I As T Q p a q ↔ SL_wellfounded_d I Vals E) := by
  obtainₛ E,hE,read := ⟪x,y∈Vals | RankedWFTruth.WFedge_d(As,T,Q,p,a,q,x,y)⟫ using I
  have re (x y : M.Domain) : M.PairMember I x y E ↔ RankedWFTruth.WFedge_d I As T Q p a q x y :=
    (read x y).trans ⟨fun h => h.2.2,fun h => ⟨(bound x y h).1,(bound x y h).2,h⟩⟩
  refine ⟨E,re,?_⟩
  constructor
  · intro h B _ hB
    obtain_dep ⟨y,hy,hmin⟩ := h B hB
    exact ⟨y,hy,fun x hx he => hmin x hx ((re x y).mp he)⟩
  · intro h B hB
    by_cases sub : M.MemberSubset B Vals
    · obtain_dep ⟨y,hy,hmin⟩ := h B sub hB
      exact ⟨y,hy,fun x hx he => hmin x hx ((re x y).mpr he)⟩
    · have bad : ∃ y, M.mem y B ∧ ¬ M.mem y Vals := by
        apply Classical.byContradiction
        intro hno
        exact sub (fun y hy => Classical.byContradiction (fun hn => hno ⟨y,hy,hn⟩))
      obtain ⟨y,hy,hn⟩ := bad
      exact ⟨y,hy,fun x _ he => hn (bound x y he).2⟩

#print axioms sl_variant2_exists_l
#print axioms sl_wf_access_table_l
#print axioms sl_wf_test_exact_l
end YesMetaZFC.SetTheory.Internal
