import SortLogicWFVariants
import SortLogicTypedModels

/-!
Actual native reindexing of partial typed assignments along a bijection
of variable labels. Every assignment is sent to the same values on the
renamed variables, and there is a genuine inverse assignment graph.
The update relations of ordinary and WF quantifiers are preserved.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {C : OrderedPairConvention}
variable (I : C.Interpretation M) (hE : Extensional M)

set_predicate SL_reindex_d / sl_reindex_m (F a b) in M using I :=
  ⟪∀ v' z, Formula.satisfies_orderedPairMem_iff(v',z,b) ↔
    ∃ v, Formula.satisfies_orderedPairMem_iff(v,v',F) ∧ Formula.satisfies_orderedPairMem_iff(v,z,a)⟫

theoremₛ sl_reindex_exact_l {F a b v v' z}
    (hF : M.IsSetInjective I F) (h : SL_reindex_d I F a b)
    (hv : M.PairMember I v v' F) :
    M.PairMember I v z a ↔ M.PairMember I v' z b := by
  constructor
  · intro ha
    exact (h v' z).mpr ⟨v,hv,ha⟩
  · intro hb
    obtain_dep ⟨w,hw,ha⟩ := (h v' z).mp hb
    exact (hF w v v' hw hv) ▸ ha

/-- Reindex an actual typed assignment, using native Separation on the
target permission graph. -/
theoremₛ sl_reindex_exists_l (Z : M.Models ZF) {V V' F P P' a}
    (hF : M.IsSetBijectionFromTo I F V V')
    (hP' : M.IsSetRelation I P')
    (_dom : ∀ v z, M.PairMember I v z P → M.mem v V)
    (perm : ∀ v v' z, M.PairMember I v v' F →
      (M.PairMember I v z P ↔ M.PairMember I v' z P'))
    (ha : SL_typed_assignment_d I P a) :
    ∃ b, SL_typed_assignment_d I P' b ∧ SL_reindex_d I F a b := by
  obtainₛ b,hb := ⟪q∈P' | ∃ w z v, OrderedPairConvention.Interpretation.satisfies_code_iff(q,w,z) ∧
    Formula.satisfies_orderedPairMem_iff(v,w,F) ∧ Formula.satisfies_orderedPairMem_iff(v,z,a)⟫ using I
  have read : SL_reindex_d I F a b := by
    intro w z
    constructor
    · rintro ⟨q,hq,hqb⟩
      obtain_dep ⟨_,w',z',v,hq',hv,ha'⟩ := (hb q).mp hqb
      obtain ⟨rfl,rfl⟩ := I.injective hq hq'
      exact ⟨v,hv,ha'⟩
    · rintro ⟨v,hv,⟨q,hq,hqa⟩⟩
      have p : M.PairMember I v z P := ⟨q,hq,ha.2 q hqa⟩
      obtain_dep ⟨q',hq',hqP⟩ := (perm v w z hv).mp p
      exact ⟨q',hq',(hb q').mpr ⟨hqP,w,z,v,hq',hv,q,hq,hqa⟩⟩
  have sub : M.MemberSubset b P' := fun q h => ((hb q).mp h).1
  have hfun : M.IsSetFunction I b := by
    refine ⟨fun q h => hP' q (sub q h),fun w z z' h1 h2 => ?_⟩
    obtain_dep ⟨v,hv,hz⟩ := (read w z).mp h1
    obtain_dep ⟨v',hv',hz'⟩ := (read w z').mp h2
    have eq := hF.1.2 v' v w hv' hv
    subst v'
    exact ha.1.2 v z z' hz hz'
  exact ⟨b,⟨hfun,sub⟩,read⟩

/-- Every target assignment has an actual unique preimage, because the
renaming is onto the new variable labels and preserves every legal
value. -/
theoremₛ sl_reindex_inverse_l (Z : M.Models ZF) {V V' F P P' b}
    (hF : M.IsSetBijectionFromTo I F V V')
    (hP : M.IsSetRelation I P)
    (dom' : ∀ v z, M.PairMember I v z P' → M.mem v V')
    (perm : ∀ v v' z, M.PairMember I v v' F →
      (M.PairMember I v z P ↔ M.PairMember I v' z P'))
    (hb : SL_typed_assignment_d I P' b) :
    ∃ a, SL_typed_assignment_d I P a ∧ SL_reindex_d I F a b := by
  obtainₛ a,ha := ⟪q∈P | ∃ v z w, OrderedPairConvention.Interpretation.satisfies_code_iff(q,v,z) ∧
    Formula.satisfies_orderedPairMem_iff(v,w,F) ∧ Formula.satisfies_orderedPairMem_iff(w,z,b)⟫ using I
  have ar (v z : M.Domain) : M.PairMember I v z a ↔
      ∃ w, M.PairMember I v w F ∧ M.PairMember I w z b := by
    constructor
    · rintro ⟨q,hq,hqa⟩
      obtain_dep ⟨_,v',z',w,hq',hv,ha'⟩ := (ha q).mp hqa
      obtain ⟨rfl,rfl⟩ := I.injective hq hq'
      exact ⟨w,hv,ha'⟩
    · rintro ⟨w,hv,⟨q,hq,hqb⟩⟩
      have p : M.PairMember I w z P' := ⟨q,hq,hb.2 q hqb⟩
      obtain_dep ⟨q',hq',hqP⟩ := (perm v w z hv).mpr p
      exact ⟨q',hq',(ha q').mpr ⟨hqP,v,z,w,hq',hv,q,hq,hqb⟩⟩
  have sub : M.MemberSubset a P := fun q h => ((ha q).mp h).1
  have hfun : M.IsSetFunction I a := by
    refine ⟨fun q h => hP q (sub q h),fun v z z' h1 h2 => ?_⟩
    obtain_dep ⟨w,hw,hz⟩ := (ar v z).mp h1
    obtain_dep ⟨w',hw',hz'⟩ := (ar v z').mp h2
    have eq := hF.1.1.1.2 v w' w hw' hw
    subst w'
    exact hb.1.2 w z z' hz hz'
  refine ⟨a,⟨hfun,sub⟩,fun w z => ?_⟩
  constructor
  · intro h
    obtain_dep ⟨q,hq,hqb⟩ := h
    have p : M.PairMember I w z P' := ⟨q,hq,hb.2 q hqb⟩
    obtain_dep ⟨v,_,hv⟩ := hF.2 w (dom' w z p)
    exact ⟨v,hv,(ar v z).mpr ⟨w,hv,q,hq,hqb⟩⟩
  · rintro ⟨v,hv,ha'⟩
    obtain_dep ⟨w',hw',hb'⟩ := (ar v z).mp ha'
    exact (hF.1.1.1.2 v w' w hw' hv) ▸ hb'

/-- The full assignment-set bijection exists as an actual native
function graph, not an ambient class correspondence. -/
theoremₛ sl_assignment_renaming_l (Z : M.Models ZF) {V V' F P P' As As'}
    (hF : M.IsSetBijectionFromTo I F V V')
    (hP : M.IsSetRelation I P) (hP' : M.IsSetRelation I P')
    (dom : ∀ v z, M.PairMember I v z P → M.mem v V)
    (dom' : ∀ v z, M.PairMember I v z P' → M.mem v V')
    (perm : ∀ v v' z, M.PairMember I v v' F →
      (M.PairMember I v z P ↔ M.PairMember I v' z P'))
    (has : ∀ a, M.mem a As ↔ SL_typed_assignment_d I P a)
    (has' : ∀ a, M.mem a As' ↔ SL_typed_assignment_d I P' a) :
    ∃ G, M.IsSetBijectionFromTo I G As As' ∧
      ∀ a b, M.PairMember I a b G ↔ M.mem a As ∧ M.mem b As' ∧ SL_reindex_d I F a b := by
  obtainₛ (point) G,hG,read := ⟪a∈As ↦ b∈As' | SL_reindex_d(F,a,b) ∧ Formula.satisfies_isFunction_iff(b)⟫ using I
  case value =>
    intro a ha
    obtain_dep ⟨b,hb,hr⟩ := sl_reindex_exists_l I Z hF hP' dom perm ((has a).mp ha)
    refine ⟨b,(has' b).mpr hb,⟨hr,hb.1⟩,?_⟩
    intro b' h'
    exact hb.1.1.eq_of_pairMember_iff Z.1 h'.2.1 (fun v z => (hr v z).trans (h'.1 v z).symm)
  have re (a b : M.Domain) : M.PairMember I a b G ↔ M.mem a As ∧ M.mem b As' ∧ SL_reindex_d I F a b := by
    exact (read a b).trans ⟨fun h => ⟨h.1,hG.output_mem_of_pairMember ((read a b).mpr h),h.2.1⟩,
      fun h => ⟨h.1,h.2.2,((has' b).mp h.2.1).1⟩⟩
  refine ⟨G,⟨⟨hG,?_⟩,?_⟩,re⟩
  · intro a a' b hab ha'b
    have h1 := (re a b).mp hab
    have h2 := (re a' b).mp ha'b
    have ha := (has a).mp h1.1
    have ha' := (has a').mp h2.1
    apply ha.1.1.eq_of_pairMember_iff Z.1 ha'.1.1
    intro v z
    constructor
    · intro hvz
      obtain_dep ⟨q,hq,hqa⟩ := hvz
      have vp : M.PairMember I v z P := ⟨q,hq,ha.2 q hqa⟩
      obtain_dep ⟨v',_,hv⟩ := hF.1.1.2.2 v (dom v z vp)
      exact (sl_reindex_exact_l I hF.1.2 h2.2.2 hv).mpr
        ((sl_reindex_exact_l I hF.1.2 h1.2.2 hv).mp ⟨q,hq,hqa⟩)
    · intro hvz
      obtain_dep ⟨q,hq,hqa⟩ := hvz
      have vp : M.PairMember I v z P := ⟨q,hq,ha'.2 q hqa⟩
      obtain_dep ⟨v',_,hv⟩ := hF.1.1.2.2 v (dom v z vp)
      exact (sl_reindex_exact_l I hF.1.2 h1.2.2 hv).mpr
        ((sl_reindex_exact_l I hF.1.2 h2.2.2 hv).mp ⟨q,hq,hqa⟩)
  · intro b hb
    obtain_dep ⟨a,ha,hr⟩ := sl_reindex_inverse_l I Z hF hP dom' perm ((has' b).mp hb)
    exact ⟨a,(has a).mpr ha,(re a b).mpr ⟨(has a).mpr ha,hb,hr⟩⟩

/-- The two-variable variant relation (and hence WF's value-pair
access relation) is preserved exactly. Values are never relabeled. -/
theoremₛ sl_variant2_renaming_l {V V' F P P' a a' b b' v v' w w' x y}
    (hF : M.IsSetBijectionFromTo I F V V')
    (ha : SL_typed_assignment_d I P a) (hb : SL_typed_assignment_d I P b)
    (ha' : SL_typed_assignment_d I P' a') (hb' : SL_typed_assignment_d I P' b')
    (dom : ∀ v z, M.PairMember I v z P → M.mem v V)
    (dom' : ∀ v z, M.PairMember I v z P' → M.mem v V')
    (ra : SL_reindex_d I F a a') (rb : SL_reindex_d I F b b')
    (hv : M.PairMember I v v' F) (hw : M.PairMember I w w' F) :
    SL_variant2_d I P a b v w x y ↔ SL_variant2_d I P' a' b' v' w' x y := by
  have memA u z (h : M.PairMember I u z a) : M.mem u V := by
    obtain ⟨c,hc,hca⟩ := h
    exact dom u z ⟨c,hc,ha.2 c hca⟩
  have memB u z (h : M.PairMember I u z b) : M.mem u V := by
    obtain ⟨c,hc,hcb⟩ := h
    exact dom u z ⟨c,hc,hb.2 c hcb⟩
  have memA' u z (h : M.PairMember I u z a') : M.mem u V' := by
    obtain ⟨c,hc,hca⟩ := h
    exact dom' u z ⟨c,hc,ha'.2 c hca⟩
  have memB' u z (h : M.PairMember I u z b') : M.mem u V' := by
    obtain ⟨c,hc,hcb⟩ := h
    exact dom' u z ⟨c,hc,hb'.2 c hcb⟩
  constructor
  · rintro ⟨_,_,hx,hy,agree⟩
    refine ⟨ha',hb',(sl_reindex_exact_l I hF.1.2 rb hv).mp hx,
      (sl_reindex_exact_l I hF.1.2 rb hw).mp hy,?_⟩
    intro u' z hnv hnw
    by_cases hu' : M.mem u' V'
    · obtain ⟨u,_,hu⟩ := hF.2 u' hu'
      have hnv' : u≠v := fun h => hnv (hF.1.1.1.2 v u' v' (h ▸ hu) hv)
      have hnw' : u≠w := fun h => hnw (hF.1.1.1.2 w u' w' (h ▸ hu) hw)
      exact (sl_reindex_exact_l I hF.1.2 rb hu).symm.trans
        ((agree u z hnv' hnw').trans (sl_reindex_exact_l I hF.1.2 ra hu))
    · exact ⟨fun h => False.elim (hu' (memB' u' z h)),fun h => False.elim (hu' (memA' u' z h))⟩
  · rintro ⟨_,_,hx,hy,agree⟩
    refine ⟨ha,hb,(sl_reindex_exact_l I hF.1.2 rb hv).mpr hx,
      (sl_reindex_exact_l I hF.1.2 rb hw).mpr hy,?_⟩
    intro u z hnv hnw
    by_cases hu : M.mem u V
    · obtain ⟨u',_,huu'⟩ := hF.1.1.2.2 u hu
      have hnv' : u'≠v' := fun h => hnv (hF.1.2 u v v' (h ▸ huu') hv)
      have hnw' : u'≠w' := fun h => hnw (hF.1.2 u w w' (h ▸ huu') hw)
      exact (sl_reindex_exact_l I hF.1.2 rb huu').trans
        ((agree u' z hnv' hnw').trans (sl_reindex_exact_l I hF.1.2 ra huu').symm)
    · exact ⟨fun h => False.elim (hu (memB u z h)),fun h => False.elim (hu (memA u z h))⟩

theoremₛ sl_update_is_variant_l {P a b v} :
    SL_update_d I P a b v ↔ ∃ z, SL_variant2_d I P a b v v z z := by
  constructor
  · rintro ⟨ha,hb,z,hz,read⟩
    have hv := (read v z).mpr (Or.inl ⟨rfl,rfl⟩)
    exact ⟨z,ha,hb,hv,hv,fun u w hnu _ => (read u w).trans
      ⟨fun h => h.elim (fun h => False.elim (hnu h.1)) And.right,
       fun h => Or.inr ⟨hnu,h⟩⟩⟩
  · rintro ⟨z,ha,hb,hv,_,agree⟩
    have hp : M.PairMember I v z P := by
      obtain ⟨q,hq,hqb⟩ := hv
      exact ⟨q,hq,hb.2 q hqb⟩
    refine ⟨ha,hb,z,hp,fun u w => ?_⟩
    by_cases e : u=v
    · subst u
      exact ⟨fun h => Or.inl ⟨rfl,hb.1.2 v w z h hv⟩,
        fun h => h.elim (fun h => h.2.symm ▸ hv) (fun h => False.elim (h.1 rfl))⟩
    · exact (agree u w e e).trans
        ⟨fun h => Or.inr ⟨e,h⟩,fun h => h.elim (fun h => False.elim (e h.1)) And.right⟩

/-- Ordinary existential access is the single-variable instance of
the exact simultaneous variant, hence also invariant. -/
theoremₛ sl_update_renaming_l {V V' F P P' a a' b b' v v'}
    (hF : M.IsSetBijectionFromTo I F V V')
    (ha : SL_typed_assignment_d I P a) (hb : SL_typed_assignment_d I P b)
    (ha' : SL_typed_assignment_d I P' a') (hb' : SL_typed_assignment_d I P' b')
    (dom : ∀ v z, M.PairMember I v z P → M.mem v V)
    (dom' : ∀ v z, M.PairMember I v z P' → M.mem v V')
    (ra : SL_reindex_d I F a a') (rb : SL_reindex_d I F b b')
    (hv : M.PairMember I v v' F) :
    SL_update_d I P a b v ↔ SL_update_d I P' a' b' v' := by
  rw [sl_update_is_variant_l,sl_update_is_variant_l]
  exact exists_congr fun _ => sl_variant2_renaming_l I hF ha hb ha' hb' dom dom' ra rb hv hv

#print axioms sl_reindex_exists_l
#print axioms sl_reindex_inverse_l
#print axioms sl_assignment_renaming_l
#print axioms sl_variant2_renaming_l
#print axioms sl_update_renaming_l
end YesMetaZFC.SetTheory.Internal
