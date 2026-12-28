import YesMetaZFC.Model.SetTheory.DependentChoice
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.Card.FiniteSequenceJoin
import YesMetaZFC.SetTheory.Card.FiniteSequenceLift
import YesMetaZFC.SetTheory.Card.FiniteSequenceEnd
import YesMetaZFC.SetTheory.Card.FiniteSequenceRecursion
import YesMetaZFC.SetTheory.FunctionSpaceAlgebra
import YesMetaZFC.SetTheory.Card.FiniteFiber
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! Internal set-model development of DKO Question 3.3 (second part). -/
namespace DKO
open YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable (hE : Extensional M)

set_predicate WF_d / wf_m (A E) in M using I :=
  ⟪∀ U, U⊆A → (∃ a∈U, a∈U) →
    ∃ a∈U, ∀ b∈U, ¬ Formula.satisfies_orderedPairMem_iff(b,a,E)⟫

set_predicate Desc_d / desc_m (ω A E g) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(g,ω,A) ∧
    ∀ i j a b, Formula.satisfies_isSuccessor_iff(j,i) →
      Formula.satisfies_orderedPairMem_iff(i,a,g) →
      Formula.satisfies_orderedPairMem_iff(j,b,g) →
      Formula.satisfies_orderedPairMem_iff(b,a,E)⟫

set_predicate NoDesc_d / nodesc_m (ω A E) in M using I :=
  ⟪∀ g, ¬ Desc_d(ω,A,E,g)⟫

theorem wf_no_desc (Z : M.Models ZF) {ω A E : M.Domain}
    (hw : M.IsOmega ω) (hWF : WF_d I A E) : NoDesc_d I ω A E := by
  rintro g ⟨hg,hchain⟩
  obtain ⟨U,hU⟩ := ZF.exists_range_of_setFunction Z I hg.1 hg.2.1
  have hsub : M.MemberSubset U A := by
    intro x hx
    obtain ⟨i,hix⟩ := (hU x).mp hx
    exact hg.output_mem_of_pairMember hix
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  obtain ⟨v,hv,hzv⟩ := hg.2.2 z hzw
  obtain ⟨x,hx,hmin⟩ := hWF U hsub ⟨v,(hU v).mpr ⟨z,hzv⟩,(hU v).mpr ⟨z,hzv⟩⟩
  obtain ⟨i,hix⟩ := (hU x).mp hx
  obtain ⟨j,hj,hjw⟩ := hw.1.2 i (hg.input_mem_of_pairMember hix)
  obtain ⟨y,hy,hjy⟩ := hg.2.2 j hjw
  exact hmin y ((hU y).mpr ⟨j,hjy⟩) (hchain i j x y hj hix hjy)

theorem dc_desc_wf (Z : M.Models ZF) {ω A E : M.Domain}
    (_hw : M.IsOmega ω) (hDC : Dc_d I ω) (hNo : NoDesc_d I ω A E) :
    WF_d I A E := by
  intro U hU hne
  apply Classical.byContradiction
  intro no
  obtain ⟨a,ha,_⟩ := hne
  obtainₛ R,hR,rread := ⟪x,y∈U | Formula.satisfies_orderedPairMem_iff(y,x,E)⟫ using I
  obtain ⟨g,hg,hzero,hchain⟩ := hDC U R a ha (by
    intro x hx
    apply Classical.byContradiction
    intro h
    exact no ⟨x,hx,fun y hy he => h ⟨y,hy,(rread x y).mpr ⟨hx,hy,he⟩⟩⟩)
  have hgA : M.IsSetFunctionFromTo I g ω A := ⟨hg.1,hg.2.1,fun i hi => by
    obtain ⟨x,hx,hix⟩ := hg.2.2 i hi
    exact ⟨x,hU x hx,hix⟩⟩
  exact hNo g ⟨hgA,fun i j x y hs hx hy => ((rread x y).mp (hchain i j x y hs hx hy)).2.2⟩

theorem not_dc_witness {ω : M.Domain} (h : ¬ Dc_d I ω) :
    ∃ X R a, M.mem a X ∧
      (∀ x, M.mem x X → ∃ y, M.mem y X ∧ M.PairMember I x y R) ∧
      ∀ g, ¬ Dc_chain_d I ω X R a g := by
  classical
  apply Classical.byContradiction
  intro no
  apply h
  intro X R a ha hserial
  apply Classical.byContradiction
  intro noG
  exact no ⟨X,R,a,ha,hserial,fun g hg => noG ⟨g,hg⟩⟩

set_predicate Countable_d / countable_m (ω A) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(A,ω)⟫

set_predicate MinIndex_d / minindex_m (U E j x y) in M using I :=
  ⟪y∈U ∧ Formula.satisfies_orderedPairMem_iff(y,x,E) ∧
    ∃ k, Formula.satisfies_orderedPairMem_iff(y,k,j) ∧
      ∀ b∈U, ∀ l, Formula.satisfies_orderedPairMem_iff(b,x,E) →
        Formula.satisfies_orderedPairMem_iff(b,l,j) → l∉k⟫

/-- The least-index predecessor is well-defined on a countable serial
subrelation, without selecting arbitrary witnesses simultaneously. -/
theorem min_index_exists_unique (Z : M.Models ZF) {ω U E j x : M.Domain}
    (hw : M.IsOmega ω) (hj : M.IsSetInjectionFromTo I j U ω)
    (hex : ∃ y, M.mem y U ∧ M.PairMember I y x E) :
    ∃ y, MinIndex_d I U E j x y ∧ ∀ b, MinIndex_d I U E j x b → b=y := by
  obtainₛ D,hD := ⟪k∈ω | ∃ y∈U, Formula.satisfies_orderedPairMem_iff(y,x,E) ∧ Formula.satisfies_orderedPairMem_iff(y,k,j)⟫ using I
  obtain ⟨y,hy,hyx⟩ := hex
  obtain ⟨k,hk,hyk⟩ := hj.1.2.2 y hy
  have ho := hw.isOrdinal (ZF.modelsKP Z)
  obtain ⟨l,hl,hmin⟩ := ho.least_eq_l Z.1 (fun i hi => ((hD i).mp hi).1)
    ⟨k,(hD k).mpr ⟨hk,y,hy,hyx,hyk⟩⟩
  obtain ⟨hlw,b,hb,hbx,hbl⟩ := (hD l).mp hl
  have hleast c (hc : M.mem c U) m (hcx : M.PairMember I c x E)
      (hcm : M.PairMember I c m j) : ¬ M.mem m l := by
    intro hm
    have hmw := hj.1.output_mem_of_pairMember hcm
    rcases hmin m ((hD m).mpr ⟨hmw,c,hc,hcx,hcm⟩) with e|hlm
    · subst m
      exact ho.wellOrder.linear.irrefl l hlw hm
    · exact ho.wellOrder.linear.irrefl l hlw (ho.wellOrder.linear.trans l hlw m hmw l hlw hlm hm)
  refine ⟨b,⟨hb,hbx,l,hbl,hleast⟩,?_⟩
  rintro c ⟨hc,hcx,m,hcm,hmin'⟩
  rcases ho.compare_eq_l Z.1 (hj.1.output_mem_of_pairMember hcm) hlw with e|hml|hlm
  · subst m
    exact hj.2 c b l hcm hbl
  · exact False.elim (hleast c hc m hcx hcm hml)
  · exact False.elim (hmin' b hb l hbx hbl hlm)

theorem countable_no_desc_wf (Z : M.Models ZF) {ω A E : M.Domain}
    (hw : M.IsOmega ω) (hc : Countable_d I ω A) (hNo : NoDesc_d I ω A E) :
    WF_d I A E := by
  intro U hU hne
  apply Classical.byContradiction
  intro no
  obtain ⟨a,ha,_⟩ := hne
  obtain ⟨j,hj⟩ := hc
  obtain ⟨k,hk⟩ := ZF.exists_restriction Z I j U
  have hkinj : M.IsSetInjectionFromTo I k U ω := ⟨hk.isSetFunctionFromTo hj.1 hU,
    fun x y i hx hy => hj.2 x y i ((hk.2 x i).mp hx).2 ((hk.2 y i).mp hy).2⟩
  obtainₛ F,hF,hread := ⟪x∈U ↦ y∈U | MinIndex_d(U,E,k,x,y)⟫ using I
  case total =>
    intro x hx
    have ex : ∃ y, M.mem y U ∧ M.PairMember I y x E := by
      apply Classical.byContradiction
      intro n
      exact no ⟨x,hx,fun y hy h => n ⟨y,hy,h⟩⟩
    obtain ⟨y,hy,_⟩ := min_index_exists_unique I Z hw hkinj ex
    exact ⟨y,hy⟩
  case unique =>
    intro x _ y y' hy hy'
    obtain ⟨b,_,uniq⟩ := min_index_exists_unique I Z hw hkinj ⟨y,hy.1,hy.2.1⟩
    exact (uniq y hy).trans (uniq y' hy').symm
  case bound => exact fun _ _ _ h => h.1
  obtain ⟨g,hg,_,hchain⟩ := ZFC.iterate_l I Z hw hF ha
  have hgA : M.IsSetFunctionFromTo I g ω A := ⟨hg.1,hg.2.1,fun i hi => by
    obtain ⟨x,hx,hix⟩ := hg.2.2 i hi
    exact ⟨x,hU x hx,hix⟩⟩
  exact hNo g ⟨hgA,fun i j x y hs hix hjy =>
    ((hread x y).mp (hchain i j x y hs hix hjy)).2.2.1⟩


set_predicate Remaining_d / remaining_m (U H x) in M using I :=
  ⟪x∈U ∧ ∀ i, ¬ Formula.satisfies_orderedPairMem_iff(i,x,H)⟫
set_predicate Minimal_d / minimal_m (U E H x) in M using I :=
  ⟪Remaining_d(U,H,x) ∧ ∀ y, Remaining_d(U,H,y) → ¬ Formula.satisfies_orderedPairMem_iff(y,x,E)⟫
set_predicate Remove_d / remove_m (U E j H x) in M using I,hE :=
  ⟪(Minimal_d(U,E,H,x) ∧ ∃ k, Formula.satisfies_orderedPairMem_iff(x,k,j) ∧
      ∀ y, Minimal_d(U,E,H,y) → ∀ l, Formula.satisfies_orderedPairMem_iff(y,l,j) → l∉k) ∨
    ((∀ y, ¬ Remaining_d(U,H,y)) ∧ Formula.satisfies_extensionalEq_iff_eq(x,U))⟫

theorem remove_exists_unique (Z : M.Models ZF) {ω U E j H : M.Domain}
    (hw : M.IsOmega ω) (hWF : WF_d I U E) (hj : M.IsSetInjectionFromTo I j U ω) :
    ∃ x, Remove_d I U E j H x ∧ (M.mem x U ∨ x=U) ∧
      ∀ y, Remove_d I U E j H y → y=x := by
  classical
  by_cases rem : ∃ x, Remaining_d I U H x
  · obtainₛ V,hV := ⟪x∈U | Remaining_d(U,H,x)⟫ using I
    have hv x : M.mem x V ↔ Remaining_d I U H x :=
      (hV x).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩
    have hsub : M.MemberSubset V U := fun x hx => ((hv x).mp hx).1
    obtain ⟨x,hx,hmin⟩ := hWF V hsub (rem.imp fun x hx => ⟨(hv x).mpr hx,(hv x).mpr hx⟩)
    have hxmin : Minimal_d I U E H x :=
      ⟨(hv x).mp hx,fun y hy => hmin y ((hv y).mpr hy)⟩
    obtainₛ D,hD := ⟪k∈ω | ∃ x, Minimal_d(U,E,H,x) ∧ Formula.satisfies_orderedPairMem_iff(x,k,j)⟫ using I
    obtain ⟨k,hk,hxk⟩ := hj.1.2.2 x (hsub x hx)
    have ho := hw.isOrdinal (ZF.modelsKP Z)
    obtain ⟨l,hl,hmin⟩ := ho.least_eq_l Z.1 (fun l hl => ((hD l).mp hl).1)
      ⟨k,(hD k).mpr ⟨hk,x,hxmin,hxk⟩⟩
    obtain ⟨hlw,y,hy,hyl⟩ := (hD l).mp hl
    have hleast b (hb : Minimal_d I U E H b) m (hbm : M.PairMember I b m j) : ¬ M.mem m l := by
      intro hm
      have hmw := hj.1.output_mem_of_pairMember hbm
      rcases hmin m ((hD m).mpr ⟨hmw,b,hb,hbm⟩) with e|hlm
      · subst m; exact ho.wellOrder.linear.irrefl l hlw hm
      · exact ho.wellOrder.linear.irrefl l hlw (ho.wellOrder.linear.trans l hlw m hmw l hlw hlm hm)
    refine ⟨y,Or.inl ⟨hy,l,hyl,hleast⟩,Or.inl hy.1.1,?_⟩
    rintro b (⟨hb,m,hbm,hmin'⟩|⟨no,_⟩)
    · rcases ho.compare_eq_l Z.1 (hj.1.output_mem_of_pairMember hbm) hlw with e|hml|hlm
      · subst m
        exact hj.2 b y l hbm hyl
      · exact False.elim (hleast b hb m hbm hml)
      · exact False.elim (hmin' y hy l hyl hlm)
    · exact False.elim (no y hy.1)
  · have no : ∀ y, ¬ Remaining_d I U H y := fun y hy => rem ⟨y,hy⟩
    refine ⟨U,Or.inr ⟨no,rfl⟩,Or.inr rfl,?_⟩
    rintro y (⟨hy,_⟩|⟨_,e⟩)
    · exact False.elim (no y hy.1)
    · exact e

theorem deletion_run (Z : M.Models ZF) {ω U E j lam : M.Domain}
    (hw : M.IsOmega ω) (hWF : WF_d I U E) (hj : M.IsSetInjectionFromTo I j U ω)
    (hlam : M.IsOrdinal lam) :
    ∃ D S, (∀ x, M.mem x D ↔ M.mem x U ∨ x=U) ∧ M.IsSetFunctionFromTo I S lam D ∧
      ∀ i, M.mem i lam → ∀ a, M.PairMember I i a S →
        ∃ H, M.IsRestrictionOf I H S i ∧ Remove_d I U E j H a := by
  obtain ⟨D,hD⟩ := KP.exists_insert (ZF.modelsKP Z) U U
  let φ : BinarySchema 3 := { code := closedₛ (remove_m (𝒞:=𝒞) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  let ρ := ((⟨fun _ => U,fun _ => U⟩ : Env M 1).push E).push j
  have sat H a : φ.denote ρ H a ↔ Remove_d I U E j H a := readₛ remove_sat_l I Z.1 ..
  have op : M.IsClassFunctionOnSequencesInBelow I (φ.denote ρ) lam D := by
    intro H _
    obtain ⟨x,hx,_,huniq⟩ := remove_exists_unique I Z hw hWF hj (H:=H)
    exact ⟨x,(sat H x).mpr hx,fun y hy => huniq y ((sat H y).mp hy)⟩
  have maps : M.MapsSequencesInBelowInto I (φ.denote ρ) lam D := by
    intro H x _ hx
    obtain ⟨y,hy,hyD,huniq⟩ := remove_exists_unique I Z hw hWF hj (H:=H)
    exact (huniq x ((sat H x).mp hx)).symm ▸ (hD y).mpr hyD
  obtain ⟨S,hS⟩ := ZF.recursiveSequenceIn_exists Z I ρ φ hlam hlam (Or.inl rfl) op maps
  exact ⟨D,S,hD,hS.1.2,fun i hi a hia => by
    obtain ⟨H,hH,hrem⟩ := hS.2 i hi a hia
    exact ⟨H,hH,(sat H a).mp hrem⟩⟩

theorem removal_fresh (Z : M.Models ZF) {U E j H a : M.Domain}
    (h : Remove_d I U E j H a) (ha : M.mem a U) : Minimal_d I U E H a := by
  rcases h with ⟨h,_⟩|⟨_,e⟩
  · exact h
  · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP Z) U (e ▸ ha))

/-- Every internally countable well-founded relation admits an internal
injective ordinal ranking into Hartogs(omega). This uses canonical
deletion, not regularity of omega1 or countable choice. -/
theorem countable_rank (Z : M.Models ZF) {ω U E lam : M.Domain}
    (hw : M.IsOmega ω) (hlam : M.IsHartogsNumber I lam ω)
    (hc : Countable_d I ω U) (hWF : WF_d I U E) :
    ∃ K, M.IsSetInjectionFromTo I K U lam ∧
      ∀ x y i j, M.PairMember I x i K → M.PairMember I y j K →
        M.PairMember I x y E → M.mem i j := by
  obtain ⟨k,hk⟩ := hc
  obtain ⟨D,S,hD,hS,run⟩ := deletion_run I Z hw hWF hk hlam.1
  have unique_idx a (ha : M.mem a U) i j (hia : M.PairMember I i a S)
      (hja : M.PairMember I j a S) : i=j := by
    have hi := hS.input_mem_of_pairMember hia
    have hj := hS.input_mem_of_pairMember hja
    rcases hlam.1.compare_eq_l Z.1 hi hj with e|hij|hji
    · exact e
    · obtain ⟨H,hH,hrem⟩ := run j hj a hja
      exact False.elim ((removal_fresh I Z hrem ha).1.2 i ((hH.2 i a).mpr ⟨hij,hia⟩))
    · obtain ⟨H,hH,hrem⟩ := run i hi a hia
      exact False.elim ((removal_fresh I Z hrem ha).1.2 j ((hH.2 j a).mpr ⟨hji,hja⟩))
  have onto a (ha : M.mem a U) : ∃ i, M.PairMember I i a S := by
    apply Classical.byContradiction
    intro no
    have hOut i x (hix : M.PairMember I i x S) : M.mem x U := by
      obtain ⟨H,hH,hrem⟩ := run i (hS.input_mem_of_pairMember hix) x hix
      rcases hrem with ⟨hm,_⟩|⟨hno,_⟩
      · exact hm.1.1
      · exact False.elim (hno a ⟨ha,fun l hla => no ⟨l,((hH.2 l a).mp hla).2⟩⟩)
    have hinj : M.IsSetInjectionFromTo I S lam U := ⟨⟨hS.1,hS.2.1,fun i hi => by
      obtain ⟨x,_,hix⟩ := hS.2.2 i hi
      exact ⟨x,hOut i x hix,hix⟩⟩,fun i j x hix hjx => unique_idx x (hOut i x hix) i j hix hjx⟩
    exact KP.mem_irrefl_d (ZF.modelsKP Z) lam ((hlam.2 lam hlam.1).mpr (ZF.exists_compositionInjection Z I hinj hk))
  obtainₛ K,hK,hread := ⟪a∈U ↦ i∈lam | Formula.satisfies_orderedPairMem_iff(i,a,S)⟫ using I
  refine ⟨K,⟨hK,fun x y i hxi hyi => hS.1.2 i x y ((hread x i).mp hxi).2 ((hread y i).mp hyi).2⟩,?_⟩
  intro x y i j hxi hyj hxy
  obtain ⟨hx,hix⟩ := (hread x i).mp hxi
  obtain ⟨hy,hjy⟩ := (hread y j).mp hyj
  have hi := hS.input_mem_of_pairMember hix
  have hj := hS.input_mem_of_pairMember hjy
  obtain ⟨H,hH,hrem⟩ := run j hj y hjy
  have hym := removal_fresh I Z hrem hy
  rcases hlam.1.compare_eq_l Z.1 hi hj with e|hij|hji
  · subst i
    have e := hS.1.2 j x y hix hjy
    subst x
    exact False.elim (hym.2 y hym.1 hxy)
  · exact hij
  · have hxrem : Remaining_d I U H x := ⟨hx,fun l hlx => by
      obtain ⟨hlj,hlx'⟩ := (hH.2 l x).mp hlx
      have e := unique_idx x hx l i hlx' hix
      subst l
      exact hlam.1.wellOrder.linear.irrefl i hi (hlam.1.wellOrder.linear.trans i hi j hj i hi hlj hji)⟩
    exact False.elim (hym.2 x hxrem hxy)


set_predicate Path_d / path_m (ω C R z e F) in M using I :=
  ⟪∃ n∈ω, Formula.satisfies_isFunctionFromTo_iff(F,n,C) ∧ z∈n ∧
    Formula.satisfies_orderedPairMem_iff(z,e,F) ∧
      ∀ i j a b, Formula.satisfies_isSuccessor_iff(j,i) →
        Formula.satisfies_orderedPairMem_iff(i,a,F) →
        Formula.satisfies_orderedPairMem_iff(j,b,F) →
        Formula.satisfies_orderedPairMem_iff(a,b,R)⟫

set_predicate Parent_d / parent_m (ω F P) in M using I,hE :=
  ⟪∃ a, fseq_end_sat_l(ω,F,P,a)⟫

set_predicate Last_d / last_m (ω F a) in M using I,hE :=
  ⟪∃ P, fseq_end_sat_l(ω,F,P,a)⟫

theorem path_space (Z : M.Models ZF) {ω C R z e : M.Domain} (hw : M.IsOmega ω) :
    ∃ A E, (∀ F, M.mem F A ↔ Path_d I ω C R z e F) ∧
      (∀ F P, M.PairMember I F P E ↔ M.mem F A ∧ M.mem P A ∧ Parent_d I ω F P) ∧ M.IsSetRelationOn I E A := by
  obtain ⟨S,hS⟩ := ZF.fseq_space_exists_l I Z hw C
  obtainₛ A,hA := ⟪F∈S | Path_d(ω,C,R,z,e,F)⟫ using I
  have hA' F : M.mem F A ↔ Path_d I ω C R z e F :=
    (hA F).trans ⟨And.right,fun h => ⟨(hS F).mpr (by
      obtain ⟨n,hn,hf,_⟩ := h
      exact ⟨n,hn,hf⟩),h⟩⟩
  obtainₛ E,hRel,hE := ⟪F, P ∈ A | Parent_d(ω,F,P)⟫ using I
  exact ⟨A,E,hA',hE,hRel⟩

theorem path_restrict {ω C R z e F G n : M.Domain}
    (hF : Path_d I ω C R z e F)
    (hG : M.IsRestrictionOf I G F n) (hn : M.mem n ω) (hzn : M.mem z n)
    (hsub : ∀ m, M.IsDomainOf I m F → M.MemberSubset n m) :
    Path_d I ω C R z e G := by
  obtain ⟨m,hm,hfm,hzm,hze,hstep⟩ := hF
  exact ⟨n,hn,hG.isSetFunctionFromTo hfm (hsub m hfm.2.1),hzn,
    (hG.2 z e).mpr ⟨hzn,hze⟩,fun i j a b hs hia hjb =>
      hstep i j a b hs ((hG.2 i a).mp hia).2 ((hG.2 j b).mp hjb).2⟩

theorem path_last (Z : M.Models ZF) {ω C R z e F : M.Domain}
    (hw : M.IsOmega ω) (hF : Path_d I ω C R z e F) :
    ∃ a, M.mem a C ∧ Last_d I ω F a := by
  obtain ⟨n,hn,hf,hzn,hze,hstep⟩ := hF
  obtain ⟨j,hj,hnj⟩ := hw.exists_predecessor_of_mem_of_nonempty Z hn ⟨z,hzn⟩
  obtain ⟨a,ha,hja⟩ := hf.2.2 j hnj.predecessor_mem
  obtain ⟨P,hP⟩ := ZF.exists_restriction Z I F j
  have hsub : M.MemberSubset j n := fun x hx => (hnj x).mpr (Or.inl hx)
  have hfp := hP.isSetFunctionFromTo hf hsub
  have hOrd := hw.isOrdinal (ZF.modelsKP Z)
  exact ⟨a,ha,P,n,j,⟨hn,⟨hOrd.mem hn,hf.1,hf.2.1⟩⟩,hj,hnj,
    ⟨hj,⟨hOrd.mem hj,hfp.1,hfp.2.1⟩⟩,hP,hja⟩

theorem path_last_unique (Z : M.Models ZF) {ω F a b : M.Domain}
    (ha : Last_d I ω F a) (hb : Last_d I ω F b) : a=b := by
  obtain ⟨P,hP⟩ := ha
  obtain ⟨Q,hQ⟩ := hb
  exact (fseq_end_unique_l I Z.1 hP hQ).2

theorem edge_entries (Z : M.Models ZF) {ω C R z e F G : M.Domain}
    (hF : Path_d I ω C R z e F) (hG : Path_d I ω C R z e G)
    (hPar : Parent_d I ω F G) :
    ∃ a m n, Last_d I ω F a ∧ M.IsSetFunctionFromTo I G m C ∧
      M.IsSetFunctionFromTo I F n C ∧ M.SuccessorOf n m ∧
      ∀ i x, M.PairMember I i x F ↔ M.PairMember I i x G ∨ (i=m ∧ x=a) := by
  obtain ⟨a,n,m,h⟩ := hPar
  obtain ⟨i,hi,hfi,_⟩ := hF
  obtain ⟨j,hj,hgj,_⟩ := hG
  have en := h.source.2.2.2.eq Z.1 hfi.2.1
  subst i
  have em := h.prefix_sequence.2.2.2.eq Z.1 hgj.2.1
  subst j
  exact ⟨a,m,n,⟨G,n,m,h⟩,hgj,hfi,h.length_successor,fun i x =>
    Fseq_end_d.entries_l I Z.1 ⟨n,m,h⟩ hgj.2.1 i x⟩

theorem path_append (Z : M.Models ZF) {ω C R z e F a b : M.Domain}
    (hw : M.IsOmega ω) (_hz : ∀ x, ¬ M.mem x z)
    (hF : Path_d I ω C R z e F) (ha : Last_d I ω F a)
    (hb : M.mem b C) (hab : M.PairMember I a b R) :
    ∃ G, Path_d I ω C R z e G ∧ Parent_d I ω G F ∧ Last_d I ω G b := by
  obtain ⟨n,hn,hfn,hzn,hze,hstep⟩ := hF
  obtain ⟨m,G,hm,hG,hend⟩ := ZF.fseq_end_exists_l I Z hw hn hfn hb
  obtain ⟨k,l,hd⟩ := hend
  have ek := hd.source.2.2.2.eq Z.1 hG.2.1
  subst k
  have el := hd.prefix_sequence.2.2.2.eq Z.1 hfn.2.1
  subst l
  have hmn := hd.length_successor
  have read := Fseq_end_d.entries_l I Z.1 ⟨m,n,hd⟩ hfn.2.1
  refine ⟨G,⟨m,hm,hG,(hmn z).mpr (Or.inl hzn),(read z e).mpr (Or.inl hze),?_⟩,
    ⟨b,m,n,hd⟩,⟨F,m,n,hd⟩⟩
  intro i j x y hji hix hjy
  rcases (read i x).mp hix with hix|⟨ein,exb⟩ <;>
    rcases (read j y).mp hjy with hjy|⟨ejn,eyb⟩
  · exact hstep i j x y hji hix hjy
  · subst j; subst y
    obtain ⟨P,v,k,hv⟩ := ha
    have ev := hv.source.2.2.2.eq Z.1 hfn.2.1
    subst v
    have ei := hji.predecessor_eq Z.1 ((hw.isOrdinal (ZF.modelsKP Z)).mem
      ((hw.isOrdinal (ZF.modelsKP Z)).transitive n hn i (hfn.input_mem_of_pairMember hix))) hv.length_successor
    -- i and k are both the predecessor of the length n.
    subst k
    have ex := hfn.1.2 i x a hix hv.last_value
    exact ex.symm ▸ hab
  · subst i
    have hi := hfn.input_mem_of_pairMember hjy
    exact False.elim (KP.mem_irrefl_d (ZF.modelsKP Z) n
      (((hw.isOrdinal (ZF.modelsKP Z)).mem hn).transitive j hi n hji.predecessor_mem))
  · subst i; subst j
    exact False.elim (KP.mem_irrefl_d (ZF.modelsKP Z) n hji.predecessor_mem)


set_predicate Good_d / good_m (tag q a r m) in M using I :=
  ⟪∃ p c, OrderedPairConvention.Interpretation.satisfies_code_iff(p,a,r) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(c,p,m) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(q,tag,c)⟫
set_predicate Bad_d / bad_m (tag q a) in M using I :=
  ⟪OrderedPairConvention.Interpretation.satisfies_code_iff(q,tag,a)⟫
set_predicate Lex_d / lex_m (a r b s) in M using hE :=
  ⟪a∈b ∨ (Formula.satisfies_extensionalEq_iff_eq(a,b) ∧ r∈s)⟫

theorem good_exists (tag a r m : M.Domain) : ∃ q, Good_d I tag q a r m := by
  obtain ⟨p,hp⟩ := I.total a r
  obtain ⟨c,hc⟩ := I.total p m
  obtain ⟨q,hq⟩ := I.total tag c
  exact ⟨q,p,c,hp,hc,hq⟩

theorem good_unique {tag q q' a r m : M.Domain}
    (h : Good_d I tag q a r m) (h' : Good_d I tag q' a r m) : q=q' := by
  obtain ⟨p,c,hp,hc,hq⟩ := h
  obtain ⟨p',c',hp',hc',hq'⟩ := h'
  have e := I.unique hp hp'
  subst p'
  have e := I.unique hc hc'
  subst c'
  exact I.unique hq hq'

theorem good_injective {tag q a r m a' r' m' : M.Domain}
    (h : Good_d I tag q a r m) (h' : Good_d I tag q a' r' m') :
    a=a' ∧ r=r' ∧ m=m' := by
  obtain ⟨p,c,hp,hc,hq⟩ := h
  obtain ⟨p',c',hp',hc',hq'⟩ := h'
  have e := (I.injective hq hq').2
  subst c'
  obtain ⟨ep,em⟩ := I.injective hc hc'
  subst p'
  obtain ⟨ea,er⟩ := I.injective hp hp'
  exact ⟨ea,er,em⟩

theorem good_bad_disjoint {tg tb q a r m x : M.Domain}
    (hne : tg≠tb) (h : Good_d I tg q a r m) (hb : Bad_d I tb q x) : False := by
  obtain ⟨p,c,hp,hc,hq⟩ := h
  exact hne (I.injective hq hb).1

set_predicate State_d / state_m (K lam X tg tb q) in M using I :=
  ⟪(∃ a∈K, ∃ r∈lam, ∃ m∈lam, Good_d(tg,q,a,r,m)) ∨
    (∃ x∈X, Bad_d(tb,q,x))⟫

set_predicate StateStep_d / statestep_m (delta R tg tb q q') in M using I :=
  ⟪(∃ a r m b s n, Good_d(tg,q,a,r,m) ∧ Good_d(tg,q',b,s,n) ∧ Lex_d(b,s,a,r)) ∨
    (∃ x y, Bad_d(tb,q,x) ∧ Bad_d(tb,q',y) ∧ Formula.satisfies_orderedPairMem_iff(x,y,R)) ∨
    (∃ x a r m, Bad_d(tb,q,x) ∧ Good_d(tg,q',a,r,m) ∧ a∈delta)⟫

theorem state_space (Z : M.Models ZF) (K lam X tg tb : M.Domain) :
    ∃ C, ∀ q, M.mem q C ↔ State_d I K lam X tg tb q := by
  obtainₛ D,hD := ⟪K × lam⟫ using I
  obtainₛ E,hE := ⟪D × lam⟫ using I
  obtainₛ F,hF := ⟪E ∪ X⟫
  obtainₛ G,hG := ⟪{tg,tb}⟫
  obtainₛ U,hU := ⟪G × F⟫ using I
  obtainₛ C,hC := ⟪q∈U | State_d(K,lam,X,tg,tb,q)⟫ using I
  refine ⟨C,fun q => (hC q).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  rcases h with ⟨a,ha,r,hr,m,hm,p,c,hp,hc,hq⟩|⟨x,hx,hq⟩
  · have hpD := (hD p).mpr ⟨a,ha,r,hr,hp⟩
    have hcE := (hE c).mpr ⟨p,hpD,m,hm,hc⟩
    exact (hU q).mpr ⟨tg,(hG tg).mpr (Or.inl rfl),c,(hF c).mpr (Or.inl hcE),hq⟩
  · exact (hU q).mpr ⟨tb,(hG tb).mpr (Or.inr rfl),x,(hF x).mpr (Or.inr hx),hq⟩

theorem state_relation (Z : M.Models ZF) (delta C R tg tb : M.Domain) :
    ∃ T, ∀ q q', M.PairMember I q q' T ↔
      M.mem q C ∧ M.mem q' C ∧ StateStep_d I delta R tg tb q q' := by
  obtainₛ T,hT,hread := ⟪q, q' ∈ C | StateStep_d(delta,R,tg,tb,q,q')⟫ using I
  exact ⟨T,hread⟩

theorem state_good_fields {K lam X tg tb C q a r m : M.Domain}
    (hC : ∀ q, M.mem q C ↔ State_d I K lam X tg tb q)
    (hne : tg≠tb) (hq : M.mem q C) (hg : Good_d I tg q a r m) :
    M.mem a K ∧ M.mem r lam ∧ M.mem m lam := by
  rcases (hC q).mp hq with ⟨a',ha,r',hr,m',hm,hg'⟩|⟨x,hx,hb⟩
  · obtain ⟨ea,er,em⟩ := good_injective I hg hg'
    subst a'; subst r'; subst m'
    exact ⟨ha,hr,hm⟩
  · exact False.elim (good_bad_disjoint I hne hg hb)

theorem state_bad_field {K lam X tg tb C q x : M.Domain}
    (hC : ∀ q, M.mem q C ↔ State_d I K lam X tg tb q)
    (hne : tg≠tb) (hq : M.mem q C) (hb : Bad_d I tb q x) :
    M.mem x X := by
  rcases (hC q).mp hq with ⟨a,ha,r,hr,m,hm,hg⟩|⟨y,hy,hyq⟩
  · exact False.elim (good_bad_disjoint I hne hg hb)
  · exact (I.injective hb hyq).2.symm ▸ hy

theorem good_step {delta R tg tb q q' a r m : M.Domain}
    (hne : tg≠tb) (hg : Good_d I tg q a r m)
    (hs : StateStep_d I delta R tg tb q q') :
    ∃ b s n, Good_d I tg q' b s n ∧ Lex_d b s a r := by
  rcases hs with ⟨a',r',m',b,s,n,hg',hq',hlex⟩|⟨x,y,hb,_,_⟩|⟨x,_,_,_,hb,_,_⟩
  · obtain ⟨ea,er,em⟩ := good_injective I hg hg'
    subst a'; subst r'
    exact ⟨b,s,n,hq',hlex⟩
  · exact False.elim (good_bad_disjoint I hne hg hb)
  · exact False.elim (good_bad_disjoint I hne hg hb)

theorem bad_step {delta R tg tb q q' x y : M.Domain}
    (hne : tg≠tb) (hx : Bad_d I tb q x) (hy : Bad_d I tb q' y)
    (hs : StateStep_d I delta R tg tb q q') :
    M.PairMember I x y R := by
  rcases hs with ⟨_,_,_,_,_,_,hg,_,_⟩|⟨x',y',hx',hy',hxy⟩|⟨_,_,_,_,_,hg,_⟩
  · exact False.elim (good_bad_disjoint I hne hg hx)
  · have ex := (I.injective hx hx').2
    have ey := (I.injective hy hy').2
    subst x'; subst y'
    exact hxy
  · exact False.elim (good_bad_disjoint I hne hg hy)


theorem path_root (Z : M.Models ZF) {ω C R z e : M.Domain}
    (hw : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x z) (he : M.mem e C) :
    ∃ F, Path_d I ω C R z e F ∧ Last_d I ω F e ∧
      ∀ i a, M.PairMember I i a F ↔ i=z ∧ a=e := by
  have hzw := hw.empty_mem_l Z.1 hz
  have hempty := Structure.IsSequenceOfLength.empty I hz
  have hf : M.IsSetFunctionFromTo I z z C :=
    ⟨hempty.2.1,hempty.2.2,fun i hi => False.elim (hz i hi)⟩
  obtain ⟨n,F,hn,hF,hend⟩ := ZF.fseq_end_exists_l I Z hw hzw hf he
  obtain ⟨v,m,hd⟩ := hend
  have e₁ := hd.source.2.2.2.eq Z.1 hF.2.1
  subst v
  have e₂ := hd.prefix_sequence.2.2.2.eq Z.1 hf.2.1
  subst m
  have read i a : M.PairMember I i a F ↔ i=z ∧ a=e :=
    (Fseq_end_d.entries_l I Z.1 ⟨n,z,hd⟩ hf.2.1 i a).trans
      (or_iff_right (fun h => hz i (hf.input_mem_of_pairMember h)))
  refine ⟨F,⟨n,hn,hF,hd.length_successor.predecessor_mem,(read z e).mpr ⟨rfl,rfl⟩,?_⟩,
    ⟨z,n,z,hd⟩,read⟩
  intro i j a b hs hi hj
  obtain ⟨ei,_⟩ := (read i a).mp hi
  obtain ⟨ej,_⟩ := (read j b).mp hj
  subst i; subst j
  exact False.elim (hz z hs.predecessor_mem)

theorem path_parent_unique (Z : M.Models ZF) {ω F P Q : M.Domain}
    (hp : Parent_d I ω F P) (hq : Parent_d I ω F Q) : P=Q := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  exact (fseq_end_unique_l I Z.1 ha hb).1

theorem path_parent_exists (Z : M.Models ZF) {ω C R z e F root : M.Domain}
    (hw : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x z)
    (hF : Path_d I ω C R z e F) (hroot : Path_d I ω C R z e root)
    (hrootread : ∀ i a, M.PairMember I i a root ↔ i=z ∧ a=e) (hne : F≠root) :
    ∃ P, Path_d I ω C R z e P ∧ Parent_d I ω F P := by
  obtain ⟨n,hn,hfn,hzn,hze,hstep⟩ := hF
  obtain ⟨j,hj,hnj⟩ := hw.exists_predecessor_of_mem_of_nonempty Z hn ⟨z,hzn⟩
  have ho := hw.isOrdinal (ZF.modelsKP Z)
  have hzw := hw.empty_mem_l Z.1 hz
  have hzj : M.mem z j := by
    rcases ho.compare_eq_l Z.1 hzw hj with e'|h|h
    · subst j
      apply False.elim ∘ hne
      obtain ⟨m,hm,hrfn,_,_,_⟩ := hroot
      apply hfn.1.1.eq_of_pairMember_iff Z.1 hrfn.1.1
      intro i a
      constructor
      · intro hia
        rcases (hnj i).mp (hfn.input_mem_of_pairMember hia) with hi|heq
        · exact False.elim (hz i hi)
        · have eq := Z.1.eq_of_same_members i z heq
          subst i
          exact (hrootread z a).mpr ⟨rfl,hfn.1.2 z a e hia hze⟩
      · intro hia
        obtain ⟨eq,ea⟩ := (hrootread i a).mp hia
        subst i; subst a
        exact hze
    · exact h
    · exact False.elim (hz j h)
  obtain ⟨P,hP⟩ := ZF.exists_restriction Z I F j
  have sub : M.MemberSubset j n := fun i hi => (hnj i).mpr (Or.inl hi)
  have hPf := hP.isSetFunctionFromTo hfn sub
  obtain ⟨a,ha,hja⟩ := hfn.2.2 j hnj.predecessor_mem
  have hp' : Path_d I ω C R z e P :=
    path_restrict I ⟨n,hn,hfn,hzn,hze,hstep⟩ hP hj hzj (fun m hm => (hm.eq Z.1 hfn.2.1).symm ▸ sub)
  exact ⟨P,hp',a,n,j,⟨hn,⟨ho.mem hn,hfn.1,hfn.2.1⟩⟩,hj,hnj,⟨hj,⟨ho.mem hj,hPf.1,hPf.2.1⟩⟩,hP,hja⟩

theorem edge_last_step (Z : M.Models ZF) {ω C R z e F P a b : M.Domain}
    (hF : Path_d I ω C R z e F) (_hP : Path_d I ω C R z e P)
    (hPar : Parent_d I ω F P) (ha : Last_d I ω P a) (hb : Last_d I ω F b) :
    M.PairMember I a b R := by
  obtain ⟨v,n,m,h⟩ := hPar
  have eb := path_last_unique I Z ⟨P,n,m,h⟩ hb
  subst v
  obtain ⟨Q,j,i,hq⟩ := ha
  have ej := hq.source.2.2.2.eq Z.1 h.prefix_sequence.2.2.2
  subst j
  obtain ⟨k,hk,hfk,hzk,hze,hstep⟩ := hF
  have ek := h.source.2.2.2.eq Z.1 hfk.2.1
  subst k
  exact hstep i m a b hq.length_successor ((h.prefix_restriction.2 i a).mp hq.last_value).2 h.last_value

set_predicate StateGood_d / stategood_m (tg q) in M using I :=
  ⟪∃ a r m, Good_d(tg,q,a,r,m)⟫
set_predicate GoodThrough_d / goodthrough_m (tg F i) in M using I :=
  ⟪∀ q, Formula.satisfies_orderedPairMem_iff(i,q,F) → StateGood_d(tg,q)⟫

theorem all_good_path (Z : M.Models ZF) {ω C T delta R tg tb z e F : M.Domain}
    (hw : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x z) (hne : tg≠tb)
    (hT : ∀ q q', M.PairMember I q q' T ↔
      M.mem q C ∧ M.mem q' C ∧ StateStep_d I delta R tg tb q q')
    (he : StateGood_d I tg e) (hF : Path_d I ω C T z e F) :
    ∀ i q, M.PairMember I i q F → StateGood_d I tg q := by
  obtain ⟨n,hn,hfn,hzn,hze,hstep⟩ := hF
  have ho := hw.isOrdinal (ZF.modelsKP Z)
  have hall : ∀ i, M.mem i ω → GoodThrough_d I tg F i := by
    apply hw.induction
    · obtainₛ D,hD := ⟪i∈ω | GoodThrough_d(tg,F,i)⟫ using I
      exact ⟨D,hD⟩
    · intro j hj q hjq
      have eq := Z.1.eq_of_same_members j z (fun x => iff_of_false (hj x) (hz x))
      subst j
      exact (hfn.1.2 z e q hze hjq) ▸ he
    · intro i hi ih j hji q hjq
      have hj := hfn.input_mem_of_pairMember hjq
      have hin := (ho.mem hn).transitive j hj i hji.predecessor_mem
      obtain ⟨p,hp,hip⟩ := hfn.2.2 i hin
      obtain ⟨a,r,m,hp'⟩ := ih p hip
      obtain ⟨b,s,k,hq,_⟩ := good_step I hne hp' ((hT p q).mp (hstep i j p q hji hip hjq)).2.2
      exact ⟨b,s,k,hq⟩
  exact fun i q hiq => hall i (ho.transitive n hn i (hfn.input_mem_of_pairMember hiq)) q hiq


set_predicate ChainMono_d / chainmono_m (g j) in M using I :=
  ⟪∀ i∈j, ∀ P Q, Formula.satisfies_orderedPairMem_iff(i,P,g) →
    Formula.satisfies_orderedPairMem_iff(j,Q,g) → P⊆Q⟫

theorem chain_mono (Z : M.Models ZF) {ω C R z e A E g : M.Domain}
    (hw : M.IsOmega ω)
    (_hA : ∀ F, M.mem F A ↔ Path_d I ω C R z e F)
    (hE : ∀ F P, M.PairMember I F P E ↔ M.mem F A ∧ M.mem P A ∧ Parent_d I ω F P)
    (hg : Desc_d I ω A E g) :
    ∀ i j P Q, M.mem j ω → M.mem i j →
      M.PairMember I i P g → M.PairMember I j Q g → M.MemberSubset P Q := by
  have all : ∀ j, M.mem j ω → ChainMono_d I g j := by
    apply hw.induction
    · obtainₛ D,hD := ⟪j∈ω | ChainMono_d(g,j)⟫ using I
      exact ⟨D,hD⟩
    · intro n hn i hi
      exact False.elim (hn i hi)
    · intro n hn ih s hs
      obtain ⟨V,hV,hnV⟩ := hg.1.2.2 n hn
      intro i hi P Q hiP hsQ
      obtain ⟨a,ha⟩ := ((hE Q V).mp (hg.2 n s V Q hs hnV hsQ)).2.2
      have sub := Fseq_end_d.subset_l I ha
      rcases (hs i).mp hi with hin|he
      · exact fun x hx => sub x (ih i hin P V hiP hnV x hx)
      · have eq := Z.1.eq_of_same_members i n he
        subst i
        have eq := hg.1.1.2 n P V hiP hnV
        subst P
        exact sub
  exact fun i j P Q hj hi hiP hjQ => all j hj i hi P Q hiP hjQ

theorem succ_before (Z : M.Models ZF) {ω i j s : M.Domain} (hw : M.IsOmega ω)
    (hi : M.mem i ω) (hj : M.mem j ω) (hs : M.mem s ω)
    (hij : M.mem i j) (hsi : M.SuccessorOf s i) :
    s=j ∨ M.mem s j := by
  let o := hw.isOrdinal (ZF.modelsKP Z)
  rcases o.compare_eq_l Z.1 hs hj with e|h|h
  · exact Or.inl e
  · exact Or.inr h
  · rcases (hsi j).mp h with hji|e
    · exact False.elim (o.wellOrder.linear.irrefl i hi (o.wellOrder.linear.trans i hi j hj i hi hij hji))
    · have eq := Z.1.eq_of_same_members j i e
      subst j
      exact False.elim (o.wellOrder.linear.irrefl i hi hij)

set_predicate ChainDepth_d / chaindepth_m (ω C g i) in M using I :=
  ⟪∀ P, Formula.satisfies_orderedPairMem_iff(i,P,g) →
    ∃ n∈ω, Formula.satisfies_isFunctionFromTo_iff(P,n,C) ∧ i∈n⟫

theorem chain_depth (Z : M.Models ZF) {ω C R z e A E g : M.Domain}
    (hw : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x z)
    (hA : ∀ F, M.mem F A ↔ Path_d I ω C R z e F)
    (hE : ∀ F P, M.PairMember I F P E ↔ M.mem F A ∧ M.mem P A ∧ Parent_d I ω F P)
    (hg : Desc_d I ω A E g) : ∀ i, M.mem i ω → ChainDepth_d I ω C g i := by
  have ho := hw.isOrdinal (ZF.modelsKP Z)
  apply hw.induction
  · obtainₛ D,hD := ⟪i∈ω | ChainDepth_d(ω,C,g,i)⟫ using I
    exact ⟨D,hD⟩
  · intro v hv P hvP
    have eq := Z.1.eq_of_same_members v z (fun x => iff_of_false (hv x) (hz x))
    subst v
    obtain ⟨n,hn,hfn,hzn,_,_⟩ := (hA P).mp (hg.1.output_mem_of_pairMember hvP)
    exact ⟨n,hn,hfn,hzn⟩
  · intro i hi ih j hji P hjP
    obtain ⟨j',hj',hj'w⟩ := hw.1.2 i hi
    have eq := hji.eq Z.1 hj'
    have hjw := eq.symm ▸ hj'w
    obtain ⟨Q,hQ,hiQ⟩ := hg.1.2.2 i hi
    obtain ⟨m,hm,hQm,him⟩ := ih Q hiQ
    have hP := hg.1.output_mem_of_pairMember hjP
    obtain ⟨a,m',n,_,hQm',hPn,hnm,hentries⟩ := edge_entries I Z
      ((hA P).mp hP) ((hA Q).mp hQ)
      ((hE P Q).mp (hg.2 i j Q P hji hiQ hjP)).2.2
    have em := hQm'.2.1.eq Z.1 hQm.2.1
    subst m'
    obtain ⟨n',hn',hPn',_⟩ := (hA P).mp hP
    have en := hPn'.2.1.eq Z.1 hPn.2.1
    subst n'
    refine ⟨n,hn',hPn,?_⟩
    rcases succ_before Z hw hi hm hjw him hji with eq|hjm
    · exact eq.symm ▸ hnm.predecessor_mem
    · exact (hnm j).mpr (Or.inl hjm)

set_predicate InfinitePath_d / infinitepath_m (ω C R z e F) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(F,ω,C) ∧ Formula.satisfies_orderedPairMem_iff(z,e,F) ∧
    ∀ i j a b, Formula.satisfies_isSuccessor_iff(j,i) →
      Formula.satisfies_orderedPairMem_iff(i,a,F) →
      Formula.satisfies_orderedPairMem_iff(j,b,F) →
      Formula.satisfies_orderedPairMem_iff(a,b,R)⟫

/-- The union of a genuine descending sequence in a path tree is a genuine
infinite path starting at the specified root; no external concatenation. -/
theorem chain_infinite_path (Z : M.Models ZF) {ω C R z e A E g : M.Domain}
    (hw : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x z)
    (hA : ∀ F, M.mem F A ↔ Path_d I ω C R z e F)
    (hE : ∀ F P, M.PairMember I F P E ↔ M.mem F A ∧ M.mem P A ∧ Parent_d I ω F P)
    (hg : Desc_d I ω A E g) : ∃ F, InfinitePath_d I ω C R z e F := by
  have mono := chain_mono I Z hw hA hE hg
  have dep := chain_depth I Z hw hz hA hE hg
  have ho := hw.isOrdinal (ZF.modelsKP Z)
  obtainₛ F,hF,hread := ⟪i∈ω ↦ a∈C | ∃ j P,
    Formula.satisfies_orderedPairMem_iff(j,P,g) ∧ Formula.satisfies_orderedPairMem_iff(i,a,P)⟫ using I
  case total =>
    intro i hi
    obtain ⟨P,hP,hiP⟩ := hg.1.2.2 i hi
    obtain ⟨n,hn,hPn,hin⟩ := dep i hi P hiP
    obtain ⟨a,ha,hia⟩ := hPn.2.2 i hin
    exact ⟨a,i,P,hiP,hia⟩
  case unique =>
    rintro i _ a b ⟨j,P,hjP,hia⟩ ⟨k,Q,hkQ,hib⟩
    have hj := hg.1.input_mem_of_pairMember hjP
    have hk := hg.1.input_mem_of_pairMember hkQ
    obtain ⟨n,hn,hPn,_⟩ := dep j hj P hjP
    obtain ⟨m,hm,hQm,_⟩ := dep k hk Q hkQ
    have transfer {P Q i a : M.Domain} (hsub : M.MemberSubset P Q)
        (hia : M.PairMember I i a P) : M.PairMember I i a Q := by
      obtain ⟨c,hc,hcP⟩ := hia
      exact ⟨c,hc,hsub c hcP⟩
    rcases ho.compare_eq_l Z.1 hj hk with e|hjk|hkj
    · subst k
      have eq := hg.1.1.2 j P Q hjP hkQ
      subst Q
      exact hPn.1.2 i a b hia hib
    · exact hQm.1.2 i a b (transfer (mono j k P Q hk hjk hjP hkQ) hia) hib
    · exact hPn.1.2 i a b hia (transfer (mono k j Q P hj hkj hkQ hjP) hib)
  case bound =>
    rintro i a _ ⟨j,P,hjP,hia⟩
    obtain ⟨n,hn,hPn,_⟩ := dep j (hg.1.input_mem_of_pairMember hjP) P hjP
    exact hPn.output_mem_of_pairMember hia
  have hzw := hw.empty_mem_l Z.1 hz
  obtain ⟨P,hP,hzP⟩ := hg.1.2.2 z hzw
  obtain ⟨n,hn,hPn,hzn,hze,_⟩ := (hA P).mp hP
  refine ⟨F,hF,(hread z e).mpr ⟨hzw,z,P,hzP,hze⟩,?_⟩
  intro i j a b hji hia hjb
  have hi := hF.input_mem_of_pairMember hia
  have hj := hF.input_mem_of_pairMember hjb
  obtain ⟨Q,hQ,hjQ⟩ := hg.1.2.2 j hj
  obtain ⟨l,hl,hQl,hjl⟩ := dep j hj Q hjQ
  obtain ⟨u,hu,hiu⟩ := hQl.2.2 i ((ho.mem hl).transitive j hjl i hji.predecessor_mem)
  obtain ⟨v,hv,hjv⟩ := hQl.2.2 j hjl
  have eu := hF.1.2 i a u hia ((hread i u).mpr ⟨hi,j,Q,hjQ,hiu⟩)
  have ev := hF.1.2 j b v hjb ((hread j v).mpr ⟨hj,j,Q,hjQ,hjv⟩)
  subst u; subst v
  obtain ⟨_,_,_,_,_,hstep⟩ := (hA Q).mp hQ
  exact hstep i j a b hji hiu hjv


set_predicate NodeLabel_d / nodelabel_m (ω tg F a r) in M using I,hE :=
  ⟪∃ q m, Last_d(ω,F,q) ∧ Good_d(tg,q,a,r,m)⟫

set_predicate BadNode_d / badnode_m (ω tb F) in M using I,hE :=
  ⟪∃ q x, Last_d(ω,F,q) ∧ Bad_d(tb,q,x)⟫

theorem node_label_unique (Z : M.Models ZF) {ω tg F a r b s : M.Domain}
    (ha : NodeLabel_d I ω tg F a r) (hb : NodeLabel_d I ω tg F b s) : a=b ∧ r=s := by
  obtain ⟨q,m,hq,hg⟩ := ha
  obtain ⟨q',m',hq',hg'⟩ := hb
  have eq := path_last_unique I Z hq hq'
  subst q'
  exact ⟨(good_injective I hg hg').1,(good_injective I hg hg').2.1⟩

theorem node_good_bad_disjoint (Z : M.Models ZF) {ω tg tb F a r : M.Domain}
    (hne : tg≠tb) (hg : NodeLabel_d I ω tg F a r) (hb : BadNode_d I ω tb F) : False := by
  obtain ⟨q,m,hq,hg⟩ := hg
  obtain ⟨p,x,hp,hb⟩ := hb
  have eq := path_last_unique I Z hq hp
  subst p
  exact good_bad_disjoint I hne hg hb

theorem node_label_fields (Z : M.Models ZF) {ω C K lam X tg tb T z e F a r : M.Domain}
    (hw : M.IsOmega ω) (hne : tg≠tb)
    (hC : ∀ q, M.mem q C ↔ State_d I K lam X tg tb q)
    (hF : Path_d I ω C T z e F) (hl : NodeLabel_d I ω tg F a r) :
    M.mem a K ∧ M.mem r lam := by
  obtain ⟨q,m,hq,hg⟩ := hl
  obtain ⟨p,hp,hlast⟩ := path_last I Z hw hF
  have eq := path_last_unique I Z hq hlast
  subst p
  exact ⟨(state_good_fields I hC hne hp hg).1,(state_good_fields I hC hne hp hg).2.1⟩

theorem node_good_or_bad (Z : M.Models ZF) {ω C K lam X tg tb T z e F : M.Domain}
    (hw : M.IsOmega ω)
    (hC : ∀ q, M.mem q C ↔ State_d I K lam X tg tb q)
    (hF : Path_d I ω C T z e F) : (∃ a r, NodeLabel_d I ω tg F a r) ∨ BadNode_d I ω tb F := by
  obtain ⟨q,hq,hql⟩ := path_last I Z hw hF
  rcases (hC q).mp hq with ⟨a,ha,r,hr,m,hm,hg⟩|⟨x,hx,hb⟩
  · exact Or.inl ⟨a,r,q,m,hql,hg⟩
  · exact Or.inr ⟨q,x,hql,hb⟩

theorem good_edge_decreases (Z : M.Models ZF) {ω C T delta R tg tb z e F P a r : M.Domain}
    (hne : tg≠tb)
    (hT : ∀ q q', M.PairMember I q q' T ↔
      M.mem q C ∧ M.mem q' C ∧ StateStep_d I delta R tg tb q q')
    (hF : Path_d I ω C T z e F) (hP : Path_d I ω C T z e P)
    (hPar : Parent_d I ω F P) (hl : NodeLabel_d I ω tg P a r) :
    ∃ b s, NodeLabel_d I ω tg F b s ∧ Lex_d b s a r := by
  obtain ⟨q,m,hq,hg⟩ := hl
  obtain ⟨p,hPar'⟩ := hPar
  have hp : Last_d I ω F p := ⟨P,hPar'⟩
  obtain ⟨b,s,n,hg',hlex⟩ := good_step I hne hg
    ((hT q p).mp (edge_last_step I Z hF hP ⟨p,hPar'⟩ hq hp)).2.2
  exact ⟨b,s,⟨p,n,hp,hg'⟩,hlex⟩

theorem all_good_nodes (Z : M.Models ZF) {ω C T delta R tg tb z e F : M.Domain}
    (hw : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x z) (hne : tg≠tb)
    (hT : ∀ q q', M.PairMember I q q' T ↔
      M.mem q C ∧ M.mem q' C ∧ StateStep_d I delta R tg tb q q')
    (he : StateGood_d I tg e) (hF : Path_d I ω C T z e F) :
    ∃ a r, NodeLabel_d I ω tg F a r := by
  obtain ⟨q,hq,⟨P,n,m,h⟩⟩ := path_last I Z hw hF
  obtain ⟨a,r,k,hg⟩ := all_good_path I Z hw hz hne hT he hF m q h.last_value
  exact ⟨a,r,q,k,⟨P,n,m,h⟩,hg⟩

theorem good_tree_wf (Z : M.Models ZF) {ω K lam X C T delta R tg tb z e A E : M.Domain}
    (hw : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x z) (hne : tg≠tb)
    (hK : M.IsOrdinal K) (hlam : M.IsOrdinal lam)
    (hC : ∀ q, M.mem q C ↔ State_d I K lam X tg tb q)
    (hT : ∀ q q', M.PairMember I q q' T ↔
      M.mem q C ∧ M.mem q' C ∧ StateStep_d I delta R tg tb q q')
    (hA : ∀ F, M.mem F A ↔ Path_d I ω C T z e F)
    (hE : ∀ F P, M.PairMember I F P E ↔ M.mem F A ∧ M.mem P A ∧ Parent_d I ω F P)
    (he : StateGood_d I tg e) : WF_d I A E := by
  intro U hU hneU
  obtain ⟨F,hF,_⟩ := hneU
  obtain ⟨a,r,hlabel⟩ := all_good_nodes I Z hw hz hne hT he ((hA F).mp (hU F hF))
  obtain ⟨ha,hr⟩ := node_label_fields I Z hw hne hC ((hA F).mp (hU F hF)) hlabel
  obtainₛ D,hD := ⟪a∈K | ∃ F∈U, ∃ r, NodeLabel_d(ω,tg,F,a,r)⟫ using I
  obtain ⟨b,hb,hmin⟩ := hK.least_eq_l Z.1 (fun i hi => ((hD i).mp hi).1)
    ⟨a,(hD a).mpr ⟨ha,F,hF,r,hlabel⟩⟩
  obtain ⟨hbK,P,hP,s,hPs⟩ := (hD b).mp hb
  have hs := (node_label_fields I Z hw hne hC ((hA P).mp (hU P hP)) hPs).2
  obtainₛ S,hS := ⟪s∈lam | ∃ P∈U, NodeLabel_d(ω,tg,P,b,s)⟫ using I
  obtain ⟨t,ht,hmin'⟩ := hlam.least_eq_l Z.1 (fun i hi => ((hS i).mp hi).1)
    ⟨s,(hS s).mpr ⟨hs,P,hP,hPs⟩⟩
  obtain ⟨htl,Q,hQ,hQt⟩ := (hS t).mp ht
  refine ⟨Q,hQ,?_⟩
  intro F hF hFQ
  obtain ⟨c,v,hFv,hlex⟩ := good_edge_decreases I Z hne hT ((hA F).mp (hU F hF))
    ((hA Q).mp (hU Q hQ)) ((hE F Q).mp hFQ).2.2 hQt
  obtain ⟨hcK,hvl⟩ := node_label_fields I Z hw hne hC ((hA F).mp (hU F hF)) hFv
  rcases hlex with hcb|⟨e,hvt⟩
  · rcases hmin c ((hD c).mpr ⟨hcK,F,hF,v,hFv⟩) with e|hbc
    · subst c; exact hK.wellOrder.linear.irrefl b hbK hcb
    · exact hK.wellOrder.linear.irrefl b hbK (hK.wellOrder.linear.trans b hbK c hcK b hbK hbc hcb)
  · subst c
    rcases hmin' v ((hS v).mpr ⟨hvl,F,hF,hFv⟩) with e|htv
    · subst v; exact hlam.wellOrder.linear.irrefl t htl hvt
    · exact hlam.wellOrder.linear.irrefl t htl (hlam.wellOrder.linear.trans t htl v hvl t htl htv hvt)

theorem bad_tree_not_wf (Z : M.Models ZF) {ω K lam X C T delta R tg tb z e A E x₀ : M.Domain}
    (hw : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x z) (hne : tg≠tb)
    (hC : ∀ q, M.mem q C ↔ State_d I K lam X tg tb q)
    (hT : ∀ q q', M.PairMember I q q' T ↔
      M.mem q C ∧ M.mem q' C ∧ StateStep_d I delta R tg tb q q')
    (hA : ∀ F, M.mem F A ↔ Path_d I ω C T z e F)
    (hE : ∀ F P, M.PairMember I F P E ↔ M.mem F A ∧ M.mem P A ∧ Parent_d I ω F P)
    (hx : M.mem x₀ X) (he : Bad_d I tb e x₀)
    (hserial : ∀ x, M.mem x X → ∃ y, M.mem y X ∧ M.PairMember I x y R) :
    ¬ WF_d I A E := by
  intro hWF
  have heC := (hC e).mpr (Or.inr ⟨x₀,hx,he⟩)
  obtain ⟨root,hroot,hre,_⟩ := path_root I Z hw hz heC (R:=T)
  obtainₛ U,hU := ⟪F∈A | BadNode_d(ω,tb,F)⟫ using I
  have hrootU := (hU root).mpr ⟨(hA root).mpr hroot,e,x₀,hre,he⟩
  obtain ⟨P,hP,hmin⟩ := hWF U (fun F hF => ((hU F).mp hF).1) ⟨root,hrootU,hrootU⟩
  obtain ⟨hPA,q,x,hq,hbad⟩ := (hU P).mp hP
  obtain ⟨q',hq'C,hq'l⟩ := path_last I Z hw ((hA P).mp hPA)
  have e' := path_last_unique I Z hq hq'l
  subst q'
  have hxX := state_bad_field I hC hne hq'C hbad
  obtain ⟨y,hy,hxy⟩ := hserial x hxX
  obtain ⟨p,hp⟩ := I.total tb y
  have hpC := (hC p).mpr (Or.inr ⟨y,hy,hp⟩)
  have hqp := (hT q p).mpr ⟨hq'C,hpC,Or.inr (Or.inl ⟨x,y,hbad,hp,hxy⟩)⟩
  obtain ⟨Q,hQ,hPar,hp'⟩ := path_append I Z hw hz ((hA P).mp hPA) hq hpC hqp
  have hQA := (hA Q).mpr hQ
  exact hmin Q ((hU Q).mpr ⟨hQA,p,y,hp',hp⟩) ((hE Q P).mpr ⟨hQA,hPA,hPar⟩)


theorem infinite_path_no_good (Z : M.Models ZF) {ω K lam X C T delta R tg tb z e F : M.Domain}
    (hw : M.IsOmega ω) (hne : tg≠tb) (hK : M.IsOrdinal K) (hlam : M.IsOrdinal lam)
    (hC : ∀ q, M.mem q C ↔ State_d I K lam X tg tb q)
    (hT : ∀ q q', M.PairMember I q q' T ↔
      M.mem q C ∧ M.mem q' C ∧ StateStep_d I delta R tg tb q q')
    (hF : InfinitePath_d I ω C T z e F) :
    ∀ i q, M.PairMember I i q F → ¬ StateGood_d I tg q := by
  intro i q hiq hg
  obtain ⟨a,r,m,hq⟩ := hg
  obtain ⟨ha,hr,hm⟩ := state_good_fields I hC hne (hF.1.output_mem_of_pairMember hiq) hq
  obtainₛ D,hD := ⟪b∈K | ∃ j q s n, Formula.satisfies_orderedPairMem_iff(j,q,F) ∧ Good_d(tg,q,b,s,n)⟫ using I
  obtain ⟨b,hb,hmin⟩ := hK.least_eq_l Z.1 (fun x hx => ((hD x).mp hx).1)
    ⟨a,(hD a).mpr ⟨ha,i,q,r,m,hiq,hq⟩⟩
  obtain ⟨hbK,j,p,s,n,hjp,hp⟩ := (hD b).mp hb
  have hs := (state_good_fields I hC hne (hF.1.output_mem_of_pairMember hjp) hp).2.1
  obtainₛ S,hS := ⟪s∈lam | ∃ j p n, Formula.satisfies_orderedPairMem_iff(j,p,F) ∧ Good_d(tg,p,b,s,n)⟫ using I
  obtain ⟨t,ht,hmin'⟩ := hlam.least_eq_l Z.1 (fun x hx => ((hS x).mp hx).1)
    ⟨s,(hS s).mpr ⟨hs,j,p,n,hjp,hp⟩⟩
  obtain ⟨htl,l,v,k,hlv,hv⟩ := (hS t).mp ht
  obtain ⟨l',hl',hl'w⟩ := hw.1.2 l (hF.1.input_mem_of_pairMember hlv)
  obtain ⟨w,hwC,hl'w⟩ := hF.1.2.2 l' hl'w
  obtain ⟨c,u,m',hw',hlex⟩ := good_step I hne hv
    ((hT v w).mp (hF.2.2 l l' v w hl' hlv hl'w)).2.2
  obtain ⟨hc,hu,_⟩ := state_good_fields I hC hne hwC hw'
  rcases hlex with hcb|⟨e',hut⟩
  · rcases hmin c ((hD c).mpr ⟨hc,l',w,u,m',hl'w,hw'⟩) with eq|hbc
    · subst c; exact hK.wellOrder.linear.irrefl b hbK hcb
    · exact hK.wellOrder.linear.irrefl b hbK (hK.wellOrder.linear.trans b hbK c hc b hbK hbc hcb)
  · subst c
    rcases hmin' u ((hS u).mpr ⟨hu,l',w,m',hl'w,hw'⟩) with eq|htu
    · subst u; exact hlam.wellOrder.linear.irrefl t htl hut
    · exact hlam.wellOrder.linear.irrefl t htl (hlam.wellOrder.linear.trans t htl u hu t htl htu hut)

theorem bad_tree_no_desc (Z : M.Models ZF) {ω K lam X C T delta R tg tb z e A E x₀ : M.Domain}
    (hw : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x z) (hne : tg≠tb)
    (hK : M.IsOrdinal K) (hlam : M.IsOrdinal lam)
    (hC : ∀ q, M.mem q C ↔ State_d I K lam X tg tb q)
    (hT : ∀ q q', M.PairMember I q q' T ↔
      M.mem q C ∧ M.mem q' C ∧ StateStep_d I delta R tg tb q q')
    (hA : ∀ F, M.mem F A ↔ Path_d I ω C T z e F)
    (hE : ∀ F P, M.PairMember I F P E ↔ M.mem F A ∧ M.mem P A ∧ Parent_d I ω F P)
    (he : Bad_d I tb e x₀)
    (hNo : ∀ g, ¬ Dc_chain_d I ω X R x₀ g) : NoDesc_d I ω A E := by
  intro g hg
  obtain ⟨F,hF⟩ := chain_infinite_path I Z hw hz hA hE hg
  have no := infinite_path_no_good I Z hw hne hK hlam hC hT hF
  have bad i q (hiq : M.PairMember I i q F) : ∃ x, M.mem x X ∧ Bad_d I tb q x := by
    rcases (hC q).mp (hF.1.output_mem_of_pairMember hiq) with ⟨a,ha,r,hr,m,hm,hg⟩|h
    · exact False.elim (no i q hiq ⟨a,r,m,hg⟩)
    · exact h
  obtainₛ G,hG,hread := ⟪i∈ω ↦ x∈X | ∃ q, Formula.satisfies_orderedPairMem_iff(i,q,F) ∧ Bad_d(tb,q,x)⟫ using I
  case total =>
    intro i hi
    obtain ⟨q,hq,hiq⟩ := hF.1.2.2 i hi
    obtain ⟨x,hx,hbad⟩ := bad i q hiq
    exact ⟨x,q,hiq,hbad⟩
  case unique =>
    rintro i _ x y ⟨q,hiq,hqx⟩ ⟨q',hiq',hq'y⟩
    have eq := hF.1.1.2 i q q' hiq hiq'
    subst q'
    exact (I.injective hqx hq'y).2
  case bound =>
    rintro i x _ ⟨q,hiq,hqx⟩
    exact state_bad_field I hC hne (hF.1.output_mem_of_pairMember hiq) hqx
  apply hNo G
  refine ⟨hG,?_,?_⟩
  · intro e' he'
    have eq := Z.1.eq_of_same_members e' z (fun x => iff_of_false (he' x) (hz x))
    subst e'
    exact (hread z x₀).mpr ⟨hw.empty_mem_l Z.1 hz,e,hF.2.1,he⟩
  · intro i j x y hs hix hjy
    obtain ⟨_,q,hiq,hqx⟩ := (hread i x).mp hix
    obtain ⟨_,p,hjp,hpy⟩ := (hread j y).mp hjy
    exact bad_step I hne hqx hpy ((hT q p).mp (hF.2.2 i j q p hs hiq hjp)).2.2


theorem prefix_domain {C F P n m : M.Domain}
    (hf : M.IsSetFunctionFromTo I F n C) (hp : M.IsSetFunctionFromTo I P m C)
    (hsub : M.MemberSubset P F) : M.MemberSubset m n := by
  intro i hi
  obtain ⟨a,ha,hia⟩ := hp.2.2 i hi
  obtain ⟨p,hp,hpP⟩ := hia
  exact hf.input_mem_of_pairMember ⟨p,hp,hsub p hpP⟩

theorem prefix_sub {C F P Q n m k : M.Domain}
    (hf : M.IsSetFunctionFromTo I F n C) (hp : M.IsSetFunctionFromTo I P m C)
    (hq : M.IsSetFunctionFromTo I Q k C)
    (hPF : M.MemberSubset P F) (hQF : M.MemberSubset Q F)
    (hdom : M.MemberSubset m k) : M.MemberSubset P Q := by
  intro p hpP
  obtain ⟨i,a,hpcode⟩ := hp.1.1 p hpP
  have hia : M.PairMember I i a P := ⟨p,hpcode,hpP⟩
  obtain ⟨b,hb,hib⟩ := hq.2.2 i (hdom i (hp.input_mem_of_pairMember hia))
  obtain ⟨q,hqcode,hqQ⟩ := hib
  have eq := hf.1.2 i a b ⟨p,hpcode,hPF p hpP⟩ ⟨q,hqcode,hQF q hqQ⟩
  subst b
  exact (I.unique hpcode hqcode).symm ▸ hqQ

theorem prefix_same_len (Z : M.Models ZF) {C F P Q n m : M.Domain}
    (hf : M.IsSetFunctionFromTo I F n C) (hp : M.IsSetFunctionFromTo I P m C)
    (hq : M.IsSetFunctionFromTo I Q m C)
    (hPF : M.MemberSubset P F) (hQF : M.MemberSubset Q F) : P=Q :=
  Z.1.eq_of_same_members P Q (fun x => ⟨prefix_sub I hf hp hq hPF hQF (fun _ h => h) x,
    prefix_sub I hf hq hp hQF hPF (fun _ h => h) x⟩)

theorem parent_subset {ω F P : M.Domain} (h : Parent_d I ω F P) : M.MemberSubset P F :=
  h.elim fun _ ha => Fseq_end_d.subset_l I ha

theorem root_prefix {ω C T z e F root : M.Domain}
    (hF : Path_d I ω C T z e F)
    (hroot : Path_d I ω C T z e root)
    (hr : ∀ i a, M.PairMember I i a root ↔ i=z ∧ a=e) :
    M.MemberSubset root F := by
  obtain ⟨n,hn,hfn,hzn,hze,hstep⟩ := hF
  obtain ⟨m,hm,hfm,_⟩ := hroot
  intro p hp
  obtain ⟨i,a,hcode⟩ := hfm.1.1 p hp
  obtain ⟨ei,ea⟩ := (hr i a).mp ⟨p,hcode,hp⟩
  subst i; subst a
  obtain ⟨q,hq,hqF⟩ := hze
  exact (I.unique hcode hq).symm ▸ hqF

set_predicate AncClosed_d / ancclosed_m (A D) in M :=
  ⟪D⊆A ∧ ∀ F∈D, ∀ P∈A, P⊆F → P∈D⟫

theorem ancestor_closure (Z : M.Models ZF) {ω C T z e A U : M.Domain}
    (hw : M.IsOmega ω) (hA : ∀ F, M.mem F A ↔ Path_d I ω C T z e F)
    (hU : M.MemberSubset U A) (hcount : Countable_d I ω U) :
    ∃ V, AncClosed_d A V ∧ Countable_d I ω V ∧ M.MemberSubset U V ∧
      ∀ P, M.mem P V ↔ M.mem P A ∧ ∃ F, M.mem F U ∧ M.MemberSubset P F := by
  obtainₛ V,hV := ⟪P∈A | ∃ F∈U, P⊆F⟫
  obtainₛ W,hW := ⟪U × ω⟫ using I
  have hWcount := ZF.countable_product_l I Z hw hcount
    (ZF.exists_inclusionInjection Z I (fun _ h => h)) hW
  obtainₛ B,hB := ⟪q∈W | ∃ F n P, OrderedPairConvention.Interpretation.satisfies_code_iff(q,F,n) ∧
    P∈A ∧ P⊆F ∧ Formula.satisfies_isDomain_iff(n,P)⟫ using I
  have hBc : M.CardinalLessOrEqual I B ω := by
    obtain ⟨g,hg⟩ := hWcount
    obtain ⟨f,hf⟩ := ZF.exists_inclusionInjection Z I (source:=B) (target:=W) (fun q hq => ((hB q).mp hq).1)
    exact ZF.exists_compositionInjection Z I hf hg
  obtainₛ g,hg,hread := ⟪q∈B ↦ P∈V | ∃ F n,
    OrderedPairConvention.Interpretation.satisfies_code_iff(q,F,n) ∧ P∈A ∧ P⊆F ∧ Formula.satisfies_isDomain_iff(n,P)⟫ using I
  case total =>
    intro q hq
    obtain ⟨_,F,n,P,hqF,hPA,hPF,hd⟩ := (hB q).mp hq
    exact ⟨P,F,n,hqF,hPA,hPF,hd⟩
  case unique =>
    rintro q hq P Q ⟨F,n,hqF,hPA,hPF,hd⟩ ⟨G,m,hqG,hQA,hQG,hd'⟩
    obtain ⟨eqF,eqn⟩ := I.injective hqF hqG
    subst G; subst m
    obtain ⟨f,hf,n',hn',hq'⟩ := (hW q).mp ((hB q).mp hq).1
    have eq := (I.injective hqF hq').1
    subst f
    obtain ⟨k,hk,hFk,_⟩ := (hA F).mp (hU F hf)
    obtain ⟨i,hi,hPi,_⟩ := (hA P).mp hPA
    obtain ⟨l,hl,hQl,_⟩ := (hA Q).mp hQA
    have ei := hd.eq Z.1 hPi.2.1
    have el := hd'.eq Z.1 hQl.2.1
    subst i; subst l
    exact prefix_same_len I Z hFk hPi hQl hPF hQG
  case bound =>
    rintro q P hq ⟨F,n,hqF,hPA,hPF,hd⟩
    obtain ⟨f,hf,n',hn',hq'⟩ := (hW q).mp ((hB q).mp hq).1
    have eq := (I.injective hqF hq').1
    subst f
    exact (hV P).mpr ⟨hPA,F,hf,hPF⟩
  have hsurj : M.IsSetSurjectiveOnto I g B V := by
    intro P hP
    obtain ⟨hPA,F,hF,hPF⟩ := (hV P).mp hP
    obtain ⟨n,hn,hfn,_⟩ := (hA P).mp hPA
    obtain ⟨q,hq⟩ := I.total F n
    have hqW := (hW q).mpr ⟨F,hF,n,hn,hq⟩
    have hqB := (hB q).mpr ⟨hqW,F,n,P,hq,hPA,hPF,hfn.2.1⟩
    exact ⟨q,hqB,(hread q P).mpr ⟨hqB,F,n,hq,hPA,hPF,hfn.2.1⟩⟩
  exact ⟨V,⟨fun P hP => ((hV P).mp hP).1,fun F hF P hP hPF => by
    obtain ⟨_,G,hG,hFG⟩ := (hV F).mp hF
    exact (hV P).mpr ⟨hP,G,hG,fun x hx => hFG x (hPF x hx)⟩⟩,
    ZF.ordinal_image_bound_l I Z (hw.isOrdinal (ZF.modelsKP Z)) hBc hg hsurj,
    fun F hF => (hV F).mpr ⟨hU F hF,F,hF,fun _ h => h⟩,hV⟩

set_predicate Nearest_d / nearest_m (D F O) in M :=
  ⟪O∈D ∧ O⊆F ∧ ∀ P∈D, P⊆F → P⊆O⟫

theorem nearest_unique (Z : M.Models ZF) {D F O P : M.Domain}
    (ho : Nearest_d D F O) (hp : Nearest_d D F P) : O=P :=
  Z.1.eq_of_same_members O P (fun x => ⟨hp.2.2 O ho.1 ho.2.1 x,ho.2.2 P hp.1 hp.2.1 x⟩)

theorem nearest_exists (Z : M.Models ZF) {ω C T z e A D F root : M.Domain}
    (hw : M.IsOmega ω)
    (hA : ∀ F, M.mem F A ↔ Path_d I ω C T z e F)
    (hD : M.MemberSubset D A) (hroot : M.mem root D)
    (hr : ∀ i a, M.PairMember I i a root ↔ i=z ∧ a=e)
    (hF : M.mem F A) : ∃ O, Nearest_d D F O := by
  have hFA := (hA F).mp hF
  obtain ⟨n,hn,hfn,_⟩ := hFA
  obtain ⟨m,hm,hrm,_⟩ := (hA root).mp (hD root hroot)
  have hsub := root_prefix I ((hA F).mp hF) ((hA root).mp (hD root hroot)) hr
  obtainₛ S,hS := ⟪k∈ω | ∃ P∈D, P⊆F ∧ Formula.satisfies_isDomain_iff(k,P)⟫ using I
  have hmS := (hS m).mpr ⟨hm,root,hroot,hsub,hrm.2.1⟩
  obtain ⟨s,hs,hsw⟩ := hw.1.2 n hn
  have ho := hw.isOrdinal (ZF.modelsKP Z)
  have hsubS : M.MemberSubset S s := by
    intro k hk
    obtain ⟨hkw,P,hP,hPF,hdom⟩ := (hS k).mp hk
    obtain ⟨l,hl,hPl,_⟩ := (hA P).mp (hD P hP)
    have e := hdom.eq Z.1 hPl.2.1
    subst l
    have sub := prefix_domain I hfn hPl hPF
    rcases ho.compare_eq_l Z.1 hkw hn with e|hkn|hnk
    · subst k; exact hs.predecessor_mem
    · exact (hs k).mpr (Or.inl hkn)
    · exact False.elim (ho.wellOrder.linear.irrefl n hn (sub n hnk))
  have hSfin := ZF.finite_subset_l I Z ⟨s,hsw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ hsubS
  obtain ⟨k,hk,hmax⟩ := ZF.finite_max_l I Z hw ho hSfin (fun k hk => ((hS k).mp hk).1) ⟨m,hmS⟩
  obtain ⟨hkw,O,hO,hOF,hdom⟩ := (hS k).mp hk
  obtain ⟨l,hl,hOl,_⟩ := (hA O).mp (hD O hO)
  have e := hdom.eq Z.1 hOl.2.1
  subst l
  refine ⟨O,hO,hOF,?_⟩
  intro P hP hPF
  obtain ⟨j,hj,hPj,_⟩ := (hA P).mp (hD P hP)
  have hjS := (hS j).mpr ⟨hj,P,hP,hPF,hPj.2.1⟩
  have hsubjk : M.MemberSubset j k := (hmax j hjS).elim
    (fun h => (ho.mem hkw).transitive j h) (fun e => e ▸ (fun _ h => h))
  exact prefix_sub I hfn hPj hOl hPF hOF hsubjk


theorem lex_trans {K lam a r b s c t : M.Domain}
    (hK : M.IsOrdinal K) (hlam : M.IsOrdinal lam)
    (ha : M.mem a K) (hb : M.mem b K) (hc : M.mem c K)
    (hr : M.mem r lam) (hs : M.mem s lam) (ht : M.mem t lam)
    (h₁ : Lex_d a r b s) (h₂ : Lex_d b s c t) : Lex_d a r c t := by
  rcases h₁ with hab|⟨e,hrs⟩ <;> rcases h₂ with hbc|⟨e',hst⟩
  · exact Or.inl (hK.wellOrder.linear.trans a ha b hb c hc hab hbc)
  · subst c; exact Or.inl hab
  · subst b; exact Or.inl hbc
  · subst b; subst c
    exact Or.inr ⟨rfl,hlam.wellOrder.linear.trans r hr s hs t ht hrs hst⟩

set_predicate GoodAfter_d / goodafter_m (tg F j) in M using I,hE :=
  ⟪∀ i∈j, ∀ p q a r m, Formula.satisfies_orderedPairMem_iff(i,p,F) →
    Formula.satisfies_orderedPairMem_iff(j,q,F) → Good_d(tg,p,a,r,m) →
      ∃ b s n, Good_d(tg,q,b,s,n) ∧ Lex_d(b,s,a,r)⟫

theorem good_after (Z : M.Models ZF) {ω K lam X C T delta R tg tb z e F : M.Domain}
    (hw : M.IsOmega ω) (hne : tg≠tb) (hK : M.IsOrdinal K) (hlam : M.IsOrdinal lam)
    (hC : ∀ q, M.mem q C ↔ State_d I K lam X tg tb q)
    (hT : ∀ q q', M.PairMember I q q' T ↔
      M.mem q C ∧ M.mem q' C ∧ StateStep_d I delta R tg tb q q')
    (hF : Path_d I ω C T z e F) :
    ∀ j, M.mem j ω → GoodAfter_d I tg F j := by
  obtain ⟨n,hn,hfn,hzn,hze,hstep⟩ := hF
  have ho := hw.isOrdinal (ZF.modelsKP Z)
  apply hw.induction
  · obtainₛ D,hD := ⟪j∈ω | GoodAfter_d(tg,F,j)⟫ using I
    exact ⟨D,hD⟩
  · intro z hz i hi
    exact False.elim (hz i hi)
  · intro j hj ih k hk
    intro i hi p q a r m hip hkq hgood
    have hkn := hfn.input_mem_of_pairMember hkq
    have hjn := (ho.mem hn).transitive k hkn j hk.predecessor_mem
    obtain ⟨v,hv,hjv⟩ := hfn.2.2 j hjn
    have step := ((hT v q).mp (hstep j k v q hk hjv hkq)).2.2
    rcases (hk i).mp hi with hij|eq
    · obtain ⟨b,s,l,hv',hlab⟩ := ih i hij p v a r m hip hjv hgood
      obtain ⟨c,t,l',hq',hlbc⟩ := good_step I hne hv' step
      obtain ⟨ha,hr,_⟩ := state_good_fields I hC hne (hfn.output_mem_of_pairMember hip) hgood
      obtain ⟨hb,hs,_⟩ := state_good_fields I hC hne hv hv'
      obtain ⟨hc,ht,_⟩ := state_good_fields I hC hne (hfn.output_mem_of_pairMember hkq) hq'
      exact ⟨c,t,l',hq',lex_trans hK hlam hc hb ha ht hs hr hlbc hlab⟩
    · have e' := Z.1.eq_of_same_members i j eq
      subst i
      have ep := hfn.1.2 j p v hip hjv
      subst p
      exact good_step I hne hgood step

theorem good_desc_prefix (Z : M.Models ZF) {ω K lam X C T delta R tg tb z e F P a r : M.Domain}
    (hw : M.IsOmega ω) (hne : tg≠tb) (hK : M.IsOrdinal K) (hlam : M.IsOrdinal lam)
    (hC : ∀ q, M.mem q C ↔ State_d I K lam X tg tb q)
    (hT : ∀ q q', M.PairMember I q q' T ↔
      M.mem q C ∧ M.mem q' C ∧ StateStep_d I delta R tg tb q q')
    (hF : Path_d I ω C T z e F) (hP : Path_d I ω C T z e P)
    (hsub : M.MemberSubset P F) (hnePF : P≠F) (hl : NodeLabel_d I ω tg P a r) :
    ∃ b s, NodeLabel_d I ω tg F b s ∧ Lex_d b s a r := by
  obtain ⟨q,m,⟨Q,np,ip,hp⟩,hg⟩ := hl
  obtain ⟨p,hpC,⟨G,nf,jf,hf⟩⟩ := path_last I Z hw hF
  obtain ⟨n,hn,hfn,hzn,hze,hstep⟩ := hF
  obtain ⟨l,hl,hpl,_⟩ := hP
  have e := hp.source.2.2.2.eq Z.1 hpl.2.1
  subst np
  have e := hf.source.2.2.2.eq Z.1 hfn.2.1
  subst nf
  have ho := hw.isOrdinal (ZF.modelsKP Z)
  have sub := prefix_domain I hfn hpl hsub
  have hln : M.mem l n := by
    rcases ho.compare_eq_l Z.1 hl hn with e|h|h
    · subst l
      exact False.elim (hnePF (prefix_same_len I Z hfn hpl hfn hsub (fun _ h => h)))
    · exact h
    · exact False.elim (ho.wellOrder.linear.irrefl n hn (sub n h))
  have hin := (ho.mem hn).transitive l hln ip hp.length_successor.predecessor_mem
  have hij : M.mem ip jf := by
    rcases (hf.length_successor ip).mp hin with h|eq
    · exact h
    · have e := Z.1.eq_of_same_members ip jf eq
      subst ip
      have e := hp.length_successor.eq Z.1 hf.length_successor
      subst l
      exact False.elim (ho.wellOrder.linear.irrefl n hn hln)
  obtain ⟨p',code,hp'⟩ := hp.last_value
  have hiq : M.PairMember I ip q F := ⟨p',code,hsub p' hp'⟩
  obtain ⟨b,s,k,hg',hlex⟩ := good_after I Z hw hne hK hlam hC hT
    ⟨n,hn,hfn,hzn,hze,hstep⟩ jf hf.predecessor_mem_omega ip hij q p a r m hiq hf.last_value hg
  exact ⟨b,s,⟨p,k,⟨G,n,jf,hf⟩,hg'⟩,hlex⟩


theorem parent_covers_prefix (Z : M.Models ZF) {ω C T z e F P O : M.Domain}
    (hw : M.IsOmega ω) (hF : Path_d I ω C T z e F) (hP : Path_d I ω C T z e P)
    (hO : Path_d I ω C T z e O) (hPar : Parent_d I ω F P)
    (hOF : M.MemberSubset O F) (hne : O≠F) : M.MemberSubset O P := by
  obtain ⟨a,m,n,_,hPm,hFn,hnm,_⟩ := edge_entries I Z hF hP hPar
  obtain ⟨n',hn,hFn',_⟩ := hF
  have e := hFn'.2.1.eq Z.1 hFn.2.1
  subst n'
  obtain ⟨k,hk,hOk,_⟩ := hO
  have ho := hw.isOrdinal (ZF.modelsKP Z)
  have sub := prefix_domain I hFn hOk hOF
  have hkn : M.mem k n := by
    rcases ho.compare_eq_l Z.1 hk hn with e|h|h
    · subst k
      exact False.elim (hne (prefix_same_len I Z hFn hOk hFn hOF (fun _ h => h)))
    · exact h
    · exact False.elim (ho.wellOrder.linear.irrefl n hn (sub n h))
  have subkm : M.MemberSubset k m := ((hnm k).mp hkn).elim
    (fun h => ((ho.mem hn).mem hnm.predecessor_mem).transitive k h)
    (fun e => (Z.1.eq_of_same_members k m e).symm ▸ (fun _ h => h))
  exact prefix_sub I hFn hOk hPm hOF (parent_subset I hPar) subkm

theorem nearest_parent (Z : M.Models ZF) {ω C T z e A D F P O : M.Domain}
    (hw : M.IsOmega ω) (hA : ∀ F, M.mem F A ↔ Path_d I ω C T z e F)
    (hD : M.MemberSubset D A) (hF : M.mem F A) (hP : M.mem P A)
    (hPar : Parent_d I ω F P) (hFn : ¬ M.mem F D)
    (hO : Nearest_d D F O) : Nearest_d D P O := by
  refine ⟨hO.1,?_,fun Q hQ hQP => hO.2.2 Q hQ (fun x hx => parent_subset I hPar x (hQP x hx))⟩
  exact parent_covers_prefix I Z hw ((hA F).mp hF) ((hA P).mp hP) ((hA O).mp (hD O hO.1))
    hPar hO.2.1 (fun e => hFn (e ▸ hO.1))

theorem nearest_old (Z : M.Models ZF) {D P O : M.Domain}
    (hp : M.mem P D) (hO : Nearest_d D P O) : O=P :=
  Z.1.eq_of_same_members O P (fun x => ⟨hO.2.1 x,hO.2.2 P hp (fun _ h => h) x⟩)

set_predicate High_d / high_m (ω tg tb eta F) in M using I,hE :=
  ⟪BadNode_d(ω,tb,F) ∨ (∃ a r, NodeLabel_d(ω,tg,F,a,r) ∧ a∉eta)⟫
set_predicate Exact_d / exact_m (ω tg F P) in M using I,hE :=
  ⟪∃ a r, NodeLabel_d(ω,tg,F,a,r) ∧ NodeLabel_d(ω,tg,P,a,r)⟫
set_predicate Match_d / match_m (ω tg tb eta F P) in M using I,hE :=
  ⟪Exact_d(ω,tg,F,P) ∨ (High_d(ω,tg,tb,eta,F) ∧ High_d(ω,tg,tb,eta,P))⟫

theorem match_symm {ω tg tb eta F P : M.Domain}
    (h : Match_d I ω tg tb eta F P) : Match_d I ω tg tb eta P F := by
  rcases h with ⟨a,r,hF,hP⟩|⟨hF,hP⟩
  · exact Or.inl ⟨a,r,hP,hF⟩
  · exact Or.inr ⟨hP,hF⟩

theorem match_weaken {ω tg tb eta eps F P : M.Domain}
    (hsub : M.MemberSubset eps eta) (h : Match_d I ω tg tb eta F P) :
    Match_d I ω tg tb eps F P := by
  have lower {F} (h : High_d I ω tg tb eta F) : High_d I ω tg tb eps F := by
    rcases h with hb|⟨a,r,hg,hno⟩
    · exact Or.inl hb
    · exact Or.inr ⟨a,r,hg,fun h => hno (hsub a h)⟩
  exact h.elim Or.inl (fun h => Or.inr ⟨lower h.1,lower h.2⟩)

theorem low_not_high (Z : M.Models ZF) {ω tg tb eps F a r : M.Domain}
    (hne : tg≠tb) (hF : NodeLabel_d I ω tg F a r) (ha : M.mem a eps) :
    ¬ High_d I ω tg tb eps F := by
  rintro (hb|⟨b,s,hlabel,hn⟩)
  · exact node_good_bad_disjoint I Z hne hF hb
  · exact hn ((node_label_unique I Z hF hlabel).1 ▸ ha)

set_predicate CanChild_d / canchild_m (ω tg tb delta P a r) in M using I,hE :=
  ⟪(BadNode_d(ω,tb,P) ∧ a∈delta) ∨
    ∃ b s, NodeLabel_d(ω,tg,P,b,s) ∧ Lex_d(a,r,b,s)⟫

theorem high_can_child (Z : M.Models ZF) {ω K lam X C T delta tg tb z e P eta a r : M.Domain}
    (hw : M.IsOmega ω) (hne : tg≠tb) (hK : M.IsOrdinal K) (hs : M.SuccessorOf K delta)
    (hC : ∀ q, M.mem q C ↔ State_d I K lam X tg tb q)
    (hP : Path_d I ω C T z e P)
    (hEta : M.mem eta K) (ha : M.mem a eta) (high : High_d I ω tg tb eta P) :
    CanChild_d I ω tg tb delta P a r := by
  rcases high with hb|⟨b,s,hlabel,hno⟩
  · refine Or.inl ⟨hb,?_⟩
    rcases (hs eta).mp hEta with h|eq
    · exact (hK.mem hs.predecessor_mem).transitive eta h a ha
    · exact (Z.1.eq_of_same_members eta delta eq) ▸ ha
  · have hb := (node_label_fields I Z hw hne hC hP hlabel).1
    refine Or.inr ⟨b,s,hlabel,Or.inl ?_⟩
    rcases hK.compare_eq_l Z.1 hb hEta with e|h|h
    · exact e.symm ▸ ha
    · exact False.elim (hno h)
    · exact (hK.mem hb).transitive eta h a ha

set_predicate LabelChild_d / labelchild_m (ω tg P a r m V) in M using I,hE :=
  ⟪∃ q, Good_d(tg,q,a,r,m) ∧ fseq_end_sat_l(ω,V,P,q)⟫

theorem label_child_exists (Z : M.Models ZF) {ω K lam X C T delta R tg tb z e P a r m : M.Domain}
    (hw : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x z) (_hne : tg≠tb)
    (hC : ∀ q, M.mem q C ↔ State_d I K lam X tg tb q)
    (hT : ∀ q q', M.PairMember I q q' T ↔
      M.mem q C ∧ M.mem q' C ∧ StateStep_d I delta R tg tb q q')
    (hP : Path_d I ω C T z e P)
    (ha : M.mem a K) (hr : M.mem r lam) (hm : M.mem m lam)
    (hc : CanChild_d I ω tg tb delta P a r) :
    ∃ V, Path_d I ω C T z e V ∧ LabelChild_d I ω tg P a r m V := by
  obtain ⟨p,hp⟩ := good_exists I tg a r m
  have hpC := (hC p).mpr (Or.inl ⟨a,ha,r,hr,m,hm,hp⟩)
  obtain ⟨q,hqC,hq⟩ := path_last I Z hw hP
  have hqp : StateStep_d I delta R tg tb q p := by
    rcases hc with ⟨⟨v,x,hv,hbad⟩,hadel⟩|⟨b,s,⟨v,n,hv,hgood⟩,hlex⟩
    · have eq := path_last_unique I Z hq hv
      subst v
      exact Or.inr (Or.inr ⟨x,a,r,m,hbad,hp,hadel⟩)
    · have eq := path_last_unique I Z hq hv
      subst v
      exact Or.inl ⟨b,s,n,a,r,m,hgood,hp,hlex⟩
  obtain ⟨V,hV,hPar,hLast⟩ := path_append I Z hw hz hP hq hpC ((hT q p).mpr ⟨hqC,hpC,hqp⟩)
  obtain ⟨p',hp'⟩ := hPar
  have eq := path_last_unique I Z ⟨P,hp'⟩ hLast
  subst p'
  exact ⟨V,hV,p,hp,hp'⟩

theorem label_child_unique (Z : M.Models ZF) {ω tg P a r m V W : M.Domain}
    (hv : LabelChild_d I ω tg P a r m V) (hw : LabelChild_d I ω tg P a r m W) : V=W := by
  obtain ⟨q,hq,hv⟩ := hv
  obtain ⟨p,hp,hw⟩ := hw
  have e := good_unique I hq hp
  subst p
  exact fseq_end_rebuild_l I Z.1 hv hw

theorem label_child_inj (Z : M.Models ZF) {ω tg P a r m n V : M.Domain}
    (hm : LabelChild_d I ω tg P a r m V) (hn : LabelChild_d I ω tg P a r n V) : m=n := by
  obtain ⟨q,hq,hm⟩ := hm
  obtain ⟨p,hp,hn⟩ := hn
  have e := (fseq_end_unique_l I Z.1 hm hn).2
  subst p
  exact (good_injective I hq hp).2.2

theorem label_child_fields {ω tg P a r m V : M.Domain} (h : LabelChild_d I ω tg P a r m V) :
    Parent_d I ω V P ∧ NodeLabel_d I ω tg V a r := by
  obtain ⟨q,hq,hV⟩ := h
  exact ⟨⟨q,hV⟩,⟨q,m,⟨P,hV⟩,hq⟩⟩


set_predicate Desired_d / desired_m (ω tg tb D f eps k F a r) in M using I,hE :=
  ⟪∃ O Q, Nearest_d(D,F,O) ∧ Formula.satisfies_orderedPairMem_iff(O,Q,f) ∧
    ((Exact_d(ω,tg,O,Q) ∧ NodeLabel_d(ω,tg,F,a,r)) ∨
      (¬ Exact_d(ω,tg,O,Q) ∧
        ((a∈eps ∧ NodeLabel_d(ω,tg,F,a,r)) ∨
          (High_d(ω,tg,tb,eps,F) ∧ Formula.satisfies_extensionalEq_iff_eq(a,eps) ∧ Formula.satisfies_orderedPairMem_iff(F,r,k)))))⟫

theorem desired_unique (Z : M.Models ZF) {ω tg tb D D' f eps k N lam F a r b s : M.Domain}
    (hne : tg≠tb) (hf : M.IsSetFunctionFromTo I f D D')
    (hk : M.IsSetFunctionFromTo I k N lam)
    (ha : Desired_d I ω tg tb D f eps k F a r) (hb : Desired_d I ω tg tb D f eps k F b s) :
    a=b ∧ r=s := by
  obtain ⟨O,Q,hO,hOQ,ha⟩ := ha
  obtain ⟨P,V,hP,hPV,hb⟩ := hb
  have e := nearest_unique Z hO hP
  subst P
  have e := hf.1.2 O Q V hOQ hPV
  subst V
  rcases ha with ⟨he,ha⟩|⟨hn,ha⟩ <;> rcases hb with ⟨he',hb⟩|⟨hn',hb⟩
  · exact node_label_unique I Z ha hb
  · exact False.elim (hn' he)
  · exact False.elim (hn he')
  · rcases ha with ⟨ha,haF⟩|⟨ha,ea,har⟩ <;> rcases hb with ⟨hb,hbF⟩|⟨hb,eb,hbs⟩
    · exact node_label_unique I Z haF hbF
    · exact False.elim (low_not_high I Z hne haF ha hb)
    · exact False.elim (low_not_high I Z hne hbF hb ha)
    · exact ⟨ea.trans eb.symm,hk.1.2 F r s har hbs⟩

theorem desired_fields (Z : M.Models ZF) {ω K lam X C T tg tb z e D f eps k N F a r : M.Domain}
    (hw : M.IsOmega ω) (hne : tg≠tb)
    (hC : ∀ q, M.mem q C ↔ State_d I K lam X tg tb q)
    (hF : Path_d I ω C T z e F) (heps : M.mem eps K)
    (hk : M.IsSetFunctionFromTo I k N lam)
    (ha : Desired_d I ω tg tb D f eps k F a r) : M.mem a K ∧ M.mem r lam := by
  obtain ⟨O,Q,hO,hOQ,ha⟩ := ha
  rcases ha with ⟨_,ha⟩|⟨_,⟨_,ha⟩|⟨_,e,hkr⟩⟩
  · exact node_label_fields I Z hw hne hC hF ha
  · exact node_label_fields I Z hw hne hC hF ha
  · exact ⟨e.symm ▸ heps,hk.output_mem_of_pairMember hkr⟩

theorem desired_match (_Z : M.Models ZF) {ω K tg tb D f eps k F a r V : M.Domain}
    (hK : M.IsOrdinal K) (heps : M.mem eps K)
    (ha : Desired_d I ω tg tb D f eps k F a r)
    (hv : NodeLabel_d I ω tg V a r) :
    Match_d I ω tg tb eps F V := by
  obtain ⟨O,Q,hO,hOQ,ha⟩ := ha
  rcases ha with ⟨_,ha⟩|⟨_,⟨_,ha⟩|⟨ha,e,_⟩⟩
  · exact Or.inl ⟨a,r,ha,hv⟩
  · exact Or.inl ⟨a,r,ha,hv⟩
  · subst a
    exact Or.inr ⟨ha,Or.inr ⟨eps,r,hv,hK.wellOrder.linear.irrefl eps heps⟩⟩

theorem desired_exists (Z : M.Models ZF) {ω K lam X C T delta R tg tb z e A D D' f eps k N F root : M.Domain}
    (hw : M.IsOmega ω) (hne : tg≠tb) (hK : M.IsOrdinal K) (hlam : M.IsOrdinal lam)
    (hC : ∀ q, M.mem q C ↔ State_d I K lam X tg tb q)
    (hT : ∀ q q', M.PairMember I q q' T ↔
      M.mem q C ∧ M.mem q' C ∧ StateStep_d I delta R tg tb q q')
    (hA : ∀ F, M.mem F A ↔ Path_d I ω C T z e F)
    (hD : M.MemberSubset D A) (hroot : M.mem root D)
    (hr : ∀ i a, M.PairMember I i a root ↔ i=z ∧ a=e)
    (hf : M.IsSetFunctionFromTo I f D D') (hk : M.IsSetFunctionFromTo I k N lam)
    (hF : M.mem F A) (hFn : ¬ M.mem F D) (hFN : M.mem F N) :
    ∃ a r, Desired_d I ω tg tb D f eps k F a r := by
  obtain ⟨O,hO⟩ := nearest_exists I Z hw hA hD hroot hr hF
  obtain ⟨P,hP,hOP⟩ := hf.2.2 O hO.1
  classical
  by_cases exact' : Exact_d I ω tg O P
  · obtain ⟨a,r,hOa,hPa⟩ := exact'
    obtain ⟨b,s,hFs,_⟩ := good_desc_prefix I Z hw hne hK hlam hC hT
      ((hA F).mp hF) ((hA O).mp (hD O hO.1)) hO.2.1 (fun e => hFn (e ▸ hO.1)) hOa
    exact ⟨b,s,O,P,hO,hOP,Or.inl ⟨⟨a,r,hOa,hPa⟩,hFs⟩⟩
  · have high_case (hh : High_d I ω tg tb eps F) : ∃ a r, Desired_d I ω tg tb D f eps k F a r := by
      obtain ⟨r,hr,hFr⟩ := hk.2.2 F hFN
      exact ⟨eps,r,O,P,hO,hOP,Or.inr ⟨exact',Or.inr ⟨hh,rfl,hFr⟩⟩⟩
    rcases node_good_or_bad I Z hw hC ((hA F).mp hF) with ⟨a,r,hFr⟩|hb
    · by_cases hlow : M.mem a eps
      · exact ⟨a,r,O,P,hO,hOP,Or.inr ⟨exact',Or.inl ⟨hlow,hFr⟩⟩⟩
      · exact high_case (Or.inr ⟨a,r,hFr,hlow⟩)
    · exact high_case (Or.inl hb)

theorem low_child (Z : M.Models ZF) {ω K lam X C T delta R tg tb z e F P b s eps : M.Domain}
    (_hw : M.IsOmega ω) (hne : tg≠tb) (hK : M.IsOrdinal K)
    (_hC : ∀ q, M.mem q C ↔ State_d I K lam X tg tb q)
    (hT : ∀ q q', M.PairMember I q q' T ↔
      M.mem q C ∧ M.mem q' C ∧ StateStep_d I delta R tg tb q q')
    (hF : Path_d I ω C T z e F) (hP : Path_d I ω C T z e P)
    (hPar : Parent_d I ω F P) (heps : M.mem eps K)
    (hp : NodeLabel_d I ω tg P b s) (hbs : M.mem b eps) :
    ∃ a r, NodeLabel_d I ω tg F a r ∧ M.mem a eps ∧ Lex_d a r b s := by
  obtain ⟨a,r,ha,hlex⟩ := good_edge_decreases I Z hne hT hF hP hPar hp
  have hlow : M.mem a eps := hlex.elim
    (fun h => (hK.mem heps).transitive b hbs a h) (fun h => h.1.symm ▸ hbs)
  exact ⟨a,r,ha,hlow,hlex⟩

/-- The label assigned by the compression procedure is a legal child label
below the already assigned parent. -/
theorem desired_parent_legal (Z : M.Models ZF)
    {ω K lam X C T delta R tg tb z e e' A D D' f eta eps k N E F P Q a r : M.Domain}
    (hw : M.IsOmega ω) (hne : tg≠tb) (hK : M.IsOrdinal K) (hKs : M.SuccessorOf K delta)
    (hC : ∀ q, M.mem q C ↔ State_d I K lam X tg tb q)
    (hT : ∀ q q', M.PairMember I q q' T ↔
      M.mem q C ∧ M.mem q' C ∧ StateStep_d I delta R tg tb q q')
    (hA : ∀ F, M.mem F A ↔ Path_d I ω C T z e F)
    (hD : M.MemberSubset D A) (hF : M.mem F A) (hP : M.mem P A)
    (hQ : Path_d I ω C T z e' Q) (hFn : ¬ M.mem F D)
    (hPar : Parent_d I ω F P) (hEdge : M.PairMember I F P E)
    (heta : M.mem eta K) (heps : M.mem eps eta)
    (hf : M.IsSetFunctionFromTo I f D D')
    (_hk : M.IsSetFunctionFromTo I k N lam)
    (hRank : ∀ x y i j, M.PairMember I x i k → M.PairMember I y j k →
      M.PairMember I x y E → M.mem i j)
    (hMatch : ∀ x y, M.PairMember I x y f → Match_d I ω tg tb eta x y)
    (hFa : Desired_d I ω tg tb D f eps k F a r)
    (parent : (M.mem P D ∧ M.PairMember I P Q f) ∨
      (¬ M.mem P D ∧ ∃ b s, Desired_d I ω tg tb D f eps k P b s ∧ NodeLabel_d I ω tg Q b s)) :
    CanChild_d I ω tg tb delta Q a r := by
  obtain ⟨O,V,hO,hOV,hFa'⟩ := hFa
  have hOP := nearest_parent I Z hw hA hD hF hP hPar hFn hO
  have hepsK := hK.transitive eta heta eps heps
  rcases parent with ⟨hPD,hPQ⟩|⟨hPn,b,s,hPb,hQb⟩
  · have e := nearest_old Z hPD hOP
    subst O
    have eq := hf.1.2 P V Q hOV hPQ
    subst V
    rcases hFa' with ⟨⟨b,s,hPb,hQb⟩,hFa⟩|⟨hno,hcase⟩
    · obtain ⟨a',r',hFa',hlex⟩ := good_edge_decreases I Z hne hT ((hA F).mp hF) ((hA P).mp hP) hPar hPb
      obtain ⟨ea,er⟩ := node_label_unique I Z hFa hFa'
      subst a'; subst r'
      exact Or.inr ⟨b,s,hQb,hlex⟩
    · have highQ := ((hMatch P Q hPQ).resolve_left hno).2
      have haeta : M.mem a eta := hcase.elim
        (fun h => (hK.mem heta).transitive eps heps a h.1)
        (fun h => h.2.1.symm ▸ heps)
      exact high_can_child I Z hw hne hK hKs hC hQ heta haeta highQ
  · obtain ⟨O',V',hO',hOV',hPb'⟩ := hPb
    have eo := nearest_unique Z hOP hO'
    subst O'
    have ev := hf.1.2 O V V' hOV hOV'
    subst V'
    rcases hFa' with ⟨he,hFa⟩|⟨hno,hFa⟩ <;> rcases hPb' with ⟨he',hPb⟩|⟨hno',hPb⟩
    · obtain ⟨a',r',hFa',hlex⟩ := good_edge_decreases I Z hne hT ((hA F).mp hF) ((hA P).mp hP) hPar hPb
      obtain ⟨ea,er⟩ := node_label_unique I Z hFa hFa'
      subst a'; subst r'
      exact Or.inr ⟨b,s,hQb,hlex⟩
    · exact False.elim (hno' he)
    · exact False.elim (hno he')
    · rcases hPb with ⟨hb,hPb⟩|⟨hHighP,eb,hPs⟩
      · obtain ⟨a',r',hFa',hlow,hlex⟩ := low_child I Z hw hne hK hC hT ((hA F).mp hF)
          ((hA P).mp hP) hPar hepsK hPb hb
        rcases hFa with ⟨ha,hFa⟩|⟨high,_,_⟩
        · obtain ⟨ea,er⟩ := node_label_unique I Z hFa hFa'
          subst a'; subst r'
          exact Or.inr ⟨b,s,hQb,hlex⟩
        · exact False.elim (low_not_high I Z hne hFa' hlow high)
      · subst b
        rcases hFa with ⟨ha,hFa⟩|⟨high,ea,hFr⟩
        · exact Or.inr ⟨eps,s,hQb,Or.inl ha⟩
        · subst a
          exact Or.inr ⟨eps,s,hQb,Or.inr ⟨rfl,hRank F P r s hFr hPs hEdge⟩⟩


theorem no_desc_subset {ω A U E : M.Domain}
    (hNo : NoDesc_d I ω A E) (hsub : M.MemberSubset U A) : NoDesc_d I ω U E := by
  rintro g ⟨hg,hstep⟩
  exact hNo g ⟨⟨hg.1,hg.2.1,fun i hi => by
    obtain ⟨x,hx,hix⟩ := hg.2.2 i hi
    exact ⟨x,hsub x hx,hix⟩⟩,hstep⟩

theorem parent_order_rank (Z : M.Models ZF) {ω C T z e A E N lam : M.Domain}
    (hw : M.IsOmega ω) (hlam : M.IsHartogsNumber I lam ω)
    (hA : ∀ F, M.mem F A ↔ Path_d I ω C T z e F)
    (hE : ∀ F P, M.PairMember I F P E ↔ M.mem F A ∧ M.mem P A ∧ Parent_d I ω F P)
    (hN : M.MemberSubset N A) (hc : Countable_d I ω N) :
    ∃ d, M.IsSetInjectionFromTo I d N lam ∧
      ∀ F P i j, M.PairMember I F i d → M.PairMember I P j d →
        M.PairMember I F P E → M.mem j i := by
  obtainₛ R,hR,hread := ⟪P, F ∈ N | Formula.satisfies_orderedPairMem_iff(F,P,E)⟫ using I
  have hwf : WF_d I N R := by
    intro U hU hne
    obtain ⟨F,hF,_⟩ := hne
    obtain ⟨n,hn,hFn,_⟩ := (hA F).mp (hN F (hU F hF))
    obtainₛ D,hD := ⟪n∈ω | ∃ P∈U, Formula.satisfies_isDomain_iff(n,P)⟫ using I
    have ho := hw.isOrdinal (ZF.modelsKP Z)
    obtain ⟨m,hm,hmin⟩ := ho.least_eq_l Z.1 (fun x hx => ((hD x).mp hx).1)
      ⟨n,(hD n).mpr ⟨hn,F,hF,hFn.2.1⟩⟩
    obtain ⟨hmw,Q,hQ,hQm⟩ := (hD m).mp hm
    refine ⟨Q,hQ,?_⟩
    intro P hP hPQ
    obtain ⟨a,j,k,_,hPj,hQk,hs,_⟩ := edge_entries I Z ((hA Q).mp (hN Q (hU Q hQ)))
      ((hA P).mp (hN P (hU P hP))) ((hE Q P).mp ((hread P Q).mp hPQ).2.2).2.2
    have e := hQm.eq Z.1 hQk.2.1
    subst k
    have hjw := ho.transitive m hmw j hs.predecessor_mem
    rcases hmin j ((hD j).mpr ⟨hjw,P,hP,hPj.2.1⟩) with e|hmj
    · subst j; exact ho.wellOrder.linear.irrefl m hmw hs.predecessor_mem
    · exact ho.wellOrder.linear.irrefl m hmw (ho.wellOrder.linear.trans m hmw j hjw m hmw hmj hs.predecessor_mem)
  obtain ⟨d,hd,hr⟩ := countable_rank I Z hw hlam hc hwf
  exact ⟨d,hd,fun F P i j hFi hPj hFP => hr P F j i hPj hFi
    ((hread P F).mpr ⟨hd.1.input_mem_of_pairMember hPj,hd.1.input_mem_of_pairMember hFi,hFP⟩)⟩

theorem countable_range (Z : M.Models ZF) {ω X Y f R : M.Domain}
    (hw : M.IsOmega ω) (hc : Countable_d I ω X)
    (hf : M.IsSetFunctionFromTo I f X Y) (hR : M.IsRangeOf I R f) : Countable_d I ω R := by
  have hfn : M.IsSetFunctionFromTo I f X R := ⟨hf.1,hf.2.1,fun x hx => by
    obtain ⟨y,_,hxy⟩ := hf.2.2 x hx
    exact ⟨y,(hR y).mpr ⟨x,hxy⟩,hxy⟩⟩
  exact ZF.ordinal_image_bound_l I Z (hw.isOrdinal (ZF.modelsKP Z)) hc hfn
    (fun y hy => by obtain ⟨x,hxy⟩ := (hR y).mp hy; exact ⟨x,hf.input_mem_of_pairMember hxy,hxy⟩)

theorem fresh_label_child (Z : M.Models ZF) {ω K lam X C T delta R tg tb z e B Q a r W : M.Domain}
    (hw : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x z) (hne : tg≠tb)
    (hlam : M.IsHartogsNumber I lam ω)
    (hC : ∀ q, M.mem q C ↔ State_d I K lam X tg tb q)
    (hT : ∀ q q', M.PairMember I q q' T ↔
      M.mem q C ∧ M.mem q' C ∧ StateStep_d I delta R tg tb q q')
    (hB : ∀ P, M.mem P B ↔ Path_d I ω C T z e P)
    (hQ : M.mem Q B) (ha : M.mem a K) (hr : M.mem r lam)
    (hcan : CanChild_d I ω tg tb delta Q a r) (hc : Countable_d I ω W) :
    ∃ m, M.mem m lam ∧ ∃ V, M.mem V B ∧ LabelChild_d I ω tg Q a r m V ∧ ¬ M.mem V W := by
  apply Classical.byContradiction
  intro no
  obtainₛ F,hF,hread := ⟪m∈lam ↦ V∈W | LabelChild_d(ω,tg,Q,a,r,m,V)⟫ using I
  case total =>
    intro m hm
    obtain ⟨V,hV,hlabel⟩ := label_child_exists I Z hw hz hne hC hT ((hB Q).mp hQ) ha hr hm hcan
    exact ⟨V,hlabel⟩
  case unique => exact fun _ _ _ _ => label_child_unique I Z
  case bound =>
    intro m V hm hlabel
    obtain ⟨P,hP,hP'⟩ := label_child_exists I Z hw hz hne hC hT ((hB Q).mp hQ) ha hr hm hcan
    have eq := label_child_unique I Z hlabel hP'
    subst P
    exact Classical.byContradiction (fun h => no ⟨m,hm,V,(hB V).mpr hP,hlabel,h⟩)
  have hFinj : M.IsSetInjectionFromTo I F lam W := ⟨hF,fun m n V hmV hnV =>
    label_child_inj I Z ((hread m V).mp hmV).2 ((hread n V).mp hnV).2⟩
  obtain ⟨k,hk⟩ := hc
  exact KP.mem_irrefl_d (ZF.modelsKP Z) lam ((hlam.2 lam hlam.1).mpr (ZF.exists_compositionInjection Z I hFinj hk))

set_predicate ParentImage_d / parentimage_m (f d H P Q) in M using I :=
  ⟪Formula.satisfies_orderedPairMem_iff(P,Q,f) ∨
    ∃ j, Formula.satisfies_orderedPairMem_iff(P,j,d) ∧ Formula.satisfies_orderedPairMem_iff(j,Q,H)⟫

set_predicate Candidate_d / candidate_m (ω tg tb D f eps k d B H i m V) in M using I,hE :=
  ⟪∃ F P Q a r, Formula.satisfies_orderedPairMem_iff(F,i,d) ∧ Parent_d(ω,F,P) ∧
    ParentImage_d(f,d,H,P,Q) ∧ Desired_d(ω,tg,tb,D,f,eps,k,F,a,r) ∧
    LabelChild_d(ω,tg,Q,a,r,m,V) ∧ V∈B ∧
    (∀ x, ¬ Formula.satisfies_orderedPairMem_iff(x,V,f)) ∧
      ∀ j, ¬ Formula.satisfies_orderedPairMem_iff(j,V,H)⟫

theorem parent_image_unique {D D' N lam B f d H i P Q Q' : M.Domain}
    (hf : M.IsSetFunctionFromTo I f D D') (hd : M.IsSetFunctionFromTo I d N lam)
    (hdis : ∀ x, M.mem x D → ¬ M.mem x N) (hH : M.IsSetFunctionFromTo I H i B)
    (hq : ParentImage_d I f d H P Q) (hq' : ParentImage_d I f d H P Q') : Q=Q' := by
  rcases hq with h|⟨j,hPj,hjQ⟩ <;> rcases hq' with h'|⟨j',hPj',hj'Q'⟩
  · exact hf.1.2 P Q Q' h h'
  · exact False.elim (hdis P (hf.input_mem_of_pairMember h) (hd.input_mem_of_pairMember hPj'))
  · exact False.elim (hdis P (hf.input_mem_of_pairMember h') (hd.input_mem_of_pairMember hPj))
  · have eq := hd.1.2 P j j' hPj hPj'
    subst j'
    exact hH.1.2 j Q Q' hjQ hj'Q'

theorem candidate_unique (Z : M.Models ZF) {ω tg tb D D' f eps k d N lam B H i j m V W : M.Domain}
    (hne : tg≠tb) (hf : M.IsSetFunctionFromTo I f D D')
    (hk : M.IsSetFunctionFromTo I k N lam) (hd : M.IsSetInjectionFromTo I d N lam)
    (hdis : ∀ x, M.mem x D → ¬ M.mem x N) (hH : M.IsSetFunctionFromTo I H j B)
    (hv : Candidate_d I ω tg tb D f eps k d B H i m V)
    (hw : Candidate_d I ω tg tb D f eps k d B H i m W) : V=W := by
  obtain ⟨F,P,Q,a,r,hFi,hPar,hQ,hdes,hlabel,_,_,_⟩ := hv
  obtain ⟨F',P',Q',b,s,hF'i,hPar',hQ',hdes',hlabel',_,_,_⟩ := hw
  have e := hd.2 F F' i hFi hF'i
  subst F'
  have e := path_parent_unique I Z hPar hPar'
  subst P'
  have e := parent_image_unique I hf hd.1 hdis hH hQ hQ'
  subst Q'
  obtain ⟨ea,er⟩ := desired_unique I Z hne hf hk hdes hdes'
  subst b; subst s
  exact label_child_unique I Z hlabel hlabel'


set_predicate CandidateSlot_d / candidateslot_m (ω tg tb D f eps k d B H i m) in M using I,hE :=
  ⟪∃ V, Candidate_d(ω,tg,tb,D,f,eps,k,d,B,H,i,m,V)⟫

set_predicate MapStep_d / mapstep_m (ω tg tb D f eps k d B lam root H V) in M using I,hE :=
  ⟪∃ i∈lam, Formula.satisfies_isDomain_iff(i,H) ∧
    ((∃ m∈lam, Candidate_d(ω,tg,tb,D,f,eps,k,d,B,H,i,m,V) ∧
      ∀ n∈m, ¬ CandidateSlot_d(ω,tg,tb,D,f,eps,k,d,B,H,i,n)) ∨
     ((∀ m∈lam, ¬ CandidateSlot_d(ω,tg,tb,D,f,eps,k,d,B,H,i,m)) ∧ Formula.satisfies_extensionalEq_iff_eq(V,root)))⟫

theorem mapstep_exists_unique (Z : M.Models ZF) {ω tg tb D D' f eps k d N B lam root H : M.Domain}
    (hne : tg≠tb) (hlam : M.IsOrdinal lam) (hf : M.IsSetFunctionFromTo I f D D')
    (hk : M.IsSetFunctionFromTo I k N lam) (hd : M.IsSetInjectionFromTo I d N lam)
    (hdis : ∀ x, M.mem x D → ¬ M.mem x N) (hroot : M.mem root B)
    (hH : M.IsSequenceInBelow I H lam B) :
    ∃ V, M.mem V B ∧ MapStep_d I ω tg tb D f eps k d B lam root H V ∧
      ∀ W, MapStep_d I ω tg tb D f eps k d B lam root H W → W=V := by
  obtain ⟨_,i,hi,_,hH⟩ := hH
  classical
  by_cases ex : ∃ m, M.mem m lam ∧ CandidateSlot_d I ω tg tb D f eps k d B H i m
  · obtainₛ U,hU := ⟪m∈lam | CandidateSlot_d(ω,tg,tb,D,f,eps,k,d,B,H,i,m)⟫ using I
    obtain ⟨m,hm,hmin⟩ := hlam.least_eq_l Z.1 (fun n hn => ((hU n).mp hn).1)
      (ex.imp fun n hn => (hU n).mpr hn)
    obtain ⟨hml,V,hV⟩ := (hU m).mp hm
    have least n (hn : M.mem n m) : ¬ CandidateSlot_d I ω tg tb D f eps k d B H i n := by
      intro hs
      have hnl := hlam.transitive m hml n hn
      rcases hmin n ((hU n).mpr ⟨hnl,hs⟩) with e|hmn
      · subst n; exact hlam.wellOrder.linear.irrefl m hml hn
      · exact hlam.wellOrder.linear.irrefl m hml (hlam.wellOrder.linear.trans m hml n hnl m hml hmn hn)
    refine ⟨V,?_,⟨i,hi,hH.2.1,Or.inl ⟨m,hml,hV,least⟩⟩,?_⟩
    · obtain ⟨F,P,Q,a,r,_,_,_,_,_,hVB,_,_⟩ := hV
      exact hVB
    · rintro W ⟨j,hj,hdom,hcase⟩
      have e := hdom.eq Z.1 hH.2.1
      subst j
      rcases hcase with ⟨n,hn,hW,hmin'⟩|⟨no,_⟩
      · rcases hlam.compare_eq_l Z.1 hn hml with e|hnm|hmn
        · subst n; exact candidate_unique I Z hne hf hk hd hdis hH hW hV
        · exact False.elim (least n hnm ⟨W,hW⟩)
        · exact False.elim (hmin' m hmn ⟨V,hV⟩)
      · exact False.elim (no m hml ⟨V,hV⟩)
  · have no : ∀ m, M.mem m lam → ¬ CandidateSlot_d I ω tg tb D f eps k d B H i m :=
      fun m hm h => ex ⟨m,hm,h⟩
    refine ⟨root,hroot,⟨i,hi,hH.2.1,Or.inr ⟨no,rfl⟩⟩,?_⟩
    rintro W ⟨j,hj,hdom,hcase⟩
    have e := hdom.eq Z.1 hH.2.1
    subst j
    rcases hcase with ⟨m,hm,hW,_⟩|⟨_,e⟩
    · exact False.elim (no m hm ⟨W,hW⟩)
    · exact e

theorem map_run (Z : M.Models ZF) {ω tg tb D D' f eps k d N B lam root : M.Domain}
    (hne : tg≠tb) (hlam : M.IsOrdinal lam) (hf : M.IsSetFunctionFromTo I f D D')
    (hk : M.IsSetFunctionFromTo I k N lam) (hd : M.IsSetInjectionFromTo I d N lam)
    (hdis : ∀ x, M.mem x D → ¬ M.mem x N) (hroot : M.mem root B) :
    ∃ S, M.IsSetFunctionFromTo I S lam B ∧
      ∀ i, M.mem i lam → ∀ V, M.PairMember I i V S →
        ∃ H, M.IsRestrictionOf I H S i ∧ MapStep_d I ω tg tb D f eps k d B lam root H V := by
  let φ : BinarySchema 11 := {code := closedₛ (mapstep_m (𝒞:=𝒞)
    (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7)
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := ((((((((((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push tg).push tb).push D).push f).push eps).push k).push d).push B).push lam).push root
  have sat H V : φ.denote ρ H V ↔ MapStep_d I ω tg tb D f eps k d B lam root H V := readₛ mapstep_sat_l I Z.1 ..
  have op : M.IsClassFunctionOnSequencesInBelow I (φ.denote ρ) lam B := by
    intro H hH
    obtain ⟨V,hV,hstep,huniq⟩ := mapstep_exists_unique I Z hne hlam hf hk hd hdis hroot hH
    exact ⟨V,(sat H V).mpr hstep,fun W hw => huniq W ((sat H W).mp hw)⟩
  have maps : M.MapsSequencesInBelowInto I (φ.denote ρ) lam B := by
    intro H V hH hstep
    obtain ⟨W,hW,_,huniq⟩ := mapstep_exists_unique I Z hne hlam hf hk hd hdis hroot hH
    exact (huniq V ((sat H V).mp hstep)).symm ▸ hW
  obtain ⟨S,hS⟩ := ZF.recursiveSequenceIn_exists Z I ρ φ hlam hlam (Or.inl rfl) op maps
  exact ⟨S,hS.1.2,fun i hi V hiV => by
    obtain ⟨H,hH,hstep⟩ := hS.2 i hi V hiV
    exact ⟨H,hH,(sat H V).mp hstep⟩⟩

set_predicate Recorded_d / recorded_m (ω tg tb D f eps k d B lam S i V) in M using I,hE :=
  ⟪∃ H, Formula.satisfies_isRestriction_iff(H,S,i) ∧
    ∃ m∈lam, Candidate_d(ω,tg,tb,D,f,eps,k,d,B,H,i,m,V)⟫

theorem recorded_fields (_Z : M.Models ZF) {ω tg tb D D' f eps k d N lam B S i V F : M.Domain}
    (hd : M.IsSetInjectionFromTo I d N lam)
    (_hf : M.IsSetFunctionFromTo I f D D')
    (hFi : M.PairMember I F i d)
    (hrec : Recorded_d I ω tg tb D f eps k d B lam S i V) :
    ∃ P Q a r m H, M.IsRestrictionOf I H S i ∧
      Parent_d I ω F P ∧ ParentImage_d I f d H P Q ∧
      Desired_d I ω tg tb D f eps k F a r ∧ LabelChild_d I ω tg Q a r m V ∧
      (∀ x, ¬ M.PairMember I x V f) ∧ ∀ j, M.mem j i → ¬ M.PairMember I j V S := by
  obtain ⟨H,hH,m,hm,F',P,Q,a,r,hF'i,hPar,hQ,hdes,hV,hVB,hfresh,hnew⟩ := hrec
  have e := hd.2 F F' i hFi hF'i
  subst F'
  exact ⟨P,Q,a,r,m,H,hH,hPar,hQ,hdes,hV,hfresh,fun j hj hjV => hnew j ((hH.2 j V).mpr ⟨hj,hjV⟩)⟩


/-- No genuine new source node is skipped by the target recursion. At a
least failed index, its parent has already been assigned, and a fresh
child of the compressed label exists by countability. -/
theorem map_run_good (Z : M.Models ZF)
    {ω K lam X C T delta R tg tb z e e' A E B D D' f eps eta k d N U root root' S : M.Domain}
    (hw : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x z) (hne : tg≠tb)
    (hK : M.IsOrdinal K) (hKs : M.SuccessorOf K delta) (hlam : M.IsHartogsNumber I lam ω)
    (hC : ∀ q, M.mem q C ↔ State_d I K lam X tg tb q)
    (hT : ∀ q q', M.PairMember I q q' T ↔
      M.mem q C ∧ M.mem q' C ∧ StateStep_d I delta R tg tb q q')
    (hA : ∀ F, M.mem F A ↔ Path_d I ω C T z e F)
    (hE : ∀ F P, M.PairMember I F P E ↔ M.mem F A ∧ M.mem P A ∧ Parent_d I ω F P)
    (hB : ∀ F, M.mem F B ↔ Path_d I ω C T z e' F)
    (hU : AncClosed_d A U) (hD : M.MemberSubset D A) (hD' : M.MemberSubset D' B)
    (hDc : Countable_d I ω D)
    (hN : ∀ F, M.mem F N ↔ M.mem F U ∧ ¬ M.mem F D)
    (hroot : M.mem root D) (hr : ∀ i a, M.PairMember I i a root ↔ i=z ∧ a=e)
    (heta : M.mem eta K) (heps : M.mem eps eta)
    (hf : M.IsSetFunctionFromTo I f D D')
    (hk : M.IsSetInjectionFromTo I k N lam) (hd : M.IsSetInjectionFromTo I d N lam)
    (hRank : ∀ x y i j, M.PairMember I x i k → M.PairMember I y j k →
      M.PairMember I x y E → M.mem i j)
    (hOrder : ∀ x y i j, M.PairMember I x i d → M.PairMember I y j d →
      M.PairMember I x y E → M.mem j i)
    (hMatch : ∀ x y, M.PairMember I x y f → Match_d I ω tg tb eta x y)
    (hS : M.IsSetFunctionFromTo I S lam B)
    (hRun : ∀ i, M.mem i lam → ∀ V, M.PairMember I i V S →
      ∃ H, M.IsRestrictionOf I H S i ∧ MapStep_d I ω tg tb D f eps k d B lam root' H V) :
    ∀ i F V, M.PairMember I F i d → M.PairMember I i V S →
      Recorded_d I ω tg tb D f eps k d B lam S i V := by
  intro i₀ F₀ V₀ hF₀ hV₀
  apply Classical.byContradiction
  intro no
  obtainₛ L,hL := ⟪i∈lam | ∃ F V,
    Formula.satisfies_orderedPairMem_iff(F,i,d) ∧ Formula.satisfies_orderedPairMem_iff(i,V,S) ∧
    ¬ Recorded_d(ω,tg,tb,D,f,eps,k,d,B,lam,S,i,V)⟫ using I
  obtain ⟨i,hi,hmin⟩ := hlam.1.least_eq_l Z.1 (fun j hj => ((hL j).mp hj).1)
    ⟨i₀,(hL i₀).mpr ⟨hS.input_mem_of_pairMember hV₀,F₀,V₀,hF₀,hV₀,no⟩⟩
  obtain ⟨hil,F,V,hFi,hiV,hno⟩ := (hL i).mp hi
  have good j (hji : M.mem j i) P Q (hPj : M.PairMember I P j d) (hjQ : M.PairMember I j Q S) :
      Recorded_d I ω tg tb D f eps k d B lam S j Q := by
    apply Classical.byContradiction
    intro no'
    have hjl := hlam.1.transitive i hil j hji
    rcases hmin j ((hL j).mpr ⟨hjl,P,Q,hPj,hjQ,no'⟩) with e|hij
    · subst j; exact hlam.1.wellOrder.linear.irrefl i hil hji
    · exact hlam.1.wellOrder.linear.irrefl i hil (hlam.1.wellOrder.linear.trans i hil j hjl i hil hij hji)
  have hFN := hd.1.input_mem_of_pairMember hFi
  obtain ⟨hFU,hFn⟩ := (hN F).mp hFN
  have hFA := hU.1 F hFU
  have hneF : F≠root := fun e => hFn (e.symm ▸ hroot)
  obtain ⟨P,hPA,hPar⟩ := path_parent_exists I Z hw hz ((hA F).mp hFA)
    ((hA root).mp (hD root hroot)) hr hneF
  have hP_A := (hA P).mpr hPA
  have hPU := hU.2 F hFU P hP_A (parent_subset I hPar)
  have hEdge := (hE F P).mpr ⟨hFA,hP_A,hPar⟩
  obtain ⟨H,hH,hstep⟩ := hRun i hil V hiV
  have hfH := hH.isSetFunctionFromTo hS (hlam.1.transitive i hil)
  have parent : ∃ Q, M.mem Q B ∧ ParentImage_d I f d H P Q ∧
      ((M.mem P D ∧ M.PairMember I P Q f) ∨
       (¬ M.mem P D ∧ ∃ b s, Desired_d I ω tg tb D f eps k P b s ∧ NodeLabel_d I ω tg Q b s)) := by
    classical
    by_cases hPD : M.mem P D
    · obtain ⟨Q,hQD,hPQ⟩ := hf.2.2 P hPD
      exact ⟨Q,hD' Q hQD,Or.inl hPQ,Or.inl ⟨hPD,hPQ⟩⟩
    · obtain ⟨j,hjl,hPj⟩ := hd.1.2.2 P ((hN P).mpr ⟨hPU,hPD⟩)
      have hji := hOrder F P i j hFi hPj hEdge
      obtain ⟨Q,hQB,hjQ⟩ := hS.2.2 j hjl
      obtain ⟨P',Q',b,s,m,H',hH',hPar',hQ',hdes,hlabel,hfresh,hnew⟩ :=
        recorded_fields I Z hd hf hPj (good j hji P Q hPj hjQ)
      exact ⟨Q,hQB,Or.inr ⟨j,hPj,(hH.2 j Q).mpr ⟨hji,hjQ⟩⟩,
        Or.inr ⟨hPD,b,s,hdes,(label_child_fields I hlabel).2⟩⟩
  obtain ⟨Q,hQB,hPQ,parent'⟩ := parent
  obtain ⟨a,r,hdes⟩ := desired_exists I Z hw hne hK hlam.1 hC hT hA hD hroot hr hf hk.1 hFA hFn hFN
  obtain ⟨ha,hr'⟩ := desired_fields I Z hw hne hC ((hA F).mp hFA) (hK.transitive eta heta eps heps) hk.1 hdes
  have hcan := desired_parent_legal I Z hw hne hK hKs hC hT hA hD hFA hP_A ((hB Q).mp hQB)
    hFn hPar hEdge heta heps hf hk.1 hRank hMatch hdes parent'
  obtain ⟨U₁,hU₁⟩ := ZF.exists_range_of_setFunction Z I hf.1 hf.2.1
  obtain ⟨U₂,hU₂⟩ := ZF.exists_range_of_setFunction Z I hfH.1 hfH.2.1
  have c₁ := countable_range I Z hw hDc hf hU₁
  have ci : Countable_d I ω i := (hlam.2 i (hlam.1.mem hil)).mp hil
  have c₂ := countable_range I Z hw ci hfH hU₂
  obtainₛ W,hW := ⟪U₁ ∪ U₂⟫
  have hcW := ZF.countable_union_two_l I Z hw c₁ c₂ hW
  obtain ⟨m,hm,V',hV',hlabel,hfresh⟩ := fresh_label_child I Z hw hz hne hlam hC hT hB hQB ha hr' hcan hcW
  have hnew : Candidate_d I ω tg tb D f eps k d B H i m V' :=
    ⟨F,P,Q,a,r,hFi,hPar,hPQ,hdes,hlabel,hV',
      fun x hx => hfresh ((hW V').mpr (Or.inl ((hU₁ V').mpr ⟨x,hx⟩))),
      fun j hj => hfresh ((hW V').mpr (Or.inr ((hU₂ V').mpr ⟨j,hj⟩)))⟩
  obtain ⟨j,hj,hdom,hcase⟩ := hstep
  have eq := hdom.eq Z.1 hfH.2.1
  subst j
  rcases hcase with ⟨m',hm',hV'',_⟩|⟨no',_⟩
  · exact hno ⟨H,hH,m',hm',hV''⟩
  · exact no' m hm ⟨V',hnew⟩


set_predicate PrefixPreserved_d / prefixpreserved_m (A V n) in M using I :=
  ⟪∀ F∈V, Formula.satisfies_isDomain_iff(n,F) → ∀ P∈A, P⊆F → P∈V⟫

theorem ancestor_closed_of_parent (Z : M.Models ZF) {ω C T z e A E V root : M.Domain}
    (hw : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x z)
    (hA : ∀ F, M.mem F A ↔ Path_d I ω C T z e F)
    (hE : ∀ F P, M.PairMember I F P E ↔ M.mem F A ∧ M.mem P A ∧ Parent_d I ω F P)
    (hV : M.MemberSubset V A) (hroot : M.mem root V)
    (hr : ∀ i a, M.PairMember I i a root ↔ i=z ∧ a=e)
    (hPar : ∀ F, M.mem F V → ∀ P, M.PairMember I F P E → M.mem P V) :
    AncClosed_d A V := by
  have hall : ∀ n, M.mem n ω → PrefixPreserved_d I A V n := by
    apply hw.induction
    · obtainₛ U,hU := ⟪n∈ω | PrefixPreserved_d(A,V,n)⟫ using I
      exact ⟨U,hU⟩
    · intro n hn F hF hdom
      obtain ⟨m,hm,hFm,hzm,_,_⟩ := (hA F).mp (hV F hF)
      have e := hdom.eq Z.1 hFm.2.1
      subst m
      exact False.elim (hn z hzm)
    · intro n hn ih s hs F hF hdom P hP hPF
      classical
      by_cases eq : P=F
      · exact eq.symm ▸ hF
      · have hne : F≠root := by
          intro e'
          subst F
          exact eq (Z.1.eq_of_same_members P root (fun x => ⟨hPF x,
            root_prefix I ((hA P).mp hP) ((hA root).mp (hV root hroot)) hr x⟩))
        obtain ⟨Q,hQA,hFQ⟩ := path_parent_exists I Z hw hz ((hA F).mp (hV F hF))
          ((hA root).mp (hV root hroot)) hr hne
        have hQ := hPar F hF Q ((hE F Q).mpr ⟨hV F hF,(hA Q).mpr hQA,hFQ⟩)
        obtain⟨a,m,k,_,hQm,hFk,hkm,_⟩ := edge_entries I Z ((hA F).mp (hV F hF)) hQA hFQ
        have e' := hdom.eq Z.1 hFk.2.1
        subst k
        have en := hs.predecessor_eq Z.1 ((hw.isOrdinal (ZF.modelsKP Z)).mem hn) hkm
        subst m
        exact ih Q hQ hQm.2.1 P hP
          (parent_covers_prefix I Z hw ((hA F).mp (hV F hF)) hQA ((hA P).mp hP) hFQ hPF eq)
  refine ⟨hV,?_⟩
  intro F hF P hP hPF
  obtain ⟨n,hn,hFn,_⟩ := (hA F).mp (hV F hF)
  exact hall n hn F hF hFn.2.1 P hP hPF

theorem countable_subset (Z : M.Models ZF) {ω D N : M.Domain}
    (hc : Countable_d I ω D) (hsub : M.MemberSubset N D) : Countable_d I ω N := by
  obtain ⟨f,hf⟩ := hc
  obtain ⟨g,hg⟩ := ZF.exists_inclusionInjection Z I hsub
  exact ZF.exists_compositionInjection Z I hg hf

set_predicate IsoOn_d / isoon_m (E E' f) in M using I :=
  ⟪∀ x y u v, Formula.satisfies_orderedPairMem_iff(x,u,f) →
    Formula.satisfies_orderedPairMem_iff(y,v,f) →
      (Formula.satisfies_orderedPairMem_iff(x,y,E) ↔ Formula.satisfies_orderedPairMem_iff(u,v,E'))⟫

set_predicate Partial_d / partial_m (ω tg tb eta A E B E' root root' D D' f) in M using I,hE :=
  ⟪Formula.satisfies_isBijectionFromTo_iff(f,D,D') ∧
    AncClosed_d(A,D) ∧ AncClosed_d(B,D') ∧ Countable_d(ω,D) ∧ Countable_d(ω,D') ∧
    Formula.satisfies_orderedPairMem_iff(root,root',f) ∧ IsoOn_d(E,E',f) ∧
    ∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,f) → Match_d(ω,tg,tb,eta,x,y)⟫

/-- A one-sided extension theorem for any internally countable prescribed
set of nodes. All maps, ancestor closures and rank functions are constructed
as actual set graphs inside the ZF model. -/
theorem extend_partial (Z : M.Models ZF)
    {ω K lam X C T delta R tg tb z e e' A E B E' root root' D D' f eta eps U₀ : M.Domain}
    (hw : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x z) (hne : tg≠tb)
    (hK : M.IsOrdinal K) (hKs : M.SuccessorOf K delta) (hlam : M.IsHartogsNumber I lam ω)
    (hC : ∀ q, M.mem q C ↔ State_d I K lam X tg tb q)
    (hT : ∀ q q', M.PairMember I q q' T ↔
      M.mem q C ∧ M.mem q' C ∧ StateStep_d I delta R tg tb q q')
    (hA : ∀ F, M.mem F A ↔ Path_d I ω C T z e F)
    (hE : ∀ F P, M.PairMember I F P E ↔ M.mem F A ∧ M.mem P A ∧ Parent_d I ω F P)
    (hB : ∀ F, M.mem F B ↔ Path_d I ω C T z e' F)
    (hE' : ∀ F P, M.PairMember I F P E' ↔ M.mem F B ∧ M.mem P B ∧ Parent_d I ω F P)
    (hr : ∀ i a, M.PairMember I i a root ↔ i=z ∧ a=e)
    (hr' : ∀ i a, M.PairMember I i a root' ↔ i=z ∧ a=e')
    (hNo : NoDesc_d I ω A E)
    (heta : M.mem eta K) (heps : M.mem eps eta)
    (hpart : Partial_d I ω tg tb eta A E B E' root root' D D' f)
    (hU₀ : M.MemberSubset U₀ A) (hU₀c : Countable_d I ω U₀) :
    ∃ U V g, Partial_d I ω tg tb eps A E B E' root root' U V g ∧
      M.MemberSubset U₀ U ∧ (∀ x y, M.PairMember I x y f → M.PairMember I x y g) := by
  obtain ⟨hf,hD,hD',hDc,hD'c,hroot,hiso,hmatch⟩ := hpart
  have hrootD := hf.1.1.input_mem_of_pairMember hroot
  have hrootD' := hf.1.1.output_mem_of_pairMember hroot
  obtainₛ W,hW := ⟪D ∪ U₀⟫
  have hcW := ZF.countable_union_two_l I Z hw hDc hU₀c hW
  have hWA : M.MemberSubset W A := fun x hx => ((hW x).mp hx).elim (hD.1 x) (hU₀ x)
  obtain ⟨U,hU,hUc,hWU,hUr⟩ := ancestor_closure I Z hw hA hWA hcW
  have hDU : M.MemberSubset D U := fun x hx => hWU x ((hW x).mpr (Or.inl hx))
  have hU₀U : M.MemberSubset U₀ U := fun x hx => hWU x ((hW x).mpr (Or.inr hx))
  obtainₛ N,hN := ⟪F∈U | F∉D⟫
  have hNc := countable_subset I Z hUc (fun F hF => ((hN F).mp hF).1)
  have hNA : M.MemberSubset N A := fun F hF => hU.1 F ((hN F).mp hF).1
  have hdis F (hF : M.mem F D) : ¬ M.mem F N := fun nh => ((hN F).mp nh).2 hF
  have hNW := countable_no_desc_wf I Z hw hNc (no_desc_subset I hNo hNA)
  obtain ⟨k,hk,hRank⟩ := countable_rank I Z hw hlam hNc hNW
  obtain ⟨d,hd,hOrder⟩ := parent_order_rank I Z hw hlam hA hE hNA hNc
  obtain ⟨S,hS,hRun⟩ := map_run I Z hne hlam.1 hf.1.1 hk.1 hd hdis (hD'.1 root' hrootD')
  have hGood := map_run_good I Z hw hz hne hK hKs hlam hC hT hA hE hB hU hD.1 hD'.1 hDc hN
    hrootD hr heta heps hf.1.1 hk hd hRank hOrder hmatch hS hRun
  obtainₛ g,hg,hread := ⟪x∈U ↦ y∈B | Formula.satisfies_orderedPairMem_iff(x,y,f) ∨
    (∃ i, Formula.satisfies_orderedPairMem_iff(x,i,d) ∧ Formula.satisfies_orderedPairMem_iff(i,y,S))⟫ using I
  case total =>
    intro x hx
    classical
    by_cases hxd : M.mem x D
    · obtain ⟨y,hy,hxy⟩ := hf.1.1.2.2 x hxd
      exact ⟨y,Or.inl hxy⟩
    · obtain ⟨i,hi,hxi⟩ := hd.1.2.2 x ((hN x).mpr ⟨hx,hxd⟩)
      obtain ⟨y,hy,hiy⟩ := hS.2.2 i hi
      exact ⟨y,Or.inr ⟨i,hxi,hiy⟩⟩
  case unique =>
    intro x _ y y' hy hy'
    rcases hy with hy|⟨i,hxi,hiy⟩ <;> rcases hy' with hy'|⟨i',hxi',hi'y'⟩
    · exact hf.1.1.1.2 x y y' hy hy'
    · exact False.elim (hdis x (hf.1.1.input_mem_of_pairMember hy) (hd.1.input_mem_of_pairMember hxi'))
    · exact False.elim (hdis x (hf.1.1.input_mem_of_pairMember hy') (hd.1.input_mem_of_pairMember hxi))
    · have e := hd.1.1.2 x i i' hxi hxi'
      subst i'
      exact hS.1.2 i y y' hiy hi'y'
  case bound =>
    rintro x y _ (hy|⟨i,hxi,hiy⟩)
    · exact hD'.1 y (hf.1.1.output_mem_of_pairMember hy)
    · exact hS.output_mem_of_pairMember hiy
  have extend x y (hxy : M.PairMember I x y f) : M.PairMember I x y g :=
    (hread x y).mpr ⟨hDU x (hf.1.1.input_mem_of_pairMember hxy),Or.inl hxy⟩
  have source_old x y (hxy : M.PairMember I x y g) (hxd : M.mem x D) : M.PairMember I x y f := by
    rcases ((hread x y).mp hxy).2 with h|⟨i,hxi,hiy⟩
    · exact h
    · exact False.elim (hdis x hxd (hd.1.input_mem_of_pairMember hxi))
  have source_new x y (hxy : M.PairMember I x y g) (hxn : ¬ M.mem x D) :
      ∃ i, M.PairMember I x i d ∧ M.PairMember I i y S := by
    rcases ((hread x y).mp hxy).2 with h|h
    · exact False.elim (hxn (hf.1.1.input_mem_of_pairMember h))
    · exact h
  have hinj : M.IsSetInjective I g := by
    intro x y v hxv hyv
    rcases ((hread x v).mp hxv).2 with h|⟨i,hxi,hiv⟩ <;>
      rcases ((hread y v).mp hyv).2 with h'|⟨j,hyj,hjv⟩
    · exact hf.1.2 x y v h h'
    · obtain ⟨P,Q,a,r,m,H,hH,hPar,hPQ,hdes,hlabel,hfresh,hnew⟩ :=
        recorded_fields I Z hd hf.1.1 hyj (hGood j y v hyj hjv)
      exact False.elim (hfresh x h)
    · obtain ⟨P,Q,a,r,m,H,hH,hPar,hPQ,hdes,hlabel,hfresh,hnew⟩ :=
        recorded_fields I Z hd hf.1.1 hxi (hGood i x v hxi hiv)
      exact False.elim (hfresh y h')
    · rcases hlam.1.compare_eq_l Z.1 (hS.input_mem_of_pairMember hiv) (hS.input_mem_of_pairMember hjv) with e|hij|hji
      · subst j; exact hd.2 x y i hxi hyj
      · obtain ⟨P,Q,a,r,m,H,hH,hPar,hPQ,hdes,hlabel,hfresh,hnew⟩ :=
          recorded_fields I Z hd hf.1.1 hyj (hGood j y v hyj hjv)
        exact False.elim (hnew i hij hiv)
      · obtain ⟨P,Q,a,r,m,H,hH,hPar,hPQ,hdes,hlabel,hfresh,hnew⟩ :=
          recorded_fields I Z hd hf.1.1 hxi (hGood i x v hxi hiv)
        exact False.elim (hnew j hji hjv)
  have newfields x y (hxy : M.PairMember I x y g) (hxn : ¬ M.mem x D) :
      ∃ P Q, M.PairMember I P Q g ∧ M.PairMember I x P E ∧
        M.PairMember I y Q E' ∧ Match_d I ω tg tb eps x y := by
    obtain ⟨i,hxi,hiy⟩ := source_new x y hxy hxn
    obtain ⟨P,Q,a,r,m,H,hH,hPar,hPQ,hdes,hlabel,hfresh,hnew⟩ :=
      recorded_fields I Z hd hf.1.1 hxi (hGood i x y hxi hiy)
    have hPQg : M.PairMember I P Q g := by
      rcases hPQ with hpq|⟨j,hPj,hjQ⟩
      · exact extend P Q hpq
      · exact (hread P Q).mpr ⟨((hN P).mp (hd.1.input_mem_of_pairMember hPj)).1,
          Or.inr ⟨j,hPj,((hH.2 j Q).mp hjQ).2⟩⟩
    have ⟨hPar',hlabel'⟩ := label_child_fields I hlabel
    exact ⟨P,Q,hPQg,(hE x P).mpr ⟨hU.1 x (hg.input_mem_of_pairMember hxy),
      hU.1 P (hg.input_mem_of_pairMember hPQg),hPar⟩,
      (hE' y Q).mpr ⟨hg.output_mem_of_pairMember hxy,hg.output_mem_of_pairMember hPQg,hPar'⟩,
      desired_match I Z hK (hK.transitive eta heta eps heps) hdes hlabel'⟩
  have iso : IsoOn_d I E E' g := by
    intro x y u v hxu hyv
    classical
    by_cases hxd : M.mem x D
    · have hxuf := source_old x u hxu hxd
      constructor
      · intro hxy
        have hyd := hD.2 x hxd y ((hE x y).mp hxy).2.1
          (parent_subset I ((hE x y).mp hxy).2.2)
        exact (hiso x y u v hxuf (source_old y v hyv hyd)).mp hxy
      · intro huv
        have hvD' := hD'.2 u (hf.1.1.output_mem_of_pairMember hxuf) v ((hE' u v).mp huv).2.1
          (parent_subset I ((hE' u v).mp huv).2.2)
        obtain ⟨y',hy',hy'v⟩ := hf.2 v hvD'
        have eq := hinj y y' v hyv (extend y' v hy'v)
        subst y'
        exact (hiso x y u v hxuf hy'v).mpr huv
    · obtain ⟨P,Q,hPQ,hxP,huQ,hM⟩ := newfields x u hxu hxd
      constructor
      · intro hxy
        have eq := path_parent_unique I Z ((hE x P).mp hxP).2.2 ((hE x y).mp hxy).2.2
        subst P
        have eq := hg.1.2 y Q v hPQ hyv
        subst Q
        exact huQ
      · intro huv
        have eq := path_parent_unique I Z ((hE' u Q).mp huQ).2.2 ((hE' u v).mp huv).2.2
        subst Q
        have eq := hinj P y v hPQ hyv
        subst P
        exact hxP
  obtain ⟨V,hV⟩ := ZF.exists_range_of_setFunction Z I hg.1 hg.2.1
  have hVB : M.MemberSubset V B := by
    intro v hv
    obtain ⟨x,hxv⟩ := (hV v).mp hv
    exact hg.output_mem_of_pairMember hxv
  have cv := countable_range I Z hw hUc hg hV
  have gb : M.IsSetBijectionFromTo I g U V :=
    ⟨⟨⟨hg.1,hg.2.1,fun x hx => by
      obtain ⟨y,_,hxy⟩ := hg.2.2 x hx
      exact ⟨y,(hV y).mpr ⟨x,hxy⟩,hxy⟩⟩,hinj⟩,fun v hv => by
      obtain ⟨x,hxv⟩ := (hV v).mp hv
      exact ⟨x,hg.input_mem_of_pairMember hxv,hxv⟩⟩
  have hD'V : M.MemberSubset D' V := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := hf.2 y hy
    exact (hV y).mpr ⟨x,extend x y hxy⟩
  have hVC : AncClosed_d B V := by
    apply ancestor_closed_of_parent I Z hw hz hB hE' hVB (hD'V root' hrootD') hr'
    intro F hF P hFP
    obtain ⟨x,hxF⟩ := (hV F).mp hF
    classical
    by_cases hxD : M.mem x D
    · have hxF' := source_old x F hxF hxD
      exact hD'V P (hD'.2 F (hf.1.1.output_mem_of_pairMember hxF') P
        ((hE' F P).mp hFP).2.1 (parent_subset I ((hE' F P).mp hFP).2.2))
    · obtain ⟨Q,W,hQW,hxQ,hFW,_⟩ := newfields x F hxF hxD
      have eq := path_parent_unique I Z ((hE' F P).mp hFP).2.2 ((hE' F W).mp hFW).2.2
      subst W
      exact (hV P).mpr ⟨Q,hQW⟩
  have match' : ∀ x y, M.PairMember I x y g → Match_d I ω tg tb eps x y := by
    intro x y hxy
    classical
    by_cases hx : M.mem x D
    · exact match_weaken I ((hK.mem heta).transitive eps heps) (hmatch x y (source_old x y hxy hx))
    · obtain ⟨_,_,_,_,_,h⟩ := newfields x y hxy hx
      exact h
  exact ⟨U,V,g,⟨gb,hU,hVC,hUc,cv,extend root root' hroot,iso,match'⟩,hU₀U,extend⟩


theorem partial_inverse (Z : M.Models ZF) {ω tg tb eta A E B E' root root' D D' f : M.Domain}
    (hp : Partial_d I ω tg tb eta A E B E' root root' D D' f) :
    ∃ g, Partial_d I ω tg tb eta B E' A E root' root D' D g ∧
      ∀ x y, M.PairMember I x y f ↔ M.PairMember I y x g := by
  obtain ⟨hf,hD,hD',hc,hc',hr,hiso,hm⟩ := hp
  obtain ⟨g,hg,hread⟩ := ZF.exists_inverseBijectionWithPairs Z I hf
  have read x y : M.PairMember I x y f ↔ M.PairMember I y x g := (hread y x).symm
  refine ⟨g,⟨hg,hD',hD,hc',hc,(read root root').mp hr,?_,?_⟩,read⟩
  · intro x y u v hxu hyv
    exact (hiso u v x y ((read u x).mpr hxu) ((read v y).mpr hyv)).symm
  · intro x y hxy
    exact match_symm I (hm y x ((read y x).mpr hxy))

theorem parent_irrefl (Z : M.Models ZF) {ω F : M.Domain} : ¬ Parent_d I ω F F := by
  rintro ⟨a,n,m,h⟩
  have e := h.source.2.2.2.eq Z.1 h.prefix_sequence.2.2.2
  subst n
  exact KP.mem_irrefl_d (ZF.modelsKP Z) m h.length_successor.predecessor_mem

theorem singleton_countable (Z : M.Models ZF) {ω D a : M.Domain}
    (hw : M.IsOmega ω) (hD : ∀ x, M.mem x D ↔ x=a) : Countable_d I ω D := by
  obtainₛ z,hz := ⟪∅[M]⟫
  have hfin := ZF.finite_insert_l I Z hw (ZF.finite_empty_l I Z hw hz)
    (fun x => (hD x).trans (or_iff_right (hz x)).symm)
  exact ZF.finite_countable_l I Z hw hfin

theorem initial_partial (Z : M.Models ZF) {ω K C T tg tb eta z e e' A E B E' root root' : M.Domain}
    (hw : M.IsOmega ω) (hK : M.IsOrdinal K) (heta : M.mem eta K)
    (hA : ∀ F, M.mem F A ↔ Path_d I ω C T z e F)
    (hE : ∀ F P, M.PairMember I F P E ↔ M.mem F A ∧ M.mem P A ∧ Parent_d I ω F P)
    (hB : ∀ F, M.mem F B ↔ Path_d I ω C T z e' F)
    (hE' : ∀ F P, M.PairMember I F P E' ↔ M.mem F B ∧ M.mem P B ∧ Parent_d I ω F P)
    (hroot : M.mem root A) (hr : ∀ i a, M.PairMember I i a root ↔ i=z ∧ a=e)
    (hroot' : M.mem root' B) (hr' : ∀ i a, M.PairMember I i a root' ↔ i=z ∧ a=e')
    (hg : NodeLabel_d I ω tg root eta z) (hb : BadNode_d I ω tb root') :
    ∃ D D' f, Partial_d I ω tg tb eta A E B E' root root' D D' f := by
  obtainₛ D,hD := ⟪{root}⟫
  obtainₛ D',hD' := ⟪{root'}⟫
  obtainₛ f,hf,hread := ⟪x∈D ↦ y∈D' | y=root'⟫ using I
  have hrootPair := (hread root root').mpr ⟨(hD root).mpr rfl,rfl⟩
  have hbij : M.IsSetBijectionFromTo I f D D' :=
    ⟨⟨hf,fun x y a hx hy => ((hD x).mp (hf.input_mem_of_pairMember hx)).trans
      ((hD y).mp (hf.input_mem_of_pairMember hy)).symm⟩,fun y hy => by
        have eq := (hD' y).mp hy
        subst y
        exact ⟨root,(hD root).mpr rfl,hrootPair⟩⟩
  have anc : AncClosed_d A D := by
    refine ⟨fun F hF => ((hD F).mp hF).symm ▸ hroot,?_⟩
    intro F hF P hP hPF
    have eq := (hD F).mp hF
    subst F
    exact (hD P).mpr (Z.1.eq_of_same_members P root (fun x => ⟨hPF x,
      root_prefix I ((hA P).mp hP) ((hA root).mp hroot) hr x⟩))
  have anc' : AncClosed_d B D' := by
    refine ⟨fun F hF => ((hD' F).mp hF).symm ▸ hroot',?_⟩
    intro F hF P hP hPF
    have eq := (hD' F).mp hF
    subst F
    exact (hD' P).mpr (Z.1.eq_of_same_members P root' (fun x => ⟨hPF x,
      root_prefix I ((hB P).mp hP) ((hB root').mp hroot') hr' x⟩))
  refine ⟨D,D',f,hbij,anc,anc',singleton_countable I Z hw hD,singleton_countable I Z hw hD',
    hrootPair,?_,?_⟩
  · intro x y u v hxu hyv
    have ex := (hD x).mp (hf.input_mem_of_pairMember hxu)
    have ey := (hD y).mp (hf.input_mem_of_pairMember hyv)
    have eu := (hD' u).mp (hf.output_mem_of_pairMember hxu)
    have ev := (hD' v).mp (hf.output_mem_of_pairMember hyv)
    subst x; subst y; subst u; subst v
    exact iff_of_false (fun h => parent_irrefl I Z ((hE root root).mp h).2.2)
      (fun h => parent_irrefl I Z ((hE' root' root').mp h).2.2)
  · intro x y hxy
    have ex := (hD x).mp (hf.input_mem_of_pairMember hxy)
    have ey := (hD' y).mp (hf.output_mem_of_pairMember hxy)
    subst x; subst y
    exact Or.inr ⟨Or.inr ⟨eta,z,hg,hK.wellOrder.linear.irrefl eta heta⟩,Or.inl hb⟩

/-- All universes, edge sets, roots and maps in this system are internal
model objects. The conditions are proven by the explicit path construction. -/
structure BuiltPair (ω K lam delta : M.Domain) where
  A : M.Domain
  E : M.Domain
  B : M.Domain
  E' : M.Domain
  tg : M.Domain
  tb : M.Domain
  root : M.Domain
  root' : M.Domain
  relA : M.IsSetRelationOn I E A
  relB : M.IsSetRelationOn I E' B
  good : WF_d I A E
  bad : ¬ WF_d I B E'
  initial : ∃ D D' f, Partial_d I ω tg tb delta A E B E' root root' D D' f
  forth : ∀ eta eps D D' f U, M.mem eta K → M.mem eps eta →
    Partial_d I ω tg tb eta A E B E' root root' D D' f →
    M.MemberSubset U A → Countable_d I ω U →
    ∃ Dnew Dnew' g, Partial_d I ω tg tb eps A E B E' root root' Dnew Dnew' g ∧
      M.MemberSubset U Dnew ∧ (∀ x y, M.PairMember I x y f → M.PairMember I x y g)
  back : ∀ eta eps D D' f U, M.mem eta K → M.mem eps eta →
    Partial_d I ω tg tb eta A E B E' root root' D D' f →
    M.MemberSubset U B → Countable_d I ω U →
    ∃ Dnew Dnew' g, Partial_d I ω tg tb eps A E B E' root root' Dnew Dnew' g ∧
      M.MemberSubset U Dnew' ∧ (∀ x y, M.PairMember I x y f → M.PairMember I x y g)

theorem build_pair (Z : M.Models ZF) {ω K lam delta : M.Domain}
    (hw : M.IsOmega ω) (hNoDC : ¬ Dc_d I ω)
    (hK : M.IsOrdinal K) (hKs : M.SuccessorOf K delta) (hlam : M.IsHartogsNumber I lam ω) :
    Nonempty (BuiltPair I ω K lam delta) := by
  obtain ⟨X,R,x₀,hx,hserial,hNo⟩ := not_dc_witness I hNoDC
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  obtain ⟨o,ho,how⟩ := hw.1.2 z hzw
  have hne : z≠o := fun e => hz z (e.symm ▸ ho.predecessor_mem)
  have hzl : M.mem z lam := (hlam.2 z (Structure.IsOrdinal.of_no_members hz)).mpr
    (ZF.exists_inclusionInjection Z I (fun i hi => False.elim (hz i hi)))
  obtain ⟨eg,hg⟩ := good_exists I z delta z z
  obtain ⟨eb,hb⟩ := I.total o x₀
  obtain ⟨C,hC⟩ := state_space I Z K lam X z o
  obtain ⟨T,hT⟩ := state_relation I Z delta C R z o
  obtain ⟨A,E,hA,hE,hRel⟩ := path_space I Z hw (C:=C) (R:=T) (z:=z) (e:=eg)
  obtain ⟨B,E',hB,hE',hRel'⟩ := path_space I Z hw (C:=C) (R:=T) (z:=z) (e:=eb)
  have hegC := (hC eg).mpr (Or.inl ⟨delta,hKs.predecessor_mem,z,hzl,z,hzl,hg⟩)
  have hebC := (hC eb).mpr (Or.inr ⟨x₀,hx,hb⟩)
  obtain ⟨root,hroot,hgLast,hr⟩ := path_root I Z hw hz hegC (R:=T)
  obtain ⟨root',hroot',hbLast,hr'⟩ := path_root I Z hw hz hebC (R:=T)
  have hrootA := (hA root).mpr hroot
  have hrootB := (hB root').mpr hroot'
  have hWF := good_tree_wf I Z hw hz hne hK hlam.1 hC hT hA hE ⟨delta,z,z,hg⟩
  have hNWF := bad_tree_not_wf I Z hw hz hne hC hT hB hE' hx hb hserial
  have hNoA := wf_no_desc I Z hw hWF
  have hNoB := bad_tree_no_desc I Z hw hz hne hK hlam.1 hC hT hB hE' hb hNo
  refine ⟨⟨A,E,B,E',z,o,root,root',hRel,hRel',hWF,hNWF,?_,?_,?_⟩⟩
  · exact initial_partial I Z hw hK hKs.predecessor_mem hA hE hB hE' hrootA hr hrootB hr'
      ⟨eg,z,hgLast,hg⟩ ⟨eb,x₀,hbLast,hb⟩
  · intro eta eps D D' f U heta heps hf hu hc
    exact extend_partial I Z hw hz hne hK hKs hlam hC hT hA hE hB hE' hr hr' hNoA heta heps hf hu hc
  · intro eta eps D D' f U heta heps hf hu hc
    obtain ⟨g,hg,hread⟩ := partial_inverse I Z hf
    obtain ⟨V,W,j,hj,hUV,hex⟩ := extend_partial I Z hw hz hne hK hKs hlam hC hT hB hE' hA hE hr' hr
      hNoB heta heps hg hu hc
    obtain ⟨k,hk,hread'⟩ := partial_inverse I Z hj
    exact ⟨W,V,k,hk,hUV,fun x y hxy => (hread' y x).mp (hex y x ((hread x y).mp hxy))⟩


/-! A genuinely internal presentation of infinitary syntax. A node is an
actual tagged set code; the pool contains its immediate subformulas and a
rank graph into K. Assignments are actual functions on a set of variables.
The formula induction below is itself carried out along the model's ranks. -/

set_predicate UnaryCode_d / unarycode_m (tag p x) in M using I :=
  ⟪OrderedPairConvention.Interpretation.satisfies_code_iff(p,tag,x)⟫
set_predicate BinaryCode_d / binarycode_m (tag p x y) in M using I :=
  ⟪∃ q, OrderedPairConvention.Interpretation.satisfies_code_iff(q,x,y) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p,tag,q)⟫
set_predicate ChildBelow_d / childbelow_m (N rk i q) in M using I :=
  ⟪q∈N ∧ ∃ j∈i, Formula.satisfies_orderedPairMem_iff(q,j,rk)⟫

set_predicate Syntax_d / syntax_m (ω V N K rk te tr tn tc tx) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(rk,N,K) ∧ ∀ p∈N, ∀ i,
    Formula.satisfies_orderedPairMem_iff(p,i,rk) →
    ((∀ x y, BinaryCode_d(te,p,x,y) → x∈V ∧ y∈V) ∧
     (∀ x y, BinaryCode_d(tr,p,x,y) → x∈V ∧ y∈V) ∧
     (∀ q, UnaryCode_d(tn,p,q) → ChildBelow_d(N,rk,i,q)) ∧
     (∀ U, UnaryCode_d(tc,p,U) → Countable_d(ω,U) ∧ ∀ q∈U, ChildBelow_d(N,rk,i,q)) ∧
     (∀ W q, BinaryCode_d(tx,p,W,q) → W⊆V ∧ Countable_d(ω,W) ∧ ChildBelow_d(N,rk,i,q)) ∧
     ((∃ x y, BinaryCode_d(te,p,x,y)) ∨ (∃ x y, BinaryCode_d(tr,p,x,y)) ∨
      (∃ q, UnaryCode_d(tn,p,q)) ∨ (∃ U, UnaryCode_d(tc,p,U)) ∨
      (∃ W q, BinaryCode_d(tx,p,W,q))))⟫

set_predicate Agree_d / agree_m (V W a b) in M using I,hE :=
  ⟪∀ x∈V, x∉W → ∀ u v, Formula.satisfies_orderedPairMem_iff(x,u,a) →
    Formula.satisfies_orderedPairMem_iff(x,v,b) → Formula.satisfies_extensionalEq_iff_eq(u,v)⟫

set_predicate Eval_d / eval_m (V E As T te tr tn tc tx p a) in M using I :=
  ⟪(∃ x y u, BinaryCode_d(te,p,x,y) ∧ Formula.satisfies_orderedPairMem_iff(x,u,a) ∧
       Formula.satisfies_orderedPairMem_iff(y,u,a)) ∨
    (∃ x y u v, BinaryCode_d(tr,p,x,y) ∧ Formula.satisfies_orderedPairMem_iff(x,u,a) ∧
       Formula.satisfies_orderedPairMem_iff(y,v,a) ∧ Formula.satisfies_orderedPairMem_iff(u,v,E)) ∨
    (∃ q, UnaryCode_d(tn,p,q) ∧ ¬ Formula.satisfies_orderedPairMem_iff(q,a,T)) ∨
    (∃ U, UnaryCode_d(tc,p,U) ∧ ∀ q∈U, Formula.satisfies_orderedPairMem_iff(q,a,T)) ∨
    (∃ W q, BinaryCode_d(tx,p,W,q) ∧ ∃ b∈As, Agree_d(V,W,a,b) ∧ Formula.satisfies_orderedPairMem_iff(q,b,T))⟫

set_predicate Truth_d / truth_m (V N E As T te tr tn tc tx) in M using I :=
  ⟪∀ p∈N, ∀ a∈As, Formula.satisfies_orderedPairMem_iff(p,a,T) ↔ Eval_d(V,E,As,T,te,tr,tn,tc,tx,p,a)⟫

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

set_predicate TruthStep_d / truthstep_m (V N E As K rk te tr tn tc tx H U) in M using I :=
  ⟪∃ i∈K, Formula.satisfies_isDomain_iff(i,H) ∧ ∃ T, PriorTable_d(H,T) ∧
    ∀ c, c∈U ↔ ∃ p∈N, ∃ a∈As, OrderedPairConvention.Interpretation.satisfies_code_iff(c,p,a) ∧
      Formula.satisfies_orderedPairMem_iff(p,i,rk) ∧ Eval_d(V,E,As,T,te,tr,tn,tc,tx,p,a)⟫

theorem truthstep_exists_unique (Z : M.Models ZF)
    {V N E As K rk te tr tn tc tx H D P : M.Domain}
    (hP : M.IsCartesianProduct I P N As) (hD : M.IsPowerSetOf D P)
    (hH : M.IsSequenceInBelow I H K D) :
    ∃ U, M.mem U D ∧ TruthStep_d I V N E As K rk te tr tn tc tx H U ∧
      ∀ U', TruthStep_d I V N E As K rk te tr tn tc tx H U' → U'=U := by
  obtain ⟨_,i,hi,_,hH⟩ := hH
  obtain ⟨T,hT⟩ := prior_table_exists I Z hH
  obtainₛ U,hU := ⟪c∈P | ∃ p∈N, ∃ a∈As, OrderedPairConvention.Interpretation.satisfies_code_iff(c,p,a) ∧
    Formula.satisfies_orderedPairMem_iff(p,i,rk) ∧ Eval_d(V,E,As,T,te,tr,tn,tc,tx,p,a)⟫ using I
  have hu c : M.mem c U ↔ ∃ p, M.mem p N ∧ ∃ a, M.mem a As ∧ I.Codes c p a ∧
      M.PairMember I p i rk ∧ Eval_d I V E As T te tr tn tc tx p a :=
    (hU c).trans ⟨And.right,fun ⟨p,hp,a,ha,hca,hpi,hev⟩ =>
      ⟨(hP c).mpr ⟨p,hp,a,ha,hca⟩,p,hp,a,ha,hca,hpi,hev⟩⟩
  refine ⟨U,(hD U).mpr (fun c hc => ((hU c).mp hc).1),⟨i,hi,hH.2.1,T,hT,hu⟩,?_⟩
  rintro U' ⟨j,hj,hdom,T',hT',hU'⟩
  have eq := hdom.eq Z.1 hH.2.1
  subst j
  have eq := Z.1.eq_of_same_members T' T (fun p => (hT' p).trans (hT p).symm)
  subst T'
  exact Z.1.eq_of_same_members U' U (fun c => (hU' c).trans (hu c).symm)

theorem truth_run (Z : M.Models ZF) {V N E As K rk te tr tn tc tx : M.Domain}
    (hK : M.IsOrdinal K) :
    ∃ D H, M.IsSetFunctionFromTo I H K D ∧
      ∀ i, M.mem i K → ∀ U, M.PairMember I i U H →
        ∃ F, M.IsRestrictionOf I F H i ∧ TruthStep_d I V N E As K rk te tr tn tc tx F U := by
  obtainₛ P,hP := ⟪N × As⟫ using I
  obtainₛ D,hD := ⟪𝒫(P)⟫
  let φ : BinarySchema 11 := {code := closedₛ (truthstep_m (𝒞:=𝒞)
    (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7)
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := ((((((((((⟨fun _ => V,fun _ => V⟩ : Env M 1).push N).push E).push As).push K).push rk).push te).push tr).push tn).push tc).push tx
  have sat H U : φ.denote ρ H U ↔ TruthStep_d I V N E As K rk te tr tn tc tx H U := readₛ truthstep_sat_l I Z.1 ..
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

theorem truth_stage_pairs {V N E As rk te tr tn tc tx i T U : M.Domain}
    (h : ∀ c, M.mem c U ↔ ∃ p, M.mem p N ∧ ∃ a, M.mem a As ∧ I.Codes c p a ∧
      M.PairMember I p i rk ∧ Eval_d I V E As T te tr tn tc tx p a) :
    ∀ p a, M.PairMember I p a U ↔ M.mem p N ∧ M.mem a As ∧ M.PairMember I p i rk ∧
      Eval_d I V E As T te tr tn tc tx p a := by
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

theorem truth_run_stage (Z : M.Models ZF) {V N E As K rk te tr tn tc tx D H i U : M.Domain}
    (hK : M.IsOrdinal K) (hH : M.IsSetFunctionFromTo I H K D)
    (run : ∀ i, M.mem i K → ∀ U, M.PairMember I i U H →
      ∃ F, M.IsRestrictionOf I F H i ∧ TruthStep_d I V N E As K rk te tr tn tc tx F U)
    (hiU : M.PairMember I i U H) :
    ∃ F T, M.IsRestrictionOf I F H i ∧ PriorTable_d I F T ∧
      ∀ p a, M.PairMember I p a U ↔ M.mem p N ∧ M.mem a As ∧ M.PairMember I p i rk ∧
        Eval_d I V E As T te tr tn tc tx p a := by
  have hi := hH.input_mem_of_pairMember hiU
  obtain ⟨F,hF,j,hj,hdom,T,hT,hU⟩ := run i hi U hiU
  have hF' := hF.isSetFunctionFromTo hH (hK.transitive i hi)
  have eq := hdom.eq Z.1 hF'.2.1
  subst j
  exact ⟨F,T,hF,hT,truth_stage_pairs I hU⟩

theorem earlier_truth_iff (Z : M.Models ZF) {V N E As K rk te tr tn tc tx D H i F T S q b j : M.Domain}
    (hK : M.IsOrdinal K) (hRk : M.IsSetFunction I rk)
    (hH : M.IsSetFunctionFromTo I H K D)
    (run : ∀ i, M.mem i K → ∀ U, M.PairMember I i U H →
      ∃ G, M.IsRestrictionOf I G H i ∧ TruthStep_d I V N E As K rk te tr tn tc tx G U)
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

theorem eval_congr {V E As T S te tr tn tc tx p a : M.Domain}
    (hneg : ∀ q, UnaryCode_d I tn p q → (M.PairMember I q a T ↔ M.PairMember I q a S))
    (hconj : ∀ U q, UnaryCode_d I tc p U → M.mem q U → (M.PairMember I q a T ↔ M.PairMember I q a S))
    (hex : ∀ W q b, BinaryCode_d I tx p W q → M.mem b As → (M.PairMember I q b T ↔ M.PairMember I q b S)) :
    Eval_d I V E As T te tr tn tc tx p a ↔ Eval_d I V E As S te tr tn tc tx p a := by
  refine ⟨?_,?_⟩
  · rintro (h|h|⟨q,hpq,hq⟩|⟨U,hU,hall⟩|⟨W,q,hq,b,hb,hagree,hqb⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨q,hpq,fun h => hq ((hneg q hpq).mpr h)⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨U,hU,fun q hq => (hconj U q hU hq).mp (hall q hq)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨W,q,hq,b,hb,hagree,(hex W q b hq hb).mp hqb⟩)))
  · rintro (h|h|⟨q,hpq,hq⟩|⟨U,hU,hall⟩|⟨W,q,hq,b,hb,hagree,hqb⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨q,hpq,fun h => hq ((hneg q hpq).mp h)⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨U,hU,fun q hq => (hconj U q hU hq).mpr (hall q hq)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨W,q,hq,b,hb,hagree,(hex W q b hq hb).mpr hqb⟩)))

/-- The actual Tarski table exists by ZF transfinite recursion over the
model's formula ranks. No external recursively-defined truth predicate is
substituted for the internal semantics. -/
theorem truth_exists (Z : M.Models ZF) {ω V N E As K rk te tr tn tc tx : M.Domain}
    (hK : M.IsOrdinal K) (hSyn : Syntax_d I ω V N K rk te tr tn tc tx) :
    ∃ S, Truth_d I V N E As S te tr tn tc tx := by
  obtain ⟨D,H,hH,run⟩ := truth_run I Z (V:=V) (N:=N) (E:=E) (As:=As)
    (rk:=rk) (te:=te) (tr:=tr) (tn:=tn) (tc:=tc) (tx:=tx) hK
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
  · apply (eval_congr I (T:=T) (S:=S) (p:=p) (a:=a) ?_ ?_ ?_).mp h.2.2.2
    · intro q hq
      obtain ⟨_,j,hji,hqj⟩ := hdata.2.2.1 q hq
      exact earlier_truth_iff I Z hK hSyn.1.1 hH run hF hT hS hqj hji
    · intro U q hu hq
      obtain ⟨_,j,hji,hqj⟩ := (hdata.2.2.2.1 U hu).2 q hq
      exact earlier_truth_iff I Z hK hSyn.1.1 hH run hF hT hS hqj hji
    · intro W q b hq hb
      obtain ⟨_,j,hji,hqj⟩ := (hdata.2.2.2.2.1 W q hq).2.2
      exact earlier_truth_iff I Z hK hSyn.1.1 hH run hF hT hS hqj hji
  · apply (eval_congr I (T:=T) (S:=S) (p:=p) (a:=a) ?_ ?_ ?_).mpr h
    · intro q hq
      obtain ⟨_,j,hji,hqj⟩ := hdata.2.2.1 q hq
      exact earlier_truth_iff I Z hK hSyn.1.1 hH run hF hT hS hqj hji
    · intro U q hu hq
      obtain ⟨_,j,hji,hqj⟩ := (hdata.2.2.2.1 U hu).2 q hq
      exact earlier_truth_iff I Z hK hSyn.1.1 hH run hF hT hS hqj hji
    · intro W q b hq hb
      obtain ⟨_,j,hji,hqj⟩ := (hdata.2.2.2.2.1 W q hq).2.2
      exact earlier_truth_iff I Z hK hSyn.1.1 hH run hF hT hS hqj hji


set_predicate Matched_d / matched_m (f a b) in M using I :=
  ⟪∀ x u v, Formula.satisfies_orderedPairMem_iff(x,u,a) →
    Formula.satisfies_orderedPairMem_iff(x,v,b) → Formula.satisfies_orderedPairMem_iff(u,v,f)⟫

theorem matched_inverse {a b f g : M.Domain}
    (h : Matched_d I f a b) (hr : ∀ x y, M.PairMember I x y f ↔ M.PairMember I y x g) :
    Matched_d I g b a := fun x u v hu hv => (hr v u).mp (h x v u hv hu)

theorem matched_extend {a b f g : M.Domain} (h : Matched_d I f a b)
    (he : ∀ x y, M.PairMember I x y f → M.PairMember I x y g) :
    Matched_d I g a b := fun x u v hu hv => he u v (h x u v hu hv)

theorem partial_weaken {ω tg tb eta eps A E B E' root root' D D' f : M.Domain}
    (hsub : M.MemberSubset eps eta)
    (hp : Partial_d I ω tg tb eta A E B E' root root' D D' f) :
    Partial_d I ω tg tb eps A E B E' root root' D D' f := by
  obtain ⟨hf,hD,hD',hc,hc',hr,hiso,hm⟩ := hp
  exact ⟨hf,hD,hD',hc,hc',hr,hiso,fun x y hxy => match_weaken I hsub (hm x y hxy)⟩

/-- Transport a block witness along the extension of the partial map.
Only the actual values on the countable block have to be newly included. -/
theorem transport_block (Z : M.Models ZF)
    {ω tg tb eta A E B E' root root' f V W As Bs a b a' : M.Domain}
    (hw : M.IsOmega ω) (hAs : M.IsFunctionSpace I As V A) (hBs : M.IsFunctionSpace I Bs V B)
    (ha : M.mem a As) (hb : M.mem b Bs) (ha' : M.mem a' As)
    (hW : M.MemberSubset W V) (hWc : Countable_d I ω W)
    (hag : Agree_d I V W a a') (hm : Matched_d I f a b)
    (extend : ∀ U, M.MemberSubset U A → Countable_d I ω U →
      ∃ U' V' g, Partial_d I ω tg tb eta A E B E' root root' U' V' g ∧
        M.MemberSubset U U' ∧ (∀ x y, M.PairMember I x y f → M.PairMember I x y g)) :
    ∃ U' V' g b', Partial_d I ω tg tb eta A E B E' root root' U' V' g ∧
      M.mem b' Bs ∧ Agree_d I V W b b' ∧ Matched_d I g a' b' := by
  have hfa := (hAs a).mp ha
  have hfb := (hBs b).mp hb
  have hfa' := (hAs a').mp ha'
  obtain ⟨F,hF⟩ := ZF.exists_restriction Z I a' W
  have hf := hF.isSetFunctionFromTo hfa' hW
  obtain ⟨U,hU⟩ := ZF.exists_range_of_setFunction Z I hf.1 hf.2.1
  have hUA : M.MemberSubset U A := fun u hu => by
    obtain ⟨x,hxu⟩ := (hU u).mp hu
    exact hf.output_mem_of_pairMember hxu
  obtain ⟨U',V',g,hg,hUU,hex⟩ := extend U hUA (countable_range I Z hw hWc hf hU)
  have gfn := hg.1.1.1
  have hval x u (hx : M.mem x V) (hxu : M.PairMember I x u a') : M.mem u U' := by
    classical
    by_cases hxW : M.mem x W
    · exact hUU u ((hU u).mpr ⟨x,(hF.2 x u).mpr ⟨hxW,hxu⟩⟩)
    · obtain ⟨v,hv,hxv⟩ := hfa.2.2 x hx
      obtain ⟨q,hq,hxq⟩ := hfb.2.2 x hx
      have eq := hag x hx hxW v u hxv hxu
      subst v
      exact gfn.input_mem_of_pairMember (hex u q (hm x u q hxv hxq))
  obtainₛ b',hb',hread := ⟪x∈V ↦ y∈B | ∃ u, Formula.satisfies_orderedPairMem_iff(x,u,a') ∧
    Formula.satisfies_orderedPairMem_iff(u,y,g)⟫ using I
  case total =>
    intro x hx
    obtain ⟨u,hu,hxu⟩ := hfa'.2.2 x hx
    obtain ⟨y,hy,huy⟩ := gfn.2.2 u (hval x u hx hxu)
    exact ⟨y,u,hxu,huy⟩
  case unique =>
    rintro x _ y y' ⟨u,hxu,huy⟩ ⟨u',hxu',hu'y'⟩
    have eq := hfa'.1.2 x u u' hxu hxu'
    subst u'
    exact gfn.1.2 u y y' huy hu'y'
  case bound =>
    rintro x y _ ⟨u,hxu,huy⟩
    exact hg.2.2.1.1 y (gfn.output_mem_of_pairMember huy)
  refine ⟨U',V',g,b',hg,(hBs b').mpr hb',?_,?_⟩
  · intro x hx hxW y y' hxy hxy'
    obtain ⟨u,hu,hxu⟩ := hfa.2.2 x hx
    obtain ⟨_,u',hxu',hu'y'⟩ := (hread x y').mp hxy'
    have eq := hag x hx hxW u u' hxu hxu'
    subst u'
    exact gfn.1.2 u y y' (hex u y (hm x u y hxu hxy)) hu'y'
  · intro x u y hxu hxy
    obtain ⟨_,u',hxu',hu'y⟩ := (hread x y).mp hxy
    have eq := hfa'.1.2 x u' u hxu' hxu
    exact eq ▸ hu'y

/-- One direction of the Tarski induction step, parameterized by the already
proved lower-rank equivalence and the model-internal extension property. -/
theorem eval_transfer_forward (Z : M.Models ZF)
    {ω V N K rk te tr tn tc tx p i tg tb A E B E' root root' D D' f As Bs T S a b : M.Domain}
    (hw : M.IsOmega ω) (hK : M.IsOrdinal K) (hi : M.mem i K)
    (hSyn : Syntax_d I ω V N K rk te tr tn tc tx)
    (hp : M.mem p N) (hpi : M.PairMember I p i rk)
    (hPart : Partial_d I ω tg tb i A E B E' root root' D D' f)
    (hAs : M.IsFunctionSpace I As V A) (hBs : M.IsFunctionSpace I Bs V B)
    (ha : M.mem a As) (hb : M.mem b Bs) (hm : Matched_d I f a b)
    (hIH : ∀ j, M.mem j i → ∀ q, M.mem q N → M.PairMember I q j rk →
      ∀ U U' g, Partial_d I ω tg tb j A E B E' root root' U U' g →
      ∀ c c', M.mem c As → M.mem c' Bs → Matched_d I g c c' →
        (M.PairMember I q c T ↔ M.PairMember I q c' S))
    (hForth : ∀ j, M.mem j i → ∀ U, M.MemberSubset U A → Countable_d I ω U →
      ∃ U' V' g, Partial_d I ω tg tb j A E B E' root root' U' V' g ∧
        M.MemberSubset U U' ∧ (∀ x y, M.PairMember I x y f → M.PairMember I x y g)) :
    Eval_d I V E As T te tr tn tc tx p a → Eval_d I V E' Bs S te tr tn tc tx p b := by
  have hData := hSyn.2 p hp i hpi
  have hf := hPart.1.1.1
  have hiso := hPart.2.2.2.2.2.2.1
  have hfa := (hAs a).mp ha
  have hfb := (hBs b).mp hb
  rintro (⟨x,y,u,hcode,hxu,hyu⟩|⟨x,y,u,v,hcode,hxu,hyv,huv⟩|
      ⟨q,hcode,hnot⟩|⟨U,hcode,hall⟩|⟨W,q,hcode,a',ha',hag,hqa'⟩)
  · obtain ⟨vx,hvx,hxv⟩ := hfb.2.2 x ((hData.1 x y hcode).1)
    obtain ⟨vy,hvy,hyv⟩ := hfb.2.2 y ((hData.1 x y hcode).2)
    have e := hf.1.2 u vx vy (hm x u vx hxu hxv) (hm y u vy hyu hyv)
    subst vy
    exact Or.inl ⟨x,y,vx,hcode,hxv,hyv⟩
  · obtain ⟨vx,hvx,hxv⟩ := hfb.2.2 x ((hData.2.1 x y hcode).1)
    obtain ⟨vy,hvy,hyv'⟩ := hfb.2.2 y ((hData.2.1 x y hcode).2)
    exact Or.inr (Or.inl ⟨x,y,vx,vy,hcode,hxv,hyv',(hiso u v vx vy (hm x u vx hxu hxv) (hm y v vy hyv hyv')).mp huv⟩)
  · obtain ⟨hq,j,hji,hqj⟩ := hData.2.2.1 q hcode
    have equiv := hIH j hji q hq hqj D D' f
      (partial_weaken I ((hK.mem hi).transitive j hji) hPart) a b ha hb hm
    exact Or.inr (Or.inr (Or.inl ⟨q,hcode,fun h => hnot (equiv.mpr h)⟩))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨U,hcode,?_⟩)))
    intro q hqU
    obtain ⟨hq,j,hji,hqj⟩ := (hData.2.2.2.1 U hcode).2 q hqU
    exact (hIH j hji q hq hqj D D' f (partial_weaken I ((hK.mem hi).transitive j hji) hPart)
      a b ha hb hm).mp (hall q hqU)
  · obtain ⟨hW,hWc,hq,j,hji,hqj⟩ := hData.2.2.2.2.1 W q hcode
    obtain ⟨U',V',g,b',hg,hb',hagree',hm'⟩ := transport_block I Z hw hAs hBs ha hb ha' hW hWc hag hm
      (hForth j hji)
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨W,q,hcode,b',hb',hagree',
      (hIH j hji q hq hqj U' V' g hg a' b' ha' hb' hm').mp hqa'⟩)))

set_predicate TransferAt_d / transferat_m (ω V N rk tg tb A E B E' root root' As Bs T S i) in M using I,hE :=
  ⟪∀ p∈N, Formula.satisfies_orderedPairMem_iff(p,i,rk) →
    ∀ D D' f, Partial_d(ω,tg,tb,i,A,E,B,E',root,root',D,D',f) →
      ∀ a∈As, ∀ b∈Bs, Matched_d(f,a,b) →
        (Formula.satisfies_orderedPairMem_iff(p,a,T) ↔ Formula.satisfies_orderedPairMem_iff(p,b,S))⟫

theorem truth_transfer (Z : M.Models ZF)
    {ω V N K rk te tr tn tc tx A E B E' tg tb root root' As Bs T S : M.Domain}
    (hw : M.IsOmega ω) (hK : M.IsOrdinal K)
    (hSyn : Syntax_d I ω V N K rk te tr tn tc tx)
    (hAs : M.IsFunctionSpace I As V A) (hBs : M.IsFunctionSpace I Bs V B)
    (hT : Truth_d I V N E As T te tr tn tc tx) (hS : Truth_d I V N E' Bs S te tr tn tc tx)
    (hForth : ∀ eta eps D D' f U, M.mem eta K → M.mem eps eta →
      Partial_d I ω tg tb eta A E B E' root root' D D' f →
      M.MemberSubset U A → Countable_d I ω U →
      ∃ Dnew Dnew' g, Partial_d I ω tg tb eps A E B E' root root' Dnew Dnew' g ∧
        M.MemberSubset U Dnew ∧ (∀ x y, M.PairMember I x y f → M.PairMember I x y g))
    (hBack : ∀ eta eps D D' f U, M.mem eta K → M.mem eps eta →
      Partial_d I ω tg tb eta A E B E' root root' D D' f →
      M.MemberSubset U B → Countable_d I ω U →
      ∃ Dnew Dnew' g, Partial_d I ω tg tb eps A E B E' root root' Dnew Dnew' g ∧
        M.MemberSubset U Dnew' ∧ (∀ x y, M.PairMember I x y f → M.PairMember I x y g)) :
    ∀ i, M.mem i K → TransferAt_d I ω V N rk tg tb A E B E' root root' As Bs T S i := by
  classical
  obtainₛ L,hL := ⟪i∈K | ¬ TransferAt_d(ω,V,N,rk,tg,tb,A,E,B,E',root,root',As,Bs,T,S,i)⟫ using I
  intro i hi
  apply Classical.byContradiction
  intro hno
  have hsub : M.MemberSubset L K := fun j hj => ((hL j).mp hj).1
  obtain ⟨k,hk,hleast⟩ := hK.least_eq_l Z.1 hsub ⟨i,(hL i).mpr ⟨hi,hno⟩⟩
  have hkK := hsub k hk
  have ih : ∀ j, M.mem j k → TransferAt_d I ω V N rk tg tb A E B E' root root' As Bs T S j := by
    intro j hj
    apply Classical.byContradiction
    intro hn
    have hjL := (hL j).mpr ⟨hK.transitive k hkK j hj,hn⟩
    obtain (e|lt) := hleast j hjL
    · exact hK.wellOrder.linear.irrefl k hkK (e ▸ hj)
    · exact hK.wellOrder.linear.irrefl k hkK (hK.wellOrder.linear.trans k hkK j (hK.transitive k hkK j hj) k hkK lt hj)
  apply ((hL k).mp hk).2
  intro p hp hpk D D' f hf a ha b hb hm
  refine (hT p hp a ha).trans ((?_ : Eval_d I V E As T te tr tn tc tx p a ↔ Eval_d I V E' Bs S te tr tn tc tx p b).trans
    (hS p hp b hb).symm)
  constructor
  · exact eval_transfer_forward I Z hw hK hkK hSyn hp hpk hf hAs hBs ha hb hm
      (fun j hj q hq hqj U U' g hg c c' hc hc' hmc => ih j hj q hq hqj U U' g hg c hc c' hc' hmc)
      (fun j hj U hU hc => hForth k j D D' f U hkK hj hf hU hc)
  · obtain ⟨inv,hinv,hr⟩ := partial_inverse I Z hf
    apply eval_transfer_forward I Z hw hK hkK hSyn hp hpk hinv hBs hAs hb ha (matched_inverse I hm hr)
    · intro j hj q hq hqj U U' g hg c c' hc hc' hmc
      obtain ⟨g',hg',hr'⟩ := partial_inverse I Z hg
      exact (ih j hj q hq hqj U' U g' hg' c' hc' c hc (matched_inverse I hmc hr')).symm
    · intro j hj U hU hc
      obtain ⟨Dnew,Dnew',g,hg,hUU,he⟩ := hBack k j D D' f U hkK hj hf hU hc
      obtain ⟨g',hg',hr'⟩ := partial_inverse I Z hg
      exact ⟨Dnew',Dnew,g',hg',hUU,fun x y h => (hr' y x).mp (he y x ((hr y x).mpr h))⟩

/-- A formula defines genuine well-foundedness if its actual Tarski
truth agrees with the least-element property on every nonempty relational structure.
For a sentence, assignments do not affect truth; the definition only uses
model-owned set functions and model-owned Tarski tables. -/
def DefinesWF (V N p te tr tn tc tx : M.Domain) : Prop :=
  ∀ A E As T, M.IsSetRelationOn I E A → M.IsFunctionSpace I As V A →
    Truth_d I V N E As T te tr tn tc tx → ∀ a, M.mem a As →
      (M.PairMember I p a T ↔ WF_d I A E)

theorem syntax_enlarge {ω V N K K' rk te tr tn tc tx : M.Domain}
    (hsub : M.MemberSubset K K') (hSyn : Syntax_d I ω V N K rk te tr tn tc tx) :
    Syntax_d I ω V N K' rk te tr tn tc tx := by
  refine ⟨⟨hSyn.1.1,hSyn.1.2.1,?_⟩,hSyn.2⟩
  intro p hp
  obtain ⟨i,hi,hpi⟩ := hSyn.1.2.2 p hp
  exact ⟨i,hsub i hi,hpi⟩

/-- DKO Question 3.3 (second question): in any actual ZF model in
which dependent choice fails, no internally coded well-ranked
L_{ω₁ω₁} sentence defines well-foundedness. -/
theorem no_wf_definition_without_dc (Z : M.Models ZF)
    {ω V N K rk te tr tn tc tx p : M.Domain}
    (hw : M.IsOmega ω) (hK : M.IsOrdinal K) (hSyn : Syntax_d I ω V N K rk te tr tn tc tx)
    (hp : M.mem p N) (hNoDC : ¬ Dc_d I ω) :
    ¬ DefinesWF I V N p te tr tn tc tx := by
  intro hdef
  obtain ⟨K',hKs⟩ := KP.exists_successor (ZF.modelsKP Z) K
  have hK' := KP.successor_isOrdinal (ZF.modelsKP Z) hK hKs
  have hKK' : M.MemberSubset K K' := fun i hi => (hKs i).mpr (Or.inl hi)
  have hSyn' := syntax_enlarge I hKK' hSyn
  obtain ⟨lam,hlam⟩ := ZF.exists_hartogsNumber Z I ω
  obtain ⟨P⟩ := build_pair I Z hw hNoDC hK' hKs hlam
  obtain ⟨D,D',f,hf⟩ := P.initial
  have hroot := hf.2.2.2.2.2.1
  have hrootA := hf.2.1.1 P.root (hf.1.1.1.input_mem_of_pairMember hroot)
  have hrootB := hf.2.2.1.1 P.root' (hf.1.1.1.output_mem_of_pairMember hroot)
  let A := P.A
  let E := P.E
  let B := P.B
  let E' := P.E'
  let root := P.root
  let root' := P.root'
  obtain ⟨As,hAs⟩ := ZF.exists_functionSpace Z I V A
  obtain ⟨Bs,hBs⟩ := ZF.exists_functionSpace Z I V B
  obtainₛ a,ha,har := ⟪x∈V ↦ y∈A | y=root⟫ using I
  obtainₛ b,hb,hbr := ⟪x∈V ↦ y∈B | y=root'⟫ using I
  have haAs := (hAs a).mpr ha
  have hbBs := (hBs b).mpr hb
  have hm : Matched_d I f a b := by
    intro x u v hxu hxv
    have eu := ((har x u).mp hxu).2
    have ev := ((hbr x v).mp hxv).2
    subst u; subst v
    exact hroot
  obtain ⟨T,hT⟩ := truth_exists I Z (E:=E) (As:=As) hK' hSyn'
  obtain ⟨S,hS⟩ := truth_exists I Z (E:=E') (As:=Bs) hK' hSyn'
  obtain ⟨j,hj,hpj⟩ := hSyn.1.2.2 p hp
  have hfj := partial_weaken I (hK.transitive j hj) hf
  have eq := truth_transfer I Z hw hK' hSyn' hAs hBs hT hS P.forth P.back j (hKK' j hj)
    p hp hpj D D' f hfj a haAs b hbBs hm
  exact P.bad ((hdef B E' Bs S P.relB hBs hS b hbBs).mp
    (eq.mp ((hdef A E As T P.relA hAs hT a haAs).mpr P.good)))


theorem binary_exists (tag x y : M.Domain) : ∃ p, BinaryCode_d I tag p x y := by
  obtain ⟨q,hq⟩ := I.total x y
  obtain ⟨p,hp⟩ := I.total tag q
  exact ⟨p,q,hq,hp⟩

theorem binary_tag {tag p x y : M.Domain} (h : BinaryCode_d I tag p x y) :
    ∃ q, UnaryCode_d I tag p q := by
  obtain ⟨q,_,hp⟩ := h
  exact ⟨q,hp⟩

theorem binary_injective {tag p x y x' y' : M.Domain} (h : BinaryCode_d I tag p x y)
    (h' : BinaryCode_d I tag p x' y') : x=x' ∧ y=y' := by
  obtain ⟨q,hq,hp⟩ := h
  obtain ⟨q',hq',hp'⟩ := h'
  have e := (I.injective hp hp').2
  subst q'
  exact I.injective hq hq'

theorem binary_unique {tag p p' x y : M.Domain} (h : BinaryCode_d I tag p x y)
    (h' : BinaryCode_d I tag p' x y) : p=p' := by
  obtain ⟨q,hq,hp⟩ := h
  obtain ⟨q',hq',hp'⟩ := h'
  have e := I.unique hq hq'
  subst q'
  exact I.unique hp hp'

theorem binary_unary_tag_eq {tag tag' p x y u : M.Domain} (h : BinaryCode_d I tag p x y)
    (h' : UnaryCode_d I tag' p u) : tag=tag' := by
  obtain ⟨q,_,hq⟩ := h
  exact (I.injective hq h').1

theorem binary_tag_eq {tag tag' p x y u v : M.Domain} (h : BinaryCode_d I tag p x y)
    (h' : BinaryCode_d I tag' p u v) : tag=tag' := by
  obtain ⟨q,hq⟩ := binary_tag I h'
  exact binary_unary_tag_eq I h hq

structure FiveTags (te tr tn tc tx : M.Domain) : Prop where
  re : tr ≠ te
  ne : tn ≠ te
  nr : tn ≠ tr
  ce : tc ≠ te
  cr : tc ≠ tr
  cn : tc ≠ tn
  xe : tx ≠ te
  xr : tx ≠ tr
  xn : tx ≠ tn
  xc : tx ≠ tc

/-- Five consecutive finite ordinals provide pairwise distinct syntax tags. -/
theorem five_tags (Z : M.Models ZF) {ω : M.Domain} (hw : M.IsOmega ω) :
    ∃ tr tc tx tn te, M.mem tr tc ∧ M.mem tr tx ∧ M.mem tr tn ∧ M.mem tr te ∧
      M.mem tc tx ∧ M.mem tc tn ∧ M.mem tc te ∧ M.mem tx tn ∧ M.mem tx te ∧ M.mem tn te ∧
      M.mem te ω ∧ FiveTags te tr tn tc tx := by
  obtain ⟨a,_,ha⟩ := hw.1.1
  obtain ⟨b,hab,hb⟩ := hw.1.2 a ha
  obtain ⟨c,hbc,hc⟩ := hw.1.2 b hb
  obtain ⟨d,hcd,hd⟩ := hw.1.2 c hc
  obtain ⟨e,hde,he⟩ := hw.1.2 d hd
  have H := hw.isOrdinal (ZF.modelsKP Z)
  have ab := hab.predecessor_mem
  have bc := hbc.predecessor_mem
  have cd := hcd.predecessor_mem
  have de := hde.predecessor_mem
  -- Transitivity within each finite ordinal.
  have ac' := (H.mem hc).transitive b bc a ab
  have ad := (H.mem hd).transitive c cd a ac'
  have ae := (H.mem he).transitive d de a ad
  have bd := (H.mem hd).transitive c cd b bc
  have be := (H.mem he).transitive d de b bd
  have ce := (H.mem he).transitive d de c cd
  have ne_of_mem {x y} (hxy : M.mem x y) (hx : M.mem x ω) : x≠y :=
    fun eq => H.wellOrder.linear.irrefl x hx (eq.symm ▸ hxy)
  exact ⟨a,b,c,d,e,ab,ac',ad,ae,bc,bd,be,cd,ce,de,he,
    ⟨ne_of_mem ae ha,ne_of_mem de hd,(ne_of_mem ad ha).symm,
      ne_of_mem be hb,(ne_of_mem ab ha).symm,ne_of_mem bd hb,
      ne_of_mem ce hc,(ne_of_mem ac' ha).symm,ne_of_mem cd hc,(ne_of_mem bc hb).symm⟩⟩

theorem edge_nodes_exist (Z : M.Models ZF) {ω tr : M.Domain} (hw : M.IsOmega ω) :
    ∃ P, Countable_d I ω P ∧
      ∀ p, M.mem p P ↔ ∃ i, M.mem i ω ∧ ∃ j, M.SuccessorOf j i ∧ BinaryCode_d I tr p j i := by
  obtainₛ U,hU := ⟪ω × ω⟫ using I
  obtainₛ S,hS := ⟪{tr}⟫
  obtainₛ V,hV := ⟪S × U⟫ using I
  obtainₛ P,hP := ⟪p∈V | ∃ i∈ω, ∃ j, Formula.satisfies_isSuccessor_iff(j,i) ∧ BinaryCode_d(tr,p,j,i)⟫ using I
  have read p : M.mem p P ↔ ∃ i, M.mem i ω ∧ ∃ j, M.SuccessorOf j i ∧ BinaryCode_d I tr p j i := by
    refine (hP p).trans ⟨And.right,?_⟩
    rintro ⟨i,hi,j,hj,hcode⟩
    obtain ⟨k,hk,hkw⟩ := hw.1.2 i hi
    have eq := hj.eq Z.1 hk
    subst k
    obtain ⟨q,hq,hpq⟩ := hcode
    exact ⟨(hV p).mpr ⟨tr,(hS tr).mpr rfl,q,(hU q).mpr ⟨j,hkw,i,hi,hq⟩,hpq⟩,
      i,hi,j,hj,q,hq,hpq⟩
  obtainₛ F,hF,hFr := ⟪i∈ω ↦ p∈P | ∃ j, Formula.satisfies_isSuccessor_iff(j,i) ∧ BinaryCode_d(tr,p,j,i)⟫ using I
  case total =>
    intro i hi
    obtain ⟨j,hj,_⟩ := hw.1.2 i hi
    obtain ⟨p,hp⟩ := binary_exists I tr j i
    exact ⟨p,j,hj,hp⟩
  case unique =>
    rintro i _ p q ⟨j,hj,hp⟩ ⟨k,hk,hq⟩
    have eq := hj.eq Z.1 hk
    subst k
    exact binary_unique I hp hq
  case bound =>
    rintro i p hi ⟨j,hj,hp⟩
    exact (read p).mpr ⟨i,hi,j,hj,hp⟩
  have surj : ∀ p, M.mem p P → ∃ i, M.mem i ω ∧ M.PairMember I i p F := by
    intro p hp
    obtain ⟨i,hi,j,hj,hcode⟩ := (read p).mp hp
    exact ⟨i,hi,(hFr i p).mpr ⟨hi,j,hj,hcode⟩⟩
  have cw : Countable_d I ω ω := ZF.exists_inclusionInjection Z I (fun _ h => h)
  exact ⟨P,ZF.ordinal_image_bound_l I Z (hw.isOrdinal (ZF.modelsKP Z)) cw hF surj,read⟩


structure DescendingSyntax (ω : M.Domain) where
  P : M.Domain
  c : M.Domain
  e : M.Domain
  p : M.Domain
  N : M.Domain
  K : M.Domain
  rk : M.Domain
  te : M.Domain
  tr : M.Domain
  tn : M.Domain
  tc : M.Domain
  tx : M.Domain
  tags : FiveTags te tr tn tc tx
  ord : M.IsOrdinal K
  synt : Syntax_d I ω ω N K rk te tr tn tc tx
  readP : ∀ q, M.mem q P ↔ ∃ i, M.mem i ω ∧ ∃ j, M.SuccessorOf j i ∧ BinaryCode_d I tr q j i
  incP : M.MemberSubset P N
  cin : M.mem c N
  ein : M.mem e N
  pin : M.mem p N
  cc : UnaryCode_d I tc c P
  ec : BinaryCode_d I tx e ω c
  pc : UnaryCode_d I tn p e

theorem descending_syntax_exists (Z : M.Models ZF) {ω : M.Domain} (hw : M.IsOmega ω) :
    Nonempty (DescendingSyntax I ω) := by
  obtain ⟨tr,tc,tx,tn,te,htrtc,htrtx,htrtn,htrte,htctx,htctn,htcte,htxtn,htxte,htnte,hte,tags⟩ :=
    five_tags Z hw
  obtain ⟨P,hPc,hP⟩ := edge_nodes_exist I Z (tr:=tr) hw
  obtain ⟨c,hc⟩ := I.total tc P
  obtain ⟨e,he⟩ := binary_exists I tx ω c
  obtain ⟨p,hp⟩ := I.total tn e
  have hcp : UnaryCode_d I tc c P := hc
  have hpp : UnaryCode_d I tn p e := hp
  obtainₛ S₁,hS₁ := ⟪{c,e}⟫
  obtainₛ S₂,hS₂ := ⟪{p}⟫
  obtainₛ S,hS := ⟪S₁ ∪ S₂⟫
  obtainₛ N,hN' := ⟪P ∪ S⟫
  have hN q : M.mem q N ↔ M.mem q P ∨ q=c ∨ q=e ∨ q=p :=
    by
    constructor
    · intro h
      rcases (hN' q).mp h with h|h
      · exact Or.inl h
      · rcases (hS q).mp h with h|h
        · rcases (hS₁ q).mp h with h|h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr ((hS₂ q).mp h)))
    · rintro (h|h|h|h)
      · exact (hN' q).mpr (Or.inl h)
      · exact (hN' q).mpr (Or.inr ((hS q).mpr (Or.inl ((hS₁ q).mpr (Or.inl h)))))
      · exact (hN' q).mpr (Or.inr ((hS q).mpr (Or.inl ((hS₁ q).mpr (Or.inr h)))))
      · exact (hN' q).mpr (Or.inr ((hS q).mpr (Or.inr ((hS₂ q).mpr h))))
  have o := hw.isOrdinal (ZF.modelsKP Z)
  have hteOrd := o.mem hte
  have hPtag q (hq : M.mem q P) : ∃ u, UnaryCode_d I tr q u := by
    obtain ⟨i,_,j,_,hq⟩ := (hP q).mp hq
    exact binary_tag I hq
  obtain ⟨eu,heu⟩ := binary_tag I he
  have cN := (hN c).mpr (Or.inr (Or.inl rfl))
  have eN := (hN e).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have pN := (hN p).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hnc : ¬ M.mem c P := fun h => by
    obtain ⟨u,hu⟩ := hPtag c h
    exact tags.cr (I.injective hc hu).1
  have hne : ¬ M.mem e P := fun h => by
    obtain ⟨u,hu⟩ := hPtag e h
    exact tags.xr (I.injective heu hu).1
  have hnp : ¬ M.mem p P := fun h => by
    obtain ⟨u,hu⟩ := hPtag p h
    exact tags.nr (I.injective hp hu).1
  have hce : c ≠ e := fun h => tags.xc (I.injective (h.symm ▸ heu) hc).1
  have hcp' : c ≠ p := fun h => tags.cn (I.injective (h ▸ hc) hp).1
  have hep : e ≠ p := fun h => tags.xn (I.injective (h ▸ heu) hp).1
  obtainₛ rk,hrk,hrr := ⟪q∈N ↦ i∈te |
    (q∈P ∧ i=tr) ∨ (q=c ∧ i=tc) ∨ (q=e ∧ i=tx) ∨ (q=p ∧ i=tn)⟫ using I
  case total =>
    intro q hq
    rcases (hN q).mp hq with h|h|h|h
    · exact ⟨tr,Or.inl ⟨h,rfl⟩⟩
    · exact ⟨tc,Or.inr (Or.inl ⟨h,rfl⟩)⟩
    · exact ⟨tx,Or.inr (Or.inr (Or.inl ⟨h,rfl⟩))⟩
    · exact ⟨tn,Or.inr (Or.inr (Or.inr ⟨h,rfl⟩))⟩
  case unique =>
    intro q _ i j hi hj
    rcases hi with ⟨h,ei⟩|⟨h,ei⟩|⟨h,ei⟩|⟨h,ei⟩
    all_goals subst i
    · rcases hj with ⟨_,ej⟩|⟨eq,ej⟩|⟨eq,ej⟩|⟨eq,ej⟩
      · exact ej.symm
      · exact False.elim (hnc (eq ▸ h))
      · exact False.elim (hne (eq ▸ h))
      · exact False.elim (hnp (eq ▸ h))
    · subst q
      rcases hj with ⟨h,ej⟩|⟨_,ej⟩|⟨eq,ej⟩|⟨eq,ej⟩
      · exact False.elim (hnc h)
      · exact ej.symm
      · exact False.elim (hce eq)
      · exact False.elim (hcp' eq)
    · subst q
      rcases hj with ⟨h,ej⟩|⟨eq,ej⟩|⟨_,ej⟩|⟨eq,ej⟩
      · exact False.elim (hne h)
      · exact False.elim (hce eq.symm)
      · exact ej.symm
      · exact False.elim (hep eq)
    · subst q
      rcases hj with ⟨h,ej⟩|⟨eq,ej⟩|⟨eq,ej⟩|⟨_,ej⟩
      · exact False.elim (hnp h)
      · exact False.elim (hcp' eq.symm)
      · exact False.elim (hep eq.symm)
      · exact ej.symm
  case bound =>
    rintro _ i _ (⟨_,ei⟩|⟨_,ei⟩|⟨_,ei⟩|⟨_,ei⟩)
    · exact ei.symm ▸ htrte
    · exact ei.symm ▸ htcte
    · exact ei.symm ▸ htxte
    · exact ei.symm ▸ htnte
  refine ⟨⟨P,c,e,p,N,te,rk,te,tr,tn,tc,tx,tags,hteOrd,?_,hP,
    fun q hq => (hN q).mpr (Or.inl hq),cN,eN,pN,hcp,he,hpp⟩⟩
  refine ⟨hrk,?_⟩
  have cw : Countable_d I ω ω := ZF.exists_inclusionInjection Z I (fun _ h => h)
  have cR := (hrr c tc).mpr ⟨cN,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  have eR := (hrr e tx).mpr ⟨eN,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩
  have pR := (hrr p tn).mpr ⟨pN,Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩
  intro q hq i hqi
  rcases (hN q).mp hq with hqP|qeq|qeq|qeq
  · obtain ⟨n,hn,m,hm,hcode⟩ := (hP q).mp hqP
    obtain ⟨s,hs,hsw⟩ := hw.1.2 n hn
    have eq := hm.eq Z.1 hs
    subst s
    refine ⟨?_,?_,?_,?_,?_,Or.inr (Or.inl ⟨m,n,hcode⟩)⟩
    · intro x y h
      exact False.elim (tags.re (binary_tag_eq I hcode h))
    · intro x y h
      obtain ⟨ex,ey⟩ := binary_injective I h hcode
      exact ⟨ex.symm ▸ hsw,ey.symm ▸ hn⟩
    · intro u h
      exact False.elim (tags.nr (binary_unary_tag_eq I hcode h).symm)
    · intro u h
      exact False.elim (tags.cr (binary_unary_tag_eq I hcode h).symm)
    · intro W u h
      exact False.elim (tags.xr (binary_tag_eq I hcode h).symm)
  · subst q
    have eq := hrk.1.2 c i tc hqi cR
    subst i
    refine ⟨?_,?_,?_,?_,?_,Or.inr (Or.inr (Or.inr (Or.inl ⟨P,hcp⟩)))⟩
    · intro x y h
      exact False.elim (tags.ce (binary_unary_tag_eq I h hcp).symm)
    · intro x y h
      exact False.elim (tags.cr (binary_unary_tag_eq I h hcp).symm)
    · intro u h
      exact False.elim (tags.cn (I.injective hcp h).1)
    · intro U h
      have eq := (I.injective h hcp).2
      subst U
      exact ⟨hPc,fun v hv => ⟨(hN v).mpr (Or.inl hv),tr,htrtc,
        (hrr v tr).mpr ⟨(hN v).mpr (Or.inl hv),Or.inl ⟨hv,rfl⟩⟩⟩⟩
    · intro W u h
      exact False.elim (tags.xc (binary_unary_tag_eq I h hcp))
  · subst q
    have eq := hrk.1.2 e i tx hqi eR
    subst i
    refine ⟨?_,?_,?_,?_,?_,Or.inr (Or.inr (Or.inr (Or.inr ⟨ω,c,he⟩)))⟩
    · intro x y h
      exact False.elim (tags.xe (binary_tag_eq I he h))
    · intro x y h
      exact False.elim (tags.xr (binary_tag_eq I he h))
    · intro u h
      exact False.elim (tags.xn (binary_unary_tag_eq I he h))
    · intro U h
      exact False.elim (tags.xc (binary_unary_tag_eq I he h))
    · intro W u h
      obtain ⟨ew,eu⟩ := binary_injective I h he
      subst W; subst u
      exact ⟨fun _ h => h,cw,cN,tc,htctx,cR⟩
  · subst q
    have eq := hrk.1.2 p i tn hqi pR
    subst i
    refine ⟨?_,?_,?_,?_,?_,Or.inr (Or.inr (Or.inl ⟨e,hpp⟩))⟩
    · intro x y h
      exact False.elim (tags.ne (binary_unary_tag_eq I h hpp).symm)
    · intro x y h
      exact False.elim (tags.nr (binary_unary_tag_eq I h hpp).symm)
    · intro u h
      have eq := (I.injective h hpp).2
      subst u
      exact ⟨eN,tx,htxtn,eR⟩
    · intro U h
      exact False.elim (tags.cn (I.injective h hpp).1)
    · intro W u h
      exact False.elim (tags.xn (binary_unary_tag_eq I h hpp))


theorem descending_syntax_truth (Z : M.Models ZF) {ω A E As T a : M.Domain}
    (hw : M.IsOmega ω) (P : DescendingSyntax I ω) (hAs : M.IsFunctionSpace I As ω A)
    (hT : Truth_d I ω P.N E As T P.te P.tr P.tn P.tc P.tx)
    (ha : M.mem a As) :
    M.PairMember I P.p a T ↔ NoDesc_d I ω A E := by
  have hrule (q : M.Domain) (hq : M.mem q P.P) (b : M.Domain) (hb : M.mem b As)
      {i j : M.Domain} (hcode : BinaryCode_d I P.tr q j i) :
      M.PairMember I q b T ↔ ∃ u v, M.PairMember I j u b ∧ M.PairMember I i v b ∧ M.PairMember I u v E := by
    refine (hT q (P.incP q hq) b hb).trans ⟨?_,?_⟩
    · rintro (⟨x,y,u,h,_,_⟩|⟨x,y,u,v,h,hxu,hyv,huv⟩|⟨u,h,_⟩|⟨U,h,_⟩|⟨W,u,h,_,_,_,_⟩)
      · exact False.elim (P.tags.re (binary_tag_eq I hcode h))
      · obtain ⟨ex,ey⟩ := binary_injective I h hcode
        subst x; subst y
        exact ⟨u,v,hxu,hyv,huv⟩
      · exact False.elim (P.tags.nr (binary_unary_tag_eq I hcode h).symm)
      · exact False.elim (P.tags.cr (binary_unary_tag_eq I hcode h).symm)
      · exact False.elim (P.tags.xr (binary_tag_eq I hcode h).symm)
    · rintro ⟨u,v,hju,hiv,huv⟩
      exact Or.inr (Or.inl ⟨j,i,u,v,hcode,hju,hiv,huv⟩)
  have hconj (b : M.Domain) (hb : M.mem b As) :
      M.PairMember I P.c b T ↔ ∀ q, M.mem q P.P → M.PairMember I q b T := by
    refine (hT P.c P.cin b hb).trans ⟨?_,?_⟩
    · rintro (⟨x,y,u,h,_,_⟩|⟨x,y,u,v,h,_,_,_⟩|⟨u,h,_⟩|⟨U,h,hall⟩|⟨W,u,h,_,_,_,_⟩)
      · exact False.elim (P.tags.ce (binary_unary_tag_eq I h P.cc).symm)
      · exact False.elim (P.tags.cr (binary_unary_tag_eq I h P.cc).symm)
      · exact False.elim (P.tags.cn (I.injective P.cc h).1)
      · have eq := (I.injective h P.cc).2
        subst U
        exact hall
      · exact False.elim (P.tags.xc (binary_unary_tag_eq I h P.cc))
    · intro hall
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨P.P,P.cc,hall⟩)))
  have hex : M.PairMember I P.e a T ↔ ∃ b, M.mem b As ∧ M.PairMember I P.c b T := by
    refine (hT P.e P.ein a ha).trans ⟨?_,?_⟩
    · rintro (⟨x,y,u,h,_,_⟩|⟨x,y,u,v,h,_,_,_⟩|⟨u,h,_⟩|⟨U,h,_⟩|⟨W,u,h,b,hb,_,hub⟩)
      · exact False.elim (P.tags.xe (binary_tag_eq I P.ec h))
      · exact False.elim (P.tags.xr (binary_tag_eq I P.ec h))
      · exact False.elim (P.tags.xn (binary_unary_tag_eq I P.ec h))
      · exact False.elim (P.tags.xc (binary_unary_tag_eq I P.ec h))
      · obtain ⟨_,eq⟩ := binary_injective I h P.ec
        subst u
        exact ⟨b,hb,hub⟩
    · rintro ⟨b,hb,hcb⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ω,P.c,P.ec,b,hb,fun x hx hnot => False.elim (hnot hx),hcb⟩)))
  have hneg : M.PairMember I P.p a T ↔ ¬ M.PairMember I P.e a T := by
    refine (hT P.p P.pin a ha).trans ⟨?_,?_⟩
    · rintro (⟨x,y,u,h,_,_⟩|⟨x,y,u,v,h,_,_,_⟩|⟨u,h,hn⟩|⟨U,h,_⟩|⟨W,u,h,_,_,_,_⟩)
      · exact False.elim (P.tags.ne (binary_unary_tag_eq I h P.pc).symm)
      · exact False.elim (P.tags.nr (binary_unary_tag_eq I h P.pc).symm)
      · have eq := (I.injective h P.pc).2
        subst u
        exact hn
      · exact False.elim (P.tags.cn (I.injective h P.pc).1)
      · exact False.elim (P.tags.xn (binary_unary_tag_eq I h P.pc))
    · intro hn
      exact Or.inr (Or.inr (Or.inl ⟨P.e,P.pc,hn⟩))
  have hc (b : M.Domain) (hb : M.mem b As) : M.PairMember I P.c b T ↔ Desc_d I ω A E b := by
    refine ⟨?_,?_⟩
    · intro hcb
      have hf := (hAs b).mp hb
      refine ⟨hf,?_⟩
      intro i j u v hij hiu hjv
      obtain ⟨q,hq⟩ := binary_exists I P.tr j i
      have hqP := (P.readP q).mpr ⟨i,hf.input_mem_of_pairMember hiu,j,hij,hq⟩
      obtain ⟨v',u',hjv',hiu',hvu⟩ := (hrule q hqP b hb hq).mp ((hconj b hb).mp hcb q hqP)
      have ev := hf.1.2 j v v' hjv hjv'
      have eu := hf.1.2 i u u' hiu hiu'
      subst v'; subst u'
      exact hvu
    · rintro ⟨hf,hdesc⟩
      apply (hconj b hb).mpr
      intro q hq
      obtain ⟨i,hi,j,hij,hcode⟩ := (P.readP q).mp hq
      obtain ⟨k,hik,hk⟩ := hw.1.2 i hi
      have eq := hij.eq Z.1 hik
      subst k
      obtain ⟨u,hu,hiu⟩ := hf.2.2 i hi
      obtain ⟨v,hv,hjv⟩ := hf.2.2 j hk
      exact (hrule q hq b hb hcode).mpr ⟨v,u,hjv,hiu,hdesc i j u v hij hiu hjv⟩
  refine hneg.trans ⟨?_,?_⟩
  · intro hn b hd
    have hb := (hAs b).mpr hd.1
    exact hn (hex.mpr ⟨b,hb,(hc b hb).mpr hd⟩)
  · intro hno hh
    obtain ⟨b,hb,hcb⟩ := hex.mp hh
    exact hno b ((hc b hb).mp hcb)

/-- In the presence of DC this actual countable-variable sentence defines
well-foundedness. The displayed sentence is exactly the negated existential
block of an ω-conjunction of descending-edge atoms. -/
theorem wf_definition_with_dc (Z : M.Models ZF) {ω : M.Domain}
    (hw : M.IsOmega ω) (hDC : Dc_d I ω) :
    ∃ V N K rk p te tr tn tc tx, M.IsOrdinal K ∧ M.mem p N ∧
      Syntax_d I ω V N K rk te tr tn tc tx ∧ DefinesWF I V N p te tr tn tc tx := by
  obtain ⟨P⟩ := descending_syntax_exists I Z hw
  refine ⟨ω,P.N,P.K,P.rk,P.p,P.te,P.tr,P.tn,P.tc,P.tx,P.ord,P.pin,P.synt,?_⟩
  intro A E As T _ hAs hT a ha
  exact (descending_syntax_truth I Z hw P hAs hT ha).trans
    ⟨dc_desc_wf I Z hw hDC,wf_no_desc I Z hw⟩

/-- Exact ZF equivalence: dependent choice iff a single genuinely internal
countable-block infinitary formula defines genuine well-foundedness. -/
theorem dc_iff_wf_definable (Z : M.Models ZF) {ω : M.Domain} (hw : M.IsOmega ω) :
    Dc_d I ω ↔ ∃ V N K rk p te tr tn tc tx, M.IsOrdinal K ∧ M.mem p N ∧
      Syntax_d I ω V N K rk te tr tn tc tx ∧ DefinesWF I V N p te tr tn tc tx := by
  refine ⟨wf_definition_with_dc I Z hw,?_⟩
  rintro ⟨V,N,K,rk,p,te,tr,tn,tc,tx,hK,hp,hSyn,hdef⟩
  apply Classical.byContradiction
  intro hNoDC
  exact no_wf_definition_without_dc I Z hw hK hSyn hp hNoDC hdef

#print axioms DKO.no_wf_definition_without_dc
#print axioms DKO.wf_definition_with_dc
#print axioms DKO.dc_iff_wf_definable
end DKO
