import YesMetaZFC.SetTheory.Card.FiniteChoice
import YesMetaZFC.SetTheory.InnerModel.OD.RelativeClosure
import YesMetaZFC.SetTheory.InnerModel.HOD.Presentation
import YesMetaZFC.SetTheory.Card.FiniteFiber
import YesMetaZFC.SetTheory.CumulativeOmega
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Card.Cofinality.OrderType
import YesMetaZFC.SetTheory.Descriptive.Game.GameShift
import YesMetaZFC.SetTheory.Card.FiniteSequenceJoin
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

namespace HuMaoShen
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate Amorphous_d / amorphous_m (ω A) in M using I :=
  ⟪¬ Finite_d(ω,A) ∧ ∀ U V, U⊆A → V⊆A → (∀ x∈U, x∉V) →
    Finite_d(ω,U) ∨ Finite_d(ω,V)⟫

theorem finite_or_cofinite {ω A U : M.Domain} (ha : Amorphous_d Z ω A)
    (hU : M.MemberSubset U A) :
    Finite_d I ω U ∨ ∃ V, (∀ x, M.mem x V ↔ M.mem x A ∧ ¬ M.mem x U) ∧ Finite_d I ω V := by
  obtainₛ V,hV := ⟪x∈A | x∉U⟫
  rcases ha.2 U V hU (fun x hx => ((hV x).mp hx).1) (fun x hx hVx => ((hV x).mp hVx).2 hx) with h|h
  · exact Or.inl h
  · exact Or.inr ⟨V,hV,h⟩

theorem ord_subset_enum {κ X : M.Domain} (hκ : M.IsOrdinal κ) (hX : M.MemberSubset X κ) :
    ∃ θ f, M.IsOrdinal θ ∧ M.IsSetBijectionFromTo I f θ X := by
  obtain ⟨R,θ,hR,hwell,ht⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal Z I hκ hX
  have hθ := ht.isOrdinal Z I hwell
  obtain ⟨c,hc,hr⟩ := ht
  have hcf : M.IsSetFunctionFromTo I c X θ := by
    refine ⟨hc.1,hc.2.1,?_⟩
    intro x hx
    obtain ⟨y,hy⟩ := (hc.2.1 x).mp hx
    exact ⟨y,(hr y).mpr ⟨x,hy⟩,hy⟩
  have hcb : M.IsSetBijectionFromTo I c X θ := ⟨⟨hcf,hc.isSetInjective Z I hwell⟩,fun y hy => by
    obtain ⟨x,hxy⟩ := (hr y).mp hy
    exact ⟨x,hcf.input_mem_of_pairMember hxy,hxy⟩⟩
  obtain ⟨f,hf,hread⟩ := ZF.exists_inverseBijectionWithPairs Z I hcb
  exact ⟨θ,f,hθ,hf⟩

theorem infinite_ordinal_subset {ω κ X : M.Domain} (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ)
    (hX : M.MemberSubset X κ) (hInf : ¬ Finite_d I ω X) :
    M.CardinalLessOrEqual I ω X := by
  obtain ⟨θ,f,hθ,hf⟩ := ord_subset_enum Z hκ hX
  obtain ⟨g,hg,_⟩ := ZF.exists_inverseBijectionWithPairs Z I hf
  have sub : M.MemberSubset ω θ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (hw.isOrdinal (ZF.modelsKP Z)) hθ with eq|h|h
    · exact eq ▸ fun _ h => h
    · exact hθ.transitive ω h
    · exact False.elim (hInf ⟨θ,h,g,hg.1⟩)
  obtain ⟨r,hr⟩ := ZF.exists_inclusionInjection Z I sub
  exact ZF.exists_compositionInjection Z I hr hf.1

variable (p : Bool) in
set_predicate ParityPull_d / paritypull_m (ω X f g x) in M using I :=
  ⟪x∈X ∧ ∃ i∈ω, gm_turn_sat_l[p] (ω,i) ∧ ∃ v,
    Formula.satisfies_orderedPairMem_iff(i,v,g) ∧ Formula.satisfies_orderedPairMem_iff(x,v,f)⟫

/-- In an amorphous set every ordinal-valued image of any subset is finite.
The parity argument uses internal omega only. -/
theorem amorphous_ordinal_image_finite {ω A X κ U f : M.Domain} (hw : M.IsOmega ω)
    (ha : Amorphous_d Z ω A) (hX : M.MemberSubset X A) (hκ : M.IsOrdinal κ)
    (hU : M.MemberSubset U κ) (hf : M.IsSetFunctionFromTo I f X U)
    (honto : M.IsSetSurjectiveOnto I f X U) : Finite_d I ω U := by
  classical
  apply Classical.byContradiction
  intro hInf
  obtain ⟨g,hg⟩ := infinite_ordinal_subset Z hw hκ hU hInf
  have parity_side (p : Bool) : ∃ V, (∀ x, M.mem x V ↔ ParityPull_d Z p ω X f g x) ∧ ¬ Finite_d I ω V := by
    obtainₛ V,hV := ⟪x∈X | ParityPull_d[p] (ω,X,f,g,x)⟫ using I
    have read x : M.mem x V ↔ ParityPull_d Z p ω X f g x :=
      (hV x).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩
    refine ⟨V,read,?_⟩
    intro hvfin
    obtainₛ D,hD := ⟪i∈ω | gm_turn_sat_l[p] (ω,i)⟫ using I
    obtainₛ F,hF,hread := ⟪x∈V ↦ i∈D | ∃ v, Formula.satisfies_orderedPairMem_iff(i,v,g) ∧
      Formula.satisfies_orderedPairMem_iff(x,v,f)⟫ using I
    case total =>
      intro x hx
      obtain ⟨_,i,hi,ht,v,hiv,hxv⟩ := (read x).mp hx
      exact ⟨i,v,hiv,hxv⟩
    case unique =>
      rintro x _ i j ⟨u,hiu,hxu⟩ ⟨v,hjv,hxv⟩
      have eq := hf.1.2 x u v hxu hxv
      subst v
      exact hg.2 i j u hiu hjv
    case bound =>
      rintro x i hx ⟨v,hiv,hxv⟩
      obtain ⟨_,j,hj,hjturn,w,hjw,hxw⟩ := (read x).mp hx
      have eq := hf.1.2 x v w hxv hxw
      subst w
      have eq := hg.2 i j v hiv hjw
      subst j
      exact (hD i).mpr ⟨hj,hjturn⟩
    have onto : M.IsSetSurjectiveOnto I F V D := by
      intro i hi
      obtain ⟨hiω,ht⟩ := (hD i).mp hi
      obtain ⟨v,hv,hiv⟩ := hg.1.2.2 i hiω
      obtain ⟨x,hx,hxv⟩ := honto v hv
      have hxV := (read x).mpr ⟨hx,i,hiω,ht,v,hiv,hxv⟩
      exact ⟨x,hxV,(hread x i).mpr ⟨hxV,v,hiv,hxv⟩⟩
    have hfin := ZF.finite_image_l I Z hw hvfin hF onto
    obtain ⟨n,hn,hbound⟩ := ZF.finite_nat_bound_l I Z hw hfin (fun i hi => ((hD i).mp hi).1)
    by_cases hturn : Gm_turn_d I p ω n
    · exact (hw.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.irrefl n hn
        (hbound n ((hD n).mpr ⟨hn,hturn⟩))
    · obtain ⟨m,hm,hmw⟩ := hw.1.2 n hn
      have hmturn : Gm_turn_d I p ω m := by
        cases p
        · exact (gm_turn_successor_l I Z false hw hn hm).mpr (Classical.byContradiction hturn)
        · exact (gm_turn_successor_l I Z true hw hn hm).mpr hturn
      have hmn := hbound m ((hD m).mpr ⟨hmw,hmturn⟩)
      have o := hw.isOrdinal (ZF.modelsKP Z)
      exact o.wellOrder.linear.irrefl n hn (o.wellOrder.linear.trans n hn m hmw n hn hm.predecessor_mem hmn)
  obtain ⟨V,hV,hVinf⟩ := parity_side true
  obtain ⟨W,hW,hWinf⟩ := parity_side false
  have Vsub : M.MemberSubset V A := fun x hx => hX x ((hV x).mp hx).1
  have Wsub : M.MemberSubset W A := fun x hx => hX x ((hW x).mp hx).1
  have disj x (hx : M.mem x V) : ¬ M.mem x W := by
    intro hxW
    obtain ⟨_,i,hi,he,u,hiu,hxu⟩ := (hV x).mp hx
    obtain ⟨_,j,hj,ho,v,hjv,hxv⟩ := (hW x).mp hxW
    have eq := hf.1.2 x u v hxu hxv
    subst v
    have eq := hg.2 i j u hiu hjv
    subst j
    exact ho he
  exact (ha.2 V W Vsub Wsub disj).elim hVinf hWinf

set_predicate MinOb_d / minob_m (P y q) in M using I :=
  ⟪Ob_eval_d(q,P,y) ∧ ∀ j∈q, ¬ Ob_eval_d(j,P,y)⟫

theorem ob_family_injection {P U : M.Domain} (hU : ∀ y, M.mem y U → Ob_d P y) :
    ∃ κ, M.IsOrdinal κ ∧ M.CardinalLessOrEqual I U κ := by
  obtain ⟨κ,hκ,hcover⟩ := ob_code_bound_l Z hU
  have least y (hy : M.mem y U) : ∃ q, M.mem q κ ∧ MinOb_d Z P y q ∧
      ∀ j, M.mem j κ → MinOb_d Z P y j → j=q := by
    obtain ⟨q,hq,hqy⟩ := hcover y hy
    obtainₛ D,hD := ⟪j∈κ | Ob_eval_d(j,P,y)⟫ using I
    obtain ⟨l,hl,hmin⟩ := hκ.least_eq_l Z.1 (fun j hj => ((hD j).mp hj).1)
      ⟨q,(hD q).mpr ⟨hq,hqy⟩⟩
    obtain ⟨hlκ,hly⟩ := (hD l).mp hl
    have hm j (hjl : M.mem j l) : ¬ Ob_eval_d I j P y := by
      intro hjy
      have hjκ := hκ.transitive l hlκ j hjl
      rcases hmin j ((hD j).mpr ⟨hjκ,hjy⟩) with eq|hlj
      · exact hκ.wellOrder.linear.irrefl l hlκ (eq ▸ hjl)
      · exact hκ.wellOrder.linear.irrefl l hlκ (hκ.wellOrder.linear.trans l hlκ j hjκ l hlκ hlj hjl)
    refine ⟨l,hlκ,⟨hly,hm⟩,?_⟩
    intro j hjκ hj
    rcases hκ.compare_eq_l Z.1 hjκ hlκ with eq|h|h
    · exact eq
    · exact False.elim (hm j h hj.1)
    · exact False.elim (hj.2 l h hly)
  obtainₛ f,hf,hread := ⟪y∈U ↦ q∈κ | q∈κ ∧ MinOb_d(P,y,q)⟫ using I
  case total =>
    intro y hy
    obtain ⟨q,hq,h,_⟩ := least y hy
    exact ⟨q,hq,h⟩
  case unique =>
    rintro y hy q j ⟨hq,h⟩ ⟨hj,h'⟩
    obtain ⟨l,_,_,hu⟩ := least y hy
    exact (hu q hq h).trans (hu j hj h').symm
  exact ⟨κ,hκ,f,hf,fun x y q hx hy =>
    ob_eval_unique_l I Z ((hread x q).mp hx).2.2.1 ((hread y q).mp hy).2.2.1⟩

set_predicate ContainsCode_d / containscode_m (X j x i) in M using I :=
  ⟪∃ Y∈X, x∈Y ∧ Formula.satisfies_orderedPairMem_iff(Y,i,j)⟫

/-- A family of finite subsets of an amorphous set has finite union as
soon as the family has an actual well-orderable index set. -/
theorem wellorderable_finite_union {ω A X κ : M.Domain} (hw : M.IsOmega ω)
    (ha : Amorphous_d Z ω A) (hκ : M.IsOrdinal κ)
    (hc : M.CardinalLessOrEqual I X κ)
    (hX : ∀ Y, M.mem Y X → M.MemberSubset Y A ∧ Finite_d I ω Y) :
    ∀ U, M.IsUnionOf U X → Finite_d I ω U := by
  obtain ⟨j,hj⟩ := hc
  intro U hU
  have hUA : M.MemberSubset U A := fun x hx => by
    obtain ⟨Y,hY,hxY⟩ := (hU x).mp hx
    exact (hX Y hY).1 x hxY
  have least x (hx : M.mem x U) : ∃ i, M.mem i κ ∧ ContainsCode_d Z X j x i ∧
      (∀ k, M.mem k i → ¬ ContainsCode_d Z X j x k) := by
    obtain ⟨Y,hY,hxY⟩ := (hU x).mp hx
    obtain ⟨i,hi,hYi⟩ := hj.1.2.2 Y hY
    obtainₛ S,hS := ⟪i∈κ | ContainsCode_d(X,j,x,i)⟫ using I
    obtain ⟨l,hl,hmin⟩ := hκ.least_eq_l Z.1 (fun i hi => ((hS i).mp hi).1)
      ⟨i,(hS i).mpr ⟨hi,Y,hY,hxY,hYi⟩⟩
    obtain ⟨hlκ,hlc⟩ := (hS l).mp hl
    refine ⟨l,hlκ,hlc,?_⟩
    intro k hkl hkc
    have hkκ := hκ.transitive l hlκ k hkl
    rcases hmin k ((hS k).mpr ⟨hkκ,hkc⟩) with eq|hlk
    · exact hκ.wellOrder.linear.irrefl l hlκ (eq ▸ hkl)
    · exact hκ.wellOrder.linear.irrefl l hlκ (hκ.wellOrder.linear.trans l hlκ k hkκ l hlκ hlk hkl)
  obtainₛ f,hf,hread := ⟪x∈U ↦ i∈κ | i∈κ ∧ ContainsCode_d(X,j,x,i) ∧
    ∀ k∈i, ¬ ContainsCode_d(X,j,x,k)⟫ using I
  case unique =>
    rintro x _ i k ⟨hi,hc,hm⟩ ⟨hk,hc',hm'⟩
    rcases hκ.compare_eq_l Z.1 hi hk with eq|hik|hki
    · exact eq
    · exact False.elim (hm' i hik hc)
    · exact False.elim (hm k hki hc')
  obtain ⟨D,hD⟩ := ZF.exists_range_of_setFunction Z I hf.1 hf.2.1
  have hDf : M.IsSetFunctionFromTo I f U D := ⟨hf.1,hf.2.1,fun x hx => by
    obtain ⟨v,hv,hxv⟩ := hf.2.2 x hx
    exact ⟨v,(hD v).mpr ⟨x,hxv⟩,hxv⟩⟩
  have Dsub : M.MemberSubset D κ := fun i hi => by
    obtain ⟨x,hxi⟩ := (hD i).mp hi
    exact hf.output_mem_of_pairMember hxi
  have Dfin := amorphous_ordinal_image_finite Z hw ha hUA hκ Dsub hDf
    (fun i hi => by obtain ⟨x,hxi⟩ := (hD i).mp hi; exact ⟨x,hf.input_mem_of_pairMember hxi,hxi⟩)
  obtainₛ V,hV := ⟪Y∈X | ∃ i∈D, Formula.satisfies_orderedPairMem_iff(Y,i,j)⟫ using I
  obtainₛ g,hg,hgread := ⟪i∈D ↦ Y∈V | Formula.satisfies_orderedPairMem_iff(Y,i,j)⟫ using I
  case total =>
    intro i hi
    obtain ⟨x,hxi⟩ := (hD i).mp hi
    obtain ⟨Y,hY,hxY,hYi⟩ := ((hread x i).mp hxi).2.2.1
    exact ⟨Y,hYi⟩
  case bound =>
    intro i Y hi hYi
    exact (hV Y).mpr ⟨hj.1.input_mem_of_pairMember hYi,i,hi,hYi⟩
  have onto : M.IsSetSurjectiveOnto I g D V := fun Y hY => by
    obtain ⟨_,i,hi,hYi⟩ := (hV Y).mp hY
    exact ⟨i,hi,(hgread i Y).mpr ⟨hi,hYi⟩⟩
  have Vfin := ZF.finite_image_l I Z hw Dfin hg onto
  obtainₛ W,hW := ⟪⋃V⟫
  have Wfin := ZF.finite_union_family_l I Z hw Vfin (fun Y hY => (hX Y ((hV Y).mp hY).1).2) hW
  have sub : M.MemberSubset U W := fun x hx => by
    obtain ⟨i,hi,hxi⟩ := hDf.2.2 x hx
    obtain ⟨Y,hY,hxY,hYi⟩ := ((hread x i).mp hxi).2.2.1
    exact (hW x).mpr ⟨Y,(hV Y).mpr ⟨hY,i,hi,hYi⟩,hxY⟩
  exact ZF.finite_subset_l I Z Wfin sub


set_predicate Insert_d / insert_m (X a Y) in M using Z.1 :=
  ⟪∀ x, x∈Y ↔ x∈X ∨ Formula.satisfies_extensionalEq_iff_eq(x,a)⟫

theorem ob_insert {P X a Y : M.Domain} (hX : Ob_d P X) (ha : Ob_d P a)
    (hY : ∀ x, M.mem x Y ↔ M.mem x X ∨ x=a) : Ob_d P Y := by
  let φ : UnarySchema 2 := {code := closedₛ insert_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 2 := (⟨fun _ => X,fun _ => X⟩ : Env M 1).push a
  exact ob_closed_l Z P φ ρ (Fin.cases ha (fun _ => hX)) (fun y => by
    have h : φ.denote ρ y ↔ Insert_d X a y := readₛ insert_sat_l Z ..
    exact h.trans ⟨fun h => Z.1.eq_of_same_members y Y (fun x => (h x).trans (hY x).symm),
      fun eq => eq.symm ▸ hY⟩)

set_predicate FiniteOb_d / finiteob_m (P X) in M :=
  ⟪(∀ x∈X, ob_sat_l(P,x)) → ob_sat_l(P,X)⟫

/-- OD[P] is closed under all *internally finite* sets of its objects,
including nonstandard finite sets. -/
theorem ob_finite_set {ω P X : M.Domain} (hw : M.IsOmega ω) (hfin : Finite_d I ω X)
    (hX : ∀ x, M.mem x X → Ob_d P x) : Ob_d P X := by
  let φ : UnarySchema 1 := {code := closedₛ finiteob_m (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => P,fun _ => P⟩
  have sat Y : φ.denote ρ Y ↔ FiniteOb_d P Y := readₛ finiteob_sat_l ..
  apply (sat X).mp (ZF.finite_ind_l I Z hw φ ρ ?_ ?_ X hfin) hX
  · intro E hE
    exact (sat E).mpr (fun _ => ob_ordinal_l Z P (Structure.IsOrdinal.of_no_members hE))
  · intro U a V _ ih hV
    apply (sat V).mpr
    intro hVob
    exact ob_insert Z ((sat U).mp ih (fun x hx => hVob x ((hV x).mpr (Or.inl hx))))
      (hVob a ((hV a).mpr (Or.inr rfl))) hV

theorem finite_graph {ω n X f : M.Domain} (hn : Finite_d I ω n)
    (hf : M.IsSetFunctionFromTo I f n X) : Finite_d I ω f := by
  obtainₛ g,hg,hread := ⟪p∈f ↦ i∈n | ∃ a, OrderedPairConvention.Interpretation.satisfies_code_iff(p,i,a)⟫ using I
  case total =>
    intro p hp
    obtain ⟨i,a,hpcode⟩ := hf.1.1 p hp
    exact ⟨i,a,hpcode⟩
  case unique =>
    rintro p _ i j ⟨a,hi⟩ ⟨b,hj⟩
    exact (I.injective hi hj).1
  case bound =>
    rintro p i hp ⟨a,hpcode⟩
    exact hf.input_mem_of_pairMember ⟨p,hpcode,hp⟩
  obtain ⟨m,hm,h⟩ := hn
  have inj : M.IsSetInjectionFromTo I g f n := ⟨hg,fun p q i hpi hqi => by
    obtain ⟨hp,a,hpcode⟩ := (hread p i).mp hpi
    obtain ⟨hq,b,hqcode⟩ := (hread q i).mp hqi
    have eq := hf.1.2 i a b ⟨p,hpcode,hp⟩ ⟨q,hqcode,hq⟩
    subst b
    exact I.unique hpcode hqcode⟩
  obtain ⟨j,hj⟩ := h
  exact ⟨m,hm,ZF.exists_compositionInjection Z I inj hj⟩

theorem ob_finite_ordinal_map {ω P n m f : M.Domain} (hw : M.IsOmega ω)
    (hn : M.mem n ω) (hm : M.mem m ω)
    (hf : M.IsSetFunctionFromTo I f n m) : Ob_d P f := by
  have nfin : Finite_d I ω n := ⟨n,hn,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  have o := hw.isOrdinal (ZF.modelsKP Z)
  apply ob_finite_set Z hw (finite_graph Z nfin hf)
  intro p hp
  obtain ⟨i,j,hcode⟩ := hf.1.1 p hp
  have hij : M.PairMember I i j f := ⟨p,hcode,hp⟩
  exact ob_pair_l Z P
    (ob_ordinal_l Z P ((o.mem hn).mem (hf.input_mem_of_pairMember hij)))
    (ob_ordinal_l Z P ((o.mem hm).mem (hf.output_mem_of_pairMember hij))) hcode

theorem finite_enum {ω X : M.Domain} (hw : M.IsOmega ω) (hfin : Finite_d I ω X) :
    ∃ n f, M.mem n ω ∧ M.IsSetBijectionFromTo I f n X := by
  obtain ⟨k,hk,j,hj⟩ := hfin
  obtain ⟨U,hU⟩ := ZF.exists_range_of_setFunction Z I hj.1.1 hj.1.2.1
  have hUk : M.MemberSubset U k := fun u hu => by
    obtain ⟨x,hxu⟩ := (hU u).mp hu
    exact hj.1.output_mem_of_pairMember hxu
  have hjb : M.IsSetBijectionFromTo I j X U := ⟨⟨⟨hj.1.1,hj.1.2.1,fun x hx => by
    obtain ⟨y,hy,hxy⟩ := hj.1.2.2 x hx
    exact ⟨y,(hU y).mpr ⟨x,hxy⟩,hxy⟩⟩,hj.2⟩,fun y hy => by
      obtain ⟨x,hxy⟩ := (hU y).mp hy
      exact ⟨x,hj.1.input_mem_of_pairMember hxy,hxy⟩⟩
  have o := hw.isOrdinal (ZF.modelsKP Z)
  obtain ⟨n,f,hno,hf⟩ := ord_subset_enum Z (o.mem hk) hUk
  obtain ⟨j',hj',_⟩ := ZF.exists_inverseBijectionWithPairs Z I hjb
  obtain ⟨g,hg⟩ := ZF.exists_compositionBijection Z I hf hj'
  have hn : M.mem n ω := by
    apply Classical.byContradiction
    intro hno'
    have sub : M.MemberSubset ω n := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) o hno with eq|h|h
      · exact eq ▸ fun _ h => h
      · exact hno.transitive ω h
      · exact False.elim (hno' h)
    obtain ⟨r,hr⟩ := ZF.exists_inclusionInjection Z I sub
    obtain ⟨t,ht⟩ := ZF.exists_compositionInjection Z I hr hg.1
    exact ZF.omega_not_le_finite_l I Z hw k hk (ZF.exists_compositionInjection Z I ht hj)
  exact ⟨n,g,hn,hg⟩

theorem finite_function_space {ω n X F : M.Domain} (hw : M.IsOmega ω) (hn : M.mem n ω)
    (hX : Finite_d I ω X) (hF : M.IsFunctionSpace I F n X) : Finite_d I ω F := by
  obtainₛ P,hP := ⟪n × X⟫ using I
  have Pfin := ZF.finite_product_l I Z hw
    (show Finite_d I ω n from ⟨n,hn,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩) hX hP
  obtainₛ D,hD := ⟪𝒫(P)⟫
  have Dfin := ZF.finite_power_l Z I hw Pfin hD
  apply ZF.finite_subset_l I Z Dfin
  intro f hf
  apply (hD f).mpr
  intro p hp
  have hf' := (hF f).mp hf
  obtain ⟨i,x,hcode⟩ := hf'.1.1 p hp
  have hix : M.PairMember I i x f := ⟨p,hcode,hp⟩
  exact (hP p).mpr ⟨i,hf'.input_mem_of_pairMember hix,x,hf'.output_mem_of_pairMember hix,hcode⟩

set_predicate RangeEq_d / rangeeq_m (f S) in M using I :=
  ⟪Formula.satisfies_isRange_iff(S,f)⟫

theorem ob_range {P f S : M.Domain} (hf : Ob_d P f) (hS : M.IsRangeOf I S f) : Ob_d P S := by
  let φ : UnarySchema 1 := {code := closedₛ rangeeq_m (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  refine ob_closed_l Z P φ ρ (fun _ => hf) (fun V => ?_)
  have h : φ.denote ρ V ↔ RangeEq_d Z f V := readₛ rangeeq_sat_l Z ..
  exact h.trans ⟨fun h => Z.1.eq_of_same_members V S (fun x => (h x).trans (hS x).symm),fun eq => eq.symm ▸ hS⟩

set_predicate CompEq_d / compeq_m (f g h) in M using I :=
  ⟪Formula.satisfies_isRelation_iff(h) ∧ ∀ i v, Formula.satisfies_orderedPairMem_iff(i,v,h) ↔
    ∃ j, Formula.satisfies_orderedPairMem_iff(i,j,f) ∧ Formula.satisfies_orderedPairMem_iff(j,v,g)⟫

theorem ob_composition {P f g h : M.Domain} (hf : Ob_d P f) (hg : Ob_d P g)
    (hc : CompEq_d Z f g h) : Ob_d P h := by
  let φ : UnarySchema 2 := {code := closedₛ compeq_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 2 := (⟨fun _ => f,fun _ => f⟩ : Env M 1).push g
  refine ob_closed_l Z P φ ρ (Fin.cases hg (fun _ => hf)) (fun y => ?_)
  have hy : φ.denote ρ y ↔ CompEq_d Z f g y := readₛ compeq_sat_l Z ..
  exact hy.trans ⟨fun q => Structure.IsSetRelation.eq_of_pairMember_iff Z.1 q.1 hc.1
    (fun i v => (q.2 i v).trans (hc.2 i v).symm),fun eq => eq.symm ▸ hc⟩

/-- Any finite tuple from a finite set is OD from an enumeration
of that set (and the fixed base), because its index map is finite
and consists of ordinal pairs. -/
theorem tuple_ob_from_enum {ω P S n m s t p : M.Domain} (hw : M.IsOmega ω)
    (hn : M.mem n ω) (hm : M.mem m ω)
    (hs : M.IsSetBijectionFromTo I s n S) (ht : M.IsSetFunctionFromTo I t m S)
    (hp : I.Codes p P s) : Ob_d p t := by
  have hsOb := (ob_pair_components_l Z p (ob_parameter_l Z p) hp).2
  obtain ⟨sinv,hsinv,hsread⟩ := ZF.exists_inverseBijectionWithPairs Z I hs
  obtain ⟨j,hj,hjread⟩ := ZF.exists_compositionFunction Z I ht hsinv.1.1
  have hjOb := ob_finite_ordinal_map Z (P:=p) hw hm hn hj
  have hc : CompEq_d Z j s t := by
    refine ⟨ht.1.1,?_⟩
    intro i v
    constructor
    · intro hiv
      obtain ⟨k,hk,hvk⟩ := hsinv.1.1.2.2 v (ht.output_mem_of_pairMember hiv)
      exact ⟨k,(hjread i k).mpr ⟨ht.input_mem_of_pairMember hiv,v,hiv,hvk⟩,(hsread v k).mp hvk⟩
    · rintro ⟨k,hik,hkv⟩
      obtain ⟨_,v',hiv',hv'k⟩ := (hjread i k).mp hik
      have eq := hs.1.1.1.2 k v' v ((hsread v' k).mp hv'k) hkv
      exact eq ▸ hiv'
  exact ob_composition Z hjOb hsOb hc


set_predicate Alg_d / alg_m (ω A P S a) in M using I :=
  ⟪∃ n∈ω, ∃ s, Formula.satisfies_isFunctionFromTo_iff(s,n,S) ∧
    ∃ p, kpair_sat_l(p,P,s) ∧ ∃ Y, Y⊆A ∧ Finite_d(ω,Y) ∧ ob_sat_l(p,Y) ∧ a∈Y⟫

set_predicate Closure_d / closure_m (ω A P S C) in M using Z, I :=
  ⟪∀ a, a∈C ↔ alg_sat_l(ω,A,P,S,a)⟫

theorem alg_enum_iff {ω A P S n s p a : M.Domain} (hw : M.IsOmega ω) (hn : M.mem n ω)
    (hs : M.IsSetBijectionFromTo I s n S) (hp : I.Codes p P s) :
    Alg_d Z ω A P S a ↔ ∃ Y, M.MemberSubset Y A ∧ Finite_d I ω Y ∧ Ob_d p Y ∧ M.mem a Y := by
  constructor
  · rintro ⟨m,hm,t,ht,p',hp',Y,hYA,hYf,hYo,ha⟩
    have htO := tuple_ob_from_enum Z hw hn hm hs ht hp
    have hPO := (ob_pair_components_l Z p (ob_parameter_l Z p) hp).1
    have hp'O := ob_pair_l Z p hPO htO hp'
    exact ⟨Y,hYA,hYf,ob_trans_l Z hp'O hYo,ha⟩
  · rintro ⟨Y,hYA,hYf,hYo,ha⟩
    exact ⟨n,hn,s,hs.1.1,p,hp,Y,hYA,hYf,hYo,ha⟩

theorem closure_exists {ω A P S : M.Domain}
    (hw : M.IsOmega ω) (ha : Amorphous_d Z ω A) (hS : Finite_d I ω S) :
    ∃ C, Closure_d Z ω A P S C ∧ M.MemberSubset C A ∧ Finite_d I ω C := by
  obtain ⟨n,s,hn,hs⟩ := finite_enum Z hw hS
  obtain ⟨p,hp⟩ := I.total P s
  obtainₛ U,hU := ⟪𝒫(A)⟫
  obtainₛ X,hX := ⟪Y∈U | Finite_d(ω,Y) ∧ ob_sat_l(p,Y)⟫ using I
  obtain ⟨κ,hκ,hXκ⟩ := ob_family_injection Z (fun Y hY => ((hX Y).mp hY).2.2)
  obtainₛ C,hC := ⟪⋃X⟫
  have hc : Closure_d Z ω A P S C := fun a =>
    (hC a).trans ((show (∃ Y, M.mem Y X ∧ M.mem a Y) ↔
        ∃ Y, M.MemberSubset Y A ∧ Finite_d I ω Y ∧ Ob_d p Y ∧ M.mem a Y from
      ⟨fun ⟨Y,hY,ha⟩ => ⟨Y,(hU Y).mp ((hX Y).mp hY).1,((hX Y).mp hY).2.1,((hX Y).mp hY).2.2,ha⟩,
        fun ⟨Y,hYA,hYf,hYo,ha⟩ => ⟨Y,(hX Y).mpr ⟨(hU Y).mpr hYA,hYf,hYo⟩,ha⟩⟩).trans
      (alg_enum_iff Z hw hn hs hp).symm)
  exact ⟨C,hc,fun a ha => by
    obtain ⟨Y,hY,haY⟩ := (hC a).mp ha
    exact (hU Y).mp ((hX Y).mp hY).1 a haY,
    wellorderable_finite_union Z hw ha hκ hXκ
      (fun Y hY => ⟨(hU Y).mp ((hX Y).mp hY).1,((hX Y).mp hY).2.1⟩) C hC⟩

theorem closure_unique {ω A P S C C' : M.Domain} (h : Closure_d Z ω A P S C)
    (h' : Closure_d Z ω A P S C') : C=C' := Z.1.eq_of_same_members C C'
  (fun a => (h a).trans (h' a).symm)

theorem alg_mono {ω A P S T a : M.Domain} (hS : M.MemberSubset S T)
    (h : Alg_d Z ω A P S a) : Alg_d Z ω A P T a := by
  obtain ⟨n,hn,s,hs,p,hp,Y,hYA,hYf,hYo,ha⟩ := h
  exact ⟨n,hn,s,⟨hs.1,hs.2.1,fun i hi => by
    obtain ⟨v,hv,hiv⟩ := hs.2.2 i hi
    exact ⟨v,hS v hv,hiv⟩⟩,p,hp,Y,hYA,hYf,hYo,ha⟩

theorem closure_mono {ω A P S T C D : M.Domain}
    (hS : M.MemberSubset S T) (hc : Closure_d Z ω A P S C)
    (hd : Closure_d Z ω A P T D) : M.MemberSubset C D :=
  fun a ha => (hd a).mpr (alg_mono Z hS ((hc a).mp ha))

theorem ob_singleton {P a Y : M.Domain} (ha : Ob_d P a) (hY : ∀ x, M.mem x Y ↔ x=a) :
    Ob_d P Y := by
  obtainₛ z,hz := ⟪∅[M]⟫
  exact ob_insert Z (ob_ordinal_l Z P (Structure.IsOrdinal.of_no_members hz)) ha
    (fun x => (hY x).trans (or_iff_right (hz x)).symm)

set_predicate Value_d / value_m (f i x) in M using I :=
  ⟪Formula.satisfies_orderedPairMem_iff(i,x,f)⟫

theorem ob_value {P f i x : M.Domain} (hf : Ob_d P f) (hi : Ob_d P i)
    (hF : M.IsSetFunction I f) (hix : M.PairMember I i x f) : Ob_d P x := by
  let φ : UnarySchema 2 := {code := closedₛ value_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 2 := (⟨fun _ => f,fun _ => f⟩ : Env M 1).push i
  refine ob_closed_l Z P φ ρ (Fin.cases hi (fun _ => hf)) (fun y => ?_)
  have h : φ.denote ρ y ↔ Value_d Z f i y := readₛ value_sat_l Z ..
  exact h.trans ⟨fun h => hF.2 i y x h hix,fun eq => eq.symm ▸ hix⟩

theorem closure_extensive {ω A P S C : M.Domain} (hw : M.IsOmega ω)
    (hS : Finite_d I ω S) (hSA : M.MemberSubset S A) (hc : Closure_d Z ω A P S C) :
    M.MemberSubset S C := by
  obtain ⟨n,s,hn,hs⟩ := finite_enum Z hw hS
  obtain ⟨p,hp⟩ := I.total P s
  have hsO := (ob_pair_components_l Z p (ob_parameter_l Z p) hp).2
  intro a ha
  obtain ⟨i,hi,hia⟩ := hs.2 a ha
  have hiO := ob_ordinal_l Z p ((hw.isOrdinal (ZF.modelsKP Z)).mem
    ((hw.isOrdinal (ZF.modelsKP Z)).transitive n hn i hi))
  have haO := ob_value Z hsO hiO hs.1.1.1 hia
  obtainₛ Y,hY := ⟪{a}⟫
  have hyf : Finite_d I ω Y := by
    obtainₛ z,hz := ⟪∅[M]⟫
    exact ZF.finite_insert_l I Z hw (ZF.finite_empty_l I Z hw hz)
      (fun x => (hY x).trans (or_iff_right (hz x)).symm)
  exact (hc a).mpr ((alg_enum_iff Z hw hn hs hp).mpr ⟨Y,fun x hx => ((hY x).mp hx).symm ▸ hSA a ha,
    hyf,ob_singleton Z haO hY,(hY a).mpr rfl⟩)

theorem ob_closure_from_enum {ω A P S n s p C : M.Domain} (hw : M.IsOmega ω)
    (hAo : Ob_d P A) (hs : M.IsSetBijectionFromTo I s n S)
    (hp : I.Codes p P s) (hc : Closure_d Z ω A P S C) : Ob_d p C := by
  obtain ⟨hPo,hso⟩ := ob_pair_components_l Z p (ob_parameter_l Z p) hp
  have hSrange : M.IsRangeOf I S s := fun x =>
    ⟨fun hx => by obtain ⟨i,_,hix⟩ := hs.2 x hx; exact ⟨i,hix⟩,
      fun ⟨i,hix⟩ => hs.1.1.output_mem_of_pairMember hix⟩
  have hSo := ob_range Z hso hSrange
  let φ : UnarySchema 4 := {code := closedₛ closure_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ := (((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push A).push P).push S
  refine ob_closed_l Z p φ ρ (Fin.cases hSo (Fin.cases hPo
    (Fin.cases (ob_trans_l Z hPo hAo) (fun _ => ob_ordinal_l Z p (hw.isOrdinal (ZF.modelsKP Z)))))) (fun D => ?_)
  have h : φ.denote ρ D ↔ Closure_d Z ω A P S D := readₛ closure_sat_l Z Z.1 ..
  exact h.trans ⟨fun h => closure_unique Z h hc,fun eq => eq.symm ▸ hc⟩

set_predicate EvalPair_d / evalpair_m (P s q Y) in M using I :=
  ⟪∃ p, kpair_sat_l(p,P,s) ∧ Ob_eval_d(q,p,Y)⟫

theorem evalpair_unique {P s q Y Y' : M.Domain}
    (h : EvalPair_d Z P s q Y) (h' : EvalPair_d Z P s q Y') : Y=Y' := by
  obtain ⟨p,hp,hq⟩ := h
  obtain ⟨p',hp',hq'⟩ := h'
  have eq := I.unique hp hp'
  subst p'
  exact ob_eval_unique_l I Z hq hq'

set_predicate EvalUnion_d / evalunion_m (ω A P F q W) in M using Z, I :=
  ⟪∀ a, a∈W ↔ ∃ s∈F, ∃ Y, Y⊆A ∧ Finite_d(ω,Y) ∧ evalpair_sat_l(P,s,q,Y) ∧ a∈Y⟫

theorem eval_union_exists {ω A P F q : M.Domain} (hw : M.IsOmega ω) (hF : Finite_d I ω F) :
    ∃ W, EvalUnion_d Z ω A P F q W ∧ Finite_d I ω W ∧ M.MemberSubset W A := by
  obtainₛ U,hU := ⟪𝒫(A)⟫
  obtainₛ X,hX := ⟪Y∈U | Finite_d(ω,Y) ∧ ∃ s∈F, EvalPair_d(P,s,q,Y)⟫ using I
  obtainₛ F',hF' := ⟪s∈F | ∃ Y∈X, EvalPair_d(P,s,q,Y)⟫ using I
  obtainₛ g,hg,hread := ⟪s∈F' ↦ Y∈X | EvalPair_d(P,s,q,Y)⟫ using I
  case total =>
    intro s hs
    obtain ⟨_,Y,_,h⟩ := (hF' s).mp hs
    exact ⟨Y,h⟩
  case unique => exact fun _ _ _ _ h h' => evalpair_unique Z h h'
  case bound =>
    intro s Y hs h
    obtain ⟨_,V,hV,h'⟩ := (hF' s).mp hs
    exact (evalpair_unique Z h' h) ▸ hV
  have onto : M.IsSetSurjectiveOnto I g F' X := fun Y hY => by
    obtain ⟨_,_,s,hs,h⟩ := (hX Y).mp hY
    have hs' := (hF' s).mpr ⟨hs,Y,hY,h⟩
    exact ⟨s,hs',(hread s Y).mpr ⟨hs',h⟩⟩
  have Xfin := ZF.finite_image_l I Z hw (ZF.finite_subset_l I Z hF (fun s hs => ((hF' s).mp hs).1)) hg onto
  obtainₛ W,hW := ⟪⋃X⟫
  have Wread : EvalUnion_d Z ω A P F q W := fun a => (hW a).trans ⟨fun ⟨Y,hY,ha⟩ => by
    obtain ⟨hYU,hYf,s,hs,h⟩ := (hX Y).mp hY
    exact ⟨s,hs,Y,(hU Y).mp hYU,hYf,h,ha⟩,
    fun ⟨s,hs,Y,hYA,hYf,h,ha⟩ => ⟨Y,(hX Y).mpr ⟨(hU Y).mpr hYA,hYf,s,hs,h⟩,ha⟩⟩
  exact ⟨W,Wread,ZF.finite_union_family_l I Z hw Xfin (fun Y hY => ((hX Y).mp hY).2.1) hW,
    fun a ha => by obtain ⟨s,hs,Y,hYA,_,_,haY⟩ := (Wread a).mp ha; exact hYA a haY⟩

theorem ob_eval_union {ω A P F q W p : M.Domain}
    (hω : Ob_d p ω) (hA : Ob_d p A) (hP : Ob_d p P) (hF : Ob_d p F) (hq : Ob_d p q)
    (h : EvalUnion_d Z ω A P F q W) : Ob_d p W := by
  let φ : UnarySchema 5 := {code := closedₛ evalunion_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ := ((((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push A).push P).push F).push q
  refine ob_closed_l Z p φ ρ (Fin.cases hq (Fin.cases hF (Fin.cases hP (Fin.cases hA (fun _ => hω))))) (fun V => ?_)
  have h' : φ.denote ρ V ↔ EvalUnion_d Z ω A P F q V := readₛ evalunion_sat_l Z Z.1 ..
  exact h'.trans ⟨fun h' => Z.1.eq_of_same_members V W (fun a => (h' a).trans (h a).symm),fun eq => eq.symm ▸ h⟩

set_predicate FunctionSpaceEq_d / functionspaceeq_m (V X F) in M using I :=
  ⟪Formula.satisfies_isFunctionSpace_iff(F,V,X)⟫

theorem ob_function_space {p V X F : M.Domain} (hV : Ob_d p V) (hX : Ob_d p X)
    (hF : M.IsFunctionSpace I F V X) : Ob_d p F := by
  let φ : UnarySchema 2 := {code := closedₛ functionspaceeq_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 2 := (⟨fun _ => V,fun _ => V⟩ : Env M 1).push X
  refine ob_closed_l Z p φ ρ (Fin.cases hX (fun _ => hV)) (fun G => ?_)
  have h : φ.denote ρ G ↔ FunctionSpaceEq_d Z V X G := readₛ functionspaceeq_sat_l Z Z.1 ..
  exact h.trans ⟨fun h => Z.1.eq_of_same_members G F (fun g => (h g).trans (hF g).symm),fun eq => eq.symm ▸ hF⟩

theorem closure_idempotent {ω A P S C D : M.Domain}
    (hw : M.IsOmega ω) (hAo : Ob_d P A) (hS : Finite_d I ω S)
    (hC : Finite_d I ω C) (hCA : M.MemberSubset C A)
    (hc : Closure_d Z ω A P S C) (hd : Closure_d Z ω A P C D) : C=D := by
  have cd := closure_extensive Z hw hC hCA hd
  obtain ⟨n,s,hn,hs⟩ := finite_enum Z hw hS
  obtain ⟨p,hp⟩ := I.total P s
  have hCo := ob_closure_from_enum Z hw hAo hs hp hc
  have hPo := (ob_pair_components_l Z p (ob_parameter_l Z p) hp).1
  have hAo' := ob_trans_l Z hPo hAo
  have hωo := ob_ordinal_l Z p (hw.isOrdinal (ZF.modelsKP Z))
  apply Z.1.eq_of_same_members C D
  intro a
  refine ⟨cd a,?_⟩
  intro ha
  obtain ⟨m,hm,t,ht,p',hp',Y,hYA,hYf,hYo,haY⟩ := (hd a).mp ha
  obtain ⟨q,hq⟩ := (ob_code_l I Z).mp hYo
  have hqo := ob_ordinal_l Z p (hq.elim fun _ h => od_eval_ordinal_l I Z h.1)
  obtain ⟨F,hF⟩ := ZF.exists_functionSpace Z I m C
  have hFfin := finite_function_space Z hw hm hC hF
  have hFo := ob_function_space Z (ob_ordinal_l Z p ((hw.isOrdinal (ZF.modelsKP Z)).mem hm)) hCo hF
  obtain ⟨W,hW,hWf,hWA⟩ := eval_union_exists Z hw hFfin (A:=A) (P:=P) (q:=q)
  have hWo := ob_eval_union Z hωo hAo' hPo hFo hqo hW
  have haW := (hW a).mpr ⟨t,(hF t).mpr ht,Y,hYA,hYf,⟨p',hp',hq⟩,haY⟩
  exact (hc a).mpr ((alg_enum_iff Z hw hn hs hp).mpr ⟨W,hWA,hWf,hWo,haW⟩)


set_predicate NoSuccInjection_d / nosuccinjection_m (n) in M using I :=
  ⟪∀ m, Formula.satisfies_isSuccessor_iff(m,n) → ¬ Formula.satisfies_cardinalLessOrEqual_iff(m,n)⟫

theorem finite_succ_not_le {ω n k : M.Domain} (hw : M.IsOmega ω) (hn : M.mem n ω)
    (hk : M.SuccessorOf k n) : ¬ M.CardinalLessOrEqual I k n := by
  have h : ∀ n, M.mem n ω → NoSuccInjection_d Z n := by
    apply hw.induction
    · obtainₛ U,hU := ⟪n∈ω | NoSuccInjection_d(n)⟫ using I
      exact ⟨U,hU⟩
    · rintro e he k hk ⟨f,hf⟩
      obtain ⟨v,hv,h⟩ := hf.1.2.2 e hk.predecessor_mem
      exact he v hv
    · rintro n hn ih m hm k hk h
      have hY x : M.mem x m ↔ M.mem x k ∧ x≠m := by
        constructor
        · intro hx
          exact ⟨(hk x).mpr (Or.inl hx),fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) m (eq ▸ hx)⟩
        · rintro ⟨hx,hne⟩
          rcases (hk x).mp hx with hx|eq
          · exact hx
          · exact False.elim (hne (Z.1.eq_of_same_members x m eq))
      exact ih m hm (ZF.delete_bound_l I Z hm h hk.predecessor_mem hY)
  exact h n hn k hk

set_predicate InjExists_d / injexists_m (A n) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(n,A)⟫

theorem infinite_finite_injection {ω A n : M.Domain} (hw : M.IsOmega ω)
    (hInf : ¬ Finite_d I ω A) (hn : M.mem n ω) : M.CardinalLessOrEqual I n A := by
  have h : ∀ n, M.mem n ω → InjExists_d Z A n := by
    apply hw.induction
    · obtainₛ U,hU := ⟪n∈ω | InjExists_d(A,n)⟫ using I
      exact ⟨U,hU⟩
    · intro z hz
      exact ZF.exists_inclusionInjection Z I (fun i hi => False.elim (hz i hi))
    · intro n hn hI m hm
      obtain ⟨f,hf⟩ := hI
      obtain ⟨R,hR⟩ := ZF.exists_range_of_setFunction Z I hf.1.1 hf.1.2.1
      have hRf : M.IsSetFunctionFromTo I f n R := ⟨hf.1.1,hf.1.2.1,fun i hi => by
        obtain ⟨v,hv,hiv⟩ := hf.1.2.2 i hi
        exact ⟨v,(hR v).mpr ⟨i,hiv⟩,hiv⟩⟩
      have Rfin := ZF.finite_image_l I Z hw (show Finite_d I ω n from
        ⟨n,hn,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩) hRf
        (fun v hv => by obtain ⟨i,hiv⟩ := (hR v).mp hv; exact ⟨i,hf.1.input_mem_of_pairMember hiv,hiv⟩)
      have ex : ∃ a, M.mem a A ∧ ¬ M.mem a R := by
        apply Classical.byContradiction
        intro no
        exact hInf (ZF.finite_subset_l I Z Rfin (fun a ha => Classical.byContradiction (fun hn => no ⟨a,ha,hn⟩)))
      obtain ⟨a,ha,haR⟩ := ex
      obtain ⟨m',g,hm',hg,hend⟩ := ZF.fseq_end_exists_l I Z hw hn hf.1 ha
      obtain ⟨k,l,hd⟩ := hend
      have eq := hd.prefix_sequence.2.2.2.eq Z.1 hf.1.2.1
      subst l
      have eq := hd.source.2.2.2.eq Z.1 hg.2.1
      subst k
      have e := hm.eq Z.1 hd.length_successor
      subst m'
      have hentries := Fseq_end_d.entries_l I Z.1 (show Fseq_end_d I ω g f a from ⟨m,n,hd⟩) hf.1.2.1
      refine ⟨g,hg,?_⟩
      intro i j v hiv hjv
      rcases (hentries i v).mp hiv with h|⟨rfl,rfl⟩ <;> rcases (hentries j v).mp hjv with h'|⟨rfl,eq⟩
      · exact hf.2 i j v h h'
      · exact False.elim (haR ((hR a).mpr ⟨i,eq ▸ h⟩))
      · exact False.elim (haR ((hR v).mpr ⟨j,h'⟩))
      · rfl
  exact h n hn

theorem append_enum {ω A S n s a Sa : M.Domain} (hw : M.IsOmega ω) (hn : M.mem n ω)
    (hs : M.IsSetBijectionFromTo I s n S) (hSA : M.MemberSubset S A)
    (ha : M.mem a A) (hna : ¬ M.mem a S)
    (hSa : ∀ x, M.mem x Sa ↔ M.mem x S ∨ x=a) :
    ∃ m t, M.mem m ω ∧ M.IsSetBijectionFromTo I t m Sa ∧ Fseq_end_d I ω t s a := by
  have hsA : M.IsSetFunctionFromTo I s n A := ⟨hs.1.1.1,hs.1.1.2.1,fun i hi => by
    obtain ⟨v,hv,hiv⟩ := hs.1.1.2.2 i hi
    exact ⟨v,hSA v hv,hiv⟩⟩
  obtain ⟨m,t,hm,ht,hend⟩ := ZF.fseq_end_exists_l I Z hw hn hsA ha
  have hread := Fseq_end_d.entries_l I Z.1 hend hsA.2.1
  have htf : M.IsSetFunctionFromTo I t m Sa := ⟨ht.1,ht.2.1,fun i hi => by
    obtain ⟨v,hv,hiv⟩ := ht.2.2 i hi
    exact ⟨v,(hSa v).mpr ((hread i v).mp hiv |>.elim
      (fun h => Or.inl (hs.1.1.output_mem_of_pairMember h)) (fun h => Or.inr h.2)),hiv⟩⟩
  refine ⟨m,t,hm,⟨⟨htf,?_⟩,?_⟩,hend⟩
  · intro i j v hiv hjv
    rcases (hread i v).mp hiv with h|⟨rfl,rfl⟩ <;> rcases (hread j v).mp hjv with h'|⟨rfl,eq⟩
    · exact hs.1.2 i j v h h'
    · exact False.elim (hna (eq ▸ hs.1.1.output_mem_of_pairMember h))
    · exact False.elim (hna (hs.1.1.output_mem_of_pairMember h'))
    · rfl
  · intro v hv
    rcases (hSa v).mp hv with hv|eq
    · obtain ⟨i,hi,hiv⟩ := hs.2 v hv
      have hit := (hread i v).mpr (Or.inl hiv)
      exact ⟨i,ht.input_mem_of_pairMember hit,hit⟩
    · subst v
      have hna := (hread n a).mpr (Or.inr ⟨rfl,rfl⟩)
      exact ⟨n,ht.input_mem_of_pairMember hna,hna⟩

set_predicate AppendEval_d / appendeval_m (ω P s a q Y) in M using Z, I :=
  ⟪∃ t, fseq_end_sat_l(ω,t,s,a) ∧ evalpair_sat_l(P,t,q,Y)⟫

theorem append_eval_unique {ω P s a q Y Y' : M.Domain}
    (h : AppendEval_d Z ω P s a q Y) (h' : AppendEval_d Z ω P s a q Y') : Y=Y' := by
  obtain ⟨t,ht,hq⟩ := h
  obtain ⟨t',ht',hq'⟩ := h'
  have eq := fseq_end_rebuild_l I Z.1 ht ht'
  subst t'
  exact evalpair_unique Z hq hq'

set_predicate SmallRel_d / smallrel_m (ω A P s q m a b) in M using Z, I :=
  ⟪∃ Y, appendeval_sat_l(ω,P,s,a,q,Y) ∧ Y⊆A ∧ Formula.satisfies_cardinalLessOrEqual_iff(Y,m) ∧ b∈Y⟫

set_predicate ReverseFiber_d / reversefiber_m (ω A P s q m b B) in M using Z,I :=
  ⟪∀ a, a∈B ↔ a∈A ∧ smallrel_sat_l(ω,A,P,s,q,m,a,b)⟫

set_predicate CofiniteRev_d / cofiniterev_m (ω A P s q m b) in M using Z,I :=
  ⟪∃ C, Finite_d(ω,C) ∧ (∀ a, a∈C ↔ a∈A ∧ ¬ smallrel_sat_l(ω,A,P,s,q,m,a,b))⟫

set_predicate AllCofinite_d / allcofinite_m (ω A P s q m D) in M using Z,I :=
  ⟪∀ b, b∈D ↔ b∈A ∧ cofiniterev_sat_l(ω,A,P,s,q,m,b)⟫

/-- The set of cofinite reverse fibres of an m-bounded relation is finite.
Here m is an actual internal natural ordinal and may be nonstandard. -/
theorem cofinite_fibers_finite {ω A P s q m D : M.Domain} (hw : M.IsOmega ω)
    (hAinf : ¬ Finite_d I ω A) (hm : M.mem m ω) (hD : AllCofinite_d Z ω A P s q m D) :
    Finite_d I ω D := by
  classical
  apply Classical.byContradiction
  intro hDinf
  obtain ⟨k,hk,hkw⟩ := hw.1.2 m hm
  obtain ⟨f,hf⟩ := infinite_finite_injection Z hw hDinf hkw
  obtain ⟨V,hV⟩ := ZF.exists_range_of_setFunction Z I hf.1.1 hf.1.2.1
  have hVf : M.IsSetFunctionFromTo I f k V := ⟨hf.1.1,hf.1.2.1,fun i hi => by
    obtain ⟨b,hb,hib⟩ := hf.1.2.2 i hi
    exact ⟨b,(hV b).mpr ⟨i,hib⟩,hib⟩⟩
  have Vfin := ZF.finite_image_l I Z hw
    (show Finite_d I ω k from ⟨k,hkw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩) hVf
    (fun b hb => by obtain ⟨i,hib⟩ := (hV b).mp hb; exact ⟨i,hf.1.input_mem_of_pairMember hib,hib⟩)
  have VD : M.MemberSubset V D := fun b hb => by
    obtain ⟨i,hib⟩ := (hV b).mp hb
    exact hf.1.output_mem_of_pairMember hib
  obtainₛ U,hU := ⟪𝒫(A)⟫
  obtainₛ F,hF := ⟪C∈U | Finite_d(ω,C) ∧ ∃ b∈V,
    ∀ a, a∈C ↔ a∈A ∧ ¬ smallrel_sat_l(ω,A,P,s,q,m,a,b)⟫ using I
  obtainₛ g,hg,hgread := ⟪b∈V ↦ C∈F | ∀ a, a∈C ↔ a∈A ∧ ¬ smallrel_sat_l(ω,A,P,s,q,m,a,b)⟫ using I
  case total =>
    intro b hb
    obtain ⟨_,C,hCf,hC⟩ := (hD b).mp (VD b hb)
    exact ⟨C,hC⟩
  case unique =>
    intro b _ C C' hC hC'
    exact Z.1.eq_of_same_members C C' (fun a => (hC a).trans (hC' a).symm)
  case bound =>
    intro b C hb hC
    obtain ⟨_,C',hC'f,hC'⟩ := (hD b).mp (VD b hb)
    have eq := Z.1.eq_of_same_members C C' (fun a => (hC a).trans (hC' a).symm)
    subst C'
    exact (hF C).mpr ⟨(hU C).mpr (fun a ha => ((hC a).mp ha).1),hC'f,b,hb,hC⟩
  have onto : M.IsSetSurjectiveOnto I g V F := fun C hC => by
    obtain ⟨_,_,b,hb,h⟩ := (hF C).mp hC
    exact ⟨b,hb,(hgread b C).mpr ⟨hb,h⟩⟩
  have Ffin := ZF.finite_image_l I Z hw Vfin hg onto
  obtainₛ W,hW := ⟪⋃F⟫
  have Wfin := ZF.finite_union_family_l I Z hw Ffin (fun C hc => ((hF C).mp hc).2.1) hW
  have ex : ∃ a, M.mem a A ∧ ¬ M.mem a W := by
    apply Classical.byContradiction
    intro no
    exact hAinf (ZF.finite_subset_l I Z Wfin (fun a ha => Classical.byContradiction (fun h => no ⟨a,ha,h⟩)))
  obtain ⟨a,ha,haW⟩ := ex
  have rel b (hb : M.mem b V) : SmallRel_d Z ω A P s q m a b := by
    obtain ⟨C,hC,hbC⟩ := hg.2.2 b hb
    apply Classical.byContradiction
    intro h
    exact haW ((hW a).mpr ⟨C,hC,(((hgread b C).mp hbC).2 a).mpr ⟨ha,h⟩⟩)
  obtain ⟨b,hb,hmb⟩ := hVf.2.2 m hk.predecessor_mem
  obtain ⟨Y,hY,hYA,hYm,hbY⟩ := rel b hb
  have sub : M.MemberSubset V Y := fun c hc => by
    obtain ⟨Y',hY',_,_,hcY⟩ := rel c hc
    exact (append_eval_unique Z hY' hY) ▸ hcY
  obtain ⟨j,hj⟩ := ZF.exists_inclusionInjection Z I sub
  obtain ⟨l,hl⟩ := hYm
  obtain ⟨r,hr⟩ := ZF.exists_compositionInjection Z I (show M.IsSetInjectionFromTo I f k V from ⟨hVf,hf.2⟩) hj
  exact finite_succ_not_le Z hw hm hk (ZF.exists_compositionInjection Z I hr hl)


set_predicate Prefix_d / prefix_m (ω t s) in M using I, Z.1 :=
  ⟪∃ a, fseq_end_sat_l(ω,t,s,a)⟫
set_predicate Last_d / last_m (ω t a) in M using I, Z.1 :=
  ⟪∃ s, fseq_end_sat_l(ω,t,s,a)⟫

theorem ob_prefix_last {ω P t s a : M.Domain} (hw : M.IsOmega ω)
    (hto : Ob_d P t) (hend : Fseq_end_d I ω t s a) :
    Ob_d P s ∧ Ob_d P a := by
  have hω := ob_ordinal_l Z P (hw.isOrdinal (ZF.modelsKP Z))
  let ρ := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push t
  have ho : ∀ i, Ob_d P (ρ.bound i) := Fin.cases hto (fun _ => hω)
  constructor
  · let φ : UnarySchema 2 := {code := closedₛ prefix_m (.bound 2) (.bound 1) .newest}
    refine ob_closed_l Z P φ ρ ho (fun y => ?_)
    have h : φ.denote ρ y ↔ Prefix_d Z ω t y := readₛ prefix_sat_l Z ..
    exact h.trans ⟨fun ⟨b,hb⟩ => (fseq_end_unique_l I Z.1 hb hend).1, fun eq => ⟨a,eq.symm ▸ hend⟩⟩
  · let φ : UnarySchema 2 := {code := closedₛ last_m (.bound 2) (.bound 1) .newest}
    refine ob_closed_l Z P φ ρ ho (fun y => ?_)
    have h : φ.denote ρ y ↔ Last_d Z ω t y := readₛ last_sat_l Z ..
    exact h.trans ⟨fun ⟨r,hr⟩ => (fseq_end_unique_l I Z.1 hr hend).2, fun eq => ⟨s,eq.symm ▸ hend⟩⟩

theorem ob_reverse_fiber {p ω A P s q m b B : M.Domain}
    (hω : Ob_d p ω) (hA : Ob_d p A) (hP : Ob_d p P) (hs : Ob_d p s)
    (hq : Ob_d p q) (hm : Ob_d p m) (hb : Ob_d p b)
    (hB : ReverseFiber_d Z ω A P s q m b B) : Ob_d p B := by
  let φ : UnarySchema 7 := {code := closedₛ reversefiber_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ := ((((((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push A).push P).push s).push q).push m).push b
  refine ob_closed_l Z p φ ρ (Fin.cases hb (Fin.cases hm (Fin.cases hq (Fin.cases hs
    (Fin.cases hP (Fin.cases hA (fun _ => hω))))))) (fun C => ?_)
  have h : φ.denote ρ C ↔ ReverseFiber_d Z ω A P s q m b C := readₛ reversefiber_sat_l Z Z.1 ..
  exact h.trans ⟨fun h => Z.1.eq_of_same_members C B (fun a => (h a).trans (hB a).symm),fun eq => eq.symm ▸ hB⟩

theorem ob_allcofinite {p ω A P s q m D : M.Domain}
    (hω : Ob_d p ω) (hA : Ob_d p A) (hP : Ob_d p P) (hs : Ob_d p s)
    (hq : Ob_d p q) (hm : Ob_d p m)
    (hD : AllCofinite_d Z ω A P s q m D) : Ob_d p D := by
  let φ : UnarySchema 6 := {code := closedₛ allcofinite_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ := (((((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push A).push P).push s).push q).push m
  refine ob_closed_l Z p φ ρ (Fin.cases hm (Fin.cases hq (Fin.cases hs
    (Fin.cases hP (Fin.cases hA (fun _ => hω)))))) (fun C => ?_)
  have h : φ.denote ρ C ↔ AllCofinite_d Z ω A P s q m C := readₛ allcofinite_sat_l Z Z.1 ..
  exact h.trans ⟨fun h => Z.1.eq_of_same_members C D (fun a => (h a).trans (hD a).symm),fun eq => eq.symm ▸ hD⟩

/-- Exchange for the actual ambient-ZF finite algebraic closure. -/
theorem closure_exchange {ω A P S C a b Sa Sb Ca Cb : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (hAo : Ob_d P A)
    (hS : Finite_d I ω S) (hSA : M.MemberSubset S A)
    (hC : Closure_d Z ω A P S C) (ha : M.mem a A) (hb : M.mem b A)
    (haC : ¬ M.mem a C) (hbC : ¬ M.mem b C)
    (hSa : ∀ x, M.mem x Sa ↔ M.mem x S ∨ x=a)
    (hSb : ∀ x, M.mem x Sb ↔ M.mem x S ∨ x=b)
    (hCa : Closure_d Z ω A P Sa Ca) (hCb : Closure_d Z ω A P Sb Cb) :
    M.mem b Ca → M.mem a Cb := by
  intro hbCa
  have ext := closure_extensive Z hw hS hSA hC
  obtain ⟨n,s,hn,hs⟩ := finite_enum Z hw hS
  obtain ⟨na,sa,hna,hsa,henda⟩ := append_enum Z hw hn hs hSA ha (fun h => haC (ext a h)) hSa
  obtain ⟨nb,sb,hnb,hsb,hendb⟩ := append_enum Z hw hn hs hSA hb (fun h => hbC (ext b h)) hSb
  obtain ⟨pa,hpa⟩ := I.total P sa
  obtain ⟨pb,hpb⟩ := I.total P sb
  obtain ⟨p,hp⟩ := I.total P s
  obtain ⟨Y,hYA,hYf,hYo,hbY⟩ := (alg_enum_iff Z hw hna hsa hpa).mp ((hCa b).mp hbCa)
  obtain ⟨m,hm,hYm⟩ := hYf
  obtain ⟨q,hq⟩ := (ob_code_l I Z).mp hYo
  have hqo := hq.elim fun _ h => od_eval_ordinal_l I Z h.1
  have hωo := hw.isOrdinal (ZF.modelsKP Z)
  have hr : SmallRel_d Z ω A P s q m a b := ⟨Y,⟨sa,henda,pa,hpa,hq⟩,hYA,hYm,hbY⟩
  obtainₛ B,hB₀ := ⟪u∈A | smallrel_sat_l(ω,A,P,s,q,m,u,b)⟫ using I
  have hB : ReverseFiber_d Z ω A P s q m b B := hB₀
  have hBA : M.MemberSubset B A := fun u hu => ((hB u).mp hu).1
  have haB := (hB a).mpr ⟨ha,hr⟩
  rcases finite_or_cofinite Z hA hBA with hBfin|⟨W,hW,hWfin⟩
  · have hPsb := ob_pair_components_l Z pb (ob_parameter_l Z pb) hpb
    have hso := ob_prefix_last Z hw hPsb.2 hendb
    have hBo := ob_reverse_fiber Z (ob_ordinal_l Z pb hωo) (ob_trans_l Z hPsb.1 hAo)
      hPsb.1 hso.1 (ob_ordinal_l Z pb hqo) (ob_ordinal_l Z pb (hωo.mem hm)) hso.2 hB
    exact (hCb a).mpr ((alg_enum_iff Z hw hnb hsb hpb).mpr ⟨B,hBA,hBfin,hBo,haB⟩)
  · obtainₛ D,hD₀ := ⟪c∈A | cofiniterev_sat_l(ω,A,P,s,q,m,c)⟫ using I
    have hD : AllCofinite_d Z ω A P s q m D := hD₀
    have hDfin := cofinite_fibers_finite Z hw hA.1 hm hD
    have hDA : M.MemberSubset D A := fun c hc => ((hD c).mp hc).1
    have hbD := (hD b).mpr ⟨hb,W,hWfin,fun u => (hW u).trans (by
      rw [hB u]; constructor
      · rintro ⟨hu,hn⟩; exact ⟨hu,fun h => hn ⟨hu,h⟩⟩
      · rintro ⟨hu,hn⟩; exact ⟨hu,fun h => hn h.2⟩)⟩
    have hPs := ob_pair_components_l Z p (ob_parameter_l Z p) hp
    have hDo := ob_allcofinite Z (ob_ordinal_l Z p hωo) (ob_trans_l Z hPs.1 hAo)
      hPs.1 hPs.2 (ob_ordinal_l Z p hqo) (ob_ordinal_l Z p (hωo.mem hm)) hD
    exact False.elim (hbC ((hC b).mpr ((alg_enum_iff Z hw hn hs hp).mpr ⟨D,hDA,hDfin,hDo,hbD⟩)))


/-- A fixed-parameter OD type of a genuine internal tuple. Unlike a
metatheoretic list of standard formulas, this ranges over all internal
ordinal-definable sets, allowing internal finite conjunctions. -/
set_predicate TypeEq_d / typeeq_m (P s t) in M :=
  ⟪∀ R, ob_sat_l(P,R) → (s∈R ↔ t∈R)⟫

theorem type_transfer {n : Nat} {P T s t : M.Domain}
    (h : TypeEq_d P s t) (hT : Ob_d P T) (hs : M.mem s T) (ht : M.mem t T)
    (φ : UnarySchema n) (ρ : Env M n) (ho : ∀ i, Ob_d P (ρ.bound i)) :
    φ.denote ρ s ↔ φ.denote ρ t := by
  obtain ⟨R,hRo,hR⟩ := oa_separation_l Z false P φ ρ
    (fun i => oa_bracket_l.mpr (ho i)) (oa_bracket_l.mpr hT)
  exact ⟨fun hφ => ((hR t).mp ((h R (oa_bracket_l.mp hRo)).mp ((hR s).mpr ⟨hs,hφ⟩))).2,
    fun hφ => ((hR s).mp ((h R (oa_bracket_l.mp hRo)).mpr ((hR t).mpr ⟨ht,hφ⟩))).2⟩

theorem ob_predicate_set {n : Nat} {P T R : M.Domain} (hT : Ob_d P T)
    (φ : UnarySchema n) (ρ : Env M n) (ho : ∀ i, Ob_d P (ρ.bound i))
    (hR : ∀ x, M.mem x R ↔ M.mem x T ∧ φ.denote ρ x) : Ob_d P R := by
  obtain ⟨R',hRo,hR'⟩ := oa_separation_l Z false P φ ρ
    (fun i => oa_bracket_l.mpr (ho i)) (oa_bracket_l.mpr hT)
  exact (Z.1.eq_of_same_members R' R (fun x => (hR' x).trans (hR x).symm)) ▸ oa_bracket_l.mp hRo

set_predicate AppIn_d / appin_m (ω s a R) in M using I, Z.1 :=
  ⟪∃ t∈R, fseq_end_sat_l(ω,t,s,a)⟫

set_predicate AppFiber_d / appfiber_m (ω A s R U) in M using Z,I :=
  ⟪∀ a, a∈U ↔ a∈A ∧ appin_sat_l(ω,s,a,R)⟫

theorem app_fiber {ω A s R : M.Domain} :
    ∃ U, AppFiber_d Z ω A s R U := by
  obtainₛ U,hU := ⟪a∈A | appin_sat_l(ω,s,a,R)⟫ using I
  exact ⟨U,hU⟩

theorem ob_app_fiber {ω A s R U p : M.Domain}
    (hω : Ob_d p ω) (hA : Ob_d p A) (hs : Ob_d p s) (hR : Ob_d p R)
    (hU : AppFiber_d Z ω A s R U) : Ob_d p U := by
  let φ : UnarySchema 4 := {code := closedₛ appfiber_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ := (((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push A).push s).push R
  refine ob_closed_l Z p φ ρ (Fin.cases hR (Fin.cases hs (Fin.cases hA (fun _ => hω)))) (fun V => ?_)
  have h : φ.denote ρ V ↔ AppFiber_d Z ω A s R V := readₛ appfiber_sat_l Z ..
  exact h.trans ⟨fun h => Z.1.eq_of_same_members V U (fun a => (h a).trans (hU a).symm),fun eq => eq.symm ▸ hU⟩

set_predicate AppNotFiber_d / appnotfiber_m (ω A s R W) in M using Z,I :=
  ⟪∀ a, a∈W ↔ a∈A ∧ ¬ appin_sat_l(ω,s,a,R)⟫

set_predicate AppCofin_d / appcofin_m (ω A R s) in M using Z,I :=
  ⟪∃ W, Finite_d(ω,W) ∧ ∀ a, a∈W ↔ a∈A ∧ ¬ appin_sat_l(ω,s,a,R)⟫

/-- A point outside the closure sees exactly the cofinite OD fibres
above an enumeration of the base. -/
theorem nonalg_fiber {ω A P S n s C a R t : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (hAo : Ob_d P A)
    (hn : M.mem n ω) (hs : M.IsSetBijectionFromTo I s n S)
    (hc : Closure_d Z ω A P S C) (ha : M.mem a A) (haC : ¬ M.mem a C)
    (hR : Ob_d P R) (hend : Fseq_end_d I ω t s a) :
    M.mem t R ↔ AppCofin_d Z ω A R s := by
  obtain ⟨p,hp⟩ := I.total P s
  have hPs := ob_pair_components_l Z p (ob_parameter_l Z p) hp
  obtain ⟨U,hU⟩ := app_fiber Z (ω:=ω) (A:=A) (s:=s) (R:=R)
  have hUA : M.MemberSubset U A := fun x hx => ((hU x).mp hx).1
  have hUo := ob_app_fiber Z (ob_ordinal_l Z p (hw.isOrdinal (ZF.modelsKP Z)))
    (ob_trans_l Z hPs.1 hAo) hPs.2 (ob_trans_l Z hPs.1 hR) hU
  have htU : M.mem t R ↔ M.mem a U := by
    refine ⟨fun h => (hU a).mpr ⟨ha,t,h,hend⟩,?_⟩
    intro h
    obtain ⟨_,t',ht',h'⟩ := (hU a).mp h
    exact (fseq_end_rebuild_l I Z.1 h' hend) ▸ ht'
  have noW {W : M.Domain} (hW : ∀ x, M.mem x W ↔ M.mem x A ∧ ¬ AppIn_d Z ω s x R) (hf : Finite_d I ω W) :
      ¬ M.mem a W := by
    have Wsub : M.MemberSubset W A := fun x hx => ((hW x).mp hx).1
    let φ : UnarySchema 4 := {code := closedₛ appnotfiber_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
    let ρ := (((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push A).push s).push R
    have hWo : Ob_d p W := by
      refine ob_closed_l Z p φ ρ (Fin.cases (ob_trans_l Z hPs.1 hR) (Fin.cases hPs.2
        (Fin.cases (ob_trans_l Z hPs.1 hAo) (fun _ => ob_ordinal_l Z p (hw.isOrdinal (ZF.modelsKP Z)))))) (fun V => ?_)
      have h : φ.denote ρ V ↔ AppNotFiber_d Z ω A s R V := readₛ appnotfiber_sat_l Z ..
      exact h.trans ⟨fun h => Z.1.eq_of_same_members V W (fun x => (h x).trans (hW x).symm),fun eq => eq.symm ▸ hW⟩
    exact fun hWa => haC ((hc a).mpr ((alg_enum_iff Z hw hn hs hp).mpr ⟨W,Wsub,hf,hWo,hWa⟩))
  constructor
  · intro ht
    rcases finite_or_cofinite Z hA hUA with hfin|⟨W,hW,hf⟩
    · exact False.elim (haC ((hc a).mpr ((alg_enum_iff Z hw hn hs hp).mpr ⟨U,hUA,hfin,hUo,htU.mp ht⟩)))
    · refine ⟨W,hf,fun x => (hW x).trans ?_⟩
      rw [hU x]
      exact ⟨fun ⟨hx,h⟩ => ⟨hx,fun h' => h ⟨hx,h'⟩⟩,
        fun ⟨hx,h⟩ => ⟨hx,fun h' => h h'.2⟩⟩
  · rintro ⟨W,hf,hW⟩
    have no := noW hW hf
    apply htU.mpr
    exact (hU a).mpr ⟨ha,Classical.byContradiction (fun h => no ((hW a).mpr ⟨ha,h⟩))⟩

/-- Appending arbitrary fresh nonalgebraic points to equal types preserves
the OD type. The assertion is valid for all internal finite base lengths. -/
theorem append_type_nonalgebraic {ω A P S S' n s s' C C' a a' t t' : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (hAo : Ob_d P A)
    (hn : M.mem n ω) (hs : M.IsSetBijectionFromTo I s n S) (hs' : M.IsSetBijectionFromTo I s' n S')
    (hSA : M.MemberSubset S A) (hS'A : M.MemberSubset S' A)
    (htype : TypeEq_d P s s') (hc : Closure_d Z ω A P S C) (hc' : Closure_d Z ω A P S' C')
    (ha : M.mem a A) (ha' : M.mem a' A) (hna : ¬ M.mem a C) (hna' : ¬ M.mem a' C')
    (hend : Fseq_end_d I ω t s a) (hend' : Fseq_end_d I ω t' s' a') : TypeEq_d P t t' := by
  obtain ⟨T,hT⟩ := ZF.exists_functionSpace Z I n A
  have Tmem {r D : M.Domain} (hr : M.IsSetBijectionFromTo I r n D) (hDA : M.MemberSubset D A) : M.mem r T := by
    exact (hT r).mpr ⟨hr.1.1.1,hr.1.1.2.1,fun i hi => by
      obtain ⟨v,hv,hiv⟩ := hr.1.1.2.2 i hi
      exact ⟨v,hDA v hv,hiv⟩⟩
  have hTob := ob_function_space Z (ob_ordinal_l Z P ((hw.isOrdinal (ZF.modelsKP Z)).mem hn)) hAo hT
  intro R hR
  let φ : UnarySchema 3 := {code := closedₛ appcofin_m (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ := ((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push A).push R
  have h : ∀ r, φ.denote ρ r ↔ AppCofin_d Z ω A R r := fun r => readₛ appcofin_sat_l Z Z.1 ..
  have tr := type_transfer Z htype hTob (Tmem hs hSA) (Tmem hs' hS'A) φ ρ
    (Fin.cases hR (Fin.cases hAo (fun _ => ob_ordinal_l Z P (hw.isOrdinal (ZF.modelsKP Z)))))
  exact (nonalg_fiber Z hw hA hAo hn hs hc ha hna hR hend).trans
    ((h s).symm.trans (tr.trans ((h s').trans (nonalg_fiber Z hw hA hAo hn hs' hc' ha' hna' hR hend').symm)))


set_predicate Trace_d / trace_m (T R x) in M :=
  ⟪x∈T ∧ x∈R⟫
set_predicate NegTrace_d / negtrace_m (T R x) in M :=
  ⟪x∈T ∧ x∉R⟫

theorem distinguish_types {P T u v : M.Domain} (hT : Ob_d P T)
    (hu : M.mem u T) (_hv : M.mem v T) (hne : ¬ TypeEq_d P u v) :
    ∃ R, Ob_d P R ∧ M.MemberSubset R T ∧ M.mem u R ∧ ¬ M.mem v R := by
  classical
  obtain ⟨R,hRo,hn⟩ : ∃ R, Ob_d P R ∧ ¬ (M.mem u R ↔ M.mem v R) := by
    apply Classical.byContradiction
    intro no
    apply hne
    intro R hR
    exact Classical.byContradiction (fun h => no ⟨R,hR,h⟩)
  by_cases h : M.mem u R
  · let φ : UnarySchema 2 := {code := closedₛ trace_m (.bound 2) (.bound 1) .newest}
    let ρ := (⟨fun _ => T,fun _ => T⟩ : Env M 1).push R
    obtain ⟨X,hXo,hX⟩ := oa_separation_l Z false P φ ρ (Fin.cases (oa_bracket_l.mpr hRo)
      (fun _ => oa_bracket_l.mpr hT)) (oa_bracket_l.mpr hT)
    have hread : ∀ x, M.mem x X ↔ M.mem x T ∧ M.mem x R := fun x => (hX x).trans
      (show (M.mem x T ∧ (M.mem x T ∧ M.mem x R)) ↔ M.mem x T ∧ M.mem x R from ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩)
    exact ⟨X,oa_bracket_l.mp hXo,fun x hx => ((hread x).mp hx).1,(hread u).mpr ⟨hu,h⟩,
      fun hvX => hn ⟨fun _ => ((hread v).mp hvX).2,fun _ => h⟩⟩
  · let φ : UnarySchema 2 := {code := closedₛ negtrace_m (.bound 2) (.bound 1) .newest}
    let ρ := (⟨fun _ => T,fun _ => T⟩ : Env M 1).push R
    obtain ⟨X,hXo,hX⟩ := oa_separation_l Z false P φ ρ (Fin.cases (oa_bracket_l.mpr hRo)
      (fun _ => oa_bracket_l.mpr hT)) (oa_bracket_l.mpr hT)
    have hread : ∀ x, M.mem x X ↔ M.mem x T ∧ ¬ M.mem x R := fun x => (hX x).trans
      (show (M.mem x T ∧ (M.mem x T ∧ ¬ M.mem x R)) ↔ M.mem x T ∧ ¬ M.mem x R from ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩)
    exact ⟨X,oa_bracket_l.mp hXo,fun x hx => ((hread x).mp hx).1,(hread u).mpr ⟨hu,h⟩,
      fun hvX => hn ⟨fun huR => False.elim (h huR),fun hvR => False.elim (((hread v).mp hvX).2 hvR)⟩⟩

set_predicate AllMembers_d / allmembers_m (F x) in M :=
  ⟪∀ Q∈F, x∈Q⟫

set_predicate LeastSeparator_d / leastseparator_m (κ O j u v R) in M using I :=
  ⟪R∈O ∧ u∈R ∧ v∉R ∧ ∃ i∈κ, Formula.satisfies_orderedPairMem_iff(R,i,j) ∧
    ∀ k∈i, ¬ ∃ S∈O, u∈S ∧ v∉S ∧ Formula.satisfies_orderedPairMem_iff(S,k,j)⟫

theorem least_separator_unique {κ O j u v R S : M.Domain} (hκ : M.IsOrdinal κ)
    (hj : M.IsSetInjectionFromTo I j O κ)
    (hR : LeastSeparator_d Z κ O j u v R) (hS : LeastSeparator_d Z κ O j u v S) :
    R=S := by
  obtain ⟨hRO,huR,hvR,i,hi,hRi,hmin⟩ := hR
  obtain ⟨hSO,huS,hvS,k,hk,hSk,hmin'⟩ := hS
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (hκ.mem hi) (hκ.mem hk) with eq|hik|hki
  · exact hj.2 R S i hRi (eq.symm ▸ hSk)
  · exact False.elim (hmin' i hik ⟨R,hRO,huR,hvR,hRi⟩)
  · exact False.elim (hmin k hki ⟨S,hSO,huS,hvS,hSk⟩)

theorem least_separator_exists {κ O j u v : M.Domain} (hκ : M.IsOrdinal κ)
    (hj : M.IsSetInjectionFromTo I j O κ) (h : ∃ R, M.mem R O ∧ M.mem u R ∧ ¬ M.mem v R) :
    ∃ R, LeastSeparator_d Z κ O j u v R := by
  obtain ⟨R,hRO,hu,hv⟩ := h
  obtain ⟨i,hi,hRi⟩ := hj.1.2.2 R hRO
  obtainₛ D,hD := ⟪k∈κ | ∃ S∈O, u∈S ∧ v∉S ∧ Formula.satisfies_orderedPairMem_iff(S,k,j)⟫ using I
  have hiD := (hD i).mpr ⟨hi,R,hRO,hu,hv,hRi⟩
  obtain ⟨l,hl,hmin⟩ := hκ.least_eq_l Z.1 (fun x hx => ((hD x).mp hx).1) ⟨i,hiD⟩
  obtain ⟨hlκ,S,hSO,huS,hvS,hSl⟩ := (hD l).mp hl
  exact ⟨S,hSO,huS,hvS,l,hlκ,hSl,fun k hk ⟨Q,hQO,huQ,hvQ,hQk⟩ =>
    (hκ.wellOrder.linear.irrefl l hlκ (hκ.wellOrder.linear.trans l hlκ k (hκ.transitive l hlκ k hk) l hlκ
      (by
        rcases hmin k ((hD k).mpr ⟨hκ.transitive l hlκ k hk,Q,hQO,huQ,hvQ,hQk⟩) with h|h
        · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP Z) l (h ▸ hk))
        · exact h) hk))⟩

/-- A single OD predicate separates a point from an internally finite set
of other types. The ordinal codes choose separators inside the model,
not via host choice on a nonstandard family. -/
theorem finite_type_separation {ω P T u U : M.Domain}
    (hw : M.IsOmega ω) (hT : Ob_d P T) (hu : M.mem u T) (hU : M.MemberSubset U T)
    (hUf : Finite_d I ω U) (hne : ∀ v, M.mem v U → ¬ TypeEq_d P u v) :
    ∃ R, Ob_d P R ∧ M.mem u R ∧ ∀ v, M.mem v U → ¬ M.mem v R := by
  obtainₛ V,hV := ⟪𝒫(T)⟫
  obtainₛ O,hO := ⟪R∈V | ob_sat_l(P,R)⟫ using I
  obtain ⟨κ,hκ,j,hj⟩ := ob_family_injection Z (fun R hR => ((hO R).mp hR).2)
  have ex v (hv : M.mem v U) : ∃ R, LeastSeparator_d Z κ O j u v R := by
    obtain ⟨R,hRo,hRT,huR,hvR⟩ := distinguish_types Z hT hu (hU v hv) (hne v hv)
    exact least_separator_exists Z hκ hj ⟨R,(hO R).mpr ⟨(hV R).mpr hRT,hRo⟩,huR,hvR⟩
  obtainₛ g,hg,hgread := ⟪v∈U ↦ R∈O | LeastSeparator_d(κ,O,j,u,v,R)⟫ using I
  case unique => exact fun _ _ _ _ h h' => least_separator_unique Z hκ hj h h'
  case bound => exact fun _ _ _ h => h.1
  obtainₛ F,hF := ⟪R∈O | ∃ v∈U, Formula.satisfies_orderedPairMem_iff(v,R,g)⟫ using I
  have gr : M.IsSetFunctionFromTo I g U F := ⟨hg.1,hg.2.1,fun v hv => by
    obtain ⟨R,hRO,hvR⟩ := hg.2.2 v hv
    exact ⟨R,(hF R).mpr ⟨hRO,v,hv,hvR⟩,hvR⟩⟩
  have hFfin := ZF.finite_image_l I Z hw hUf gr
    (fun R hR => ((hF R).mp hR).2)
  have hFo := ob_finite_set Z hw hFfin (fun R hR => ((hO R).mp ((hF R).mp hR).1).2)
  let φ : UnarySchema 1 := {code := closedₛ allmembers_m (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  obtain ⟨R,hRo,hR⟩ := oa_separation_l Z false P φ ρ (fun _ => oa_bracket_l.mpr hFo) (oa_bracket_l.mpr hT)
  have hread : ∀ x, M.mem x R ↔ M.mem x T ∧ (∀ Q, M.mem Q F → M.mem x Q) := hR
  refine ⟨R,oa_bracket_l.mp hRo,(hread u).mpr ⟨hu,?_⟩,?_⟩
  · intro Q hQ
    obtain ⟨_,v,hv,hvQ⟩ := (hF Q).mp hQ
    exact ((hgread v Q).mp hvQ).2.2.1
  · intro v hv hvR
    obtain ⟨Q,hQ,hvQ⟩ := gr.2.2 v hv
    exact ((hgread v Q).mp hvQ).2.2.2.1 (((hread v).mp hvR).2 Q hQ)


set_predicate AppGood_d / appgood_m (ω A P q R s) in M using Z,I :=
  ⟪∃ Y, Y⊆A ∧ Finite_d(ω,Y) ∧ evalpair_sat_l(P,s,q,Y) ∧ ∃ a∈Y,
    (∀ i, ¬ Formula.satisfies_orderedPairMem_iff(i,a,s)) ∧ appin_sat_l(ω,s,a,R)⟫

theorem enum_into {s n S A : M.Domain} (hs : M.IsSetBijectionFromTo I s n S)
    (hSA : M.MemberSubset S A) : M.IsSetFunctionFromTo I s n A := ⟨hs.1.1.1,hs.1.1.2.1,fun i hi => by
  obtain ⟨a,ha,hia⟩ := hs.1.1.2.2 i hi
  exact ⟨a,hSA a ha,hia⟩⟩


/-- A corresponding algebraic point exists outside the enumerated base.
Finite type separation is internal, so the proof also handles arbitrarily
large nonstandard finite bases. -/
theorem append_type_algebraic {ω A P S S' n s s' C C' a : M.Domain}
    (hw : M.IsOmega ω) (hAo : Ob_d P A)
    (hn : M.mem n ω) (hs : M.IsSetBijectionFromTo I s n S) (hs' : M.IsSetBijectionFromTo I s' n S')
    (hSA : M.MemberSubset S A) (hS'A : M.MemberSubset S' A)
    (htype : TypeEq_d P s s') (hc : Closure_d Z ω A P S C) (hc' : Closure_d Z ω A P S' C')
    (ha : M.mem a A) (haC : M.mem a C) (haS : ¬ M.mem a S) :
    ∃ a', M.mem a' C' ∧ M.mem a' A ∧ ¬ M.mem a' S' ∧
      ∃ t t', Fseq_end_d I ω t s a ∧ Fseq_end_d I ω t' s' a' ∧ TypeEq_d P t t' := by
  obtain ⟨p,hp⟩ := I.total P s
  obtain ⟨p',hp'⟩ := I.total P s'
  obtain ⟨Y,hYA,hYfin,hYo,haY⟩ := (alg_enum_iff Z hw hn hs hp).mp ((hc a).mp haC)
  obtain ⟨q,hq⟩ := (ob_code_l I Z).mp hYo
  have hqo := hq.elim fun _ h => od_eval_ordinal_l I Z h.1
  have hω := hw.isOrdinal (ZF.modelsKP Z)
  have hsA := enum_into Z hs hSA
  have hs'A := enum_into Z hs' hS'A
  obtain ⟨T,hT⟩ := ZF.exists_functionSpace Z I n A
  have hTo := ob_function_space Z (ob_ordinal_l Z P (hω.mem hn)) hAo hT
  obtain ⟨m,t,hm,ht,hend⟩ := ZF.fseq_end_exists_l I Z hw hn hsA ha
  have hmsucc : M.SuccessorOf m n := by
    obtain ⟨m',n',hd⟩ := hend
    have e1 := hd.source.2.2.2.eq Z.1 ht.2.1
    have e2 := hd.prefix_sequence.2.2.2.eq Z.1 hsA.2.1
    subst m'; subst n'
    exact hd.length_successor
  obtain ⟨Tm,hTm⟩ := ZF.exists_functionSpace Z I m A
  have hTmo := ob_function_space Z (ob_ordinal_l Z P (hω.mem hm)) hAo hTm
  have htTm := (hTm t).mpr ht
  have fresh {a' : M.Domain} (ha' : M.mem a' A) :
      ∃ t', M.mem t' Tm ∧ Fseq_end_d I ω t' s' a' := by
    obtain ⟨k,t',_,ht',hd⟩ := ZF.fseq_end_exists_l I Z hw hn hs'A ha'
    have hks : M.SuccessorOf k n := by
      obtain ⟨k',n',hd⟩ := hd
      have e1 := hd.source.2.2.2.eq Z.1 ht'.2.1
      have e2 := hd.prefix_sequence.2.2.2.eq Z.1 hs'A.2.1
      subst k'; subst n'
      exact hd.length_successor
    have e := hks.eq Z.1 hmsucc
    subst k
    exact ⟨t',(hTm t').mpr ht',hd⟩
  have transfer {R : M.Domain} (hR : Ob_d P R) :
      AppGood_d Z ω A P q R s ↔ AppGood_d Z ω A P q R s' := by
    let φ : UnarySchema 5 := {code := closedₛ appgood_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
    let ρ := ((((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push A).push P).push q).push R
    have sat : ∀ r, φ.denote ρ r ↔ AppGood_d Z ω A P q R r := fun r => readₛ appgood_sat_l Z Z.1 ..
    exact (sat s).symm.trans ((type_transfer Z htype hTo ((hT s).mpr hsA) ((hT s').mpr hs'A) φ ρ
      (Fin.cases hR (Fin.cases (ob_ordinal_l Z P hqo) (Fin.cases (ob_parameter_l Z P)
        (Fin.cases hAo (fun _ => ob_ordinal_l Z P hω)))))).trans (sat s'))
  have good {R : M.Domain} (htR : M.mem t R) : AppGood_d Z ω A P q R s :=
    ⟨Y,hYA,hYfin,⟨p,hp,hq⟩,a,haY,fun i hi => haS (hs.1.1.output_mem_of_pairMember hi),t,htR,hend⟩
  obtain ⟨Y',hY'A,hY'fin,hY'eval,_,_,_,_,_,_⟩ := (transfer hTmo).mp (good htTm)
  have hY'o : Ob_d p' Y' := by
    obtain ⟨pp,hpp,hval⟩ := hY'eval
    have e := I.unique hpp hp'
    subst pp
    exact (ob_code_l I Z).mpr ⟨q,hval⟩
  obtainₛ W,hW := ⟪b∈Y' | ∀ i, ¬ Formula.satisfies_orderedPairMem_iff(i,b,s')⟫ using I
  have hWfin := ZF.finite_subset_l I Z hY'fin (fun b hb => ((hW b).mp hb).1)
  obtainₛ U,hU := ⟪r∈Tm | ∃ b∈W, fseq_end_sat_l(ω,r,s',b)⟫ using I
  obtainₛ g,hg,hgread := ⟪b∈W ↦ r∈U | fseq_end_sat_l(ω,r,s',b)⟫ using I
  case total =>
    intro b hb
    obtain ⟨r,_,hr⟩ := fresh (hY'A b ((hW b).mp hb).1)
    exact ⟨r,hr⟩
  case unique => exact fun _ _ _ _ hr hr' => fseq_end_rebuild_l I Z.1 hr hr'
  case bound =>
    intro b r hb hr
    obtain ⟨r',hr'Tm,hr'⟩ := fresh (hY'A b ((hW b).mp hb).1)
    have eq := fseq_end_rebuild_l I Z.1 hr' hr
    exact (hU r).mpr ⟨eq ▸ hr'Tm,b,hb,hr⟩
  have hUfin := ZF.finite_image_l I Z hw hWfin hg (fun r hr => by
    obtain ⟨_,b,hb,hbr⟩ := (hU r).mp hr
    exact ⟨b,hb,(hgread b r).mpr ⟨hb,hbr⟩⟩)
  classical
  apply Classical.byContradiction
  intro no
  have neq r (hr : M.mem r U) : ¬ TypeEq_d P t r := by
    intro htr
    obtain ⟨_,b,hb,hend'⟩ := (hU r).mp hr
    obtain ⟨hbY',hbS'⟩ := (hW b).mp hb
    have hbC' := (hc' b).mpr ((alg_enum_iff Z hw hn hs' hp').mpr ⟨Y',hY'A,hY'fin,hY'o,hbY'⟩)
    have hbnot : ¬ M.mem b S' := fun hb => by
      obtain ⟨i,_,hib⟩ := hs'.2 b hb
      exact hbS' i hib
    exact no ⟨b,hbC',hY'A b hbY',hbnot,t,r,hend,hend',htr⟩
  obtain ⟨R,hRo,htR,hsep⟩ := finite_type_separation Z hw hTmo htTm
    (fun r hr => ((hU r).mp hr).1) hUfin neq
  obtain ⟨Y'',_,_,hY''eval,b,hbY'',hbnew,r,hrR,hbr⟩ := (transfer hRo).mp (good htR)
  have eq := evalpair_unique Z hY''eval hY'eval
  subst Y''
  have hbW := (hW b).mpr ⟨hbY'',hbnew⟩
  obtain ⟨r',hr'Tm,hbr'⟩ := fresh (hY'A b hbY'')
  have er := fseq_end_rebuild_l I Z.1 hbr' hbr
  exact hsep r ((hU r).mpr ⟨er ▸ hr'Tm,b,hbW,hbr⟩) hrR


theorem ordinal_nat_le {ω n k : M.Domain} (hw : M.IsOmega ω)
    (hn : M.mem n ω) (hk : M.mem k ω) (h : M.CardinalLessOrEqual I n k) :
    M.mem n k ∨ n=k := by
  have o := hw.isOrdinal (ZF.modelsKP Z)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (o.mem hn) (o.mem hk) with eq|h'|h'
  · exact Or.inr eq
  · exact Or.inl h'
  · obtain ⟨l,hl,_⟩ := hw.1.2 k hk
    have sub : M.MemberSubset l n := fun i hi => by
      rcases (hl i).mp hi with h|h
      · exact (o.mem hn).transitive k h' i h
      · exact (Z.1.eq_of_same_members i k h).symm ▸ h'
    obtain ⟨f,hf⟩ := ZF.exists_inclusionInjection Z I sub
    obtain ⟨g,hg⟩ := h
    exact False.elim (finite_succ_not_le Z hw hk hl (ZF.exists_compositionInjection Z I hf hg))

theorem enum_range_subset {n n' s s' S S' : M.Domain}
    (hs : M.IsSetBijectionFromTo I s n S) (hs' : M.IsSetBijectionFromTo I s' n' S')
    (h : M.MemberSubset s s') : M.MemberSubset S S' := by
  intro a ha
  obtain ⟨i,_,p,hp,hpa⟩ := hs.2 a ha
  exact hs'.1.1.output_mem_of_pairMember ⟨p,hp,h p hpa⟩

set_predicate TupleExt_d / tupleext_m (ω P s t C C' n) in M using Z,I :=
  ⟪∃ D E u v, D⊆C ∧ E⊆C' ∧ s⊆u ∧ t⊆v ∧
    Formula.satisfies_isBijectionFromTo_iff(u,n,D) ∧ Formula.satisfies_isBijectionFromTo_iff(v,n,E) ∧
    typeeq_sat_l(P,u,v)⟫

/-- Maximal length of a prescribed type-preserving enumeration extension
inside two actual finite carriers. -/
theorem tuple_ext_max {ω P s t C C' n : M.Domain}
    (hw : M.IsOmega ω) (hC : Finite_d I ω C) (hn : M.mem n ω)
    (hex : TupleExt_d Z ω P s t C C' n) :
    ∃ k, M.mem k ω ∧ TupleExt_d Z ω P s t C C' k ∧
      ∀ l, M.mem l ω → TupleExt_d Z ω P s t C C' l → M.mem l k ∨ l=k := by
  obtainₛ L,hL := ⟪k∈ω | TupleExt_d(ω,P,s,t,C,C',k)⟫ using I
  obtain ⟨c,hc,j,hj⟩ := hC
  obtain ⟨d,hd,hdω⟩ := hw.1.2 c hc
  have Lsub : M.MemberSubset L d := by
    intro l hl
    obtain ⟨hlω,D,E,u,v,hDC,_,_,_,hu,_,_⟩ := (hL l).mp hl
    obtain ⟨r,hr⟩ := ZF.exists_inclusionInjection Z I hDC
    obtain ⟨g,hg⟩ := ZF.exists_compositionInjection Z I hu.1 hr
    have h := ordinal_nat_le Z hw hlω hc (ZF.exists_compositionInjection Z I hg hj)
    exact (hd l).mpr (h.elim Or.inl (fun eq => Or.inr (eq ▸ fun _ => Iff.rfl)))
  have hLfin := ZF.finite_subset_l I Z
    (show Finite_d I ω d from ⟨d,hdω,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩) Lsub
  have hLω : M.MemberSubset L ω := fun l hl => ((hL l).mp hl).1
  obtain ⟨k,hk,hmax⟩ := ZF.finite_max_l I Z hw (hw.isOrdinal (ZF.modelsKP Z)) hLfin hLω
    ⟨n,(hL n).mpr ⟨hn,hex⟩⟩
  exact ⟨k,((hL k).mp hk).1,((hL k).mp hk).2,fun l hl hl' => hmax l ((hL l).mpr ⟨hl,hl'⟩)⟩

/-- If S⊆D⊆cl(S), their closures coincide. -/
theorem closure_between {ω A P S C D E : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (hAo : Ob_d P A)
    (hS : Finite_d I ω S) (hC : Finite_d I ω C) (hCA : M.MemberSubset C A)
    (hSD : M.MemberSubset S D) (hDC : M.MemberSubset D C)
    (hc : Closure_d Z ω A P S C) (he : Closure_d Z ω A P D E) : C=E := by
  obtain ⟨F,hf,_,_⟩ := closure_exists Z hw hA hC (P:=P)
  have eq := closure_idempotent Z hw hAo hS hC hCA hc hf
  subst F
  exact Z.1.eq_of_same_members C E (fun a => ⟨closure_mono Z hSD hc he a,closure_mono Z hDC he hf a⟩)

/-- Equal OD types of two finite enumerations extend to enumerations of
their entire algebraic closures. -/
theorem fill_closures {ω A P S S' n s s' C C' : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (hAo : Ob_d P A)
    (hn : M.mem n ω) (hs : M.IsSetBijectionFromTo I s n S) (hs' : M.IsSetBijectionFromTo I s' n S')
    (htype : TypeEq_d P s s') (hc : Closure_d Z ω A P S C) (hc' : Closure_d Z ω A P S' C')
    (hS : Finite_d I ω S) (hS' : Finite_d I ω S')
    (hC : Finite_d I ω C) (hC' : Finite_d I ω C')
    (hSA : M.MemberSubset S A) (hS'A : M.MemberSubset S' A)
    (hCA : M.MemberSubset C A) (hC'A : M.MemberSubset C' A) :
    ∃ k u v, M.mem k ω ∧ M.IsSetBijectionFromTo I u k C ∧ M.IsSetBijectionFromTo I v k C' ∧
      M.MemberSubset s u ∧ M.MemberSubset s' v ∧ TypeEq_d P u v := by
  have ex : TupleExt_d Z ω P s s' C C' n :=
    ⟨S,S',s,s',closure_extensive Z hw hS hSA hc,closure_extensive Z hw hS' hS'A hc',
      fun _ h => h,fun _ h => h,hs,hs',htype⟩
  obtain ⟨k,hk,⟨D,E,u,v,hDC,hEC',hsu,hs'v,hu,hv,huv⟩,hmax⟩ := tuple_ext_max Z hw hC hn ex
  have Dfin := ZF.finite_subset_l I Z hC hDC
  have Efin := ZF.finite_subset_l I Z hC' hEC'
  have hDA : M.MemberSubset D A := fun a ha => hCA a (hDC a ha)
  have hEA : M.MemberSubset E A := fun a ha => hC'A a (hEC' a ha)
  have hSD := enum_range_subset Z hs hu hsu
  have hS'E := enum_range_subset Z hs' hv hs'v
  obtain ⟨C₀,hc₀,_,_⟩ := closure_exists Z hw hA Dfin (P:=P)
  obtain ⟨C₁,hc₁,_,_⟩ := closure_exists Z hw hA Efin (P:=P)
  have e₀ := closure_between Z hw hA hAo hS hC hCA hSD hDC hc hc₀
  have e₁ := closure_between Z hw hA hAo hS' hC' hC'A hS'E hEC' hc' hc₁
  subst C₀; subst C₁
  have extend_no {l : M.Domain} (hl : M.mem l ω) (hkl : M.SuccessorOf l k) :
      ¬ TupleExt_d Z ω P s s' C C' l := by
    intro h
    rcases hmax l hl h with hlk|eq
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) k
        ((hw.isOrdinal (ZF.modelsKP Z)).mem hk |>.transitive l hlk k hkl.predecessor_mem)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) k (eq ▸ hkl.predecessor_mem)
  have Dall : D=C := by
    apply Z.1.eq_of_same_members D C
    intro a
    refine ⟨hDC a,?_⟩
    intro ha
    classical
    apply Classical.byContradiction
    intro haD
    obtain ⟨b,hb,hbA,hbE,r,r',hend,hend',hrr'⟩ := append_type_algebraic Z hw hAo hk hu hv hDA hEA huv hc₀ hc₁
      (hCA a ha) ha haD
    obtainₛ D',hD' := ⟪D ∪ {a}⟫
    obtainₛ E',hE' := ⟪E ∪ {b}⟫
    obtain ⟨l,w,hl,hw',hwe⟩ := append_enum Z hw hk hu hDA (hCA a ha) haD hD'
    obtain ⟨l',w',hl',hw'',hwe'⟩ := append_enum Z hw hk hv hEA hbA hbE hE'
    have er := fseq_end_rebuild_l I Z.1 hend hwe
    have er' := fseq_end_rebuild_l I Z.1 hend' hwe'
    subst r; subst r'
    have ext₀ := Fseq_end_d.subset_l I hwe
    have ext₁ := Fseq_end_d.subset_l I hwe'
    obtain ⟨k',p,hd⟩ := hwe
    obtain ⟨k'',p',hd'⟩ := hwe'
    have e := hd.source.2.2.2.eq Z.1 hw'.1.1.2.1
    have e' := hd'.source.2.2.2.eq Z.1 hw''.1.1.2.1
    have ep := hd.prefix_sequence.2.2.2.eq Z.1 hu.1.1.2.1
    have ep' := hd'.prefix_sequence.2.2.2.eq Z.1 hv.1.1.2.1
    subst k'; subst k''; subst p; subst p'
    have eq := hd.length_successor.eq Z.1 hd'.length_successor
    subst l'
    exact extend_no hl hd.length_successor ⟨D',E',w,w',
      fun x hx => ((hD' x).mp hx).elim (hDC x) (fun eq => eq.symm ▸ ha),
      fun x hx => ((hE' x).mp hx).elim (hEC' x) (fun eq => eq.symm ▸ hb),
      fun x hx => ext₀ x (hsu x hx),fun x hx => ext₁ x (hs'v x hx),hw',hw'',hrr'⟩
  have Eall : E=C' := by
    apply Z.1.eq_of_same_members E C'
    intro b
    refine ⟨hEC' b,?_⟩
    intro hb
    classical
    apply Classical.byContradiction
    intro hbE
    obtain ⟨a,ha,haA,haD,r',r,hend',hend,hr'r⟩ := append_type_algebraic Z hw hAo hk hv hu hEA hDA
      (fun R hR => (huv R hR).symm) hc₁ hc₀ (hC'A b hb) hb hbE
    exact haD (Dall.symm ▸ ha)
  subst D; subst E
  exact ⟨k,u,v,hk,hu,hv,hsu,hs'v,huv⟩


theorem append_enum_pair {ω A n D E u v a b D' E' : M.Domain}
    (hw : M.IsOmega ω) (hn : M.mem n ω)
    (hu : M.IsSetBijectionFromTo I u n D) (hv : M.IsSetBijectionFromTo I v n E)
    (hDA : M.MemberSubset D A) (hEA : M.MemberSubset E A)
    (ha : M.mem a A) (hb : M.mem b A) (haD : ¬ M.mem a D) (hbE : ¬ M.mem b E)
    (hD' : ∀ x, M.mem x D' ↔ M.mem x D ∨ x=a)
    (hE' : ∀ x, M.mem x E' ↔ M.mem x E ∨ x=b) :
    ∃ m u' v', M.mem m ω ∧ M.SuccessorOf m n ∧ M.IsSetBijectionFromTo I u' m D' ∧
      M.IsSetBijectionFromTo I v' m E' ∧ Fseq_end_d I ω u' u a ∧ Fseq_end_d I ω v' v b := by
  obtain ⟨l,w,hl,hw',hwe⟩ := append_enum Z hw hn hu hDA ha haD hD'
  obtain ⟨l',w',hl',hw'',hwe'⟩ := append_enum Z hw hn hv hEA hb hbE hE'
  have hls : M.SuccessorOf l n := by
    obtain ⟨k,p,hd⟩ := hwe
    have e := hd.source.2.2.2.eq Z.1 hw'.1.1.2.1
    have ep := hd.prefix_sequence.2.2.2.eq Z.1 hu.1.1.2.1
    exact ep ▸ (e ▸ hd.length_successor)
  have hl's : M.SuccessorOf l' n := by
    obtain ⟨k,p,hd⟩ := hwe'
    have e := hd.source.2.2.2.eq Z.1 hw''.1.1.2.1
    have ep := hd.prefix_sequence.2.2.2.eq Z.1 hv.1.1.2.1
    exact ep ▸ (e ▸ hd.length_successor)
  have e := hl's.eq Z.1 hls
  subst l'
  exact ⟨l,w,w',hl,hls,hw',hw'',hwe,hwe'⟩

theorem closed_subset_closure {ω A P S T C : M.Domain}
    (hST : M.MemberSubset S T) (hT : Closure_d Z ω A P T T)
    (hC : Closure_d Z ω A P S C) : M.MemberSubset C T := closure_mono Z hST hC hT

set_predicate ClosedTupleExt_d / closedtupleext_m (ω A P s t T n) in M using Z,I :=
  ⟪∃ D E u v, D⊆T ∧ E⊆T ∧ s⊆u ∧ t⊆v ∧
    Formula.satisfies_isBijectionFromTo_iff(u,n,D) ∧ Formula.satisfies_isBijectionFromTo_iff(v,n,E) ∧
    typeeq_sat_l(P,u,v) ∧ closure_sat_l(ω,A,P,D,D) ∧ closure_sat_l(ω,A,P,E,E)⟫

theorem closed_tuple_ext_max {ω A P s t T n : M.Domain} (hw : M.IsOmega ω)
    (hT : Finite_d I ω T) (hn : M.mem n ω) (hex : ClosedTupleExt_d Z ω A P s t T n) :
    ∃ k, M.mem k ω ∧ ClosedTupleExt_d Z ω A P s t T k ∧
      ∀ l, M.mem l ω → ClosedTupleExt_d Z ω A P s t T l → M.mem l k ∨ l=k := by
  obtainₛ L,hL := ⟪k∈ω | ClosedTupleExt_d(ω,A,P,s,t,T,k)⟫ using I
  obtain ⟨c,hc,j,hj⟩ := hT
  obtain ⟨d,hd,hdω⟩ := hw.1.2 c hc
  have Lsub : M.MemberSubset L d := by
    intro l hl
    obtain ⟨hlω,D,E,u,v,hDT,_,_,_,hu,_,_,_,_⟩ := (hL l).mp hl
    obtain ⟨r,hr⟩ := ZF.exists_inclusionInjection Z I hDT
    obtain ⟨g,hg⟩ := ZF.exists_compositionInjection Z I hu.1 hr
    have h := ordinal_nat_le Z hw hlω hc (ZF.exists_compositionInjection Z I hg hj)
    exact (hd l).mpr (h.elim Or.inl (fun eq => Or.inr (eq ▸ fun _ => Iff.rfl)))
  have hLf := ZF.finite_subset_l I Z
    (show Finite_d I ω d from ⟨d,hdω,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩) Lsub
  obtain ⟨k,hk,hmax⟩ := ZF.finite_max_l I Z hw (hw.isOrdinal (ZF.modelsKP Z)) hLf
    (fun l hl => ((hL l).mp hl).1) ⟨n,(hL n).mpr ⟨hn,hex⟩⟩
  exact ⟨k,((hL k).mp hk).1,((hL k).mp hk).2,fun l hl hl' => hmax l ((hL l).mpr ⟨hl,hl'⟩)⟩

/-- A finite closed carrier admits a same-type extension of any
equal-type tuples lying in it. The resulting tuples enumerate the carrier. -/
theorem extend_to_closed {ω A P T n s s' S S' : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (hAo : Ob_d P A)
    (hT : Finite_d I ω T) (hTA : M.MemberSubset T A) (hcT : Closure_d Z ω A P T T)
    (hn : M.mem n ω) (hs : M.IsSetBijectionFromTo I s n S) (hs' : M.IsSetBijectionFromTo I s' n S')
    (hST : M.MemberSubset S T) (hS'T : M.MemberSubset S' T) (htype : TypeEq_d P s s') :
    ∃ k u v, M.mem k ω ∧ M.IsSetBijectionFromTo I u k T ∧ M.IsSetBijectionFromTo I v k T ∧
      M.MemberSubset s u ∧ M.MemberSubset s' v ∧ TypeEq_d P u v := by
  have hS := ZF.finite_subset_l I Z hT hST
  have hS' := ZF.finite_subset_l I Z hT hS'T
  have hSA : M.MemberSubset S A := fun a ha => hTA a (hST a ha)
  have hS'A : M.MemberSubset S' A := fun a ha => hTA a (hS'T a ha)
  obtain ⟨C,hc,hCA,hC⟩ := closure_exists Z hw hA hS (P:=P)
  obtain ⟨C',hc',hC'A,hC'⟩ := closure_exists Z hw hA hS' (P:=P)
  have Csub := closed_subset_closure Z hST hcT hc
  have C'sub := closed_subset_closure Z hS'T hcT hc'
  obtain ⟨C₀,hc₀,_,_⟩ := closure_exists Z hw hA hC (P:=P)
  obtain ⟨C₁,hc₁,_,_⟩ := closure_exists Z hw hA hC' (P:=P)
  have e₀ := closure_idempotent Z hw hAo hS hC hCA hc hc₀
  have e₁ := closure_idempotent Z hw hAo hS' hC' hC'A hc' hc₁
  subst C₀; subst C₁
  obtain ⟨m,u,v,hm,hu,hv,hsu,hs'v,htuv⟩ := fill_closures Z hw hA hAo hn hs hs' htype hc hc'
    hS hS' hC hC' hSA hS'A hCA hC'A
  obtain ⟨k,hk,⟨D,E,r,r',hDT,hET,hsr,hs'r',hr,hr',hrr',hcD,hcE⟩,hmax⟩ := closed_tuple_ext_max Z hw hT hm
    (show ClosedTupleExt_d Z ω A P s s' T m from ⟨C,C',u,v,Csub,C'sub,hsu,hs'v,hu,hv,htuv,hc₀,hc₁⟩)
  have hDA : M.MemberSubset D A := fun a ha => hTA a (hDT a ha)
  have hEA : M.MemberSubset E A := fun a ha => hTA a (hET a ha)
  have missing {X Y f g : M.Domain} (hX : M.MemberSubset X T)
      (hf : M.IsSetBijectionFromTo I f k X) (hg : M.IsSetBijectionFromTo I g k Y)
      (hex : ∃ a, M.mem a T ∧ ¬ M.mem a X) (hY : M.MemberSubset Y T) :
      ∃ b, M.mem b T ∧ ¬ M.mem b Y := by
    obtain ⟨a,ha,haX⟩ := hex
    apply Classical.byContradiction
    intro no
    have eq : Y=T := Z.1.eq_of_same_members Y T (fun b => ⟨hY b,fun hb =>
      Classical.byContradiction (fun h => no ⟨b,hb,h⟩)⟩)
    subst Y
    obtainₛ X',hX' := ⟪X ∪ {a}⟫
    obtain ⟨l,f',hl,hf',he⟩ := append_enum Z hw hk hf hX ha haX hX'
    have hls : M.SuccessorOf l k := by
      obtain ⟨l',k',hd⟩ := he
      exact (hd.prefix_sequence.2.2.2.eq Z.1 hf.1.1.2.1) ▸
        ((hd.source.2.2.2.eq Z.1 hf'.1.1.2.1) ▸ hd.length_successor)
    obtain ⟨j,hj⟩ := ZF.exists_inclusionInjection Z I
      (show M.MemberSubset X' T from fun x hx => ((hX' x).mp hx).elim (hX x) (fun e => e.symm ▸ ha))
    obtain ⟨g',hg',_⟩ := ZF.exists_inverseBijectionWithPairs Z I hg
    obtain ⟨i,hi⟩ := ZF.exists_compositionInjection Z I hf'.1 hj
    exact finite_succ_not_le Z hw hk hls (ZF.exists_compositionInjection Z I hi hg'.1)
  have Dall : D=T := by
    apply Z.1.eq_of_same_members D T
    intro a
    refine ⟨hDT a,?_⟩
    intro ha
    apply Classical.byContradiction
    intro haD
    obtain ⟨b,hb,hbE⟩ := missing hDT hr hr' ⟨a,ha,haD⟩ hET
    obtainₛ D',hD' := ⟪D ∪ {a}⟫
    obtainₛ E',hE' := ⟪E ∪ {b}⟫
    obtain ⟨l,w,w',hl,hls,hw',hw'',hwe,hwe'⟩ := append_enum_pair Z hw hk hr hr' hDA hEA
      (hTA a ha) (hTA b hb) haD hbE hD' hE'
    have hww' := append_type_nonalgebraic Z hw hA hAo hk hr hr' hDA hEA hrr' hcD hcE
      (hTA a ha) (hTA b hb) haD hbE hwe hwe'
    have hD'T : M.MemberSubset D' T := fun x hx => ((hD' x).mp hx).elim (hDT x) (fun e => e.symm ▸ ha)
    have hE'T : M.MemberSubset E' T := fun x hx => ((hE' x).mp hx).elim (hET x) (fun e => e.symm ▸ hb)
    have hD'f := ZF.finite_subset_l I Z hT hD'T
    have hE'f := ZF.finite_subset_l I Z hT hE'T
    have hD'A : M.MemberSubset D' A := fun x hx => hTA x (hD'T x hx)
    have hE'A : M.MemberSubset E' A := fun x hx => hTA x (hE'T x hx)
    obtain ⟨F,hcF,hFA,hF⟩ := closure_exists Z hw hA hD'f (P:=P)
    obtain ⟨G,hcG,hGA,hG⟩ := closure_exists Z hw hA hE'f (P:=P)
    have hFT := closure_mono Z hD'T hcF hcT
    have hGT := closure_mono Z hE'T hcG hcT
    obtain ⟨F₀,hcF₀,_,_⟩ := closure_exists Z hw hA hF (P:=P)
    obtain ⟨G₀,hcG₀,_,_⟩ := closure_exists Z hw hA hG (P:=P)
    have eF := closure_idempotent Z hw hAo hD'f hF hFA hcF hcF₀
    have eG := closure_idempotent Z hw hAo hE'f hG hGA hcG hcG₀
    subst F₀; subst G₀
    obtain ⟨j,j₀,j₁,hj,hj₀,hj₁,hwj₀,hw'j₁,hjj⟩ := fill_closures Z hw hA hAo hl hw' hw'' hww'
      hcF hcG hD'f hE'f hF hG hD'A hE'A hFA hGA
    have h := hmax j hj ⟨F,G,j₀,j₁,hFT,hGT,
      fun x hx => hwj₀ x (Fseq_end_d.subset_l I hwe x (hsr x hx)),
      fun x hx => hw'j₁ x (Fseq_end_d.subset_l I hwe' x (hs'r' x hx)),hj₀,hj₁,hjj,hcF₀,hcG₀⟩
    have lj : M.MemberSubset l j := by
      intro i hi
      obtain ⟨x,_,p,hp,hpw⟩ := hw'.1.1.2.2 i hi
      exact hj₀.1.1.input_mem_of_pairMember ⟨p,hp,hwj₀ p hpw⟩
    have kj := lj k hls.predecessor_mem
    rcases h with h|e
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) k ((hw.isOrdinal (ZF.modelsKP Z)).mem hk |>.transitive j h k kj)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) k (e ▸ kj)
  have Eall : E=T := by
    apply Z.1.eq_of_same_members E T
    intro b
    refine ⟨hET b,?_⟩
    intro hb
    apply Classical.byContradiction
    intro hbE
    obtain ⟨a,ha,haD⟩ := missing hET hr' hr ⟨b,hb,hbE⟩ hDT
    exact haD (Dall.symm ▸ ha)
  subst D; subst E
  exact ⟨k,r,r',hk,hr,hr',hsr,hs'r',hrr'⟩


theorem comp_unique {f g h h' : M.Domain} (hh : CompEq_d Z f g h) (hh' : CompEq_d Z f g h') : h=h' :=
  Structure.IsSetRelation.eq_of_pairMember_iff Z.1 hh.1 hh'.1 (fun i x => (hh.2 i x).trans (hh'.2 i x).symm)

set_predicate CompIn_d / compin_m (f R s) in M using Z,I :=
  ⟪∃ r∈R, compeq_sat_l(f,s,r)⟫

/-- Relabelling internal finite coordinates preserves the OD type. -/
theorem type_pullback {ω A P n m s t f r r' : M.Domain}
    (hw : M.IsOmega ω) (hAo : Ob_d P A)
    (hn : M.mem n ω) (hm : M.mem m ω)
    (hs : M.IsSetFunctionFromTo I s n A) (ht : M.IsSetFunctionFromTo I t n A)
    (hf : M.IsSetFunctionFromTo I f m n) (hst : TypeEq_d P s t)
    (hr : CompEq_d Z f s r) (hr' : CompEq_d Z f t r') : TypeEq_d P r r' := by
  obtain ⟨T,hT⟩ := ZF.exists_functionSpace Z I n A
  have hTo := ob_function_space Z (ob_ordinal_l Z P ((hw.isOrdinal (ZF.modelsKP Z)).mem hn)) hAo hT
  have hfo := ob_finite_ordinal_map Z (P:=P) hw hm hn hf
  intro R hRo
  let φ : UnarySchema 2 := {code := closedₛ compin_m (.bound 2) (.bound 1) .newest}
  let ρ := (⟨fun _ => f,fun _ => f⟩ : Env M 1).push R
  have h : ∀ x, φ.denote ρ x ↔ CompIn_d Z f R x := fun x => readₛ compin_sat_l Z ..
  have htr := type_transfer Z hst hTo ((hT s).mpr hs) ((hT t).mpr ht) φ ρ (Fin.cases hRo (fun _ => hfo))
  have h₀ : M.mem r R ↔ CompIn_d Z f R s :=
    ⟨fun h => ⟨r,h,hr⟩,fun ⟨u,hu,hcu⟩ => (comp_unique Z hcu hr) ▸ hu⟩
  have h₁ : M.mem r' R ↔ CompIn_d Z f R t :=
    ⟨fun h => ⟨r',h,hr'⟩,fun ⟨u,hu,hcu⟩ => (comp_unique Z hcu hr') ▸ hu⟩
  exact h₀.trans ((h s).symm.trans (htr.trans ((h t).trans h₁.symm)))

/-- Finite partial elementarity is preservation of every internal
finite tuple's OD type. -/
set_predicate PE_d / pe_m (ω P e D E) in M using Z,I :=
  ⟪Formula.satisfies_isBijectionFromTo_iff(e,D,E) ∧
    ∀ n∈ω, ∀ s t, Formula.satisfies_isFunctionFromTo_iff(s,n,D) →
      Formula.satisfies_isFunctionFromTo_iff(t,n,E) →
      (∀ i x y, Formula.satisfies_orderedPairMem_iff(i,x,s) →
        Formula.satisfies_orderedPairMem_iff(i,y,t) →
        Formula.satisfies_orderedPairMem_iff(x,y,e)) → typeeq_sat_l(P,s,t)⟫

theorem enum_type_PE {ω A P n D E s t e : M.Domain} (hw : M.IsOmega ω) (hAo : Ob_d P A)
    (hn : M.mem n ω) (hDA : M.MemberSubset D A) (hEA : M.MemberSubset E A)
    (hs : M.IsSetBijectionFromTo I s n D) (ht : M.IsSetBijectionFromTo I t n E)
    (hst : TypeEq_d P s t) (he : M.IsSetBijectionFromTo I e D E)
    (halign : ∀ i x y, M.PairMember I i x s → M.PairMember I i y t → M.PairMember I x y e) :
    PE_d Z ω P e D E := by
  refine ⟨he,?_⟩
  intro m hm r r' hr hr' hrel
  obtain ⟨v,hv,hvr⟩ := ZF.exists_inverseBijectionWithPairs Z I hs
  obtain ⟨f,hf,hfread⟩ := ZF.exists_compositionFunction Z I hr hv.1.1
  have hcomp : CompEq_d Z f s r := by
    refine ⟨hr.1.1,fun i x => ?_⟩
    constructor
    · intro hix
      obtain ⟨j,_,hxj⟩ := hv.1.1.2.2 x (hr.output_mem_of_pairMember hix)
      exact ⟨j,(hfread i j).mpr ⟨hr.input_mem_of_pairMember hix,x,hix,hxj⟩,(hvr x j).mp hxj⟩
    · rintro ⟨j,hij,hjx⟩
      obtain ⟨_,y,hiy,hyj⟩ := (hfread i j).mp hij
      have eq := hs.1.1.1.2 j y x ((hvr y j).mp hyj) hjx
      exact eq ▸ hiy
  have hcomp' : CompEq_d Z f t r' := by
    refine ⟨hr'.1.1,fun i y => ?_⟩
    constructor
    · intro hiy
      obtain ⟨x,_,hix⟩ := hr.2.2 i (hr'.input_mem_of_pairMember hiy)
      obtain ⟨j,_,hxj⟩ := hv.1.1.2.2 x (hr.output_mem_of_pairMember hix)
      have hij := (hfread i j).mpr ⟨hr.input_mem_of_pairMember hix,x,hix,hxj⟩
      obtain ⟨w,_,hjw⟩ := ht.1.1.2.2 j (hf.output_mem_of_pairMember hij)
      have eq := he.1.1.1.2 x w y (halign j x w ((hvr x j).mp hxj) hjw) (hrel i x y hix hiy)
      exact ⟨j,hij,eq ▸ hjw⟩
    · rintro ⟨j,hij,hjy⟩
      obtain ⟨_,x,hix,hxj⟩ := (hfread i j).mp hij
      obtain ⟨w,_,hiw⟩ := hr'.2.2 i (hr.input_mem_of_pairMember hix)
      have eq := he.1.1.1.2 x y w (halign j x y ((hvr x j).mp hxj) hjy) (hrel i x w hix hiw)
      exact eq.symm ▸ hiw
  exact type_pullback Z hw hAo hn hm (enum_into Z hs hDA) (enum_into Z ht hEA) hf hst hcomp hcomp'

/-- Actual bijection determined by two equal-length enumeration graphs. -/
theorem enum_pair_map {n D E s t : M.Domain}
    (hs : M.IsSetBijectionFromTo I s n D) (ht : M.IsSetBijectionFromTo I t n E) :
    ∃ e, M.IsSetBijectionFromTo I e D E ∧
      ∀ i x y, M.PairMember I i x s → M.PairMember I i y t → M.PairMember I x y e := by
  obtain ⟨v,hv,hread⟩ := ZF.exists_inverseBijectionWithPairs Z I hs
  obtain ⟨e,he,heread⟩ := ZF.exists_compositionFunction Z I hv.1.1 ht.1.1
  refine ⟨e,⟨⟨he,?_⟩,?_⟩,?_⟩
  · intro x x' y hxy hx'y
    obtain ⟨_,i,hxi,hiy⟩ := (heread x y).mp hxy
    obtain ⟨_,i',hx'i',hi'y⟩ := (heread x' y).mp hx'y
    have eq := ht.1.2 i i' y hiy hi'y
    subst i'
    exact hs.1.1.1.2 i x x' ((hread x i).mp hxi) ((hread x' i).mp hx'i')
  · intro y hy
    obtain ⟨i,hi,hiy⟩ := ht.2 y hy
    obtain ⟨x,hx,hix⟩ := hs.1.1.2.2 i hi
    exact ⟨x,hx,(heread x y).mpr ⟨hx,i,(hread x i).mpr hix,hiy⟩⟩
  · intro i x y hix hiy
    exact (heread x y).mpr ⟨hs.1.1.output_mem_of_pairMember hix,i,(hread x i).mpr hix,hiy⟩

/-- A partial elementary bijection of finite subsets of a finite closed
carrier extends to a partial elementary permutation of the carrier. -/
theorem pe_extend_closed {ω A P T D E e : M.Domain} (hw : M.IsOmega ω)
    (hA : Amorphous_d Z ω A) (hAo : Ob_d P A) (hT : Finite_d I ω T) (hTA : M.MemberSubset T A)
    (hcT : Closure_d Z ω A P T T) (hDT : M.MemberSubset D T) (hET : M.MemberSubset E T)
    (he : PE_d Z ω P e D E) :
    ∃ g, PE_d Z ω P g T T ∧ M.MemberSubset e g := by
  obtain ⟨n,s,hn,hs⟩ := finite_enum Z hw (ZF.finite_subset_l I Z hT hDT)
  obtain ⟨t,ht,hread⟩ := ZF.exists_compositionFunction Z I hs.1.1 he.1.1.1
  have htbij : M.IsSetBijectionFromTo I t n E := ⟨⟨ht,fun i j y hiy hjy => by
    obtain ⟨_,x,hix,hxy⟩ := (hread i y).mp hiy
    obtain ⟨_,x',hjx',hx'y⟩ := (hread j y).mp hjy
    have eq := he.1.1.2 x x' y hxy hx'y
    subst x'
    exact hs.1.2 i j x hix hjx'⟩,fun y hy => by
      obtain ⟨x,hx,hxy⟩ := he.1.2 y hy
      obtain ⟨i,hi,hix⟩ := hs.2 x hx
      exact ⟨i,hi,(hread i y).mpr ⟨hi,x,hix,hxy⟩⟩⟩
  have hst := he.2 n hn s t hs.1.1 ht (fun i x y hix hiy => by
    obtain ⟨_,x',hix',hx'y⟩ := (hread i y).mp hiy
    exact (hs.1.1.1.2 i x' x hix' hix) ▸ hx'y)
  obtain ⟨k,u,v,hk,hu,hv,hsu,htv,huv⟩ := extend_to_closed Z hw hA hAo hT hTA hcT hn hs htbij hDT hET hst
  obtain ⟨g,hg,hgalign⟩ := enum_pair_map Z hu hv
  have hgpe := enum_type_PE Z hw hAo hk hTA hTA hu hv huv hg hgalign
  refine ⟨g,hgpe,?_⟩
  intro p hp
  obtain ⟨x,y,hpcode⟩ := he.1.1.1.1.1 p hp
  have hxy : M.PairMember I x y e := ⟨p,hpcode,hp⟩
  obtain ⟨i,hi,q,hq,hqs⟩ := hs.2 x (he.1.1.1.input_mem_of_pairMember hxy)
  have hiy := (hread i y).mpr ⟨hi,x,⟨q,hq,hqs⟩,hxy⟩
  obtain ⟨q',hq',hqt⟩ := hiy
  obtain ⟨p',hp',hpg⟩ := hgalign i x y ⟨q,hq,hsu q hqs⟩ ⟨q',hq',htv q' hqt⟩
  exact (I.unique hp' hpcode) ▸ hpg


set_predicate ImageEq_d / imageeq_m (e S T) in M using I :=
  ⟪∀ y, y∈T ↔ ∃ x∈S, Formula.satisfies_orderedPairMem_iff(x,y,e)⟫

set_predicate AlgLast_d / alglast_m (ω A P r) in M using Z,I :=
  ⟪∃ s a S, fseq_end_sat_l(ω,r,s,a) ∧ Formula.satisfies_isRange_iff(S,s) ∧ alg_sat_l(ω,A,P,S,a)⟫

theorem alg_last_iff {ω A P r s a S : M.Domain} (he : Fseq_end_d I ω r s a)
    (hS : M.IsRangeOf I S s) : AlgLast_d Z ω A P r ↔ Alg_d Z ω A P S a := by
  refine ⟨?_,fun h => ⟨s,a,S,he,hS,h⟩⟩
  rintro ⟨t,b,T,he',hT,h⟩
  obtain ⟨e₀,e₁⟩ := fseq_end_unique_l I Z.1 he' he
  subst t; subst b
  have e := Z.1.eq_of_same_members T S (fun x => (hT x).trans (hS x).symm)
  exact e ▸ h

theorem pe_alg_image {ω A P D E e S S' a b : M.Domain} (hw : M.IsOmega ω)
    (hAo : Ob_d P A) (hDA : M.MemberSubset D A) (hEA : M.MemberSubset E A)
    (he : PE_d Z ω P e D E) (hS : Finite_d I ω S)
    (hSD : M.MemberSubset S D) (_hS'E : M.MemberSubset S' E) (himage : ImageEq_d Z e S S')
    (ha : M.mem a D) (hb : M.mem b E) (hab : M.PairMember I a b e) :
    Alg_d Z ω A P S a ↔ Alg_d Z ω A P S' b := by
  obtain ⟨n,s,hn,hs⟩ := finite_enum Z hw hS
  have hsD := enum_into Z hs hSD
  obtain ⟨t,ht,hread⟩ := ZF.exists_compositionFunction Z I hsD he.1.1.1
  have htS' : M.IsRangeOf I S' t := by
    intro y
    refine ⟨?_,?_⟩
    · intro hy
      obtain ⟨x,hx,hxy⟩ := (himage y).mp hy
      obtain ⟨i,hi,hix⟩ := hs.2 x hx
      exact ⟨i,(hread i y).mpr ⟨hi,x,hix,hxy⟩⟩
    · rintro ⟨i,hiy⟩
      obtain ⟨_,x,hix,hxy⟩ := (hread i y).mp hiy
      exact (himage y).mpr ⟨x,hs.1.1.output_mem_of_pairMember hix,hxy⟩
  have hsS : M.IsRangeOf I S s := fun x => ⟨fun hx => by
    obtain ⟨i,_,hix⟩ := hs.2 x hx
    exact ⟨i,hix⟩,fun ⟨_,hix⟩ => hs.1.1.output_mem_of_pairMember hix⟩
  obtain ⟨m,r,hm,hr,hend⟩ := ZF.fseq_end_exists_l I Z hw hn hsD ha
  obtain ⟨m',r',hm',hr',hend'⟩ := ZF.fseq_end_exists_l I Z hw hn ht hb
  have hsuc : M.SuccessorOf m n := by
    obtain ⟨k,l,hd⟩ := hend
    exact (hd.prefix_sequence.2.2.2.eq Z.1 hsD.2.1) ▸
      ((hd.source.2.2.2.eq Z.1 hr.2.1) ▸ hd.length_successor)
  have hsuc' : M.SuccessorOf m' n := by
    obtain ⟨k,l,hd⟩ := hend'
    exact (hd.prefix_sequence.2.2.2.eq Z.1 ht.2.1) ▸
      ((hd.source.2.2.2.eq Z.1 hr'.2.1) ▸ hd.length_successor)
  have eq := hsuc'.eq Z.1 hsuc
  subst m'
  have hrr' := he.2 m hm r r' hr hr' (fun i x y hix hiy => by
    rcases (Fseq_end_d.entries_l I Z.1 hend hsD.2.1 i x).mp hix with hix|⟨rfl,rfl⟩
    · rcases (Fseq_end_d.entries_l I Z.1 hend' ht.2.1 i y).mp hiy with hiy|⟨rfl,rfl⟩
      · obtain ⟨_,x',hix',hx'y⟩ := (hread i y).mp hiy
        exact (hsD.1.2 i x' x hix' hix) ▸ hx'y
      · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP Z) i (hsD.input_mem_of_pairMember hix))
    · rcases (Fseq_end_d.entries_l I Z.1 hend' ht.2.1 i y).mp hiy with hiy|⟨_,rfl⟩
      · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP Z) i (ht.input_mem_of_pairMember hiy))
      · exact hab)
  obtain ⟨T,hT⟩ := ZF.exists_functionSpace Z I m A
  have hTo := ob_function_space Z (ob_ordinal_l Z P ((hw.isOrdinal (ZF.modelsKP Z)).mem hm)) hAo hT
  have hrT := (hT r).mpr ⟨hr.1,hr.2.1,fun i hi => by
    obtain ⟨x,hx,hix⟩ := hr.2.2 i hi
    exact ⟨x,hDA x hx,hix⟩⟩
  have hr'T := (hT r').mpr ⟨hr'.1,hr'.2.1,fun i hi => by
    obtain ⟨x,hx,hix⟩ := hr'.2.2 i hi
    exact ⟨x,hEA x hx,hix⟩⟩
  let φ : UnarySchema 3 := {code := closedₛ alglast_m (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ := ((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push A).push P
  have sat : ∀ u, φ.denote ρ u ↔ AlgLast_d Z ω A P u := fun u => readₛ alglast_sat_l Z Z.1 ..
  have tr := type_transfer Z hrr' hTo hrT hr'T φ ρ (Fin.cases (ob_parameter_l Z P)
    (Fin.cases hAo (fun _ => ob_ordinal_l Z P (hw.isOrdinal (ZF.modelsKP Z)))))
  exact (alg_last_iff Z hend hsS).symm.trans ((sat r).symm.trans (tr.trans ((sat r').trans (alg_last_iff Z hend' htS'))))

/-- A first nonalgebraic choice over a finite closed base produces the
locally homogeneous partial permutation; it can then extend to any
larger finite closed carrier. -/
theorem local_homogeneous_PE {ω A P S T a b : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (hAo : Ob_d P A)
    (hT : Finite_d I ω T) (hTA : M.MemberSubset T A)
    (hcS : Closure_d Z ω A P S S) (hcT : Closure_d Z ω A P T T)
    (hST : M.MemberSubset S T) (ha : M.mem a T) (hb : M.mem b T)
    (haS : ¬ M.mem a S) (hbS : ¬ M.mem b S) :
    ∃ e, PE_d Z ω P e T T ∧ (∀ x, M.mem x S → M.PairMember I x x e) ∧ M.PairMember I a b e := by
  obtain ⟨n,s,hn,hs⟩ := finite_enum Z hw (ZF.finite_subset_l I Z hT hST)
  have hSA : M.MemberSubset S A := fun a ha => hTA a (hST a ha)
  obtainₛ D,hD := ⟪S ∪ {a}⟫
  obtainₛ E,hE := ⟪S ∪ {b}⟫
  obtain ⟨m,u,v,hm,_,hu,hv,hend,hend'⟩ := append_enum_pair Z hw hn hs hs hSA hSA
    (hTA a ha) (hTA b hb) haS hbS hD hE
  have hst : TypeEq_d P s s := fun _ _ => Iff.rfl
  have huv := append_type_nonalgebraic Z hw hA hAo hn hs hs hSA hSA hst hcS hcS
    (hTA a ha) (hTA b hb) haS hbS hend hend'
  have hDT : M.MemberSubset D T := fun x hx => ((hD x).mp hx).elim (hST x) (fun e => e.symm ▸ ha)
  have hET : M.MemberSubset E T := fun x hx => ((hE x).mp hx).elim (hST x) (fun e => e.symm ▸ hb)
  obtain ⟨k,r,r',hk,hr,hr',hur,hvr',hrr'⟩ := extend_to_closed Z hw hA hAo hT hTA hcT hm hu hv hDT hET huv
  obtain ⟨e,he,halign⟩ := enum_pair_map Z hr hr'
  refine ⟨e,enum_type_PE Z hw hAo hk hTA hTA hr hr' hrr' he halign,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,p,hp,hps⟩ := hs.2 x hx
    exact halign i x x
      ⟨p,hp,hur p (Fseq_end_d.subset_l I hend p hps)⟩
      ⟨p,hp,hvr' p (Fseq_end_d.subset_l I hend' p hps)⟩
  · obtain ⟨p,hp,hpu⟩ := (Fseq_end_d.entries_l I Z.1 hend hs.1.1.2.1 n a).mpr (Or.inr ⟨rfl,rfl⟩)
    obtain ⟨q,hq,hqv⟩ := (Fseq_end_d.entries_l I Z.1 hend' hs.1.1.2.1 n b).mpr (Or.inr ⟨rfl,rfl⟩)
    exact halign n a b ⟨p,hp,hur p hpu⟩ ⟨q,hq,hvr' q hqv⟩


theorem pair_subset {f g x y : M.Domain} (hfg : M.MemberSubset f g)
    (hxy : M.PairMember I x y f) : M.PairMember I x y g := by
  obtain ⟨p,hp,hpf⟩ := hxy
  exact ⟨p,hp,hfg p hpf⟩

theorem pe_inverse {ω P e D E : M.Domain} (he : PE_d Z ω P e D E) :
    ∃ f, PE_d Z ω P f E D ∧ ∀ y x, M.PairMember I y x f ↔ M.PairMember I x y e := by
  obtain ⟨f,hf,hread⟩ := ZF.exists_inverseBijectionWithPairs Z I he.1
  refine ⟨f,⟨hf,?_⟩,hread⟩
  intro n hn s t hs ht halign R hR
  exact (he.2 n hn t s ht hs (fun i x y hix hiy => (hread y x).mp (halign i y x hiy hix)) R hR).symm

theorem pe_comp {ω P e f D E F : M.Domain} (he : PE_d Z ω P e D E) (hf : PE_d Z ω P f E F) :
    ∃ g, PE_d Z ω P g D F ∧ CompEq_d Z e f g := by
  obtain ⟨g,hg,hread⟩ := ZF.exists_compositionFunction Z I he.1.1.1 hf.1.1.1
  have hgb : M.IsSetBijectionFromTo I g D F := ⟨⟨hg,fun x y v hxv hyv => by
    obtain ⟨_,u,hxu,huv⟩ := (hread x v).mp hxv
    obtain ⟨_,u',hyu',hu'v⟩ := (hread y v).mp hyv
    have eq := hf.1.1.2 u u' v huv hu'v
    subst u'
    exact he.1.1.2 x y u hxu hyu'⟩,fun v hv => by
      obtain ⟨u,hu,huv⟩ := hf.1.2 v hv
      obtain ⟨x,hx,hxu⟩ := he.1.2 u hu
      exact ⟨x,hx,(hread x v).mpr ⟨hx,u,hxu,huv⟩⟩⟩
  have hcomp : CompEq_d Z e f g := ⟨hg.1.1,fun x v => (hread x v).trans
    ⟨fun ⟨_,u,hxu,huv⟩ => ⟨u,hxu,huv⟩,
      fun ⟨u,hxu,huv⟩ => ⟨he.1.1.1.input_mem_of_pairMember hxu,u,hxu,huv⟩⟩⟩
  refine ⟨g,⟨hgb,?_⟩,hcomp⟩
  intro n hn s t hs ht halign
  obtain ⟨r,hr,hrread⟩ := ZF.exists_compositionFunction Z I hs he.1.1.1
  have hsr := he.2 n hn s r hs hr (fun i x u hix hiu => by
    obtain ⟨_,x',hix',hx'u⟩ := (hrread i u).mp hiu
    exact (hs.1.2 i x' x hix' hix) ▸ hx'u)
  have hrt := hf.2 n hn r t hr ht (fun i u v hiu hiv => by
    obtain ⟨_,x,hix,hxu⟩ := (hrread i u).mp hiu
    obtain ⟨u',hxu',hu'v⟩ := (hcomp.2 x v).mp (halign i x v hix hiv)
    exact (he.1.1.1.1.2 x u' u hxu' hxu) ▸ hu'v)
  exact fun R hR => (hsr R hR).trans (hrt R hR)

theorem pe_restrict {ω P e D E S T : M.Domain} (he : PE_d Z ω P e D E)
    (hSD : M.MemberSubset S D) (hTE : M.MemberSubset T E) (himage : ImageEq_d Z e S T) :
    ∃ g, PE_d Z ω P g S T ∧ M.IsRestrictionOf I g e S := by
  obtain ⟨g,hg⟩ := ZF.exists_restriction Z I e S
  have hgl : M.IsSetFunctionFromTo I g S T := ⟨⟨hg.1,fun x u v hxu hxv =>
    he.1.1.1.1.2 x u v ((hg.2 x u).mp hxu).2 ((hg.2 x v).mp hxv).2⟩,
    fun x => ⟨fun hx => by
      obtain ⟨y,_,hxy⟩ := he.1.1.1.2.2 x (hSD x hx)
      exact ⟨y,(hg.2 x y).mpr ⟨hx,hxy⟩⟩,
      fun ⟨y,hxy⟩ => ((hg.2 x y).mp hxy).1⟩,fun x hx => by
        obtain ⟨y,_,hxy⟩ := he.1.1.1.2.2 x (hSD x hx)
        exact ⟨y,(himage y).mpr ⟨x,hx,hxy⟩,(hg.2 x y).mpr ⟨hx,hxy⟩⟩⟩
  have hgb : M.IsSetBijectionFromTo I g S T := ⟨⟨hgl,fun x y v hxv hyv =>
    he.1.1.2 x y v ((hg.2 x v).mp hxv).2 ((hg.2 y v).mp hyv).2⟩,fun y hy => by
      obtain ⟨x,hx,hxy⟩ := (himage y).mp hy
      exact ⟨x,hx,(hg.2 x y).mpr ⟨hx,hxy⟩⟩⟩
  refine ⟨g,⟨hgb,?_⟩,hg⟩
  intro n hn s t hs ht halign
  exact he.2 n hn s t ⟨hs.1,hs.2.1,fun i hi => by
      obtain ⟨x,hx,hix⟩ := hs.2.2 i hi
      exact ⟨x,hSD x hx,hix⟩⟩
    ⟨ht.1,ht.2.1,fun i hi => by
      obtain ⟨y,hy,hiy⟩ := ht.2.2 i hi
      exact ⟨y,hTE y hy,hiy⟩⟩
    (fun i x y hix hiy => ((hg.2 x y).mp (halign i x y hix hiy)).2)

theorem pe_id {ω P D : M.Domain} :
    ∃ e, PE_d Z ω P e D D ∧ ∀ x, M.mem x D → M.PairMember I x x e := by
  obtainₛ e,he,heread := ⟪x∈D ↦ y∈D | x=y⟫ using I
  have hb : M.IsSetBijectionFromTo I e D D := ⟨⟨he,fun x y v hxv hyv =>
    ((heread x v).mp hxv).2.trans (((heread y v).mp hyv).2.symm)⟩,fun x hx => ⟨x,hx,(heread x x).mpr ⟨hx,rfl⟩⟩⟩
  refine ⟨e,⟨hb,?_⟩,fun x hx => (heread x x).mpr ⟨hx,rfl⟩⟩
  intro n hn s t hs ht hrel
  have eq := Structure.IsSetRelation.eq_of_pairMember_iff Z.1 hs.1.1 ht.1.1 (fun i x => by
    constructor
    · intro hix
      obtain ⟨y,_,hiy⟩ := ht.2.2 i (hs.input_mem_of_pairMember hix)
      exact (((heread x y).mp (hrel i x y hix hiy)).2).symm ▸ hiy
    · intro hix
      obtain ⟨y,_,hiy⟩ := hs.2.2 i (ht.input_mem_of_pairMember hix)
      exact (((heread y x).mp (hrel i y x hiy hix)).2) ▸ hiy)
  subst t
  exact fun _ _ => Iff.rfl

theorem enum_PE_pair {ω P D E e n s : M.Domain}
    (hn : M.mem n ω) (hs : M.IsSetBijectionFromTo I s n D)
    (he : PE_d Z ω P e D E) :
    ∃ t, M.IsSetBijectionFromTo I t n E ∧ TypeEq_d P s t ∧ CompEq_d Z s e t := by
  obtain ⟨t,ht,hread⟩ := ZF.exists_compositionFunction Z I hs.1.1 he.1.1.1
  have htbij : M.IsSetBijectionFromTo I t n E := ⟨⟨ht,fun i j y hiy hjy => by
    obtain ⟨_,x,hix,hxy⟩ := (hread i y).mp hiy
    obtain ⟨_,x',hjx',hx'y⟩ := (hread j y).mp hjy
    have eq := he.1.1.2 x x' y hxy hx'y
    subst x'
    exact hs.1.2 i j x hix hjx'⟩,fun y hy => by
      obtain ⟨x,hx,hxy⟩ := he.1.2 y hy
      obtain ⟨i,hi,hix⟩ := hs.2 x hx
      exact ⟨i,hi,(hread i y).mpr ⟨hi,x,hix,hxy⟩⟩⟩
  have hst := he.2 n hn s t hs.1.1 ht (fun i x y hix hiy => by
    obtain ⟨_,x',hix',hx'y⟩ := (hread i y).mp hiy
    exact (hs.1.1.1.2 i x' x hix' hix) ▸ hx'y)
  exact ⟨t,htbij,hst,⟨ht.1.1,fun i y => (hread i y).trans ⟨fun ⟨_,x,hix,hxy⟩ => ⟨x,hix,hxy⟩,
    fun ⟨x,hix,hxy⟩ => ⟨hs.1.1.input_mem_of_pairMember hix,x,hix,hxy⟩⟩⟩⟩

/-- Extend a finite partial elementary map over fresh points, then fill
their closures. This avoids any global automorphism or choice assumption. -/
theorem pe_extend_fresh_closures {ω A P D E e a b Da Eb C C' : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (hAo : Ob_d P A)
    (hD : Finite_d I ω D) (hE : Finite_d I ω E) (hDA : M.MemberSubset D A) (hEA : M.MemberSubset E A)
    (hcD : Closure_d Z ω A P D D) (hcE : Closure_d Z ω A P E E)
    (he : PE_d Z ω P e D E) (ha : M.mem a A) (hb : M.mem b A)
    (haD : ¬ M.mem a D) (hbE : ¬ M.mem b E)
    (hDa : ∀ x, M.mem x Da ↔ M.mem x D ∨ x=a)
    (hEb : ∀ x, M.mem x Eb ↔ M.mem x E ∨ x=b)
    (hcC : Closure_d Z ω A P Da C) (hcC' : Closure_d Z ω A P Eb C')
    (hC : Finite_d I ω C) (hC' : Finite_d I ω C')
    (hCA : M.MemberSubset C A) (hC'A : M.MemberSubset C' A) :
    ∃ g, PE_d Z ω P g C C' ∧ M.MemberSubset e g ∧ M.PairMember I a b g := by
  obtain ⟨n,s,hn,hs⟩ := finite_enum Z hw hD
  obtain ⟨t,ht,hst,hcomp⟩ := enum_PE_pair Z hn hs he
  obtain ⟨m,u,v,hm,hms,hu,hv,hend,hend'⟩ := append_enum_pair Z hw hn hs ht hDA hEA ha hb haD hbE hDa hEb
  have huv := append_type_nonalgebraic Z hw hA hAo hn hs ht hDA hEA hst hcD hcE ha hb haD hbE hend hend'
  have hDaf := ZF.finite_insert_l I Z hw hD hDa
  have hEbf := ZF.finite_insert_l I Z hw hE hEb
  have hDaA : M.MemberSubset Da A := fun x hx => ((hDa x).mp hx).elim (hDA x) (fun e => e.symm ▸ ha)
  have hEbA : M.MemberSubset Eb A := fun x hx => ((hEb x).mp hx).elim (hEA x) (fun e => e.symm ▸ hb)
  obtain ⟨k,r,r',hk,hr,hr',hur,hvr',hrr'⟩ := fill_closures Z hw hA hAo hm hu hv huv hcC hcC'
    hDaf hEbf hC hC' hDaA hEbA hCA hC'A
  obtain ⟨g,hg,halign⟩ := enum_pair_map Z hr hr'
  refine ⟨g,enum_type_PE Z hw hAo hk hCA hC'A hr hr' hrr' hg halign,?_,?_⟩
  · intro p hp
    obtain ⟨x,y,hpcode⟩ := he.1.1.1.1.1 p hp
    have hxy : M.PairMember I x y e := ⟨p,hpcode,hp⟩
    obtain ⟨i,_,hix⟩ := hs.2 x (he.1.1.1.input_mem_of_pairMember hxy)
    have hiy := (hcomp.2 i y).mpr ⟨x,hix,hxy⟩
    obtain ⟨q,hq,hqg⟩ := halign i x y (pair_subset Z hur (pair_subset Z (Fseq_end_d.subset_l I hend) hix))
      (pair_subset Z hvr' (pair_subset Z (Fseq_end_d.subset_l I hend') hiy))
    exact (I.unique hq hpcode) ▸ hqg
  · exact halign n a b
      (pair_subset Z hur ((Fseq_end_d.entries_l I Z.1 hend hs.1.1.2.1 n a).mpr (Or.inr ⟨rfl,rfl⟩)))
      (pair_subset Z hvr' ((Fseq_end_d.entries_l I Z.1 hend' ht.1.1.2.1 n b).mpr (Or.inr ⟨rfl,rfl⟩)))


set_predicate SingletonAlg_d / singletonalg_m (ω A P a x) in M using Z,I :=
  ⟪∃ S, (∀ y, y∈S ↔ Formula.satisfies_extensionalEq_iff_eq(y,a)) ∧ alg_sat_l(ω,A,P,S,x)⟫

set_predicate Degenerate_d / degenerate_m (ω A P) in M using Z,I :=
  ⟪∀ S, S⊆A → Finite_d(ω,S) → (∃ a∈S, a∈S) →
    ∀ x, alg_sat_l(ω,A,P,S,x) ↔ ∃ a∈S, singletonalg_sat_l(ω,A,P,a,x)⟫

set_predicate ComponentOf_d / componentof_m (ω A P O a C) in M using Z,I :=
  ⟪a∈A ∧ a∉O ∧ ∀ x, x∈C ↔ x∉O ∧ singletonalg_sat_l(ω,A,P,a,x)⟫

set_predicate Component_d / component_m (ω A P O C) in M using Z,I :=
  ⟪∃ a, componentof_sat_l(ω,A,P,O,a,C)⟫

set_predicate UnionEq_d / unioneq_m (S T U) in M :=
  ⟪∀ x, x∈U ↔ x∈S ∨ x∈T⟫

set_predicate CompTypeEq_d / comptypeeq_m (ω P D d u v) in M using Z,I :=
  ⟪∃ C C' U U' e, Formula.satisfies_isBijectionFromTo_iff(u,d,C) ∧
    Formula.satisfies_isBijectionFromTo_iff(v,d,C') ∧
    unioneq_sat_l(D,C,U) ∧ unioneq_sat_l(D,C',U') ∧ pe_sat_l(ω,P,e,U,U') ∧
    (∀ x∈D, Formula.satisfies_orderedPairMem_iff(x,x,e)) ∧
    ∀ i x y, Formula.satisfies_orderedPairMem_iff(i,x,u) →
      Formula.satisfies_orderedPairMem_iff(i,y,v) → Formula.satisfies_orderedPairMem_iff(x,y,e)⟫

theorem singleton_alg_iff {ω A P a S x : M.Domain} (hS : ∀ y, M.mem y S ↔ y=a) :
    SingletonAlg_d Z ω A P a x ↔ Alg_d Z ω A P S x := by
  refine ⟨?_,fun h => ⟨S,hS,h⟩⟩
  rintro ⟨T,hT,h⟩
  exact (Z.1.eq_of_same_members T S (fun y => (hT y).trans (hS y).symm)) ▸ h

theorem singleton_finite {ω a S : M.Domain} (hw : M.IsOmega ω) (hS : ∀ x, M.mem x S ↔ x=a) :
    Finite_d I ω S := by
  obtainₛ z,hz := ⟪∅[M]⟫
  exact ZF.finite_insert_l I Z hw (ZF.finite_empty_l I Z hw hz) (fun x => (hS x).trans (or_iff_right (hz x)).symm)

theorem component_exists {ω A P O a : M.Domain} (ha : M.mem a A) (haO : ¬ M.mem a O) :
    ∃ C, ComponentOf_d Z ω A P O a C := by
  obtainₛ C,hC := ⟪x∈A | x∉O ∧ singletonalg_sat_l(ω,A,P,a,x)⟫ using I
  refine ⟨C,ha,haO,fun x => (hC x).trans ?_⟩
  exact ⟨And.right, fun h => by
    obtain ⟨S,hS,n,hn,s,hs,p,hp,Y,hYA,_,_,hxY⟩ := h.2
    exact ⟨hYA x hxY,h⟩⟩

theorem component_finite {ω A P O a C : M.Domain} (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A)
    (hC : ComponentOf_d Z ω A P O a C) : Finite_d I ω C ∧ M.MemberSubset C A ∧ M.mem a C := by
  obtainₛ S,hS := ⟪{a}⟫
  have hSf := singleton_finite Z hw hS
  obtain ⟨V,hV,hVA,hVfin⟩ := closure_exists Z hw hA hSf (P:=P)
  have sub : M.MemberSubset C V := fun x hx => (hV x).mpr
    ((singleton_alg_iff Z hS).mp (((hC.2.2 x).mp hx).2))
  have haV := closure_extensive Z hw hSf (fun x hx => ((hS x).mp hx).symm ▸ hC.1) hV a ((hS a).mpr rfl)
  exact ⟨ZF.finite_subset_l I Z hVfin sub,fun x hx => hVA x (sub x hx),
    (hC.2.2 a).mpr ⟨hC.2.1,(singleton_alg_iff Z hS).mpr ((hV a).mp haV)⟩⟩

theorem component_unique {ω A P O a C C' : M.Domain}
    (hC : ComponentOf_d Z ω A P O a C) (hC' : ComponentOf_d Z ω A P O a C') :
    C=C' := Z.1.eq_of_same_members C C' (fun x => (hC.2.2 x).trans (hC'.2.2 x).symm)

theorem singleton_alg_same_component {ω A P z O a b : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (hAo : Ob_d P A)
    (hz : ∀ x, ¬ M.mem x z) (hO : Closure_d Z ω A P z O)
    (ha : M.mem a A) (hb : M.mem b A) (haO : ¬ M.mem a O) (hbO : ¬ M.mem b O)
    (hab : SingletonAlg_d Z ω A P a b) :
    ∀ x, SingletonAlg_d Z ω A P a x ↔ SingletonAlg_d Z ω A P b x := by
  obtainₛ Sa,hSa := ⟪{a}⟫
  obtainₛ Sb,hSb := ⟪{b}⟫
  have hSaF := singleton_finite Z hw hSa
  have hSbF := singleton_finite Z hw hSb
  obtain ⟨Ca,hCa,hCaA,hCaF⟩ := closure_exists Z hw hA hSaF (P:=P)
  obtain ⟨Cb,hCb,hCbA,hCbF⟩ := closure_exists Z hw hA hSbF (P:=P)
  have hbCa := (hCa b).mpr ((singleton_alg_iff Z hSa).mp hab)
  have haCb := closure_exchange Z hw hA hAo (ZF.finite_empty_l I Z hw hz)
    (fun x hx => False.elim (hz x hx)) hO ha hb haO hbO
    (fun x => (hSa x).trans (or_iff_right (hz x)).symm)
    (fun x => (hSb x).trans (or_iff_right (hz x)).symm) hCa hCb hbCa
  obtain ⟨Fa,hFa,_,_⟩ := closure_exists Z hw hA hCaF (P:=P)
  obtain ⟨Fb,hFb,_,_⟩ := closure_exists Z hw hA hCbF (P:=P)
  have eq₀ := closure_idempotent Z hw hAo hSaF hCaF hCaA hCa hFa
  have eq₁ := closure_idempotent Z hw hAo hSbF hCbF hCbA hCb hFb
  subst Fa; subst Fb
  have sub₀ := closure_mono Z (show M.MemberSubset Sa Cb from fun x hx => ((hSa x).mp hx).symm ▸ haCb) hCa hFb
  have sub₁ := closure_mono Z (show M.MemberSubset Sb Ca from fun x hx => ((hSb x).mp hx).symm ▸ hbCa) hCb hFa
  intro x
  exact (singleton_alg_iff Z hSa).trans ((hCa x).symm.trans (Iff.intro (sub₀ x) (sub₁ x) |>.trans
    ((hCb x).trans (singleton_alg_iff Z hSb).symm)))

theorem component_of_member {ω A P z O a C b : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (hAo : Ob_d P A)
    (hz : ∀ x, ¬ M.mem x z) (hO : Closure_d Z ω A P z O)
    (hC : ComponentOf_d Z ω A P O a C) (hb : M.mem b C) :
    ComponentOf_d Z ω A P O b C := by
  have ⟨hfin,hCA,haC⟩ := component_finite Z hw hA hC
  have hbO := ((hC.2.2 b).mp hb).1
  have same := singleton_alg_same_component Z hw hA hAo hz hO hC.1 (hCA b hb) hC.2.1 hbO
    ((hC.2.2 b).mp hb).2
  exact ⟨hCA b hb,hbO,fun x => (hC.2.2 x).trans
    ⟨fun ⟨hx,h⟩ => ⟨hx,(same x).mp h⟩,fun ⟨hx,h⟩ => ⟨hx,(same x).mpr h⟩⟩⟩

theorem component_disjoint {ω A P z O C C' : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (hAo : Ob_d P A)
    (hz : ∀ x, ¬ M.mem x z) (hO : Closure_d Z ω A P z O)
    (hC : Component_d Z ω A P O C) (hC' : Component_d Z ω A P O C') :
    C=C' ∨ (∀ x, M.mem x C → ¬ M.mem x C') := by
  classical
  by_cases h : ∃ x, M.mem x C ∧ M.mem x C'
  · obtain ⟨x,hx,hx'⟩ := h
    obtain ⟨a,ha⟩ := hC
    obtain ⟨b,hb⟩ := hC'
    exact Or.inl (component_unique Z (component_of_member Z hw hA hAo hz hO ha hx)
      (component_of_member Z hw hA hAo hz hO hb hx'))
  · exact Or.inr (fun x hx hx' => h ⟨x,hx,hx'⟩)

theorem component_meets_closed {ω A P z O D C : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (hAo : Ob_d P A)
    (hz : ∀ x, ¬ M.mem x z) (hO : Closure_d Z ω A P z O)
    (hD : Closure_d Z ω A P D D) (hC : Component_d Z ω A P O C)
    {a : M.Domain} (ha : M.mem a D) (haC : M.mem a C) : M.MemberSubset C D := by
  obtain ⟨b,hb⟩ := hC
  have hc := component_of_member Z hw hA hAo hz hO hb haC
  obtainₛ S,hS := ⟪{a}⟫
  have sub : M.MemberSubset S D := fun x hx => ((hS x).mp hx).symm ▸ ha
  exact fun x hx => (hD x).mpr (alg_mono Z sub ((singleton_alg_iff Z hS).mp ((hc.2.2 x).mp hx).2))

theorem component_closure_insert {ω A P O z D C a Da U : M.Domain}
    (hw : M.IsOmega ω) (_hA : Amorphous_d Z ω A) (_hAo : Ob_d P A) (hdeg : Degenerate_d Z ω A P)
    (hz : ∀ x, ¬ M.mem x z) (hO : Closure_d Z ω A P z O)
    (hD : Finite_d I ω D) (hDA : M.MemberSubset D A) (hcD : Closure_d Z ω A P D D)
    (hC : ComponentOf_d Z ω A P O a C) (hDa : ∀ x, M.mem x Da ↔ M.mem x D ∨ x=a)
    (hU : UnionEq_d D C U) : Closure_d Z ω A P Da U := by
  have hDaA : M.MemberSubset Da A := fun x hx => ((hDa x).mp hx).elim (hDA x) (fun eq => eq.symm ▸ hC.1)
  have hDaf := ZF.finite_insert_l I Z hw hD hDa
  have hOsub : M.MemberSubset O D := closure_mono Z (fun x hx => False.elim (hz x hx)) hO hcD
  have hdeg' := hdeg Da hDaA hDaf ⟨a,(hDa a).mpr (Or.inr rfl),(hDa a).mpr (Or.inr rfl)⟩
  intro x
  constructor
  · intro hx
    rcases (hU x).mp hx with hxD|hxC
    · exact alg_mono Z (fun y hy => (hDa y).mpr (Or.inl hy)) ((hcD x).mp hxD)
    · obtainₛ S,hS := ⟪{a}⟫
      exact alg_mono Z (fun y hy => (hDa y).mpr (Or.inr ((hS y).mp hy)))
        ((singleton_alg_iff Z hS).mp ((hC.2.2 x).mp hxC).2)
  · intro hx
    obtain ⟨b,hb,hbx⟩ := (hdeg' x).mp hx
    rcases (hDa b).mp hb with hbD|rfl
    · obtainₛ S,hS := ⟪{b}⟫
      exact (hU x).mpr (Or.inl ((hcD x).mpr (alg_mono Z (fun y hy => ((hS y).mp hy).symm ▸ hbD)
        ((singleton_alg_iff Z hS).mp hbx))))
    · classical
      by_cases hxO : M.mem x O
      · exact (hU x).mpr (Or.inl (hOsub x hxO))
      · exact (hU x).mpr (Or.inr ((hC.2.2 x).mpr ⟨hxO,hbx⟩))


theorem enum_range_eq {n s D E : M.Domain} (hs : M.IsSetBijectionFromTo I s n D)
    (hs' : M.IsSetBijectionFromTo I s n E) : D=E :=
  Z.1.eq_of_same_members D E (fun x => ⟨enum_range_subset Z hs hs' (fun _ h => h) x,
    enum_range_subset Z hs' hs (fun _ h => h) x⟩)

theorem union_eq_unique {X Y U V : M.Domain} (hU : UnionEq_d X Y U) (hV : UnionEq_d X Y V) : U=V :=
  Z.1.eq_of_same_members U V (fun x => (hU x).trans (hV x).symm)

theorem comp_type_refl {ω P D d C u : M.Domain} (hu : M.IsSetBijectionFromTo I u d C) :
    CompTypeEq_d Z ω P D d u u := by
  obtainₛ U,hU := ⟪D ∪ C⟫
  obtain ⟨e,he,hfix⟩ := pe_id Z (ω:=ω) (P:=P) (D:=U)
  exact ⟨C,C,U,U,e,hu,hu,hU,hU,he,fun x hx => hfix x ((hU x).mpr (Or.inl hx)),
    fun i x y hix hiy => (hu.1.1.1.2 i x y hix hiy) ▸
      hfix x ((hU x).mpr (Or.inr (hu.1.1.output_mem_of_pairMember hix)))⟩

theorem comp_type_symm {ω P D d u v : M.Domain} (h : CompTypeEq_d Z ω P D d u v) :
    CompTypeEq_d Z ω P D d v u := by
  obtain ⟨C,C',U,U',e,hu,hv,hU,hU',he,hfix,halign⟩ := h
  obtain ⟨f,hf,hread⟩ := pe_inverse Z he
  exact ⟨C',C,U',U,f,hv,hu,hU',hU,hf,fun x hx => (hread x x).mpr (hfix x hx),
    fun i x y hix hiy => (hread x y).mpr (halign i y x hiy hix)⟩

theorem comp_type_trans {ω P D d u v w : M.Domain}
    (h : CompTypeEq_d Z ω P D d u v) (h' : CompTypeEq_d Z ω P D d v w) :
    CompTypeEq_d Z ω P D d u w := by
  obtain ⟨C,C',U,U',e,hu,hv,hU,hU',he,hfix,halign⟩ := h
  obtain ⟨E,E',V,V',f,hv',hw,hV,hV',hf,hfix',halign'⟩ := h'
  have eq := enum_range_eq Z hv hv'
  subst E
  have eq := union_eq_unique Z hU' hV
  subst V
  obtain ⟨g,hg,hcomp⟩ := pe_comp Z he hf
  exact ⟨C,E',U,V',g,hu,hw,hU,hV',hg,
    fun x hx => (hcomp.2 x x).mpr ⟨x,hfix x hx,hfix' x hx⟩,
    fun i x y hix hiy => by
      obtain ⟨z,_,hiz⟩ := hv.1.1.2.2 i (hu.1.1.input_mem_of_pairMember hix)
      exact (hcomp.2 x y).mpr ⟨z,halign i x z hix hiz,halign' i z y hiz hiy⟩⟩

/-- Restrict a type equivalence to a smaller fixed base. -/
theorem comp_type_restrict {ω P D E d u v : M.Domain} (hDE : M.MemberSubset D E)
    (h : CompTypeEq_d Z ω P E d u v) : CompTypeEq_d Z ω P D d u v := by
  obtain ⟨C,C',U,U',e,hu,hv,hU,hU',he,hfix,halign⟩ := h
  obtainₛ V,hV := ⟪D ∪ C⟫
  obtainₛ V',hV' := ⟪D ∪ C'⟫
  have hVU : M.MemberSubset V U := fun x hx => (hU x).mpr (((hV x).mp hx).elim
    (fun h => Or.inl (hDE x h)) Or.inr)
  have hV'U' : M.MemberSubset V' U' := fun x hx => (hU' x).mpr (((hV' x).mp hx).elim
    (fun h => Or.inl (hDE x h)) Or.inr)
  have himage : ImageEq_d Z e V V' := by
    intro y
    constructor
    · intro hy
      rcases (hV' y).mp hy with hyD|hyC
      · exact ⟨y,(hV y).mpr (Or.inl hyD),hfix y (hDE y hyD)⟩
      · obtain ⟨i,hi,hiy⟩ := hv.2 y hyC
        obtain ⟨x,hx,hix⟩ := hu.1.1.2.2 i hi
        exact ⟨x,(hV x).mpr (Or.inr hx),halign i x y hix hiy⟩
    · rintro ⟨x,hx,hxy⟩
      rcases (hV x).mp hx with hxD|hxC
      · exact (hV' y).mpr (Or.inl ((he.1.1.1.1.2 x x y (hfix x (hDE x hxD)) hxy) ▸ hxD))
      · obtain ⟨i,hi,hix⟩ := hu.2 x hxC
        obtain ⟨z,hz,hiz⟩ := hv.1.1.2.2 i hi
        exact (hV' y).mpr (Or.inr ((he.1.1.1.1.2 x z y (halign i x z hix hiz) hxy) ▸ hz))
  obtain ⟨g,hg,hgr⟩ := pe_restrict Z he hVU hV'U' himage
  exact ⟨C,C',V,V',g,hu,hv,hV,hV',hg,fun x hx => (hgr.2 x x).mpr ⟨(hV x).mpr (Or.inl hx),hfix x (hDE x hx)⟩,
    fun i x y hix hiy => (hgr.2 x y).mpr ⟨(hV x).mpr (Or.inr (hu.1.1.output_mem_of_pairMember hix)),halign i x y hix hiy⟩⟩

theorem component_fresh {ω A P z O D : M.Domain} (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A)
    (hAo : Ob_d P A) (hz : ∀ x, ¬ M.mem x z) (hO : Closure_d Z ω A P z O)
    (hD : Finite_d I ω D) (hcD : Closure_d Z ω A P D D) :
    ∃ C, Component_d Z ω A P O C ∧ (∀ x, M.mem x C → ¬ M.mem x D) := by
  have ex : ∃ a, M.mem a A ∧ ¬ M.mem a D := by
    apply Classical.byContradiction
    intro no
    exact hA.1 (ZF.finite_subset_l I Z hD (fun a ha => Classical.byContradiction (fun h => no ⟨a,ha,h⟩)))
  obtain ⟨a,ha,haD⟩ := ex
  have sub := closure_mono Z (show M.MemberSubset z D from fun x hx => False.elim (hz x hx)) hO hcD
  obtain ⟨C,hC⟩ := component_exists Z ha (fun h => haD (sub a h))
  refine ⟨C,⟨a,hC⟩,fun x hx hxD => ?_⟩
  exact haD (component_meets_closed Z hw hA hAo hz hO hcD ⟨a,hC⟩ hxD hx a (component_finite Z hw hA hC).2.2)

theorem union_finite {ω X Y U : M.Domain} (hw : M.IsOmega ω)
    (hX : Finite_d I ω X) (hY : Finite_d I ω Y) (hU : UnionEq_d X Y U) :
    Finite_d I ω U := by
  obtainₛ F,hF := ⟪{X,Y}⟫
  obtainₛ E,hE := ⟪{X}⟫
  have hEf := singleton_finite Z hw hE
  have hFf := ZF.finite_insert_l I Z hw hEf (fun x => (hF x).trans
    ⟨fun h => h.elim (fun h => Or.inl ((hE x).mpr h)) Or.inr,
      fun h => h.elim (fun h => Or.inl ((hE x).mp h)) Or.inr⟩)
  have hU' : M.IsUnionOf U F := fun x => (hU x).trans
    ⟨fun h => h.elim (fun hx => ⟨X,(hF X).mpr (Or.inl rfl),hx⟩)
      (fun hy => ⟨Y,(hF Y).mpr (Or.inr rfl),hy⟩),
      fun ⟨V,hV,hx⟩ => ((hF V).mp hV).elim (fun e => Or.inl (e ▸ hx)) (fun e => Or.inr (e ▸ hx))⟩
  exact ZF.finite_union_family_l I Z hw hFf
    (fun V hV => ((hF V).mp hV).elim (fun e => e.symm ▸ hX) (fun e => e.symm ▸ hY)) hU'

/-- Over a finite closed base every fresh component can be mapped
elementarily to every other fresh component. In particular any chosen
enumeration type is realized on every fresh component. -/
theorem component_type_everywhere {ω A P z O D C C' d u : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (hAo : Ob_d P A) (hdeg : Degenerate_d Z ω A P)
    (hz : ∀ x, ¬ M.mem x z) (hO : Closure_d Z ω A P z O)
    (hD : Finite_d I ω D) (hDA : M.MemberSubset D A) (hcD : Closure_d Z ω A P D D)
    (hC : Component_d Z ω A P O C) (hC' : Component_d Z ω A P O C')
    (hCD : ∀ x, M.mem x C → ¬ M.mem x D) (hC'D : ∀ x, M.mem x C' → ¬ M.mem x D)
    (hu : M.IsSetBijectionFromTo I u d C) :
    ∃ v, M.IsSetBijectionFromTo I v d C' ∧ CompTypeEq_d Z ω P D d u v := by
  obtain ⟨a,ha⟩ := hC
  obtain ⟨b,hb⟩ := hC'
  obtain ⟨hCf,hCA,haC⟩ := component_finite Z hw hA ha
  obtain ⟨hC'f,hC'A,hbC'⟩ := component_finite Z hw hA hb
  obtainₛ Da,hDa := ⟪D ∪ {a}⟫
  obtainₛ Db,hDb := ⟪D ∪ {b}⟫
  obtainₛ U,hU := ⟪D ∪ C⟫
  obtainₛ U',hU' := ⟪D ∪ C'⟫
  have hUf := union_finite Z hw hD hCf hU
  have hU'f := union_finite Z hw hD hC'f hU'
  have hUA : M.MemberSubset U A := fun x hx => ((hU x).mp hx).elim (hDA x) (hCA x)
  have hU'A : M.MemberSubset U' A := fun x hx => ((hU' x).mp hx).elim (hDA x) (hC'A x)
  have hcU := component_closure_insert Z hw hA hAo hdeg hz hO hD hDA hcD ha hDa hU
  have hcU' := component_closure_insert Z hw hA hAo hdeg hz hO hD hDA hcD hb hDb hU'
  obtain ⟨e,he,hfix⟩ := pe_id Z (ω:=ω) (P:=P) (D:=D)
  obtain ⟨g,hg,heg,_⟩ := pe_extend_fresh_closures Z hw hA hAo hD hD hDA hDA hcD hcD he ha.1 hb.1
    (hCD a haC) (hC'D b hbC') hDa hDb hcU hcU' hUf hU'f hUA hU'A
  have fix x (hx : M.mem x D) := pair_subset Z heg (hfix x hx)
  have img : ImageEq_d Z g C C' := by
    intro y
    constructor
    · intro hy
      obtain ⟨x,hx,hxy⟩ := hg.1.2 y ((hU' y).mpr (Or.inr hy))
      rcases (hU x).mp hx with hxD|hxC
      · exact False.elim (hC'D y hy ((hg.1.1.1.1.2 x x y (fix x hxD) hxy) ▸ hxD))
      · exact ⟨x,hxC,hxy⟩
    · rintro ⟨x,hx,hxy⟩
      rcases (hU' y).mp (hg.1.1.1.output_mem_of_pairMember hxy) with hyD|hyC
      · exact False.elim (hCD x hx ((hg.1.1.2 y x y (fix y hyD) hxy) ▸ hyD))
      · exact hyC
  obtain ⟨f,hf,hfr⟩ := pe_restrict Z hg
    (fun x hx => (hU x).mpr (Or.inr hx)) (fun x hx => (hU' x).mpr (Or.inr hx)) img
  obtain ⟨v,hv,hvr⟩ := ZF.exists_compositionFunction Z I hu.1.1 hf.1.1.1
  have hvb : M.IsSetBijectionFromTo I v d C' := ⟨⟨hv,fun i j y hiy hjy => by
    obtain ⟨_,x,hix,hxy⟩ := (hvr i y).mp hiy
    obtain ⟨_,x',hjx',hx'y⟩ := (hvr j y).mp hjy
    have eq := hf.1.1.2 x x' y hxy hx'y
    subst x'
    exact hu.1.2 i j x hix hjx'⟩,fun y hy => by
      obtain ⟨x,hx,hxy⟩ := hf.1.2 y hy
      obtain ⟨i,hi,hix⟩ := hu.2 x hx
      exact ⟨i,hi,(hvr i y).mpr ⟨hi,x,hix,hxy⟩⟩⟩
  exact ⟨v,hvb,C,C',U,U',g,hu,hvb,hU,hU',hg,fix,fun i x y hix hiy => by
    obtain ⟨_,x',hix',hx'y⟩ := (hvr i y).mp hiy
    exact ((hu.1.1.1.2 i x' x hix' hix) ▸ (((hfr.2 x' y).mp hx'y).2))⟩


set_predicate EnumRep_d / enumrep_m (ω P D d C R) in M using Z,I :=
  ⟪(∀ u∈R, Formula.satisfies_isBijectionFromTo_iff(u,d,C)) ∧
    ∀ u∈R, ∀ v∈R, comptypeeq_sat_l(ω,P,D,d,u,v) → Formula.satisfies_extensionalEq_iff_eq(u,v)⟫

set_predicate RepCount_d / repcount_m (ω A P O d n) in M using Z,I :=
  ⟪∃ D C R g, Finite_d(ω,D) ∧ D⊆A ∧ O⊆D ∧ closure_sat_l(ω,A,P,D,D) ∧
    component_sat_l(ω,A,P,O,C) ∧ (∀ x∈C, x∉D) ∧ enumrep_sat_l(ω,P,D,d,C,R) ∧
    Formula.satisfies_isBijectionFromTo_iff(g,n,R)⟫


/-- Any set of length-d enumerations of a size-d carrier embeds in the
fixed internal function space d^d. -/
theorem enum_family_bound {d C R F u : M.Domain}
    (hF : M.IsFunctionSpace I F d d) (hu : M.IsSetBijectionFromTo I u d C)
    (hR : ∀ r, M.mem r R → M.IsSetBijectionFromTo I r d C) :
    M.CardinalLessOrEqual I R F := by
  obtain ⟨v,hv,hread⟩ := ZF.exists_inverseBijectionWithPairs Z I hu
  have ex r (hr : M.mem r R) : ∃ s, M.mem s F ∧ CompEq_d Z r v s := by
    obtain ⟨s,hs,hsread⟩ := ZF.exists_compositionFunction Z I (hR r hr).1.1 hv.1.1
    exact ⟨s,(hF s).mpr hs,hs.1.1,fun i x => (hsread i x).trans
      ⟨fun ⟨_,y,hiy,hyx⟩ => ⟨y,hiy,hyx⟩,
        fun ⟨y,hiy,hyx⟩ => ⟨(hR r hr).1.1.input_mem_of_pairMember hiy,y,hiy,hyx⟩⟩⟩
  obtainₛ f,hf,hfread := ⟪r∈R ↦ s∈F | CompEq_d(r,v,s)⟫ using I
  case unique => exact fun _ _ _ _ h h' => comp_unique Z h h'
  case bound =>
    intro r s hr h
    obtain ⟨s',hs',h'⟩ := ex r hr
    exact (comp_unique Z h' h) ▸ hs'
  refine ⟨f,hf,?_⟩
  intro r r' s hrs hr's
  obtain ⟨hr,hrc⟩ := (hfread r s).mp hrs
  obtain ⟨hr',hr'c⟩ := (hfread r' s).mp hr's
  apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 (hR r hr).1.1.1.1 (hR r' hr').1.1.1.1
  intro i x
  constructor
  · intro hix
    obtain ⟨y,_,hy⟩ := hv.1.1.2.2 x ((hR r hr).1.1.output_mem_of_pairMember hix)
    obtain ⟨x',hix',hx'y⟩ := (hr'c.2 i y).mp ((hrc.2 i y).mpr ⟨x,hix,hy⟩)
    exact (hv.1.2 x' x y hx'y hy) ▸ hix'
  · intro hix
    obtain ⟨y,_,hy⟩ := hv.1.1.2.2 x ((hR r' hr').1.1.output_mem_of_pairMember hix)
    obtain ⟨x',hix',hx'y⟩ := (hrc.2 i y).mp ((hr'c.2 i y).mpr ⟨x,hix,hy⟩)
    exact (hv.1.2 x' x y hx'y hy) ▸ hix'

/-- Finite type counts attain a maximum over all finite closed bases. -/
theorem maximal_rep_count {ω A P O d : M.Domain}
    (hw : M.IsOmega ω) (hd : M.mem d ω)
    (all_enum : ∀ C, Component_d Z ω A P O C → ∃ u, M.IsSetBijectionFromTo I u d C)
    (hne : ∃ n, M.mem n ω ∧ RepCount_d Z ω A P O d n) :
    ∃ k, M.mem k ω ∧ RepCount_d Z ω A P O d k ∧
      ∀ n, M.mem n ω → RepCount_d Z ω A P O d n → M.mem n k ∨ n=k := by
  obtain ⟨F,hF⟩ := ZF.exists_functionSpace Z I d d
  have hdf : Finite_d I ω d := ⟨d,hd,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  have hFf := finite_function_space Z hw hd hdf hF
  obtain ⟨b,hb,j,hj⟩ := hFf
  obtain ⟨l,hl,hlω⟩ := hw.1.2 b hb
  obtainₛ L,hL := ⟪n∈ω | RepCount_d(ω,A,P,O,d,n)⟫ using I
  have sub : M.MemberSubset L l := by
    intro n hn
    obtain ⟨hnω,D,C,R,g,_,_,_,_,hC,_,hR,hg⟩ := (hL n).mp hn
    obtain ⟨u,hu⟩ := all_enum C hC
    obtain ⟨f,hf⟩ := enum_family_bound Z hF hu hR.1
    obtain ⟨t,ht⟩ := ZF.exists_compositionInjection Z I hg.1 hf
    exact (hl n).mpr ((ordinal_nat_le Z hw hnω hb (ZF.exists_compositionInjection Z I ht hj)).elim
      Or.inl (fun e => Or.inr (e ▸ fun _ => Iff.rfl)))
  have hLf := ZF.finite_subset_l I Z
    (show Finite_d I ω l from ⟨l,hlω,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩) sub
  obtain ⟨n,hn,hr⟩ := hne
  obtain ⟨k,hk,hmax⟩ := ZF.finite_max_l I Z hw (hw.isOrdinal (ZF.modelsKP Z)) hLf
    (fun n hn => ((hL n).mp hn).1) ⟨n,(hL n).mpr ⟨hn,hr⟩⟩
  exact ⟨k,((hL k).mp hk).1,((hL k).mp hk).2,fun n hn hr => hmax n ((hL n).mpr ⟨hn,hr⟩)⟩

theorem maximal_rep_forbids_new {ω A P O d k D C R g v : M.Domain}
    (hw : M.IsOmega ω) (hk : M.mem k ω) (hD : Finite_d I ω D)
    (hDA : M.MemberSubset D A) (hOD : M.MemberSubset O D) (hcD : Closure_d Z ω A P D D)
    (hC : Component_d Z ω A P O C) (hCD : ∀ x, M.mem x C → ¬ M.mem x D)
    (hR : EnumRep_d Z ω P D d C R) (hg : M.IsSetBijectionFromTo I g k R)
    (hmax : ∀ n, M.mem n ω → RepCount_d Z ω A P O d n → M.mem n k ∨ n=k)
    (hv : M.IsSetBijectionFromTo I v d C) :
    ∃ r, M.mem r R ∧ CompTypeEq_d Z ω P D d v r := by
  classical
  apply Classical.byContradiction
  intro no
  have hvR : ¬ M.mem v R := fun h => no ⟨v,h,comp_type_refl Z hv⟩
  obtainₛ R',hR' := ⟪R ∪ {v}⟫
  have hRrep : EnumRep_d Z ω P D d C R' := by
    refine ⟨fun u hu => ((hR' u).mp hu).elim (hR.1 u) (fun eq => eq.symm ▸ hv),?_⟩
    intro u hu w hw' ht
    rcases (hR' u).mp hu with hu|rfl
    · rcases (hR' w).mp hw' with hw'|rfl
      · exact hR.2 u hu w hw' ht
      · exact False.elim (no ⟨u,hu,comp_type_symm Z ht⟩)
    · rcases (hR' w).mp hw' with hw'|rfl
      · exact False.elim (no ⟨w,hw',ht⟩)
      · rfl
  obtainₛ A',hA' := ⟪R ∪ {v}⟫
  obtain ⟨l,g',hl,hg',hend⟩ := append_enum Z hw hk hg
    (show M.MemberSubset R A' from fun x hx => (hA' x).mpr (Or.inl hx))
    ((hA' v).mpr (Or.inr rfl)) hvR hR'
  have hls : M.SuccessorOf l k := by
    obtain ⟨l',k',hd⟩ := hend
    exact (hd.prefix_sequence.2.2.2.eq Z.1 hg.1.1.2.1) ▸
      ((hd.source.2.2.2.eq Z.1 hg'.1.1.2.1) ▸ hd.length_successor)
  rcases hmax l hl ⟨D,C,R',g',hD,hDA,hOD,hcD,hC,hCD,hRrep,hg'⟩ with h|eq
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) k ((hw.isOrdinal (ZF.modelsKP Z)).mem hk |>.transitive l h k hls.predecessor_mem)
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) k (eq ▸ hls.predecessor_mem)

/-- A maximum-size list on a fresh component represents all types over
the maximizing base (not merely the types on that component). -/
theorem maximal_rep_covers {ω A P z O d k D C R g C' u : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (hAo : Ob_d P A) (hdeg : Degenerate_d Z ω A P)
    (hz : ∀ x, ¬ M.mem x z) (hO : Closure_d Z ω A P z O)
    (hk : M.mem k ω) (hD : Finite_d I ω D) (hDA : M.MemberSubset D A) (hOD : M.MemberSubset O D)
    (hcD : Closure_d Z ω A P D D) (hC : Component_d Z ω A P O C) (hCD : ∀ x, M.mem x C → ¬ M.mem x D)
    (hR : EnumRep_d Z ω P D d C R) (hg : M.IsSetBijectionFromTo I g k R)
    (hmax : ∀ n, M.mem n ω → RepCount_d Z ω A P O d n → M.mem n k ∨ n=k)
    (hC' : Component_d Z ω A P O C') (hC'D : ∀ x, M.mem x C' → ¬ M.mem x D)
    (hu : M.IsSetBijectionFromTo I u d C') :
    ∃ r, M.mem r R ∧ CompTypeEq_d Z ω P D d u r := by
  obtain ⟨v,hv,huv⟩ := component_type_everywhere Z hw hA hAo hdeg hz hO hD hDA hcD hC' hC hC'D hCD hu
  obtain ⟨r,hr,hvr⟩ := maximal_rep_forbids_new Z hw hk hD hDA hOD hcD hC hCD hR hg hmax hv
  exact ⟨r,hr,comp_type_trans Z huv hvr⟩

set_predicate RepMatch_d / repmatch_m (ω P D d g i s) in M using Z,I :=
  ⟪∃ r, Formula.satisfies_orderedPairMem_iff(i,r,g) ∧ comptypeeq_sat_l(ω,P,D,d,r,s)⟫

/-- Internal simultaneous choice of one realization of each representative
on a single component, preserving pairwise distinctness. -/
theorem transfer_rep_list {ω A P z O d k D C R g C' : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (hAo : Ob_d P A) (hdeg : Degenerate_d Z ω A P)
    (hz : ∀ x, ¬ M.mem x z) (hO : Closure_d Z ω A P z O)
    (hk : M.mem k ω) (hD : Finite_d I ω D) (hDA : M.MemberSubset D A)
    (hcD : Closure_d Z ω A P D D) (hC : Component_d Z ω A P O C) (hCD : ∀ x, M.mem x C → ¬ M.mem x D)
    (hR : EnumRep_d Z ω P D d C R) (hg : M.IsSetBijectionFromTo I g k R)
    (hC' : Component_d Z ω A P O C') (hC'D : ∀ x, M.mem x C' → ¬ M.mem x D) :
    ∃ R' g', M.IsSetBijectionFromTo I g' k R' ∧ EnumRep_d Z ω P D d C' R' ∧
      ∀ i r s, M.PairMember I i r g → M.PairMember I i s g' → CompTypeEq_d Z ω P D d r s := by
  obtain ⟨F,hF⟩ := ZF.exists_functionSpace Z I d C'
  obtainₛ G,hG := ⟪s∈F | Formula.satisfies_isBijectionFromTo_iff(s,d,C')⟫ using I
  let φ : BinarySchema 5 := {code := closedₛ repmatch_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ := ((((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push P).push D).push d).push g
  have sat i s : φ.denote ρ i s ↔ RepMatch_d Z ω P D d g i s := readₛ repmatch_sat_l Z Z.1 ..
  obtain ⟨g',hg',hread⟩ := ZF.finite_uniformize_l I Z hw hk φ ρ (Y:=G) (by
    intro i hi
    obtain ⟨r,hr,hir⟩ := hg.1.1.2.2 i hi
    obtain ⟨s,hs,hrs⟩ := component_type_everywhere Z hw hA hAo hdeg hz hO hD hDA hcD hC hC' hCD hC'D (hR.1 r hr)
    exact ⟨s,(hG s).mpr ⟨(hF s).mpr hs.1.1,hs⟩,(sat i s).mpr ⟨r,hir,hrs⟩⟩)
  have corresponding i r s (hir : M.PairMember I i r g) (his : M.PairMember I i s g') :
      CompTypeEq_d Z ω P D d r s := by
    obtain ⟨r',hir',hrs⟩ := (sat i s).mp (hread i s his)
    exact (hg.1.1.1.2 i r' r hir' hir) ▸ hrs
  obtain ⟨R',hR'⟩ := ZF.exists_range_of_setFunction Z I hg'.1 hg'.2.1
  have hfun : M.IsSetFunctionFromTo I g' k R' := ⟨hg'.1,hg'.2.1,fun i hi => by
    obtain ⟨s,_,his⟩ := hg'.2.2 i hi
    exact ⟨s,(hR' s).mpr ⟨i,his⟩,his⟩⟩
  have distinct {i j s t : M.Domain} (his : M.PairMember I i s g') (hjt : M.PairMember I j t g')
      (hst : CompTypeEq_d Z ω P D d s t) : i=j := by
    obtain ⟨r,hr,hir⟩ := hg.1.1.2.2 i (hg'.input_mem_of_pairMember his)
    obtain ⟨r',hr',hjr'⟩ := hg.1.1.2.2 j (hg'.input_mem_of_pairMember hjt)
    have eq := hR.2 r hr r' hr' (comp_type_trans Z (corresponding i r s hir his)
      (comp_type_trans Z hst (comp_type_symm Z (corresponding j r' t hjr' hjt))))
    subst r'
    exact hg.1.2 i j r hir hjr'
  have hbij : M.IsSetBijectionFromTo I g' k R' := ⟨⟨hfun,fun i j s his hjs =>
    distinct his hjs (comp_type_refl Z ((hG s).mp (hg'.output_mem_of_pairMember his)).2)⟩,
      fun s hs => by obtain ⟨i,his⟩ := (hR' s).mp hs; exact ⟨i,hg'.input_mem_of_pairMember his,his⟩⟩
  refine ⟨R',g',hbij,⟨?_,?_⟩,corresponding⟩
  · intro s hs
    obtain ⟨i,his⟩ := (hR' s).mp hs
    exact ((hG s).mp (hg'.output_mem_of_pairMember his)).2
  · intro s hs t ht hst
    obtain ⟨i,his⟩ := (hR' s).mp hs
    obtain ⟨j,hjt⟩ := (hR' t).mp ht
    have eq := distinct his hjt hst
    subst j
    exact hg'.1.2 i s t his hjt


/-- Stabilization of component-enumeration types above a maximizing
finite closed base. Internal finite type counts suffice. -/
theorem maximal_type_stable {ω A P z O d k D C R g E C₁ C₂ u v : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (hAo : Ob_d P A) (hdeg : Degenerate_d Z ω A P)
    (hz : ∀ x, ¬ M.mem x z) (hO : Closure_d Z ω A P z O)
    (hk : M.mem k ω) (hD : Finite_d I ω D) (hDA : M.MemberSubset D A) (hOD : M.MemberSubset O D)
    (hcD : Closure_d Z ω A P D D) (hC : Component_d Z ω A P O C) (hCD : ∀ x, M.mem x C → ¬ M.mem x D)
    (hR : EnumRep_d Z ω P D d C R) (hg : M.IsSetBijectionFromTo I g k R)
    (hmax : ∀ n, M.mem n ω → RepCount_d Z ω A P O d n → M.mem n k ∨ n=k)
    (hE : Finite_d I ω E) (hEA : M.MemberSubset E A) (hcE : Closure_d Z ω A P E E)
    (hDE : M.MemberSubset D E) (hC₁ : Component_d Z ω A P O C₁) (hC₂ : Component_d Z ω A P O C₂)
    (hC₁E : ∀ x, M.mem x C₁ → ¬ M.mem x E) (hC₂E : ∀ x, M.mem x C₂ → ¬ M.mem x E)
    (hu : M.IsSetBijectionFromTo I u d C₁) (hv : M.IsSetBijectionFromTo I v d C₂)
    (huv : CompTypeEq_d Z ω P D d u v) :
    CompTypeEq_d Z ω P E d u v := by
  obtain ⟨K,hK,hKE⟩ := component_fresh Z hw hA hAo hz hO hE hcE
  have hKD : ∀ x, M.mem x K → ¬ M.mem x D := fun x hx hxD => hKE x hx (hDE x hxD)
  obtain ⟨R',g',hg',hR',_⟩ := transfer_rep_list Z hw hA hAo hdeg hz hO hk hD hDA hcD hC hCD hR hg hK hKD
  have rep : EnumRep_d Z ω P E d K R' := ⟨hR'.1,fun u hu v hv ht => hR'.2 u hu v hv (comp_type_restrict Z hDE ht)⟩
  obtain ⟨u',hu',huu'⟩ := component_type_everywhere Z hw hA hAo hdeg hz hO hE hEA hcE hC₁ hK hC₁E hKE hu
  obtain ⟨v',hv',hvv'⟩ := component_type_everywhere Z hw hA hAo hdeg hz hO hE hEA hcE hC₂ hK hC₂E hKE hv
  have hOE : M.MemberSubset O E := fun x hx => hDE x (hOD x hx)
  obtain ⟨r,hr,hur⟩ := maximal_rep_forbids_new Z hw hk hE hEA hOE hcE hK hKE rep hg' hmax hu'
  obtain ⟨s,hs,hvs⟩ := maximal_rep_forbids_new Z hw hk hE hEA hOE hcE hK hKE rep hg' hmax hv'
  have hrs₀ := comp_type_trans Z (comp_type_symm Z (comp_type_restrict Z hDE hur))
    (comp_type_trans Z (comp_type_symm Z (comp_type_restrict Z hDE huu'))
      (comp_type_trans Z huv (comp_type_trans Z (comp_type_restrict Z hDE hvv') (comp_type_restrict Z hDE hvs))))
  have eq := hR'.2 r hr s hs hrs₀
  subst s
  exact comp_type_trans Z huu' (comp_type_trans Z hur (comp_type_trans Z (comp_type_symm Z hvs) (comp_type_symm Z hvv')))

/-- Common component size and a base maximizing the component type count
exist without selecting infinitely many enumerations. -/
theorem maximal_base_exists {ω A P z O : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (hAo : Ob_d P A) (hdeg : Degenerate_d Z ω A P)
    (hz : ∀ x, ¬ M.mem x z) (hO : Closure_d Z ω A P z O)
    (hOf : Finite_d I ω O) (hOA : M.MemberSubset O A) (hcO : Closure_d Z ω A P O O) :
    ∃ d k D C R g, M.mem d ω ∧
      (∀ C', Component_d Z ω A P O C' → ∃ u, M.IsSetBijectionFromTo I u d C') ∧
      M.mem k ω ∧ Finite_d I ω D ∧ M.MemberSubset D A ∧ M.MemberSubset O D ∧ Closure_d Z ω A P D D ∧
      Component_d Z ω A P O C ∧ (∀ x, M.mem x C → ¬ M.mem x D) ∧
      EnumRep_d Z ω P D d C R ∧ M.IsSetBijectionFromTo I g k R ∧
      (∀ n, M.mem n ω → RepCount_d Z ω A P O d n → M.mem n k ∨ n=k) := by
  obtain ⟨C,hC,hCO⟩ := component_fresh Z hw hA hAo hz hO hOf hcO
  obtain ⟨a,ha⟩ := hC
  obtain ⟨hCf,_,_⟩ := component_finite Z hw hA ha
  obtain ⟨d,u,hd,hu⟩ := finite_enum Z hw hCf
  have all_enum : ∀ C', Component_d Z ω A P O C' → ∃ v, M.IsSetBijectionFromTo I v d C' := by
    intro C' hC'
    obtain ⟨b,hb⟩ := hC'
    obtain ⟨v,hv,_⟩ := component_type_everywhere Z hw hA hAo hdeg hz hO hOf hOA hcO ⟨a,ha⟩ ⟨b,hb⟩ hCO
      (fun x hx => ((hb.2.2 x).mp hx).1) hu
    exact ⟨v,hv⟩
  obtainₛ R,hR := ⟪{u}⟫
  obtain ⟨n,f,hn,hf⟩ := finite_enum Z hw (singleton_finite Z hw hR)
  have rep : EnumRep_d Z ω P O d C R := ⟨fun v hv => ((hR v).mp hv).symm ▸ hu,
    fun v hv w hw' _ => ((hR v).mp hv).trans ((hR w).mp hw').symm⟩
  have ex : RepCount_d Z ω A P O d n := ⟨O,C,R,f,hOf,hOA,fun _ h => h,hcO,⟨a,ha⟩,hCO,rep,hf⟩
  obtain ⟨k,hk,⟨D,C',R',g,hD,hDA,hOD,hcD,hC',hCD,hR',hg⟩,hmax⟩ :=
    maximal_rep_count Z hw hd all_enum ⟨n,hn,ex⟩
  exact ⟨d,k,D,C',R',g,hd,all_enum,hk,hD,hDA,hOD,hcD,hC',hCD,hR',hg,hmax⟩


/-- The set of components meeting any closed finite carrier is saturated;
conversely a finite set containing the empty closure and entire components
is closed under a degenerate closure. -/
theorem closed_of_saturated {ω A P z O S : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (_hAo : Ob_d P A) (hdeg : Degenerate_d Z ω A P)
    (hz : ∀ x, ¬ M.mem x z) (hO : Closure_d Z ω A P z O)
    (hcO : Closure_d Z ω A P O O) (hS : Finite_d I ω S) (hSA : M.MemberSubset S A) (hOS : M.MemberSubset O S)
    (sat : ∀ C, Component_d Z ω A P O C → (∃ x, M.mem x C ∧ M.mem x S) → M.MemberSubset C S) :
    Closure_d Z ω A P S S := by
  obtain ⟨U,hU,_,_⟩ := closure_exists Z hw hA hS (P:=P)
  have hSU := closure_extensive Z hw hS hSA hU
  have sub : M.MemberSubset U S := by
    intro x hx
    classical
    by_cases hxO : M.mem x O
    · exact hOS x hxO
    · by_cases hne : ∃ y, M.mem y S
      · obtain ⟨a,ha,hax⟩ := (hdeg S hSA hS (hne.imp fun y hy => ⟨hy,hy⟩) x).mp ((hU x).mp hx)
        have haO : ¬ M.mem a O := by
          intro haO
          obtainₛ Sa,hSa := ⟪{a}⟫
          exact hxO ((hcO x).mpr (alg_mono Z (fun y hy => ((hSa y).mp hy).symm ▸ haO)
            ((singleton_alg_iff Z hSa).mp hax)))
        obtain ⟨C,hC⟩ := component_exists Z (hSA a ha) haO
        have haC := (component_finite Z hw hA hC).2.2
        exact sat C ⟨a,hC⟩ ⟨a,haC,ha⟩ x ((hC.2.2 x).mpr ⟨hxO,hax⟩)
      · have eq : S=z := Z.1.eq_of_same_members S z (fun y => ⟨fun hy => False.elim (hne ⟨y,hy⟩),fun hy => False.elim (hz y hy)⟩)
        subst S
        exact False.elim (hxO ((hO x).mpr ((hU x).mp hx)))
  exact fun x => ⟨fun hx => (hU x).mp (hSU x hx),fun hx => sub x ((hU x).mpr hx)⟩

theorem component_type_from_map {ω P D d C C' U U' u v e : M.Domain}
    (he : PE_d Z ω P e U U') (hDU : M.MemberSubset D U) (hDU' : M.MemberSubset D U')
    (hCU : M.MemberSubset C U) (hC'U' : M.MemberSubset C' U')
    (hu : M.IsSetBijectionFromTo I u d C) (hv : M.IsSetBijectionFromTo I v d C')
    (hfix : ∀ x, M.mem x D → M.PairMember I x x e)
    (halign : ∀ i x y, M.PairMember I i x u → M.PairMember I i y v → M.PairMember I x y e) :
    CompTypeEq_d Z ω P D d u v := by
  obtainₛ V,hV := ⟪D ∪ C⟫
  obtainₛ V',hV' := ⟪D ∪ C'⟫
  have hVU : M.MemberSubset V U := fun x hx => ((hV x).mp hx).elim (hDU x) (hCU x)
  have hV'U' : M.MemberSubset V' U' := fun x hx => ((hV' x).mp hx).elim (hDU' x) (hC'U' x)
  have img : ImageEq_d Z e V V' := by
    intro y
    constructor
    · intro hy
      rcases (hV' y).mp hy with hyD|hyC
      · exact ⟨y,(hV y).mpr (Or.inl hyD),hfix y hyD⟩
      · obtain ⟨i,hi,hiy⟩ := hv.2 y hyC
        obtain ⟨x,hx,hix⟩ := hu.1.1.2.2 i hi
        exact ⟨x,(hV x).mpr (Or.inr hx),halign i x y hix hiy⟩
    · rintro ⟨x,hx,hxy⟩
      rcases (hV x).mp hx with hxD|hxC
      · exact (hV' y).mpr (Or.inl ((he.1.1.1.1.2 x x y (hfix x hxD) hxy) ▸ hxD))
      · obtain ⟨i,hi,hix⟩ := hu.2 x hxC
        obtain ⟨z,hz,hiz⟩ := hv.1.1.2.2 i hi
        exact (hV' y).mpr (Or.inr ((he.1.1.1.1.2 x z y (halign i x z hix hiz) hxy) ▸ hz))
  obtain ⟨g,hg,hgr⟩ := pe_restrict Z he hVU hV'U' img
  exact ⟨C,C',V,V',g,hu,hv,hV,hV',hg,fun x hx => (hgr.2 x x).mpr ⟨(hV x).mpr (Or.inl hx),hfix x hx⟩,
    fun i x y hix hiy => (hgr.2 x y).mpr ⟨(hV x).mpr (Or.inr (hu.1.1.output_mem_of_pairMember hix)),halign i x y hix hiy⟩⟩

/-- Extending a bijection on the bases maps complementary components
onto each other. -/
theorem complement_image {ω P e f U V T W C K : M.Domain}
    (he : PE_d Z ω P e U V) (hf : PE_d Z ω P f T W) (hef : M.MemberSubset e f)
    (hT : UnionEq_d U C T) (hW : UnionEq_d V K W)
    (hCU : ∀ x, M.mem x C → ¬ M.mem x U) (hKV : ∀ x, M.mem x K → ¬ M.mem x V) :
    ImageEq_d Z f C K := by
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx,hxy⟩ := hf.1.2 y ((hW y).mpr (Or.inr hy))
    rcases (hT x).mp hx with hxU|hxC
    · obtain ⟨v,hv,hxv⟩ := he.1.1.1.2.2 x hxU
      have eq := hf.1.1.1.1.2 x v y (pair_subset Z hef hxv) hxy
      exact False.elim (hKV y hy (eq ▸ hv))
    · exact ⟨x,hxC,hxy⟩
  · rintro ⟨x,hx,hxy⟩
    rcases (hW y).mp (hf.1.1.1.output_mem_of_pairMember hxy) with hyV|hyK
    · obtain ⟨u,hu,huy⟩ := he.1.2 y hyV
      have eq := hf.1.1.2 u x y (pair_subset Z hef huy) hxy
      exact False.elim (hCU x hx (eq ▸ hu))
    · exact hyK

/-- Literal swap of two equally typed components above a maximizing base.
The proof factors the swap through a fresh component outside the carrier. -/
theorem component_swap {ω A P z O d k D C R g T C₁ C₂ u v : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (hAo : Ob_d P A) (hdeg : Degenerate_d Z ω A P)
    (hz : ∀ x, ¬ M.mem x z) (hO : Closure_d Z ω A P z O) (hcO : Closure_d Z ω A P O O)
    (hk : M.mem k ω) (hD : Finite_d I ω D) (hDA : M.MemberSubset D A) (hOD : M.MemberSubset O D)
    (hcD : Closure_d Z ω A P D D) (hC : Component_d Z ω A P O C) (hCD : ∀ x, M.mem x C → ¬ M.mem x D)
    (hR : EnumRep_d Z ω P D d C R) (hg : M.IsSetBijectionFromTo I g k R)
    (hmax : ∀ n, M.mem n ω → RepCount_d Z ω A P O d n → M.mem n k ∨ n=k)
    (hT : Finite_d I ω T) (hTA : M.MemberSubset T A) (hcT : Closure_d Z ω A P T T) (hDT : M.MemberSubset D T)
    (hC₁ : Component_d Z ω A P O C₁) (hC₂ : Component_d Z ω A P O C₂)
    (hC₁T : M.MemberSubset C₁ T) (hC₂T : M.MemberSubset C₂ T)
    (hC₁D : ∀ x, M.mem x C₁ → ¬ M.mem x D) (hC₂D : ∀ x, M.mem x C₂ → ¬ M.mem x D)
    (hne : C₁ ≠ C₂) (hu : M.IsSetBijectionFromTo I u d C₁) (hv : M.IsSetBijectionFromTo I v d C₂)
    (htype : CompTypeEq_d Z ω P D d u v) :
    ∃ e, PE_d Z ω P e T T ∧ (∀ x, M.mem x T → ¬ M.mem x C₁ → ¬ M.mem x C₂ → M.PairMember I x x e) ∧
      ∀ i x y, M.PairMember I i x u → M.PairMember I i y v →
        M.PairMember I x y e ∧ M.PairMember I y x e := by
  have disj := (component_disjoint Z hw hA hAo hz hO hC₁ hC₂).resolve_left hne
  obtainₛ B,hB := ⟪x∈T | x∉C₁ ∧ x∉C₂⟫
  have hDB : M.MemberSubset D B := fun x hx => (hB x).mpr ⟨hDT x hx,
    fun h => hC₁D x h hx,fun h => hC₂D x h hx⟩
  have hBT : M.MemberSubset B T := fun x hx => ((hB x).mp hx).1
  have hBA : M.MemberSubset B A := fun x hx => hTA x (hBT x hx)
  have hBf := ZF.finite_subset_l I Z hT hBT
  have hcB := closed_of_saturated Z hw hA hAo hdeg hz hO hcO hBf hBA (fun x hx => hDB x (hOD x hx)) (by
    rintro K hK ⟨x,hxK,hxB⟩ y hyK
    have hKT := component_meets_closed Z hw hA hAo hz hO hcT hK (hBT x hxB) hxK
    have ne₁ : K≠C₁ := fun e => ((hB x).mp hxB).2.1 (e ▸ hxK)
    have ne₂ : K≠C₂ := fun e => ((hB x).mp hxB).2.2 (e ▸ hxK)
    exact (hB y).mpr ⟨hKT y hyK,
      (component_disjoint Z hw hA hAo hz hO hK hC₁).resolve_left ne₁ y hyK,
      (component_disjoint Z hw hA hAo hz hO hK hC₂).resolve_left ne₂ y hyK⟩)
  have hC₁B : ∀ x, M.mem x C₁ → ¬ M.mem x B := fun x hx h => ((hB x).mp h).2.1 hx
  have hC₂B : ∀ x, M.mem x C₂ → ¬ M.mem x B := fun x hx h => ((hB x).mp h).2.2 hx
  have hstable {E C₁ C₂ u v : M.Domain} := maximal_type_stable Z (E:=E) (C₁:=C₁) (C₂:=C₂) (u:=u) (v:=v) hw hA hAo hdeg hz hO hk hD hDA hOD hcD hC hCD hR hg hmax
  have htypeB := hstable hBf hBA hcB hDB hC₁ hC₂ hC₁B hC₂B hu hv htype
  obtain ⟨C₁',C₂',U,V,e,hu',hv',hU,hV,he,hfix,halign⟩ := htypeB
  have e₁ := enum_range_eq Z hu' hu
  have e₂ := enum_range_eq Z hv' hv
  subst C₁'; subst C₂'
  have hUT : M.MemberSubset U T := fun x hx => ((hU x).mp hx).elim (hBT x) (hC₁T x)
  have hVT : M.MemberSubset V T := fun x hx => ((hV x).mp hx).elim (hBT x) (hC₂T x)
  have hUA : M.MemberSubset U A := fun x hx => hTA x (hUT x hx)
  have hVA : M.MemberSubset V A := fun x hx => hTA x (hVT x hx)
  have hUf := ZF.finite_subset_l I Z hT hUT
  have hVf := ZF.finite_subset_l I Z hT hVT
  have hcU := closed_of_saturated Z hw hA hAo hdeg hz hO hcO hUf hUA
    (fun x hx => (hU x).mpr (Or.inl (hDB x (hOD x hx)))) (by
      rintro K hK ⟨x,hxK,hxU⟩ y hyK
      rcases (hU x).mp hxU with hxB|hxC
      · exact (hU y).mpr (Or.inl (component_meets_closed Z hw hA hAo hz hO hcB hK hxB hxK y hyK))
      · rcases component_disjoint Z hw hA hAo hz hO hK hC₁ with eq|dis
        · exact (hU y).mpr (Or.inr (eq ▸ hyK))
        · exact False.elim (dis x hxK hxC))
  have hcV := closed_of_saturated Z hw hA hAo hdeg hz hO hcO hVf hVA
    (fun x hx => (hV x).mpr (Or.inl (hDB x (hOD x hx)))) (by
      rintro K hK ⟨x,hxK,hxV⟩ y hyK
      rcases (hV x).mp hxV with hxB|hxC
      · exact (hV y).mpr (Or.inl (component_meets_closed Z hw hA hAo hz hO hcB hK hxB hxK y hyK))
      · rcases component_disjoint Z hw hA hAo hz hO hK hC₂ with eq|dis
        · exact (hV y).mpr (Or.inr (eq ▸ hyK))
        · exact False.elim (dis x hxK hxC))
  have hC₂U : ∀ x, M.mem x C₂ → ¬ M.mem x U := fun x hx h => ((hU x).mp h).elim
    (hC₂B x hx) (fun h => disj x h hx)
  have hC₁V : ∀ x, M.mem x C₁ → ¬ M.mem x V := fun x hx h => ((hV x).mp h).elim
    (hC₁B x hx) (disj x hx)
  have hTU : UnionEq_d U C₂ T := by
    intro x
    refine ⟨?_,fun h => h.elim (hUT x) (hC₂T x)⟩
    intro hx
    classical
    by_cases hx₂ : M.mem x C₂
    · exact Or.inr hx₂
    · by_cases hx₁ : M.mem x C₁
      · exact Or.inl ((hU x).mpr (Or.inr hx₁))
      · exact Or.inl ((hU x).mpr (Or.inl ((hB x).mpr ⟨hx,hx₁,hx₂⟩)))
  have hTV : UnionEq_d V C₁ T := by
    intro x
    refine ⟨?_,fun h => h.elim (hVT x) (hC₁T x)⟩
    intro hx
    classical
    by_cases hx₁ : M.mem x C₁
    · exact Or.inr hx₁
    · by_cases hx₂ : M.mem x C₂
      · exact Or.inl ((hV x).mpr (Or.inr hx₂))
      · exact Or.inl ((hV x).mpr (Or.inl ((hB x).mpr ⟨hx,hx₁,hx₂⟩)))
  obtain ⟨K,hK,hKT⟩ := component_fresh Z hw hA hAo hz hO hT hcT
  obtain ⟨a,ha⟩ := hC₂
  obtain ⟨b,hb⟩ := hK
  have haC₂ := (component_finite Z hw hA ha).2.2
  obtain ⟨hKf,hKA,hbK⟩ := component_finite Z hw hA hb
  obtainₛ W,hW := ⟪V ∪ K⟫
  have hWf := union_finite Z hw hVf hKf hW
  have hWA : M.MemberSubset W A := fun x hx => ((hW x).mp hx).elim (hVA x) (hKA x)
  obtainₛ Ua,hUa := ⟪U ∪ {a}⟫
  obtainₛ Vb,hVb := ⟪V ∪ {b}⟫
  have hcUa := component_closure_insert Z hw hA hAo hdeg hz hO hUf hUA hcU ha hUa hTU
  have hcVb := component_closure_insert Z hw hA hAo hdeg hz hO hVf hVA hcV hb hVb hW
  obtain ⟨f,hf,hef,_⟩ := pe_extend_fresh_closures Z hw hA hAo hUf hVf hUA hVA hcU hcV he ha.1 hb.1
    (hC₂U a haC₂) (fun h => hKT b hbK (hVT b h)) hUa hVb hcUa hcVb hT hWf hTA hWA
  have hKV : ∀ x, M.mem x K → ¬ M.mem x V := fun x hx h => hKT x hx (hVT x h)
  have hC₂K := complement_image Z he hf hef hTU hW hC₂U hKV
  obtain ⟨f',hf',hfr⟩ := pe_restrict Z hf hC₂T (fun x hx => (hW x).mpr (Or.inr hx)) hC₂K
  obtain ⟨w,hw',hvw⟩ := ZF.exists_compositionFunction Z I hv.1.1 hf'.1.1.1
  have hwb : M.IsSetBijectionFromTo I w d K := ⟨⟨hw',fun i j x hix hjx => by
    obtain ⟨_,y,hiy,hyx⟩ := (hvw i x).mp hix
    obtain ⟨_,y',hjy',hy'x⟩ := (hvw j x).mp hjx
    have eq := hf'.1.1.2 y y' x hyx hy'x
    subst y'
    exact hv.1.2 i j y hiy hjy'⟩,fun x hx => by
      obtain ⟨y,hy,hyx⟩ := hf'.1.2 x hx
      obtain ⟨i,hi,hiy⟩ := hv.2 y hy
      exact ⟨i,hi,(hvw i x).mpr ⟨hi,y,hiy,hyx⟩⟩⟩
  have hfw i y x (hiy : M.PairMember I i y v) (hix : M.PairMember I i x w) : M.PairMember I y x f := by
    obtain ⟨_,y',hiy',hy'x⟩ := (hvw i x).mp hix
    exact (hv.1.1.1.2 i y' y hiy' hiy) ▸ ((hfr.2 y' x).mp hy'x).2
  have hDBU : M.MemberSubset D U := fun x hx => (hU x).mpr (Or.inl (hDB x hx))
  have hDBV : M.MemberSubset D V := fun x hx => (hV x).mpr (Or.inl (hDB x hx))
  have hDfix x (hx : M.mem x D) := pair_subset Z hef (hfix x (hDB x hx))
  have hvwD := component_type_from_map Z hf hDT (fun x hx => (hW x).mpr (Or.inl (hDBV x hx))) hC₂T
    (fun x hx => (hW x).mpr (Or.inr hx)) hv hwb hDfix hfw
  have hwuD := comp_type_symm Z (comp_type_trans Z htype hvwD)
  have hwuV := hstable hVf hVA hcV hDBV ⟨b,hb⟩ hC₁ hKV hC₁V hwb hu hwuD
  obtain ⟨K',C₁',W',T',j,hw'',hu'',hW',hT',hj,hjfix,hjmap⟩ := hwuV
  have ek := enum_range_eq Z hw'' hwb
  have ec := enum_range_eq Z hu'' hu
  subst K'; subst C₁'
  have ew := union_eq_unique Z hW' hW
  have et := union_eq_unique Z hT' hTV
  subst W'; subst T'
  obtain ⟨σ,hσ,hcomp⟩ := pe_comp Z hf hj
  refine ⟨σ,hσ,?_,?_⟩
  · intro x hx hx₁ hx₂
    have hxB := (hB x).mpr ⟨hx,hx₁,hx₂⟩
    exact (hcomp.2 x x).mpr ⟨x,pair_subset Z hef (hfix x hxB),hjfix x ((hV x).mpr (Or.inl hxB))⟩
  · intro i x y hix hiy
    have hyV := (hV y).mpr (Or.inr (hv.1.1.output_mem_of_pairMember hiy))
    have first := (hcomp.2 x y).mpr ⟨y,pair_subset Z hef (halign i x y hix hiy),hjfix y hyV⟩
    obtain ⟨a,_,hia⟩ := hwb.1.1.2.2 i (hu.1.1.input_mem_of_pairMember hix)
    exact ⟨first,(hcomp.2 y x).mpr ⟨a,hfw i y a hiy hia,hjmap i a x hia hix⟩⟩

end HuMaoShen
