import Goldberg.Q52SampleMeasure
import Goldberg.Q52ClubCompleteness
import YesMetaZFC.SetTheory.Ord.OrderType

/-! Goldberg 3.6: a single well-founded measure yields an actual
wellorderable family of pushforward ultrafilters. We use least reduced
ordinal classes among *all* projection functions, rather than choosing
representatives of their equivalence classes. -/
set_option autoImplicit false
set_option warningAsError true

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate EqualMod / equalMod_m (W f g) in M :=
  ⟪∃ A ∈ W, ∀ x ∈ A, ∃ y, rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(x,y,g)⟫

set_predicate WfProjects / wfProjects_m (D δ W f U) in M :=
  ⟪fn0_sat_l(D,δ,f) ∧ ∀ T, T ∈ U ↔ T ⊆ δ ∧
    ∃ A ∈ W, ∀ x, x ∈ A ↔ ∃ y ∈ T, rd_entry0_sat_l(x,y,f)⟫

private theorem modBelow_not_refl {D δ W f : M.Domain}
    (ult : Maximal_d (ℳ := M) D W)
    (ff : M.IsSetFunctionFromTo J f D δ) : ¬ BelowMod W f f := by
  rintro ⟨A,AW,hA⟩
  obtain ⟨x,xa⟩ := ult.2.1 A AW
  obtain ⟨y,t,xy,xt,yt⟩ := hA x xa
  exact KP.mem_irrefl_d (ZF.modelsKP z) t (ff.1.2 x y t xy xt ▸ yt)

private theorem modBelow_trans {D δ W f g h : M.Domain}
    (od : M.IsOrdinal δ) (ult : Maximal_d (ℳ := M) D W)
    (gf : M.IsSetFunctionFromTo J g D δ)
    (hf : M.IsSetFunctionFromTo J h D δ)
    (fg : BelowMod W f g) (gh : BelowMod W g h) : BelowMod W f h := by
  obtain ⟨A,AW,hA⟩ := fg
  obtain ⟨B,BW,hB⟩ := gh
  obtain ⟨C,CW,cA,cB⟩ := ult.1.2.2.2 A B AW BW
  refine ⟨C,CW,fun x xc => ?_⟩
  obtain ⟨u,v,xu,xv,uv⟩ := hA x (cA x xc)
  obtain ⟨v',t,xv',xt,vt⟩ := hB x (cB x xc)
  obtain rfl := gf.1.2 x v v' xv xv'
  exact ⟨u,t,xu,xt,(od.mem (hf.output_mem_of_pairMember xt)).transitive v vt u uv⟩

private theorem modBelow_equal_trans {D δ W f g h : M.Domain}
    (ult : Maximal_d (ℳ := M) D W) (gf : M.IsSetFunctionFromTo J g D δ)
    (fg : BelowMod W f g) (gh : EqualMod W g h) : BelowMod W f h := by
  obtain ⟨A,AW,hA⟩ := fg
  obtain ⟨B,BW,hB⟩ := gh
  obtain ⟨C,CW,cA,cB⟩ := ult.1.2.2.2 A B AW BW
  refine ⟨C,CW,fun x xc => ?_⟩
  obtain ⟨y,t,xy,xt,yt⟩ := hA x (cA x xc)
  obtain ⟨u,xu,xu'⟩ := hB x (cB x xc)
  obtain rfl := gf.1.2 x t u xt xu
  exact ⟨y,t,xy,xu',yt⟩

private theorem modCompare {D δ W f g : M.Domain}
    (od : M.IsOrdinal δ) (ult : Maximal_d (ℳ := M) D W)
    (ff : M.IsSetFunctionFromTo J f D δ) (gf : M.IsSetFunctionFromTo J g D δ) :
    BelowMod W f g ∨ EqualMod W f g ∨ BelowMod W g f := by
  let K := ZF.modelsKP z
  obtainₛ P,hP := ⟪𝒫(D)⟫
  obtainₛ A,hA := ⟪x ∈ D | ∃ y v, rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(x,v,g) ∧ y ∈ v⟫
  obtainₛ C,hC := ⟪x ∈ D | x ∉ A⟫
  rcases maximal_decides_d K hP ult (fun x hx => ((hA x).mp hx).1) hC with AW | CW
  · exact .inl ⟨A,AW,fun x hx => ((hA x).mp hx).2⟩
  obtainₛ B,hB := ⟪x ∈ D | ∃ y, rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(x,y,g)⟫
  obtainₛ E,hE := ⟪x ∈ D | x ∉ B⟫
  rcases maximal_decides_d K hP ult (fun x hx => ((hB x).mp hx).1) hE with BW | EW
  · exact .inr (.inl ⟨B,BW,fun x hx => ((hB x).mp hx).2⟩)
  obtain ⟨F,FW,FC,FE⟩ := ult.1.2.2.2 C E CW EW
  refine .inr (.inr ⟨F,FW,fun x xF => ?_⟩)
  have xd := ult.1.1 F FW x xF
  obtain ⟨u,uδ,xu⟩ := ff.2.2 x xd
  obtain ⟨v,vδ,xv⟩ := gf.2.2 x xd
  rcases od.compare_eq_l z.1 uδ vδ with e | uv | vu
  · exact (((hE x).mp (FE x xF)).2 ((hB x).mpr ⟨xd,u,xu,e.symm ▸ xv⟩)).elim
  · exact (((hC x).mp (FC x xF)).2 ((hA x).mpr ⟨xd,u,v,xu,xv,uv⟩)).elim
  · exact ⟨v,u,xv,xu,vu⟩

include z in
private theorem projecting_ultrafilter {D δ W f U : M.Domain}
    (ult : Maximal_d (ℳ := M) D W) (pr : WfProjects (M := M) D δ W f U) :
    Maximal_d (ℳ := M) δ U := by
  obtain ⟨V,push,vult⟩ := fi_push_ultra_l J z (fn0_function_l (ZF.modelsKP z) pr.1) ult
  have eq := z.1.eq_of_same_members U V (fun T => (pr.2 T).trans (push T).symm)
  exact eq.symm ▸ vult

include z in
private theorem equalMod_same_projection {D δ W f g U V : M.Domain}
    (ult : Maximal_d (ℳ := M) D W)
    (pf : WfProjects (M := M) D δ W f U) (pg : WfProjects (M := M) D δ W g V)
    (same : EqualMod W f g) : U = V := by
  have ff := fn0_function_l (ZF.modelsKP z) pf.1
  have gf := fn0_function_l (ZF.modelsKP z) pg.1
  have uult := projecting_ultrafilter z ult pf
  have vult := projecting_ultrafilter z ult pg
  obtain ⟨A,AW,hA⟩ := same
  have sub : M.MemberSubset U V := by
    intro T TU
    obtain ⟨td,B,BW,hB⟩ := (pf.2 T).mp TU
    obtain ⟨C,pre⟩ := fe_pull_exists_l J z gf T
    obtain ⟨E,EW,ea,eb⟩ := ult.1.2.2.2 A B AW BW
    have cW : M.mem C W := by
      refine ult.1.2.2.1 E C EW (fun x xe => ?_)
        (fun x xc => ((pre x).mp xc).elim fun y hy => gf.input_mem_of_pairMember hy.2)
      obtain ⟨y,yt,xy⟩ := (hB x).mp (eb x xe)
      obtain ⟨v,xv,xv'⟩ := hA x (ea x xe)
      exact (pre x).mpr ⟨v,(ff.1.2 x y v xy xv) ▸ yt,xv'⟩
    exact (pg.2 T).mpr ⟨td,C,cW,pre⟩
  exact z.1.eq_of_same_members U V (fun T => ⟨sub T,uult.2.2 V vult.1 vult.2.1 sub T⟩)

set_predicate ProjectionBelow / projectionBelow_m (D δ W U V) in M :=
  ⟪∃ f, WfProjects(D,δ,W,f,U) ∧ ∀ g, WfProjects(D,δ,W,g,V) → BelowMod(W,f,g)⟫

/-- All actual ordinal pushforwards of one well-founded ultrafilter are
simultaneously wellorderable. This strengthens the required family
part of Goldberg 3.6, and does not assume any choice of least maps. -/
theorem wellordered_projection_family {D δ W : M.Domain}
    (od : M.IsOrdinal δ) (ult : Maximal_d (ℳ := M) D W)
    (wf : ReducedWellFoundedOn z D δ W) :
    ∃ L r ν, M.IsSetCodedWellOrder J r L ∧ M.IsOrdinal ν ∧ M.Equinumerous J L ν ∧
      ∀ U, M.mem U L ↔ ∃ f, WfProjects (M := M) D δ W f U := by
  let K := ZF.modelsKP z
  obtainₛ P,hP := ⟪𝒫(δ)⟫
  obtainₛ Q,hQ := ⟪𝒫(P)⟫
  obtainₛ L,hL := ⟪U ∈ Q | ∃ f, WfProjects(D,δ,W,f,U)⟫ using J
  have fam (U : M.Domain) : M.mem U L ↔ ∃ f, WfProjects (M := M) D δ W f U :=
    (hL U).trans ⟨And.right,fun h => ⟨(hQ U).mpr (fun T TU =>
      (hP T).mpr ((h.choose_spec.2 T).mp TU).1),h⟩⟩
  obtain ⟨Space,space⟩ := ZF.exists_functionSpace z J D δ
  have minimal (U : M.Domain) (UL : M.mem U L) :
      ∃ f, WfProjects (M := M) D δ W f U ∧
        ∀ g, WfProjects (M := M) D δ W g U → ¬ BelowMod W g f := by
    obtainₛ A,hA := ⟪f ∈ Space | WfProjects(D,δ,W,f,U)⟫ using J
    have memA (f : M.Domain) : M.mem f A ↔ WfProjects (M := M) D δ W f U :=
      (hA f).trans ⟨And.right,fun h => ⟨(space f).mpr (fn0_function_l K h.1),h⟩⟩
    obtain ⟨f,pf⟩ := (fam U).mp UL
    obtain ⟨g,gA,gmin⟩ := wf A (fun t ta => (space t).mp ((hA t).mp ta).1) ⟨f,(memA f).mpr pf⟩
    exact ⟨g,(memA g).mp gA,fun h ph => gmin h ((memA h).mpr ph)⟩
  have irrefl (U : M.Domain) : ¬ ProjectionBelow (M := M) D δ W U U := by
    rintro ⟨f,pf,low⟩
    exact modBelow_not_refl z ult (fn0_function_l K pf.1) (low f pf)
  have trans {U V T : M.Domain} (uv : ProjectionBelow (M := M) D δ W U V)
      (vt : ProjectionBelow (M := M) D δ W V T) :
      ProjectionBelow (M := M) D δ W U T := by
    obtain ⟨f,pf,lowf⟩ := uv
    obtain ⟨g,pg,lowg⟩ := vt
    exact ⟨f,pf,fun h ph => modBelow_trans z od ult (fn0_function_l K pg.1)
      (fn0_function_l K ph.1) (lowf g pg) (lowg h ph)⟩
  have below_min {U V f g : M.Domain} (pf : WfProjects (M := M) D δ W f U)
      (pg : WfProjects (M := M) D δ W g V)
      (min : ∀ t, WfProjects (M := M) D δ W t V → ¬ BelowMod W t g)
      (fg : BelowMod W f g) : ProjectionBelow (M := M) D δ W U V := by
    refine ⟨f,pf,fun h ph => ?_⟩
    have gf := fn0_function_l K pg.1
    have hf := fn0_function_l K ph.1
    rcases modCompare z od ult gf hf with gh | eq | hg
    · exact modBelow_trans z od ult gf hf fg gh
    · exact modBelow_equal_trans z ult gf fg eq
    · exact (min h ph hg).elim
  have compare {U V : M.Domain} (UL : M.mem U L) (VL : M.mem V L) :
      U = V ∨ ProjectionBelow (M := M) D δ W U V ∨ ProjectionBelow (M := M) D δ W V U := by
    obtain ⟨f,pf,mf⟩ := minimal U UL
    obtain ⟨g,pg,mg⟩ := minimal V VL
    rcases modCompare z od ult (fn0_function_l K pf.1) (fn0_function_l K pg.1) with lt | eq | gt
    · exact .inr (.inl (below_min pf pg mg lt))
    · exact .inl (equalMod_same_projection z ult pf pg eq)
    · exact .inr (.inr (below_min pg pf mf gt))
  obtainₛ r,rr,hr := ⟪U,V ∈ L | ProjectionBelow(D,δ,W,U,V)⟫ using J
  have ord : M.IsSetCodedWellOrder J r L := by
    refine ⟨⟨rr.1,⟨fun U _ e => irrefl U ((hr U U).mp e).2.2,?_⟩,?_⟩,?_⟩
    · intro A AL B BL C CL ab bc
      exact (hr A C).mpr ⟨AL,CL,trans ((hr A B).mp ab).2.2 ((hr B C).mp bc).2.2⟩
    · intro U UL V VL
      rcases compare UL VL with eq | lt | gt
      · exact .inl (eq ▸ fun _ => Iff.rfl)
      · exact .inr (.inl ((hr U V).mpr ⟨UL,VL,lt⟩))
      · exact .inr (.inr ((hr V U).mpr ⟨VL,UL,gt⟩))
    · intro S subS nonemptyS
      obtainₛ T,hT := ⟪f ∈ Space | ∃ U ∈ S, WfProjects(D,δ,W,f,U)⟫ using J
      have memT (f : M.Domain) : M.mem f T ↔ ∃ U, M.mem U S ∧ WfProjects (M := M) D δ W f U :=
        (hT f).trans ⟨And.right,fun h => ⟨(space f).mpr (fn0_function_l K h.choose_spec.2.1),h⟩⟩
      obtain ⟨U,US⟩ := nonemptyS
      obtain ⟨f,pf⟩ := (fam U).mp (subS U US)
      obtain ⟨g,gT,gmin⟩ := wf T (fun h h' => (space h).mp ((hT h).mp h').1)
        ⟨f,(memT f).mpr ⟨U,US,pf⟩⟩
      obtain ⟨V,VS,pg⟩ := (memT g).mp gT
      refine ⟨V,VS,fun A AS => ?_⟩
      rcases compare (subS V VS) (subS A AS) with eq | lt | gt
      · exact .inl (eq ▸ fun _ => Iff.rfl)
      · exact .inr ((hr V A).mpr ⟨subS V VS,subS A AS,lt⟩)
      · obtain ⟨h,ph,low⟩ := gt
        exact (gmin h ((memT h).mpr ⟨A,AS,ph⟩) (low g pg)).elim
  obtain ⟨ν,typ,_⟩ := ZF.wellOrderType_existsUnique z J ord
  exact ⟨L,r,ν,ord,typ.isOrdinal z J ord,typ.equinumerous z J ord,fam⟩

/-- Simultaneous form of Goldberg 3.6. Unlike making an external
choice of one extension for each F, this produces a single internally
wellordered family. Every member is a ν-complete well-founded
ultrafilter, and it meets the extension requirement for every actual
ε-complete proper filter on the underlying ordinal. -/
theorem wellordered_extensions_of_fine_source_at
    {δ ε ν D W C Y ξ : M.Domain}
    (od : M.IsOrdinal δ) (oe : M.IsOrdinal ε) (pow : M.IsPowerSetOf Y δ)
    (ult : Maximal_d (ℳ := M) D W) (compl : OrdComplete z ν W)
    (range : M.MemberSubset δ ξ) (wf : ReducedWellFoundedOn z D ξ W) (CW : M.mem C W)
    (small : ∀ σ, M.mem σ C → ∃ P, M.IsPowerSetOf P σ ∧
      ¬ M.CardinalLessOrEqual J ε P)
    (fine : ∀ B, M.mem B Y → ∃ A, M.mem A W ∧ ∀ σ, M.mem σ A → M.mem B σ) :
    ∃ L r τ, M.IsSetCodedWellOrder J r L ∧ M.IsOrdinal τ ∧ M.Equinumerous J L τ ∧
      (∀ U, M.mem U L →
        Maximal_d (ℳ := M) δ U ∧ OrdComplete z ν U ∧ ReducedWellFoundedOn z δ ξ U) ∧
      (∀ F, IsFilter_d (ℳ := M) δ F → Proper_d F → OrdComplete z ε F →
        ∃ U, M.mem U L ∧ M.MemberSubset F U) := by
  let K := ZF.modelsKP z
  obtain ⟨L,r,τ,ord,oτ,equi,fam⟩ := wellordered_projection_family z od ult (fun S sf ne =>
    wf S (fun f fs => (sf f fs).mono_target_l J range) ne)
  refine ⟨L,r,τ,ord,oτ,equi,?_,?_⟩
  · intro U UL
    obtain ⟨f,pr⟩ := (fam U).mp UL
    have ff := fn0_function_l K pr.1
    exact ⟨projecting_ultrafilter z ult pr,push_ordinal_complete z ff pr.2 ult.1 compl,
      push_reduced_wellfounded z ff pr.2 wf⟩
  · intro F fil proper complete
    have hit (σ : M.Domain) (hs : M.mem σ C) :
        ∃ a, M.mem a δ ∧ KHit (M := M) F σ a := by
      obtain ⟨P,pP,no⟩ := small σ hs
      obtainₛ T,hT := ⟪B ∈ σ | B ∈ F⟫
      obtainₛ Q,hQ := ⟪𝒫(T)⟫
      have qP : M.MemberSubset Q P := fun A AQ =>
        (pP A).mpr fun x hx => ((hT x).mp ((hQ A).mp AQ x hx)).1
      have noQ : ¬ M.CardinalLessOrEqual J ε Q := by
        rintro ⟨g,gi⟩
        obtain ⟨h,hi⟩ := ZF.exists_inclusionInjection z J qP
        exact no (ZF.exists_compositionInjection z J gi hi)
      obtain ⟨A,AF,sub⟩ := ordinal_filter_small_family_intersection z od oe fil complete
        (fun B BT => ((hT B).mp BT).2) hQ noQ
      obtain ⟨a,aA⟩ := proper A AF
      exact ⟨a,fil.1 A AF a aA,fun B BS BF => sub B ((hT B).mpr ⟨BS,BF⟩) a aA⟩
    obtain ⟨f,ff,pull⟩ := ordinal_filter_katetov z od fil proper ult.1 CW hit
      (fun B BF => fine B ((pow B).mpr (fil.1 B BF)))
    obtain ⟨U,push,_⟩ := fi_push_ultra_l J z ff ult
    refine ⟨U,(fam U).mpr ⟨f,fn0_of_function_l K ff,push⟩,fun B BF => (push B).mpr ?_⟩
    obtain ⟨A,AW,pre⟩ := pull B BF
    exact ⟨fil.1 B BF,A,AW,pre⟩

/-- The carrier-range form of the simultaneous family theorem. -/
theorem wellordered_extensions_of_fine_source
    {δ ε ν D W C Y : M.Domain}
    (od : M.IsOrdinal δ) (oe : M.IsOrdinal ε) (pow : M.IsPowerSetOf Y δ)
    (ult : Maximal_d (ℳ := M) D W) (compl : OrdComplete z ν W)
    (wf : ReducedWellFoundedOn z D δ W) (CW : M.mem C W)
    (small : ∀ σ, M.mem σ C → ∃ P, M.IsPowerSetOf P σ ∧
      ¬ M.CardinalLessOrEqual J ε P)
    (fine : ∀ B, M.mem B Y → ∃ A, M.mem A W ∧ ∀ σ, M.mem σ A → M.mem B σ) :
    ∃ L r τ, M.IsSetCodedWellOrder J r L ∧ M.IsOrdinal τ ∧ M.Equinumerous J L τ ∧
      (∀ U, M.mem U L →
        Maximal_d (ℳ := M) δ U ∧ OrdComplete z ν U ∧ ReducedWellFoundedOn z δ δ U) ∧
      (∀ F, IsFilter_d (ℳ := M) δ F → Proper_d F → OrdComplete z ε F →
        ∃ U, M.mem U L ∧ M.MemberSubset F U) :=
  wellordered_extensions_of_fine_source_at z od oe pow ult compl (fun _ h => h) wf CW small fine

private set_predicate NaturalPredecessorValue / naturalPredecessorValue_m (f e x y) in M :=
  ⟪∃ t, rd_entry0_sat_l(x,t,f) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(t,e) ∧ Formula.satisfies_extensionalEq_iff_eq(y,e)) ∨
      Formula.satisfies_isSuccessor_iff(t,y))⟫

/-- Internal well-foundedness of the ω-valued reduced product implies
that every natural-valued actual function is constant modulo W. An
internal least nonconstant function would have a strictly smaller
nonconstant predecessor. No countable dependent choice is required. -/
theorem omega_reduced_wellfounded_large_constant
    {ω D W : M.Domain} (hw : M.IsOmega ω)
    (ult : Maximal_d (ℳ := M) D W) (wf : ReducedWellFoundedOn z D ω W) :
    ∀ f, M.IsSetFunctionFromTo J f D ω → LargeConstant (M := M) W f := by
  let K := ZF.modelsKP z
  let ow := hw.isOrdinal K
  obtain ⟨Space,space⟩ := ZF.exists_functionSpace z J D ω
  obtainₛ T,hT := ⟪f ∈ Space | ¬ LargeConstant(W,f)⟫ using J
  intro f ff
  apply Classical.byContradiction
  intro no
  obtain ⟨h,ht,min⟩ := wf T (fun g gt => (space g).mp ((hT g).mp gt).1)
    ⟨f,(hT f).mpr ⟨(space f).mpr ff,no⟩⟩
  obtain ⟨hSpace,hno⟩ := (hT h).mp ht
  have hh := (space h).mp hSpace
  obtain ⟨e,he,ew⟩ := hw.1.1
  have pred (x : M.Domain) (xd : M.mem x D) : ∃ y, NaturalPredecessorValue (M := M) h e x y := by
    obtain ⟨t,tw,xt⟩ := hh.2.2 x xd
    by_cases eq : t = e
    · exact ⟨e,t,xt,.inl ⟨eq,rfl⟩⟩
    · have nonemptyT : ∃ y, M.mem y t := by
        apply Classical.byContradiction
        intro ne
        exact eq (z.1.eq_of_same_members t e (fun y => ⟨fun hy => (ne ⟨y,hy⟩).elim,
          fun hy => (he y hy).elim⟩))
      obtain ⟨y,_,sy⟩ := hw.exists_predecessor_of_mem_of_nonempty z tw nonemptyT
      exact ⟨y,t,xt,.inr sy⟩
  obtainₛ g,gg,hg := ⟪x ∈ D ↦ y ∈ ω | NaturalPredecessorValue(h,e,x,y)⟫ using J
  case unique =>
    intro x _ y v hy hv
    obtain ⟨a,xa,hya⟩ := hy
    obtain ⟨b,xb,hvb⟩ := hv
    obtain rfl := hh.1.2 x a b xa xb
    rcases hya with ⟨rfl,rfl⟩ | sa <;> rcases hvb with ⟨e,rfl⟩ | sb
    · rfl
    · exact (he v sb.predecessor_mem).elim
    · exact (he y (e ▸ sa.predecessor_mem)).elim
    · exact Structure.SuccessorOf.predecessor_eq z.1
        (ow.mem (ow.transitive a (hh.output_mem_of_pairMember xa) y sa.predecessor_mem)) sa sb
  case bound =>
    intro x y _ hy
    obtain ⟨t,xt,hyp⟩ := hy
    rcases hyp with ⟨_,rfl⟩ | hs
    · exact ew
    · exact ow.transitive t (hh.output_mem_of_pairMember xt) y hs.predecessor_mem
  obtainₛ P,hP := ⟪𝒫(D)⟫
  obtainₛ Z,hZ := ⟪x ∈ D | rd_entry0_sat_l(x,e,h)⟫
  obtainₛ E,hE := ⟪x ∈ D | x ∉ Z⟫
  have EW : M.mem E W := by
    rcases maximal_decides_d K hP ult (fun x hx => ((hZ x).mp hx).1) hE with ZW | EW
    · exact (hno ⟨Z,ZW,e,fun x hx => ((hZ x).mp hx).2⟩).elim
    · exact EW
  have successor {x y : M.Domain} (xE : M.mem x E) (xy : M.PairMember J x y g) :
      ∃ t, M.PairMember J x t h ∧ M.SuccessorOf t y := by
    obtain ⟨t,xt,pr⟩ := ((hg x y).mp xy).2
    rcases pr with ⟨te,_⟩ | hs
    · exact (((hE x).mp xE).2 ((hZ x).mpr ⟨((hE x).mp xE).1,te ▸ xt⟩)).elim
    · exact ⟨t,xt,hs⟩
  have gh : BelowMod W g h := by
    refine ⟨E,EW,fun x xE => ?_⟩
    obtain ⟨y,_,xy⟩ := gg.2.2 x ((hE x).mp xE).1
    obtain ⟨t,xt,hs⟩ := successor xE xy
    exact ⟨y,t,xy,xt,hs.predecessor_mem⟩
  have gno : ¬ LargeConstant (M := M) W g := by
    rintro ⟨A,AW,i,ai⟩
    obtain ⟨B,BW,ba,be⟩ := ult.1.2.2.2 A E AW EW
    obtain ⟨x,xb⟩ := ult.2.1 B BW
    obtain ⟨t,xt,hs⟩ := successor (be x xb) (ai x (ba x xb))
    apply hno
    refine ⟨B,BW,t,fun y yb => ?_⟩
    obtain ⟨u,yu,ht⟩ := successor (be y yb) (ai y (ba y yb))
    exact Structure.SuccessorOf.eq z.1 ht hs ▸ yu
  exact min g ((hT g).mpr ⟨(space g).mpr gg,gno⟩) gh

/-- The ω+1 completeness needed for countable measures follows solely
from the internal well-founded ordinal-valued reduced product. -/
theorem omega_reduced_wellfounded_countably_complete
    {ω D W ν : M.Domain} (hw : M.IsOmega ω) (succ : M.SuccessorOf ν ω)
    (ult : Maximal_d (ℳ := M) D W) (wf : ReducedWellFoundedOn z D ω W) :
    OrdComplete z ν W := by
  let K := ZF.modelsKP z
  have ow := hw.isOrdinal K
  apply ordinal_complete_of_large_constants z (KP.successor_isOrdinal K ow succ) ult
  intro γ f γν ff
  have sub : M.MemberSubset γ ω := by
    rcases (succ γ).mp γν with γw | eq
    · exact ow.transitive γ γw
    · exact (z.1.eq_of_same_members γ ω eq) ▸ fun _ h => h
  exact omega_reduced_wellfounded_large_constant z hw ult wf f (ff.mono_target_l J sub)

private set_predicate NativeReducedWf / nativeReducedWf_m (D ξ W) in M :=
  ⟪∀ S, (∀ f ∈ S, fn0_sat_l(D,ξ,f)) → (∃ f ∈ S, ¬ ⊥) →
    ∃ f ∈ S, ∀ g ∈ S, ¬ BelowMod(W,g,f)⟫

include z in
private theorem nativeReducedWf_iff {D ξ W : M.Domain} :
    NativeReducedWf (M := M) D ξ W ↔ ReducedWellFoundedOn z D ξ W := by
  let K := ZF.modelsKP z
  constructor
  · intro h S sf ne
    exact h S (fun f fs => fn0_of_function_l K (sf f fs)) (ne.imp fun _ fs => ⟨fs,id⟩)
  · intro h S sf ne
    exact h S (fun f fs => fn0_function_l K (sf f fs)) (ne.imp fun _ h => h.1)

/-- A single ordinal bound detects *all* failures of internally
well-founded ordinal reduced products for filters on a fixed set δ.
The candidate filters form the set P(P(δ)); collection of bad-range
witnesses yields one bounded set, with no choice of counterexamples. -/
theorem uniform_reduced_wellfounded_test_bound {δ : M.Domain} (od : M.IsOrdinal δ) :
    ∃ ξ, M.IsOrdinal ξ ∧ M.mem δ ξ ∧ ∀ U,
      (∀ A, M.mem A U → M.MemberSubset A δ) → ReducedWellFoundedOn z δ ξ U →
      ∀ η, M.IsOrdinal η → ReducedWellFoundedOn z δ η U := by
  obtainₛ P,hP := ⟪𝒫(δ)⟫
  obtainₛ Q,hQ := ⟪𝒫(P)⟫
  obtainₛ B,hB := ⟪U ∈ Q | ∃ η, Formula.satisfies_isOrdinal_iff(η) ∧ ¬ NativeReducedWf(δ,η,U)⟫ using J
  have vals (U : M.Domain) (UB : M.mem U B) :
      ∃ η, M.IsOrdinal η ∧ ¬ NativeReducedWf (M := M) δ η U := ((hB U).mp UB).2
  obtainₛ (via [vals]) C,hC := ⟪∀ U ∈ B, ∃ η ∈ C,
    Formula.satisfies_isOrdinal_iff(η) ∧ ¬ NativeReducedWf(δ,η,U)⟫ using J
  obtain ⟨ξ,oξ,δξ,upper⟩ := ordinal_member_bound z od C
  refine ⟨ξ,oξ,δξ,fun U sub wf η oη => ?_⟩
  apply Classical.byContradiction
  intro no
  have UQ := (hQ U).mpr (fun A AU => (hP A).mpr (sub A AU))
  have UB := (hB U).mpr ⟨UQ,η,oη,fun h => no ((nativeReducedWf_iff z).mp h)⟩
  obtain ⟨γ,γC,oγ,bad⟩ := hC U UB
  have γξ := upper γ γC oγ
  apply bad
  apply (nativeReducedWf_iff z).mpr
  intro S sf ne
  exact wf S (fun f fs => (sf f fs).mono_target_l J (oξ.transitive γ γξ)) ne

/-- One threshold above a rank Berkeley cardinal suffices for
simultaneous extension of every complete ordinal filter. For each
carrier δ>ω and completeness ε above that threshold, we obtain a
single genuine wellordered set of ω+1-complete fully well-founded
ultrafilters. No high critical point is required. -/
theorem wellordered_full_extensions_of_rankBerkeley
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ b, M.IsOrdinal b ∧ M.mem lam b ∧
      ∀ δ ε, M.IsOrdinal δ → M.mem ω δ → M.IsOrdinal ε → M.mem b ε →
        ∃ L r τ ν, M.IsSetCodedWellOrder J r L ∧ M.IsOrdinal τ ∧
          M.Equinumerous J L τ ∧ M.SuccessorOf ν ω ∧
          (∀ U, M.mem U L → Maximal_d (ℳ := M) δ U ∧
            OrdComplete z ν U ∧ (∀ ξ, M.IsOrdinal ξ → ReducedWellFoundedOn z δ ξ U)) ∧
          (∀ F, IsFilter_d (ℳ := M) δ F → Proper_d F → OrdComplete z ε F →
            ∃ U, M.mem U L ∧ M.MemberSubset F U) := by
  let K := ZF.modelsKP z
  obtain ⟨θ,lθ,oθ,asc⟩ := asc_unbounded_of_ordinary z hw rb rb.1
  have wθ := oθ.transitive lam lθ ω rb.2.1
  obtain ⟨Z,rz⟩ := ZF.v_exists_l J z oθ
  obtainₛ PZ,pZ := ⟪𝒫(Z)⟫
  obtain ⟨κ,hκ⟩ := ZF.exists_hartogsNumber z J PZ
  obtainₛ H,hH := ⟪{κ,κ}⟫
  obtain ⟨b,ob,lb,upper⟩ := ordinal_member_bound z rb.1 H
  have kb := upper κ ((hH κ).mpr (.inl rfl)) hκ.1
  refine ⟨b,ob,lb,fun δ ε od wδ oe bε => ?_⟩
  have no : ¬ M.CardinalLessOrEqual J ε PZ := by
    rintro ⟨f,fi⟩
    obtain ⟨g,gi⟩ := ZF.exists_inclusionInjection z J (oe.transitive κ (oe.transitive b bε κ kb))
    exact hκ.not_cardinalLessOrEqual K (ZF.exists_compositionInjection z J gi fi)
  obtain ⟨ξ,oξ,δξ,full⟩ := uniform_reduced_wellfounded_test_bound z od
  have wξ := oξ.transitive δ δξ ω wδ
  obtain ⟨Y,Space,W,C,hY,_,wult,wf,cW,small,fine⟩ :=
    fine_wellfounded_source_of_almostSupercompact_at_threshold z hw wθ asc rz pZ no oξ
  have wfw : ReducedWellFoundedOn z Space ω W := fun S sf hs =>
    wf S (fun f fs => (sf f fs).mono_target_l J (oξ.transitive ω wξ)) hs
  obtainₛ ν,hν := ⟪succₛ(ω)⟫
  have compl := omega_reduced_wellfounded_countably_complete z hw hν wult wfw
  obtain ⟨L,r,τ,ord,oτ,eq,members,extension⟩ :=
    wellordered_extensions_of_fine_source_at z od oe hY wult compl (oξ.transitive δ δξ) wf cW small fine
  refine ⟨L,r,τ,ν,ord,oτ,eq,hν,fun U UL => ?_,extension⟩
  obtain ⟨ult,comp,uwf⟩ := members U UL
  exact ⟨ult,comp,full U ult.1.1 uwf⟩

/-- Bounded-range consequence of the fully well-founded family. -/
theorem wellordered_extensions_of_rankBerkeley
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ b, M.IsOrdinal b ∧ M.mem lam b ∧
      ∀ δ ε, M.IsOrdinal δ → M.mem ω δ → M.IsOrdinal ε → M.mem b ε →
        ∃ L r τ ν, M.IsSetCodedWellOrder J r L ∧ M.IsOrdinal τ ∧
          M.Equinumerous J L τ ∧ M.SuccessorOf ν ω ∧
          (∀ U, M.mem U L → Maximal_d (ℳ := M) δ U ∧
            OrdComplete z ν U ∧ ReducedWellFoundedOn z δ δ U) ∧
          (∀ F, IsFilter_d (ℳ := M) δ F → Proper_d F → OrdComplete z ε F →
            ∃ U, M.mem U L ∧ M.MemberSubset F U) := by
  obtain ⟨b,ob,lb,full⟩ := wellordered_full_extensions_of_rankBerkeley z hw rb
  refine ⟨b,ob,lb,fun δ ε od wδ oe bε => ?_⟩
  obtain ⟨L,r,τ,ν,ord,oτ,equi,hν,members,ext⟩ := full δ ε od wδ oe bε
  refine ⟨L,r,τ,ν,ord,oτ,equi,hν,fun U UL => ?_,ext⟩
  obtain ⟨ult,comp,wf⟩ := members U UL
  exact ⟨ult,comp,wf δ od⟩

/-- A single actual wellordered family of countably complete measures
hits every stationary subset of any sufficiently high regular
cardinal. Each member extends the *ordinary* club filter, not just
the ω-club filter. The construction does not assert that the members
are normal, or that every stationary set is a set of regular cardinals. -/
theorem wellordered_full_stationary_measures_of_rankBerkeley
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ b, M.IsOrdinal b ∧ M.mem lam b ∧
      ∀ δ, M.IsRegularCardinal J δ → M.mem b δ →
        ∃ L r τ ν, M.IsSetCodedWellOrder J r L ∧ M.IsOrdinal τ ∧
          M.Equinumerous J L τ ∧ M.SuccessorOf ν ω ∧
          (∀ U, M.mem U L → Maximal_d (ℳ := M) δ U ∧ OrdComplete z ν U ∧
            (∀ ξ, M.IsOrdinal ξ → ReducedWellFoundedOn z δ ξ U) ∧
            (∀ C, Oc_club_d δ C → M.mem C U)) ∧
          (∀ S, Oc_stationary_d δ S → ∃ U, M.mem U L ∧ M.mem S U) := by
  let K := ZF.modelsKP z
  obtain ⟨b,ob,lb,extensions⟩ := wellordered_full_extensions_of_rankBerkeley z hw rb
  obtain ⟨ε,bε,oe,asc⟩ := asc_unbounded_of_ordinary z hw rb ob
  have lε := oe.transitive b bε lam lb
  have wε := oe.transitive lam lε ω rb.2.1
  refine ⟨ε,oe,lε,fun δ reg εδ => ?_⟩
  have od := reg.1.1
  have wδ := od.transitive ε εδ ω wε
  obtain ⟨L₀,r₀,_,ν,ord₀,_,_,succ,all,ext⟩ := extensions δ ε od wδ oe bε
  obtain ⟨F,fil,_,readF,compl⟩ := ordinaryClubFilter_exists_and_complete z hw oe wε asc reg
    (od.transitive ε εδ)
  obtainₛ L,hL := ⟪U ∈ L₀ | F ⊆ U⟫
  have lsub : M.MemberSubset L L₀ := fun U UL => ((hL U).mp UL).1
  obtainₛ r,rr,hr := ⟪U,V ∈ L | rd_entry0_sat_l(U,V,r₀)⟫ using J
  have ord : M.IsSetCodedWellOrder J r L := by
    refine ⟨⟨rr.1,⟨fun U UL e => ord₀.irrefl (lsub U UL) ((hr U U).mp e).2.2,?_⟩,?_⟩,?_⟩
    · intro A AL B BL C CL ab bc
      exact (hr A C).mpr ⟨AL,CL,ord₀.trans (lsub A AL) (lsub B BL) (lsub C CL)
        ((hr A B).mp ab).2.2 ((hr B C).mp bc).2.2⟩
    · intro A AL B BL
      rcases ord₀.compare (lsub A AL) (lsub B BL) with eq | lt | gt
      · exact .inl eq
      · exact .inr (.inl ((hr A B).mpr ⟨AL,BL,lt⟩))
      · exact .inr (.inr ((hr B A).mpr ⟨BL,AL,gt⟩))
    · intro T tL ne
      obtain ⟨U,UT,min⟩ := ord₀.least T (fun x hx => lsub x (tL x hx)) ne
      exact ⟨U,UT,fun V VT => (min V VT).elim Or.inl
        (fun r => .inr ((hr U V).mpr ⟨tL U UT,tL V VT,r⟩))⟩
  obtain ⟨τ,typ,_⟩ := ZF.wellOrderType_existsUnique z J ord
  refine ⟨L,r,τ,ν,ord,typ.isOrdinal z J ord,typ.equinumerous z J ord,succ,?_,?_⟩
  · intro U UL
    obtain ⟨U₀,FU⟩ := (hL U).mp UL
    obtain ⟨ult,comp,wf⟩ := all U U₀
    exact ⟨ult,comp,wf,fun C cc => FU C ((readF C).mpr ⟨cc.1.1,C,cc,fun _ h => h⟩)⟩
  · intro S st
    obtainₛ P,hP := ⟪𝒫(δ)⟫
    obtain ⟨G,gfil,fg,sG,read⟩ := adjoin_exists_d K hP fil st.1
    have properG : Proper_d G := by
      intro A AG
      obtain ⟨_,B,BF,into⟩ := (read A).mp AG
      obtain ⟨_,C,cc,cb⟩ := (readF B).mp BF
      obtain ⟨x,xS,xC⟩ := st.2 C cc
      exact ⟨x,into x (cb x xC) xS⟩
    obtain ⟨U,UL,GU⟩ := ext G gfil properG (atom_extension_complete z fil compl read)
    exact ⟨U,(hL U).mpr ⟨UL,fun A AF => GU A (fg A AF)⟩,GU S sG⟩

/-- Carrier-bounded well-foundedness is the immediate specialization
of the fully well-founded stationary-trace family. -/
theorem wellordered_stationary_measures_of_rankBerkeley
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ b, M.IsOrdinal b ∧ M.mem lam b ∧
      ∀ δ, M.IsRegularCardinal J δ → M.mem b δ →
        ∃ L r τ ν, M.IsSetCodedWellOrder J r L ∧ M.IsOrdinal τ ∧
          M.Equinumerous J L τ ∧ M.SuccessorOf ν ω ∧
          (∀ U, M.mem U L → Maximal_d (ℳ := M) δ U ∧ OrdComplete z ν U ∧
            ReducedWellFoundedOn z δ δ U ∧ (∀ C, Oc_club_d δ C → M.mem C U)) ∧
          (∀ S, Oc_stationary_d δ S → ∃ U, M.mem U L ∧ M.mem S U) := by
  obtain ⟨b,ob,lb,full⟩ := wellordered_full_stationary_measures_of_rankBerkeley z hw rb
  refine ⟨b,ob,lb,fun δ reg bδ => ?_⟩
  obtain ⟨L,r,τ,ν,ord,oτ,equi,hν,members,ext⟩ := full δ reg bδ
  refine ⟨L,r,τ,ν,ord,oτ,equi,hν,fun U UL => ?_,ext⟩
  obtain ⟨ult,comp,wf,club⟩ := members U UL
  exact ⟨ult,comp,wf δ reg.1.1,club⟩

end Goldberg.Internal
#print axioms Goldberg.Internal.wellordered_projection_family
#print axioms Goldberg.Internal.wellordered_extensions_of_fine_source
#print axioms Goldberg.Internal.omega_reduced_wellfounded_large_constant
#print axioms Goldberg.Internal.omega_reduced_wellfounded_countably_complete
#print axioms Goldberg.Internal.wellordered_extensions_of_rankBerkeley
#print axioms Goldberg.Internal.wellordered_stationary_measures_of_rankBerkeley
#print axioms Goldberg.Internal.uniform_reduced_wellfounded_test_bound
#print axioms Goldberg.Internal.wellordered_full_extensions_of_rankBerkeley
#print axioms Goldberg.Internal.wellordered_full_stationary_measures_of_rankBerkeley
