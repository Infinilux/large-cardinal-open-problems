import Goldberg.Q52MeasureExistence
import Goldberg.Answer

/-! Producing ordinal measures from sample-filter atoms, and reducing
their completeness to the first genuinely nonconstant ordinal map.
All filters, representatives, and sequences are internal ZF sets. -/
set_option autoImplicit false
set_option warningAsError true

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Combinatorics
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

private set_predicate AtomExtendRow / atomExtendRow_m (X B h i A) in M :=
  ⟪∃ T, rd_entry0_sat_l(i,T,h) ∧ ∀ x, x ∈ A ↔ x ∈ X ∧ (x ∉ B ∨ x ∈ T)⟫

/-- Adjoining one set to a filter preserves any of its ordinal
completeness. The F-large antecedents of all extended members are
defined canonically, without choosing witnesses from F. -/
theorem atom_extension_complete {X F B U κ : M.Domain}
    (fil : IsFilter_d (ℳ := M) X F) (compl : OrdComplete z κ F)
    (ext : ∀ T, M.mem T U ↔ M.MemberSubset T X ∧ ∃ D, M.mem D F ∧
      ∀ x, M.mem x D → M.mem x B → M.mem x T) :
    OrdComplete z κ U := by
  intro γ g γκ gg
  have canon (i : M.Domain) (iγ : M.mem i γ) :
      ∃ A, AtomExtendRow (M := M) X B g i A ∧ M.mem A F := by
    obtain ⟨T,TU,iT⟩ := gg.2.2 i iγ
    obtain ⟨_,D,DF,into⟩ := (ext T).mp TU
    obtainₛ A,hA := ⟪x ∈ X | x ∉ B ∨ x ∈ T⟫
    have af := fil.2.2.1 D A DF (fun x xD => (hA x).mpr
      ⟨fil.1 D DF x xD, (Classical.em (M.mem x B)).elim (fun xB => .inr (into x xD xB)) Or.inl⟩)
      (fun x hx => ((hA x).mp hx).1)
    exact ⟨A,⟨T,iT,hA⟩,af⟩
  obtainₛ f,ff,hf := ⟪i ∈ γ ↦ A ∈ F | AtomExtendRow(X,B,g,i,A) ∧ A ∈ F⟫ using J
  case unique =>
    intro i _ A A' ha ha'
    obtain ⟨⟨T,iT,hA⟩,_⟩ := ha
    obtain ⟨⟨T',iT',hA'⟩,_⟩ := ha'
    obtain rfl := gg.1.2 i T T' iT iT'
    exact z.1.eq_of_same_members A A' fun x => (hA x).trans (hA' x).symm
  obtain ⟨L,LF,all⟩ := compl γ f γκ ff
  obtainₛ W,hW := ⟪x ∈ L | x ∈ B⟫
  refine ⟨W,(ext W).mpr ⟨fun x wx => fil.1 L LF x ((hW x).mp wx).1,L,LF,
    fun x xL xB => (hW x).mpr ⟨xL,xB⟩⟩,fun i T iγ iT x xW => ?_⟩
  obtain ⟨A,_,iA⟩ := ff.2.2 i iγ
  obtain ⟨⟨T',iT',hA⟩,_⟩ := ((hf i A).mp iA).2
  obtain rfl := gg.1.2 i T T' iT iT'
  obtain ⟨xL,xB⟩ := (hW x).mp xW
  exact (((hA x).mp (all i A iγ iA x xL)).2).resolve_left fun h => h xB

private set_predicate SampleMinimum / sampleMinimum_m (x y) in M :=
  ⟪y ∈ x ∧ ∀ t ∈ y, t ∉ x⟫

/-- The exact Q5.1 atomic sample filter gives a uniform ordinal
ultrafilter by taking the minimum of each sample. Its completeness
is inherited from the original sample filter, when available. -/
theorem uniform_ultra_of_complete_atomic_samples
    {ω δ X S F κ : M.Domain} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal J δ) (p : Presentation J ω δ X S F)
    (proper : Proper_d F) (atom : Atomic M X F) (compl : OrdComplete z κ F) :
    ∃ U, Maximal_d (ℳ := M) δ U ∧ OrdComplete z κ U ∧
      (∀ A b, M.mem A U → M.mem b δ → ∃ a, M.mem a A ∧ M.mem b a) := by
  let K := ZF.modelsKP z
  have od := reg.1.1
  have lim := reg.isLimitOrdinal
  obtain ⟨B,_,_,G,gult,hext⟩ := atom X (fun _ h => h) (fun D DF =>
    (proper D DF).imp fun x xD => ⟨xD,p.filter.1 D DF x xD⟩)
  have gcompl := atom_extension_complete z p.filter compl hext
  have gen : M.MemberSubset F G := fun A AF => (hext A).mpr
    ⟨p.filter.1 A AF,A,AF,fun _ h _ => h⟩
  have mins (x : M.Domain) (xX : M.mem x X) : ∃ y, SampleMinimum (M := M) x y := by
    obtain ⟨sub,eq⟩ := (p.space x).mp xX
    obtain ⟨e,_,ew⟩ := hw.1.1
    obtain ⟨g,gg⟩ := eq.symm z J
    obtain ⟨a,ax,_⟩ := gg.1.1.2.2 e ew
    obtain ⟨y,yx,min⟩ := od.least_eq_l z.1 sub ⟨a,ax⟩
    refine ⟨y,yx,fun t ty tx => ?_⟩
    rcases min t tx with eq | yt
    · exact KP.mem_irrefl_d K y (eq ▸ ty)
    · exact KP.mem_irrefl_d K y ((od.mem (sub y yx)).transitive t ty y yt)
  obtainₛ f,ff,hf := ⟪x ∈ X ↦ y ∈ δ | SampleMinimum(x,y)⟫ using J
  case unique =>
    intro x hx y v hy hv
    have xd := ((p.space x).mp hx).1
    rcases od.compare_eq_l z.1 (xd y hy.1) (xd v hv.1) with eq | yv | vy
    · exact eq
    · exact (hv.2 y yv hy.1).elim
    · exact (hy.2 v vy hv.1).elim
  case bound =>
    intro x y hx hy
    exact ((p.space x).mp hx).1 y hy.1
  obtain ⟨U,push,ult⟩ := fi_push_ultra_l J z ff gult
  refine ⟨U,ult,push_ordinal_complete z ff push gult.1 gcompl,fun A b AU bd => ?_⟩
  obtain ⟨_,D,DG,pre⟩ := (push A).mp AU
  obtainₛ C,hC := ⟪y ∈ δ | b ∈ y⟫
  have clubC : OmegaClub J ω δ C := by
    refine ⟨fun y hy => ((hC y).mp hy).1,?_,?_⟩
    · intro y yd
      rcases od.compare_eq_l z.1 yd bd with eq | yb | by'
      · obtain ⟨t,td,bt⟩ := lim.2.2 b bd
        exact ⟨t,(hC t).mpr ⟨td,bt⟩,eq.symm ▸ bt⟩
      · obtain ⟨t,td,bt⟩ := lim.2.2 b bd
        exact ⟨t,(hC t).mpr ⟨td,bt⟩,(od.mem td).transitive b bt y yb⟩
      · obtain ⟨t,td,yt⟩ := lim.2.2 y yd
        exact ⟨t,(hC t).mpr ⟨td,(od.mem td).transitive y yt b by'⟩,yt⟩
    · intro t td cof acc
      obtain ⟨g,hg⟩ := cof
      obtain ⟨q,qt⟩ := hg.isLimitOrdinal.2.1
      obtain ⟨y,yt,_,yC⟩ := acc q qt
      exact (hC t).mpr ⟨td,(od.mem td).transitive y yt b ((hC y).mp yC).2⟩
  obtainₛ L,hL := ⟪x ∈ X | x ⊆ C⟫
  have LF := p.contains L ((p.base L).mpr ⟨C,clubC,hL⟩)
  obtain ⟨K₀,KG,kD,kL⟩ := gult.1.2.2.2 D L DG (gen L LF)
  obtain ⟨x,xK⟩ := gult.2.1 K₀ KG
  obtain ⟨a,aA,xa⟩ := (pre x).mp (kD x xK)
  exact ⟨a,aA,((hC a).mp (((hL x).mp (kL x xK)).2 a ((hf x a).mp xa).2.1)).2⟩

set_predicate LargeConstant / largeConstant_m (U f) in M :=
  ⟪∃ A ∈ U, ∃ i, ∀ x ∈ A, rd_entry0_sat_l(x,i,f)⟫

private set_predicate AvoidValue / avoidValue_m (D f i A) in M :=
  ⟪∀ x, x ∈ A ↔ x ∈ D ∧ ¬ rd_entry0_sat_l(x,i,f)⟫

/-- A complete ultrafilter cannot support a genuinely nonconstant
map to a smaller ordinal. The fiber complements are unique actual sets. -/
theorem large_constant_of_ordinal_complete
    {D U κ γ f : M.Domain} (ult : Maximal_d (ℳ := M) D U)
    (compl : OrdComplete z κ U) (γκ : M.mem γ κ)
    (ff : M.IsSetFunctionFromTo J f D γ) : LargeConstant (M := M) U f := by
  let K := ZF.modelsKP z
  apply Classical.byContradiction
  intro no
  obtainₛ P,hP := ⟪𝒫(D)⟫
  have comp (i : M.Domain) : ∃ A, AvoidValue (M := M) D f i A ∧ M.mem A U := by
    obtainₛ B,hB := ⟪x ∈ D | rd_entry0_sat_l(x,i,f)⟫ using J
    obtainₛ A,hA := ⟪x ∈ D | x ∉ B⟫
    rcases maximal_decides_d K hP ult (fun x xb => ((hB x).mp xb).1) hA with BU | AU
    · exact (no ⟨B,BU,i,fun x xb => ((hB x).mp xb).2⟩).elim
    · exact ⟨A,fun x => (hA x).trans
        ⟨fun ⟨xd,nb⟩ => ⟨xd,fun edge => nb ((hB x).mpr ⟨xd,edge⟩)⟩,
          fun ⟨xd,ne⟩ => ⟨xd,fun xb => ne ((hB x).mp xb).2⟩⟩,AU⟩
  obtainₛ g,gg,hg := ⟪i ∈ γ ↦ A ∈ U | AvoidValue(D,f,i,A) ∧ A ∈ U⟫ using J
  case unique =>
    exact fun _ _ A B hA hB => z.1.eq_of_same_members A B (fun x => (hA.1 x).trans (hB.1 x).symm)
  obtain ⟨L,LU,all⟩ := compl γ g γκ gg
  obtain ⟨x,xl⟩ := ult.2.1 L LU
  obtain ⟨i,iγ,xi⟩ := ff.2.2 x (ult.1.1 L LU x xl)
  obtain ⟨A,_,iA⟩ := gg.2.2 i iγ
  exact ((((hg i A).mp iA).2.1 x).mp (all i A iγ iA x xl)).2 xi

private set_predicate FailsRow / failsRow_m (g x i) in M :=
  ⟪∃ A, rd_entry0_sat_l(i,A,g) ∧ x ∉ A⟫

private set_predicate FirstFailureOrDefault / firstFailureOrDefault_m (γ g i₀ x i) in M :=
  ⟪(FailsRow(g,x,i) ∧ ∀ j ∈ i, ¬ FailsRow(g,x,j)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(i,i₀) ∧ ∀ j ∈ γ, ¬ FailsRow(g,x,j))⟫

/-- Conversely, constant-fiber indecomposability on all smaller
ordinals implies completeness. The least failed row is definable. -/
theorem ordinal_complete_of_large_constants
    {D U κ : M.Domain} (ok : M.IsOrdinal κ) (ult : Maximal_d (ℳ := M) D U)
    (const : ∀ γ f, M.mem γ κ → M.IsSetFunctionFromTo J f D γ → LargeConstant (M := M) U f) :
    OrdComplete z κ U := by
  let K := ZF.modelsKP z
  intro γ g γκ gg
  let oγ := ok.mem γκ
  obtainₛ A,hA := ⟪x ∈ D | ∀ i ∈ γ, ¬ FailsRow(g,x,i)⟫
  obtainₛ P,hP := ⟪𝒫(D)⟫
  obtainₛ B,hB := ⟪x ∈ D | x ∉ A⟫
  have aD : M.MemberSubset A D := fun x xa => ((hA x).mp xa).1
  rcases maximal_decides_d K hP ult aD hB with au | bu
  · refine ⟨A,au,fun i R iγ ir x xa => ?_⟩
    apply Classical.byContradiction
    exact fun no => ((hA x).mp xa).2 i iγ ⟨R,ir,no⟩
  · obtain ⟨x,xB⟩ := ult.2.1 B bu
    have existsRow (x : M.Domain) (xB : M.mem x B) : ∃ i, M.mem i γ ∧ FailsRow (M := M) g x i := by
      apply Classical.byContradiction
      intro no
      exact ((hB x).mp xB).2 ((hA x).mpr ⟨((hB x).mp xB).1,fun i iγ hi => no ⟨i,iγ,hi⟩⟩)
    obtain ⟨i₀,i₀γ,_⟩ := existsRow x xB
    have rows (y : M.Domain) : ∃ i, M.mem i γ ∧ FirstFailureOrDefault (M := M) γ g i₀ y i := by
      obtainₛ T,hT := ⟪i ∈ γ | FailsRow(g,y,i)⟫
      rcases Classical.em (∃ i, M.mem i T) with yes | no
      · obtain ⟨i,iT,min⟩ := oγ.least_eq_l z.1 (fun i iT => ((hT i).mp iT).1) yes
        obtain ⟨iγ,hi⟩ := (hT i).mp iT
        refine ⟨i,iγ,.inl ⟨hi,fun j ji hj => ?_⟩⟩
        rcases min j ((hT j).mpr ⟨oγ.transitive i iγ j ji,hj⟩) with e | lt
        · exact KP.mem_irrefl_d K i (e ▸ ji)
        · exact KP.mem_irrefl_d K i ((oγ.mem iγ).transitive j ji i lt)
      · exact ⟨i₀,i₀γ,.inr ⟨rfl,fun i iγ hi => no ⟨i,(hT i).mpr ⟨iγ,hi⟩⟩⟩⟩
    obtainₛ f,ff,hf := ⟪x ∈ D ↦ i ∈ γ | i ∈ γ ∧ FirstFailureOrDefault(γ,g,i₀,x,i)⟫ using J
    case unique =>
      intro x _ i j ⟨iγ,hi⟩ ⟨jγ,hj⟩
      rcases hi with ⟨hi,mi⟩ | ⟨rfl,hi⟩ <;> rcases hj with ⟨hj,mj⟩ | ⟨rfl,hj⟩
      · rcases oγ.compare_eq_l z.1 iγ jγ with eq | ij | ji
        · exact eq
        · exact (mj i ij hi).elim
        · exact (mi j ji hj).elim
      · exact (hj i iγ hi).elim
      · exact (hi j jγ hj).elim
      · rfl
    obtain ⟨Q,QU,i,read⟩ := const γ f γκ ff
    obtain ⟨y,yQ⟩ := ult.2.1 Q QU
    have iγ := ff.output_mem_of_pairMember (read y yQ)
    obtain ⟨R,RU,iR⟩ := gg.2.2 i iγ
    obtain ⟨L,LU,lQ,lB⟩ := ult.1.2.2.2 Q B QU bu
    obtain ⟨L',L'U,lL,lR⟩ := ult.1.2.2.2 L R LU RU
    obtain ⟨t,ht⟩ := ult.2.1 L' L'U
    have tB := lB t (lL t ht)
    have ti := read t (lQ t (lL t ht))
    exfalso
    rcases ((hf t i).mp ti).2.2 with ⟨⟨R',iR',no⟩,_⟩ | ⟨_,all⟩
    · exact no ((gg.1.2 i R R' iR iR') ▸ lR t ht)
    · obtain ⟨j,jγ,hj⟩ := existsRow t tB
      exact all j jγ hj

private set_predicate NonconstantMap / nonconstantMap_m (D U γ) in M :=
  ⟪∃ f, fn0_sat_l(D,γ,f) ∧ ¬ LargeConstant(U,f)⟫

/-- A uniform ordinal ultrafilter with high completeness produces a
measurable cardinal at least as high as that completeness bound.
Find the least range of a genuinely nonconstant map, then push forward
by that map. This is the minimum-completeness step of Goldberg 3.13. -/
theorem measurable_of_uniform_complete_ordinal_ultra
    {ω κ δ U : M.Domain} (wκ : M.mem ω κ)
    (ok : M.IsOrdinal κ) (od : M.IsOrdinal δ)
    (ult : Maximal_d (ℳ := M) δ U) (compl : OrdComplete z κ U)
    (uniform : ∀ A b, M.mem A U → M.mem b δ → ∃ a, M.mem a A ∧ M.mem b a) :
    ∃ μ W, M.MemberSubset κ μ ∧ M.IsInfiniteCardinal J ω μ ∧
      Maximal_d (ℳ := M) μ W ∧ OrdComplete z μ W ∧ Nonprincipal μ W := by
  let K := ZF.modelsKP z
  obtainₛ s,hs := ⟪succₛ(δ)⟫
  have os := KP.successor_isOrdinal K od hs
  obtainₛ B,hB := ⟪γ ∈ s | NonconstantMap(δ,U,γ)⟫ using J
  have haveB : M.mem δ B := by
    obtainₛ f,ff,hf := ⟪x ∈ δ ↦ y ∈ δ | x = y⟫ using J
    refine (hB δ).mpr ⟨hs.predecessor_mem,f,fn0_of_function_l K ff,?_⟩
    rintro ⟨A,AU,i,ai⟩
    obtain ⟨x,xa⟩ := ult.2.1 A AU
    have id := ff.output_mem_of_pairMember (ai x xa)
    obtain ⟨a,aA,ia⟩ := uniform A i AU id
    have eq := ((hf a i).mp (ai a aA)).2
    exact KP.mem_irrefl_d K i (eq ▸ ia)
  obtain ⟨μ,μB,least⟩ := os.least_eq_l z.1 (fun i iB => ((hB i).mp iB).1) ⟨δ,haveB⟩
  obtain ⟨μs,f,f0,fnc⟩ := (hB μ).mp μB
  have oμ := os.mem μs
  have ff := fn0_function_l K f0
  have sub : M.MemberSubset κ μ := by
    rcases KP.ordinal_trichotomy_l K ok oμ with eq | lt | gt
    · exact eq ▸ (fun _ h => h)
    · exact oμ.transitive κ lt
    · exact (fnc (large_constant_of_ordinal_complete z ult compl gt ff)).elim
  have smaller (γ : M.Domain) (γμ : M.mem γ μ) :
      ∀ g, M.IsSetFunctionFromTo J g δ γ → LargeConstant (M := M) U g := by
    intro g gg
    apply Classical.byContradiction
    intro no
    have γB := (hB γ).mpr ⟨os.transitive μ μs γ γμ,g,fn0_of_function_l K gg,no⟩
    rcases least γ γB with eq | lt
    · exact KP.mem_irrefl_d K μ (eq ▸ γμ)
    · exact KP.mem_irrefl_d K μ (oμ.transitive γ γμ μ lt)
  have μcard : M.IsCardinal J μ := by
    refine ⟨oμ,fun γ γμ ⟨h,hh⟩ => ?_⟩
    obtain ⟨l,ll,lr⟩ := ZF.exists_inverseBijectionWithPairs z J hh
    obtain ⟨g,gg,gr⟩ := ZF.exists_compositionFunction z J ff ll.1.1
    obtain ⟨A,AU,i,read⟩ := smaller γ γμ g gg
    obtain ⟨x,xA⟩ := ult.2.1 A AU
    obtain ⟨_,a,xa,ai⟩ := (gr x i).mp (read x xA)
    apply fnc
    refine ⟨A,AU,a,fun y yA => ?_⟩
    obtain ⟨_,b,yb,bi⟩ := (gr y i).mp (read y yA)
    exact (ll.1.2 b a i bi ai) ▸ yb
  have inf : M.IsInfiniteCardinal J ω μ :=
    ⟨μcard,ZF.exists_inclusionInjection z J (oμ.transitive ω (sub ω wκ))⟩
  have compμ := ordinal_complete_of_large_constants z oμ ult (fun γ g hγ hg => smaller γ hγ g hg)
  obtain ⟨W,push,wult⟩ := fi_push_ultra_l J z ff ult
  refine ⟨μ,W,sub,inf,wult,push_ordinal_complete z ff push ult.1 compμ,fun A b AW _ one => ?_⟩
  obtain ⟨_,L,LU,pre⟩ := (push A).mp AW
  exact fnc ⟨L,LU,b,fun x hx => by
    obtain ⟨y,yA,xy⟩ := (pre x).mp hx
    exact one y yA ▸ xy⟩

/-- The Q5.1 sample-filter route to a high measurable. Completeness
of the *original* sample filter to the supplied threshold is the only
additional filter input; no completeness of the atom is assumed. -/
theorem measurable_of_atomic_complete_samples
    {ω δ X S F κ : M.Domain} (hw : M.IsOmega ω) (wκ : M.mem ω κ)
    (ok : M.IsOrdinal κ) (reg : M.IsRegularCardinal J δ)
    (p : Presentation J ω δ X S F) (proper : Proper_d F)
    (atom : Atomic M X F) (compl : OrdComplete z κ F) :
    ∃ μ W, M.MemberSubset κ μ ∧ M.IsInfiniteCardinal J ω μ ∧
      Maximal_d (ℳ := M) μ W ∧ OrdComplete z μ W ∧ Nonprincipal μ W := by
  obtain ⟨U,ult,ucompl,uni⟩ :=
    uniform_ultra_of_complete_atomic_samples z hw reg p proper atom compl
  exact measurable_of_uniform_complete_ordinal_ultra z wκ ok reg.1.1 ult ucompl uni

end Goldberg.Internal
#print axioms Goldberg.Internal.atom_extension_complete
#print axioms Goldberg.Internal.uniform_ultra_of_complete_atomic_samples
#print axioms Goldberg.Internal.large_constant_of_ordinal_complete
#print axioms Goldberg.Internal.ordinal_complete_of_large_constants
#print axioms Goldberg.Internal.measurable_of_uniform_complete_ordinal_ultra
#print axioms Goldberg.Internal.measurable_of_atomic_complete_samples
