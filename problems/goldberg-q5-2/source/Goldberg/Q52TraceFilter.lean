import Goldberg.Q52AtomicReflection
import Goldberg.MahloNormalMeasure
import YesMetaZFC.SetTheory.Ideal.StationaryFilter

/-! The club-and-cofinality-tail filter is constructed internally.
Properness and inherited completeness need unbounded regular cardinals
below the chosen regular delta and the indicated completeness of its
club filter. No normal extension or solution of Q5.2 is claimed. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

section TraceTail
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate Q52TraceTail / q52TraceTail_m[𝒞] (b a) in M using I :=
  ⟪∃ k, b ∈ k ∧ isCof(k,a)⟫
set_predicate Q52TraceBase / q52TraceBase_m[𝒞] (δ b A) in M using I :=
  ⟪∃ C, Oc_club_d(δ,C) ∧ ∀ a ∈ C, Q52TraceTail(b,a) → a ∈ A⟫
set_predicate Q52TraceFilter / q52TraceFilter_m[𝒞] (δ A) in M using I :=
  ⟪A ⊆ δ ∧ ∃ b ∈ δ, Q52TraceBase(δ,b,A)⟫
set_predicate Q52RowBasis / q52RowBasis_m[𝒞] (δ g i b) in M using I :=
  ⟪∃ A, rd_entry0_sat_l(i,A,g) ∧ Q52TraceBase(δ,b,A)⟫
set_predicate Q52RowClub / q52RowClub_m[𝒞] (δ g f i B) in M using I :=
  ⟪∃ b A, rd_entry0_sat_l(i,b,f) ∧ rd_entry0_sat_l(i,A,g) ∧
    ∀ a, a ∈ B ↔ a ∈ δ ∧ (Q52TraceTail(b,a) → a ∈ A)⟫
end TraceTail

private theorem trace_tail_mono {b c a : M.Domain}
    (bc : b = c ∨ M.mem b c)
    (h : Q52TraceTail J c a) : Q52TraceTail J b a := by
  obtain ⟨k,ck,cf⟩ := h
  exact ⟨k,bc.elim (fun e => e.symm ▸ ck) (fun e => cf.1.1.transitive c ck b e),cf⟩

/-- The trace filter has a canonical definition by Separation and is
proper under the necessary unboundedness of regulars below delta. -/
theorem trace_filter_exists {ω δ : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (unbd : ∀ b, M.mem b δ → ∃ θ, M.mem θ δ ∧ M.mem b θ ∧ M.IsRegularCardinal J θ) :
    ∃ F, IsFilter_d (ℳ := M) δ F ∧ Proper_d F ∧
      (∀ A, M.mem A F ↔ Q52TraceFilter J δ A) := by
  obtainₛ P,hP := ⟪𝒫(δ)⟫
  obtainₛ F,hF := ⟪A ∈ P | Q52TraceFilter(δ,A)⟫ using J
  have read A : M.mem A F ↔ Q52TraceFilter J δ A :=
    ⟨fun h => ((hF A).mp h).2,fun h => (hF A).mpr ⟨(hP A).mpr h.1,h⟩⟩
  obtain ⟨T,tc,_⟩ := oc_tail_club_l (ZF.modelsKP z) reg.isLimitOrdinal wδ
  refine ⟨F,⟨fun A af => ((read A).mp af).1,
    (read δ).mpr ⟨fun _ h => h,ω,wδ,T,tc,fun a ac _ => tc.1.1 a ac⟩,?_,?_⟩,?_,read⟩
  · intro A B af ab bd
    obtain ⟨_,b,bδ,C,cc,hC⟩ := (read A).mp af
    exact (read B).mpr ⟨bd,b,bδ,C,cc,fun a ac ht => ab a (hC a ac ht)⟩
  · intro A B af bf
    obtain ⟨ad,b,bδ,C,cc,hC⟩ := (read A).mp af
    obtain ⟨_,c,cδ,D,dc,hD⟩ := (read B).mp bf
    obtain ⟨E,ec,hE⟩ := oc_inter_club_l J z hw wδ reg cc dc
    obtainₛ K,hK := ⟪a ∈ A | a ∈ B⟫
    have kd : M.MemberSubset K δ := fun a ak => ad a ((hK a).mp ak).1
    obtain ⟨d,dδ,bd,cd⟩ : ∃ d, M.mem d δ ∧ (b=d ∨ M.mem b d) ∧ (c=d ∨ M.mem c d) := by
      rcases reg.1.1.compare_eq_l z.1 bδ cδ with eq | lt | gt
      · exact ⟨c,cδ,.inl eq,.inl rfl⟩
      · exact ⟨c,cδ,.inr lt,.inl rfl⟩
      · exact ⟨b,bδ,.inl rfl,.inr gt⟩
    exact ⟨K,(read K).mpr ⟨kd,d,dδ,E,ec,fun a ae ta =>
      (hK a).mpr ⟨hC a ((hE a).mp ae).1 (trace_tail_mono z bd ta),
      hD a ((hE a).mp ae).2 (trace_tail_mono z cd ta)⟩⟩,
      fun a h => ((hK a).mp h).1,fun a h => ((hK a).mp h).2⟩
  · intro A af
    obtain ⟨_,b,bδ,C,cc,hC⟩ := (read A).mp af
    obtain ⟨θ,θδ,bθ,rθ⟩ := unbd b bδ
    obtain ⟨a,ac,cf⟩ := club_hits_smaller_cofinality z rθ reg θδ cc
    exact ⟨a,hC a ac ⟨θ,bθ,cf⟩⟩

/-- Every short ordinal-indexed family of the trace filter has a common
refinement, provided the ordinary club filter admits intersections indexed
by that same ordinal. Thresholds are chosen by the least-ordinal rule,
and the family of *club supersets* is defined uniquely. No clubs are chosen
one per index. -/
theorem trace_filter_meet {δ F γ g : M.Domain}
    (reg : M.IsRegularCardinal J δ) (short : M.mem γ δ)
    (read : ∀ A, M.mem A F ↔ Q52TraceFilter J δ A)
    (complete : ∀ W H, Oc_club_filter_d δ W → M.IsSetFunctionFromTo J H γ W →
      ∃ C, Oc_club_d δ C ∧ ∀ i B, M.PairMember J i B H → M.MemberSubset C B)
    (gg : M.IsSetFunctionFromTo J g γ F) :
    ∃ K, M.mem K F ∧ ∀ i A, M.mem i γ → M.PairMember J i A g → M.MemberSubset K A := by
  let φ : BinarySchema 2 := ⟨closedₛ q52RowBasis_m kpair_convention_l (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 2 := ((⟨Fin.elim0,fun _ => δ⟩ : Env M 0).push δ).push g
  have sat i b : φ.denote ρ i b ↔ Q52RowBasis J δ g i b := readₛ q52RowBasis_sat_l J z.1 ..
  obtain ⟨f,ff,fr⟩ := zf_least_in_ordinal_l z φ ρ (X := γ) reg.1.1 (fun i hi => by
    obtain ⟨A,af,iA⟩ := gg.2.2 i hi
    obtain ⟨_,b,bδ,B⟩ := (read A).mp af
    exact ⟨b,bδ,(sat i b).mpr ⟨A,iA,B⟩⟩)
  have fn := fn0_function_l (ZF.modelsKP z) ff
  obtain ⟨b,bδ,bd⟩ := ZF.ord_range_bound_l J z reg short
    (ZF.exists_inclusionInjection z J (fun _ h => h)) fn
  obtain ⟨W,clubW⟩ := oc_club_filter_exists_l z δ
  obtainₛ (point) H,hh,hr := ⟪i ∈ γ ↦ B ∈ W | Q52RowClub(δ,g,f,i,B)⟫ using J
  case value =>
    intro i hi
    obtain ⟨v,_,iv⟩ := fn.2.2 i hi
    obtain ⟨A,iA,C,cc,hC⟩ := (sat i v).mp (fr i v iv).2.2
    obtainₛ B,hB := ⟪a ∈ δ | Q52TraceTail(v,a) → a ∈ A⟫ using J
    refine ⟨B,(clubW B).mpr ⟨fun a ab => ((hB a).mp ab).1,C,cc,
      fun a ac => (hB a).mpr ⟨cc.1.1 a ac,hC a ac⟩⟩,?_⟩
    refine ⟨⟨v,A,iv,iA,hB⟩,?_⟩
    intro B' hB'
    obtain ⟨v',A',iv',iA',read'⟩ := hB'
    obtain rfl := fn.1.2 i v v' iv iv'
    obtain rfl := gg.1.2 i A A' iA iA'
    exact z.1.eq_of_same_members B B' (fun a => (hB a).trans (read' a).symm)
  obtain ⟨C,cc,hC⟩ := complete W H clubW hh
  obtainₛ K,hK := ⟪a ∈ C | Q52TraceTail(b,a)⟫ using J
  refine ⟨K,(read K).mpr ⟨fun a ak => cc.1.1 a ((hK a).mp ak).1,b,bδ,C,cc,
    fun a ac ht => (hK a).mpr ⟨ac,ht⟩⟩,?_⟩
  intro i A hi iA a ak
  obtain ⟨B,_,iB⟩ := hh.2.2 i hi
  obtain ⟨v,A',iv,iA',read'⟩ := ((hr i B).mp iB).2
  obtain rfl := gg.1.2 i A A' iA iA'
  have aB := hC i B iB a ((hK a).mp ak).1
  exact ((read' a).mp aB).2 (trace_tail_mono z (.inr (bd.output_mem_of_pairMember iv))
    ((hK a).mp ak).2)

/-- Ordinary club containment and exact membership of each cofinality tail
are preserved by ANY extension of the constructed filter. This does not
assert that a normal extension exists. -/
theorem trace_filter_contains {ω δ F : M.Domain}
    (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (read : ∀ A, M.mem A F ↔ Q52TraceFilter J δ A) :
    (∀ C, Oc_club_d δ C → M.mem C F) ∧
    ∀ b, M.mem b δ → ∃ T, M.mem T F ∧
      ∀ a, M.mem a T ↔ M.mem a δ ∧ Q52TraceTail J b a := by
  refine ⟨fun C cc => (read C).mpr ⟨cc.1.1,ω,wδ,C,cc,fun _ ac _ => ac⟩,?_⟩
  intro b bδ
  obtainₛ T,hT := ⟪a ∈ δ | Q52TraceTail(b,a)⟫ using J
  obtain ⟨C,cc,_⟩ := oc_tail_club_l (ZF.modelsKP z) reg.isLimitOrdinal wδ
  exact ⟨T,(read T).mpr ⟨fun a ha => ((hT a).mp ha).1,b,bδ,C,cc,fun a ac ht => (hT a).mpr ⟨cc.1.1 a ac,ht⟩⟩,hT⟩

/-- Exact obstruction: a normal extension of this explicitly proper and
often highly complete trace filter necessarily solves weak Mahloness for
the chosen delta. In particular generic ultrafilter extension alone cannot
be used to infer that normalization preserves the generating tails. -/
theorem trace_filter_normal_extension_mahlo {ω δ F U : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (read : ∀ A, M.mem A F ↔ Q52TraceFilter J δ A)
    (fil : IsFilter_d (ℳ := M) δ U) (proper : Proper_d U)
    (normal : OrdNormal z δ U) (extension : M.MemberSubset F U) :
    WeaklyMahlo z ω δ := by
  obtain ⟨clubs,tails⟩ := trace_filter_contains z wδ reg read
  refine ⟨wδ,reg,fun C cc => Classical.byContradiction fun no => ?_⟩
  obtain ⟨γ,S,γδ,SU,_,cf⟩ := constant_cofinality_on_bad_club z hw wδ reg normal
    (fun C hc => extension C (clubs C hc)) cc (fun a ac ar => no ⟨a,ac,ar⟩)
  obtain ⟨T,TF,hT⟩ := tails γ γδ
  obtain ⟨X,XU,xs,xt⟩ := fil.2.2.2 S T SU (extension T TF)
  obtain ⟨a,ax⟩ := proper X XU
  obtain ⟨k,γk,hk⟩ := ((hT a).mp (xt a ax)).2
  have eq := hk.eq ((cf a (xs a ax)).2)
  exact KP.mem_irrefl_d (ZF.modelsKP z) γ (eq ▸ γk)

end Goldberg.Internal

#print axioms Goldberg.Internal.trace_filter_exists
#print axioms Goldberg.Internal.trace_filter_meet
#print axioms Goldberg.Internal.trace_filter_contains
#print axioms Goldberg.Internal.trace_filter_normal_extension_mahlo

