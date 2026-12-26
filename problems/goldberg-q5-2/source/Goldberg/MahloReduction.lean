import Goldberg.UnboundedRegulars
import YesMetaZFC.SetTheory.Ideal.ClubLimits
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound
import YesMetaZFC.SetTheory.Filter.Extension

/-! First reductions toward Goldberg Question 5.2. The final question is
not proved here: unbounded regulars do not establish stationarity. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- Exact question 5.2 target: a regular cardinal above λ meeting every
internal club in a regular cardinal, all in the original ZF model. -/
def WeaklyMahlo (ω κ : M.Domain) : Prop :=
  M.mem ω κ ∧ M.IsRegularCardinal J κ ∧
    ∀ C, Oc_club_d κ C → ∃ α, M.mem α C ∧ M.IsRegularCardinal J α

def Question52 (ω lam : M.Domain) : Prop :=
  ∃ κ, M.mem lam κ ∧ WeaklyMahlo z ω κ

/-- Strengthen the existing successor-cofinality bound to its precise
adjacent-cardinal dichotomy (when the ASC threshold is a cardinal).
This is the choice-free argument in Goldberg, Corollaries 2.18–2.19. -/
theorem asc_regular_or_successor_regular {ω η μ : M.Domain}
    (hw : M.IsOmega ω) (wη : M.mem ω η) (ca : M.IsInfiniteCardinal J ω η)
    (asc : AlmostSupercompactLimit z ω η) (succ : M.IsCardinalSuccessor J μ η) :
    M.IsRegularCardinal J η ∨ M.IsRegularCardinal J μ := by
  have wμ := succ.1.1.transitive η succ.2.1 ω wη
  have infμ : M.IsInfiniteCardinal J ω μ := ⟨succ.1,
    ZF.exists_inclusionInjection z J (succ.1.1.transitive ω wμ)⟩
  have lm := ZF.infiniteCardinal_isLimitOrdinal z J hw (ZF.omega_cardinal_l J z hw) infμ
  obtain ⟨γ, cf⟩ := ZF.cofinality_exists_l J z lm
  have eg := asc_successor_cofinality_bound z hw ca.1.1 asc ca (fun _ h => h) succ cf
  have ge : γ = η ∨ M.mem η γ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) cf.1.1 ca.1.1 with eq | lt | gt
    · exact .inl eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) γ (eg γ lt)).elim
    · exact .inr gt
  rcases ge with rfl | h
  · exact .inl (cf.isRegularCardinal z J)
  · have mγ := succ.2.2 γ cf.1 h
    obtain ⟨f, hf⟩ := lm.hasCofinalOrdinalSequence_self z J
    rcases cf.2.2 μ ⟨f,hf⟩ with eq | lt
    · exact .inr (eq ▸ cf.isRegularCardinal z J)
    · rcases mγ with eq | gt
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) γ (eq ▸ lt)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) γ (cf.1.1.transitive μ gt γ lt)).elim

section NormalFilter
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate TableFiber / tableFiber_m[𝒞] (S i b T A) in M using I :=
  ⟪∀ a, a ∈ A ↔ a ∈ S ∧ ProductValue(a,i,b,T)⟫

set_predicate LargeTableFiber / largeTableFiber_m[𝒞] (S i b T U) in M using I :=
  ⟪∃ A ∈ U, TableFiber(S,i,b,T,A)⟫

end NormalFilter

/-- Normality for actual internal regressive functions, not external functions. -/
def OrdNormal (δ U : M.Domain) : Prop :=
  ∀ S f, M.mem S U → M.IsSetFunctionFromTo J f S δ →
    (∀ a b, M.mem a S → M.PairMember J a b f → M.mem b a) →
    ∃ b A, M.mem b δ ∧ M.mem A U ∧
      (∀ a, M.mem a A → M.mem a S ∧ M.PairMember J a b f)

/-- Completeness is formulated only for a sequence actually in the model. -/
def OrdComplete (δ U : M.Domain) : Prop :=
  ∀ γ g, M.mem γ δ → M.IsSetFunctionFromTo J g γ U →
    ∃ X, M.mem X U ∧ ∀ i A, M.mem i γ → M.PairMember J i A g → M.MemberSubset X A

/-- No internal choice of cofinal rows of the same short length can exist
on a large set of a proper uniform normal δ-complete filter. This is the
actual choice obstruction in the usual normal-measure-to-Mahlo argument. -/
theorem no_uniform_cofinal_table {δ U γ S D T : M.Domain}
    (reg : M.IsRegularCardinal J δ) (short : M.mem γ δ)
    (fil : IsFilter_d (ℳ := M) δ U) (proper : Proper_d U)
    (normal : OrdNormal z δ U) (complete : OrdComplete z δ U)
    (uniform : ∀ X b, M.mem X U → M.mem b δ → ∃ a, M.mem a X ∧ M.mem b a)
    (large : M.mem S U) (prod : M.IsCartesianProduct J D S γ)
    (table : M.IsSetFunctionFromTo J T D δ)
    (below : ∀ a i b, M.mem a S → M.mem i γ → ProductValue J a i b T → M.mem b a)
    (cofinal : ∀ a b, M.mem a S → M.mem b a →
      ∃ i v, M.mem i γ ∧ M.mem b v ∧ ProductValue J a i v T) : False := by
  have row {i : M.Domain} (hi : M.mem i γ) :
      ∃ b, M.mem b δ ∧ LargeTableFiber J S i b T U := by
    obtainₛ f,ff,hf := ⟪a ∈ S ↦ y ∈ δ | ProductValue(a,i,y,T)⟫ using J
    · intro a ha
      obtain ⟨y,_,h⟩ := productValue_of_pair z prod table ha hi
      exact ⟨y,h⟩
    · intro a _ y v hy hv
      exact productValue_unique z table hy hv
    · intro a y _ h
      obtain ⟨p,_,hy⟩ := h
      exact table.output_mem_of_pairMember hy
    obtain ⟨b,A,bδ,AU,read⟩ := normal S f large ff
      (fun a y ha ay => below a i y ha hi ((hf a y).mp ay).2)
    obtainₛ B,hB := ⟪a ∈ S | ProductValue(a,i,b,T)⟫ using J
    exact ⟨b,bδ,B,fil.2.2.1 A B AU
      (fun a ha => (hB a).mpr ⟨(read a ha).1,((hf a b).mp (read a ha).2).2⟩)
      (fun a ha => fil.1 S large a ((hB a).mp ha).1),hB⟩
  have unique {i b c : M.Domain} (h : LargeTableFiber J S i b T U)
      (h' : LargeTableFiber J S i c T U) : b = c := by
    obtain ⟨A,AU,ar⟩ := h
    obtain ⟨B,BU,br⟩ := h'
    obtain ⟨X,XU,xa,xb⟩ := fil.2.2.2 A B AU BU
    obtain ⟨a,ax⟩ := proper X XU
    exact productValue_unique z table ((ar a).mp (xa a ax)).2 ((br a).mp (xb a ax)).2
  obtainₛ f,ff,hf := ⟪i ∈ γ ↦ b ∈ δ | LargeTableFiber(S,i,b,T,U)⟫ using J
  · intro i b hi h
    obtain ⟨c,cδ,hc⟩ := row hi
    exact (unique h hc).symm ▸ cδ
  obtain ⟨b,bδ,fb⟩ := ZF.ord_range_bound_l J z reg short
    (ZF.exists_inclusionInjection z J (fun _ h => h)) ff
  obtainₛ g,gg,hg := ⟪i ∈ γ ↦ A ∈ U | ∃ v, rd_entry0_sat_l(i,v,f) ∧ TableFiber(S,i,v,T,A) ∧ A ∈ U⟫ using J
  · intro i hi
    obtain ⟨v,_,iv⟩ := ff.2.2 i hi
    obtain ⟨A,AU,ar⟩ := ((hf i v).mp iv).2
    exact ⟨A,v,iv,ar,AU⟩
  · intro i _ A B h h'
    obtain ⟨v,iv,ar,_⟩ := h
    obtain ⟨w,iw,br,_⟩ := h'
    obtain rfl := ff.1.2 i v w iv iw
    exact z.1.eq_of_same_members A B (fun a => (ar a).trans (br a).symm)
  · intro i A _ h
    obtain ⟨_,_,_,AU⟩ := h
    exact AU
  obtain ⟨X,XU,all⟩ := complete γ g short gg
  obtain ⟨Y,YU,yx,ys⟩ := fil.2.2.2 X S XU large
  obtain ⟨a,aY,ba⟩ := uniform Y b YU bδ
  obtain ⟨i,v,hi,bv,av⟩ := cofinal a b (ys a aY) ba
  obtain ⟨A,_,iA⟩ := gg.2.2 i hi
  obtain ⟨w,iw,ar,_⟩ := ((hg i A).mp iA).2
  have aw := ((ar a).mp (all i A hi iA a (yx a aY))).2
  have vw := productValue_unique z table av aw
  have wb := fb.output_mem_of_pairMember iw
  exact KP.mem_irrefl_d (ZF.modelsKP z) b ((reg.isCardinal.1.mem bδ).transitive w wb b (vw ▸ bv))

/-- The accumulation points of a club form a club in every internal
uncountable regular cardinal. The ω-iteration is internal. -/
theorem club_accumulation {ω δ C : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (club : Oc_club_d δ C) :
    ∃ L, Oc_club_d δ L ∧ M.MemberSubset L C ∧
      ∀ a, M.mem a L → M.IsLimitOrdinal a := by
  obtainₛ L,hL := ⟪a ∈ δ | Oc_acc_d(C,a)⟫
  have sub : M.MemberSubset L δ := fun a ha => ((hL a).mp ha).1
  have acc : ∀ a, M.mem a L → Oc_acc_d C a := fun a ha => ((hL a).mp ha).2
  refine ⟨L,⟨⟨sub,?_⟩,?_⟩,fun a ha => club.1.2 a (sub a ha) (acc a ha),
    fun a ha => (acc a ha).limit_l (reg.1.1.mem (sub a ha))⟩
  · intro a aδ h
    have oa := reg.1.1.mem aδ
    have co : ∀ b, M.mem b a → ∃ v, M.mem v a ∧ M.mem b v ∧ M.mem v C := by
      intro b ba
      obtain ⟨t,ta,bt,tL⟩ := h.2 b ba
      obtain ⟨v,vt,bv,vC⟩ := (acc t tL).2 b bt
      exact ⟨v,oa.transitive t ta v vt,bv,vC⟩
    obtain ⟨b,ba,_⟩ := h.1
    obtain ⟨v,va,_,vC⟩ := co b ba
    exact (hL a).mpr ⟨aδ,⟨⟨v,va,vC⟩,co⟩⟩
  · intro b bδ
    obtain ⟨a,aδ,ba,ac,_⟩ := oc_common_acc_l J z hw wδ reg club.1.1 club.1.1 club.2 club.2 bδ
    exact ⟨a,(hL a).mpr ⟨aδ,ac⟩,ba⟩

/-- If a club avoids all regular cardinals, a normal filter containing the
clubs concentrates on a single *strictly smaller* cofinality there.  The
cofinality function is obtained by uniqueness and internal replacement,
without selecting a family of cofinal sequences. -/
theorem constant_cofinality_on_bad_club {ω δ C U : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (normal : OrdNormal z δ U)
    (contains : ∀ L, Oc_club_d δ L → M.mem L U)
    (club : Oc_club_d δ C)
    (bad : ∀ a, M.mem a C → ¬ M.IsRegularCardinal J a) :
    ∃ γ S, M.mem γ δ ∧ M.mem S U ∧ M.MemberSubset S C ∧
      ∀ a, M.mem a S → M.mem γ a ∧ M.IsCofinality J γ a := by
  obtain ⟨L,lc,lC,ll⟩ := club_accumulation z hw wδ reg club
  have lδ : M.MemberSubset L δ := lc.1.1
  have small {a γ : M.Domain} (ha : M.mem a L) (hc : M.IsCofinality J γ a) : M.mem γ a := by
    obtain ⟨f,hf⟩ := (ll a ha).hasCofinalOrdinalSequence_self z J
    exact (hc.minimal ⟨f,hf⟩).elim (fun eq => (bad a (lC a ha) (eq ▸ hc)).elim) id
  obtainₛ g,gg,hg := ⟪a ∈ L ↦ c ∈ δ | isCof(c,a)⟫ using J
  · intro a ha
    exact ZF.cofinality_exists_l J z (ll a ha)
  · intro a _ c c' hc hc'
    exact hc.eq hc'
  · intro a c ha hc
    exact reg.1.1.transitive a (lδ a ha) c (small ha hc)
  obtain ⟨γ,S,γδ,SU,read⟩ := normal L g (contains L lc) gg
    (fun a c ha ac => small ha ((hg a c).mp ac).2)
  exact ⟨γ,S,γδ,SU,fun a ha => lC a (read a ha).1,fun a ha =>
    ⟨small (read a ha).1 ((hg a γ).mp (read a ha).2).2,((hg a γ).mp (read a ha).2).2⟩⟩

/-- Sufficient no-choice route to weak Mahloness.  Only the final explicit
uniformization condition and existence of the filter remain to be derived
from rank Berkeley; this theorem does NOT prove that they hold. -/
theorem weaklyMahlo_of_cofinality_uniformization {ω δ U : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (fil : IsFilter_d (ℳ := M) δ U) (proper : Proper_d U)
    (normal : OrdNormal z δ U) (complete : OrdComplete z δ U)
    (contains : ∀ C, Oc_club_d δ C → M.mem C U)
    (uniform : ∀ X b, M.mem X U → M.mem b δ → ∃ a, M.mem a X ∧ M.mem b a)
    (chooseRows : ∀ γ S, M.mem γ δ → M.mem S U →
      (∀ a, M.mem a S → M.mem γ a ∧ M.IsCofinality J γ a) →
      ∃ S' D T, M.mem S' U ∧ M.MemberSubset S' S ∧
        M.IsCartesianProduct J D S' γ ∧ M.IsSetFunctionFromTo J T D δ ∧
        (∀ a i b, M.mem a S' → M.mem i γ → ProductValue J a i b T → M.mem b a) ∧
        (∀ a b, M.mem a S' → M.mem b a →
          ∃ i v, M.mem i γ ∧ M.mem b v ∧ ProductValue J a i v T)) :
    WeaklyMahlo z ω δ := by
  refine ⟨wδ,reg,fun C c => ?_⟩
  apply Classical.byContradiction
  intro notHit
  have bad : ∀ a, M.mem a C → ¬ M.IsRegularCardinal J a :=
    fun a ha h => notHit ⟨a,ha,h⟩
  obtain ⟨γ,S,γδ,SU,_,cf⟩ := constant_cofinality_on_bad_club z hw wδ reg normal contains c bad
  obtain ⟨S',D,T,S'U,_,prod,table,below,cofinal⟩ := chooseRows γ S γδ SU cf
  exact no_uniform_cofinal_table z reg γδ fil proper normal complete uniform S'U prod table below cofinal

/-- Uniformity follows from containing the clubs, with no external choice. -/
theorem uniform_of_contains_clubs {δ U : M.Domain}
    (reg : M.IsRegularCardinal J δ) (fil : IsFilter_d (ℳ := M) δ U)
    (proper : Proper_d U) (contains : ∀ C, Oc_club_d δ C → M.mem C U) :
    ∀ X b, M.mem X U → M.mem b δ → ∃ a, M.mem a X ∧ M.mem b a := by
  intro X b XU bδ
  obtain ⟨C,cc,hr⟩ := oc_tail_club_l (ZF.modelsKP z) reg.isLimitOrdinal bδ
  obtain ⟨Y,YU,yx,yc⟩ := fil.2.2.2 X C XU (contains C cc)
  obtain ⟨a,ha⟩ := proper Y YU
  exact ⟨a,yx a ha,((hr a).mp (yc a ha)).2⟩

section NormalCompleteness
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate MissingIndex / missingIndex_m[𝒞] (g a i) in M using I :=
  ⟪∃ A, rd_entry0_sat_l(i,A,g) ∧ a ∉ A⟫
set_predicate FirstMissing / firstMissing_m[𝒞] (g a i γ) in M using I :=
  ⟪i ∈ γ ∧ MissingIndex(g,a,i) ∧ ∀ j ∈ i, ¬ MissingIndex(g,a,j)⟫
end NormalCompleteness

/-- Normality of a genuine ultrafilter containing all internal clubs
implies ordinal-indexed completeness in ZF. Use the least failing index,
not a chosen family of complement witnesses. -/
theorem normal_ultra_complete {δ U : M.Domain}
    (reg : M.IsRegularCardinal J δ) (ultra : Maximal_d (ℳ := M) δ U)
    (normal : OrdNormal z δ U) (contains : ∀ C, Oc_club_d δ C → M.mem C U) :
    OrdComplete z δ U := by
  intro γ g γδ gg
  obtainₛ X,hX := ⟪a ∈ δ | ∀ i ∈ γ, ∀ A, rd_entry0_sat_l(i,A,g) → a ∈ A⟫ using J
  obtainₛ P,hP := ⟪𝒫(δ)⟫
  obtainₛ B,hB := ⟪a ∈ δ | a ∉ X⟫
  rcases maximal_decides_d (ZF.modelsKP z) hP ultra (fun a ha => ((hX a).mp ha).1) hB with XU | BU
  · exact ⟨X,XU,fun i A hi iA a ha => ((hX a).mp ha).2 i hi A iA⟩
  · obtain ⟨C,cl,hC⟩ := oc_tail_club_l (ZF.modelsKP z) reg.isLimitOrdinal γδ
    obtainₛ S,hS := ⟪a ∈ B | a ∈ C⟫
    have SU := inter_mem_d ultra.1 BU (contains C cl) hS
    have og := reg.1.1.mem γδ
    have has {a : M.Domain} (ha : M.mem a S) : ∃ i, FirstMissing g a i γ := by
      have bad := ((hB a).mp ((hS a).mp ha).1).2
      have aδ := ((hB a).mp ((hS a).mp ha).1).1
      have ex : ∃ i, M.mem i γ ∧ MissingIndex g a i := by
        apply Classical.byContradiction
        intro hn
        apply bad
        exact (hX a).mpr ⟨aδ,fun i hi A iA => Classical.byContradiction
          (fun haA => hn ⟨i,hi,A,iA,haA⟩)⟩
      obtainₛ V,hV := ⟪i ∈ γ | MissingIndex(g,a,i)⟫ using J
      obtain ⟨i,hi,least⟩ := og.least_eq_l z.1 (fun i hi => ((hV i).mp hi).1)
        (by obtain ⟨i,hi,miss⟩ := ex; exact ⟨i,(hV i).mpr ⟨hi,miss⟩⟩)
      obtain ⟨iγ,miss⟩ := (hV i).mp hi
      refine ⟨i,iγ,miss,fun j ji jm => ?_⟩
      rcases least j ((hV j).mpr ⟨og.transitive i iγ j ji,jm⟩) with eq | ij
      · exact KP.mem_irrefl_d (ZF.modelsKP z) j (eq ▸ ji)
      · exact KP.mem_irrefl_d (ZF.modelsKP z) i ((og.mem iγ).transitive j ji i ij)
    have uniq {a i j : M.Domain} (h : FirstMissing g a i γ) (h' : FirstMissing g a j γ) : i = j := by
      rcases og.compare_eq_l z.1 h.1 h'.1 with eq | ij | ji
      · exact eq
      · exact (h'.2.2 i ij h.2.1).elim
      · exact (h.2.2 j ji h'.2.1).elim
    obtainₛ f,ff,hf := ⟪a ∈ S ↦ i ∈ δ | FirstMissing(g,a,i,γ)⟫ using J
    · intro a i _ h
      exact reg.1.1.transitive γ γδ i h.1
    obtain ⟨i,A,iδ,AU,read⟩ := normal S f SU ff (fun a j ha aj =>
      (reg.1.1.mem (ultra.1.1 S SU a ha)).transitive γ ((hC a).mp ((hS a).mp ha).2).2 j
        ((hf a j).mp aj).2.1)
    obtain ⟨a,ha⟩ := ultra.2.1 A AU
    have iγ := ((hf a i).mp (read a ha).2).2.1
    obtain ⟨D,DU,iD⟩ := gg.2.2 i iγ
    obtain ⟨R,RU,ra,rd⟩ := ultra.1.2.2.2 A D AU DU
    obtain ⟨b,br⟩ := ultra.2.1 R RU
    obtain ⟨E,iE,bE⟩ := ((hf b i).mp (read b (ra b br)).2).2.2.1
    exact (bE ((gg.1.2 i D E iD iE) ▸ rd b br)).elim

/-- Sufficient condition with normal ultrafilter and actual cofinal uniformization.
No separate completeness or uniformity premise is necessary. -/
theorem weaklyMahlo_of_normal_ultra_uniformization {ω δ U : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (ultra : Maximal_d (ℳ := M) δ U) (normal : OrdNormal z δ U)
    (contains : ∀ C, Oc_club_d δ C → M.mem C U)
    (chooseRows : ∀ γ S, M.mem γ δ → M.mem S U →
      (∀ a, M.mem a S → M.mem γ a ∧ M.IsCofinality J γ a) →
      ∃ S' D T, M.mem S' U ∧ M.MemberSubset S' S ∧
        M.IsCartesianProduct J D S' γ ∧ M.IsSetFunctionFromTo J T D δ ∧
        (∀ a i b, M.mem a S' → M.mem i γ → ProductValue J a i b T → M.mem b a) ∧
        (∀ a b, M.mem a S' → M.mem b a →
          ∃ i v, M.mem i γ ∧ M.mem b v ∧ ProductValue J a i v T)) :
    WeaklyMahlo z ω δ :=
  weaklyMahlo_of_cofinality_uniformization z hw wδ reg ultra.1 ultra.2.1 normal
    (normal_ultra_complete z reg ultra normal contains) contains
    (uniform_of_contains_clubs z reg ultra.1 ultra.2.1 contains) chooseRows

section ClubBound
set_predicate LowerClubBound / lowerClubBound_m (C a b) in M :=
  ⟪b ∈ a ∧ ∀ c ∈ a, c ∈ C → ¬ b ∈ c⟫
set_predicate LeastLowerClubBound / leastLowerClubBound_m (C a b) in M :=
  ⟪LowerClubBound(C,a,b) ∧ ∀ d ∈ b, ¬ LowerClubBound(C,a,d)⟫
end ClubBound

/-- A normal uniform maximal filter on an internal regular cardinal
contains every ordinary club.  Does not use the axiom of choice or a
selection of a family of clubs. -/
theorem normal_uniform_ultra_contains_clubs {δ U : M.Domain}
    (reg : M.IsRegularCardinal J δ) (ultra : Maximal_d (ℳ := M) δ U)
    (normal : OrdNormal z δ U)
    (tails : ∀ X b, M.mem X U → M.mem b δ → ∃ a, M.mem a X ∧ M.mem b a) :
    ∀ C, Oc_club_d δ C → M.mem C U := by
  intro C club
  obtainₛ P,hP := ⟪𝒫(δ)⟫
  obtainₛ B,hB := ⟪a ∈ δ | a ∉ C⟫
  rcases maximal_decides_d (ZF.modelsKP z) hP ultra club.1.1 hB with CU | BU
  · exact CU
  · obtain ⟨o,oδ⟩ := reg.isLimitOrdinal.2.1
    obtain ⟨c₀,c₀C,_⟩ := club.2 o oδ
    have c₀δ := club.1.1 c₀ c₀C
    obtainₛ S,hS := ⟪a ∈ B | c₀ ∈ a⟫
    have SU : M.mem S U := by
      obtain ⟨T,Tc,hT⟩ := oc_tail_club_l (ZF.modelsKP z) reg.isLimitOrdinal c₀δ
      -- A uniform filter need not contain every arbitrary unbounded set;
      -- maximality and uniformity here imply the particular final segment.
      obtainₛ E,hE := ⟪a ∈ δ | a ∉ T⟫
      have TU : M.mem T U := by
        rcases maximal_decides_d (ZF.modelsKP z) hP ultra Tc.1.1 hE with TU | EU
        · exact TU
        · obtain ⟨a,ha,c₀a⟩ := tails E c₀ EU c₀δ
          exact (((hE a).mp ha).2 ((hT a).mpr ⟨((hE a).mp ha).1,c₀a⟩)).elim
      exact inter_mem_d ultra.1 BU TU (fun a => (hS a).trans
        ⟨fun ⟨ha,lt⟩ => ⟨ha,(hT a).mpr ⟨((hB a).mp ha).1,lt⟩⟩,
          fun ⟨ha,ht⟩ => ⟨ha,((hT a).mp ht).2⟩⟩)
    have sδ : M.MemberSubset S δ := fun a ha => ((hB a).mp ((hS a).mp ha).1).1
    have has {a : M.Domain} (ha : M.mem a S) : ∃ b, LeastLowerClubBound C a b := by
      have oa := reg.1.1.mem (sδ a ha)
      have notC := ((hB a).mp ((hS a).mp ha).1).2
      have existsB : ∃ b, LowerClubBound C a b := by
        apply Classical.byContradiction
        intro hb
        have acc : Oc_acc_d C a := by
          refine ⟨⟨c₀,((hS a).mp ha).2,c₀C⟩,fun b ba => ?_⟩
          apply Classical.byContradiction
          intro hc
          apply hb
          exact ⟨b,ba,fun c ca cc bc => hc ⟨c,ca,bc,cc⟩⟩
        exact notC (club.1.2 a (sδ a ha) acc)
      obtainₛ V,hV := ⟪b ∈ a | LowerClubBound(C,a,b)⟫
      obtain ⟨b,hb,least⟩ := oa.least_eq_l z.1 (fun b hb => ((hV b).mp hb).1)
        (by obtain ⟨b,lb⟩ := existsB; exact ⟨b,(hV b).mpr ⟨lb.1,lb⟩⟩)
      have lb := ((hV b).mp hb).2
      refine ⟨b,lb,fun d db ld => ?_⟩
      rcases least d ((hV d).mpr ⟨ld.1,ld⟩) with eq | bd
      · exact KP.mem_irrefl_d (ZF.modelsKP z) d (eq ▸ db)
      · exact KP.mem_irrefl_d (ZF.modelsKP z) b ((oa.mem lb.1).transitive d db b bd)
    have uniq {a b c : M.Domain} (ha : M.mem a S) (h : LeastLowerClubBound C a b)
        (h' : LeastLowerClubBound C a c) : b = c := by
      rcases (reg.1.1.mem (sδ a ha)).compare_eq_l z.1 h.1.1 h'.1.1 with eq | bc | cb
      · exact eq
      · exact (h'.2 b bc h.1).elim
      · exact (h.2 c cb h'.1).elim
    obtainₛ f,ff,hf := ⟪a ∈ S ↦ b ∈ δ | LeastLowerClubBound(C,a,b)⟫ using J
    · intro a b ha hb
      exact reg.1.1.transitive a (sδ a ha) b hb.1.1
    obtain ⟨b,A,bδ,AU,read⟩ := normal S f SU ff
      (fun a i _ ai => ((hf a i).mp ai).2.1.1)
    obtain ⟨c,cC,bc⟩ := club.2 b bδ
    obtain ⟨a,aA,ca⟩ := tails A c AU (club.1.1 c cC)
    exact ((((hf a b).mp (read a aA).2).2.1.2 c ca cC bc)).elim

end Goldberg.Internal

#print axioms Goldberg.Internal.asc_regular_or_successor_regular

#print axioms Goldberg.Internal.no_uniform_cofinal_table

#print axioms Goldberg.Internal.constant_cofinality_on_bad_club
#print axioms Goldberg.Internal.weaklyMahlo_of_cofinality_uniformization

#print axioms Goldberg.Internal.normal_ultra_complete
#print axioms Goldberg.Internal.weaklyMahlo_of_normal_ultra_uniformization

#print axioms Goldberg.Internal.normal_uniform_ultra_contains_clubs
