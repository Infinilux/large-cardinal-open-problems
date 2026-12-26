import Goldberg.Q52KetonenWf
import Goldberg.BerkeleyQuotient

/-! Goldberg 4.6 and fixed Ketonen-rank layers. Work with actual
self-embeddings of limit-rank segments and actual derived seed
ultrafilters. No assertion of external well-foundedness is used. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- Any ordinal-fixing rank self-embedding compares its original
ultrafilter with the image by the actual strict Ketonen order,
unless the image is exactly the original ultrafilter.
The test bound is a single ordinal high enough to detect every
failure of reduced-product well-foundedness on δ. -/
theorem ketonen_embedding_dichotomy
    {ω α V c R j δ ξ K U G : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (od : M.IsOrdinal δ) (δfix : Rd_entry_d δ δ j)
    (oξ : M.IsOrdinal ξ) (ξV : M.mem ξ V)
    (test : ∀ W, (∀ A, M.mem A W → M.MemberSubset A δ) →
      ReducedWellFoundedOn z δ ξ W → ∀ η, M.IsOrdinal η → ReducedWellFoundedOn z δ η W)
    (allK : ∀ F, M.mem F K ↔ KetWfFilter (M := M) δ F)
    (ue : Rd_entry_d U G j) (uult : Maximal_d (ℳ := M) δ U)
    (gult : Maximal_d (ℳ := M) δ G) :
    U = G ∨ KetLt (M := M) K U G := by
  let kp := ZF.modelsKP z
  have tr := v_transitive_l J rk
  have δV := map.1.1.input_mem_of_pairMember δfix
  obtainₛ P,hP := ⟪𝒫(δ)⟫
  have pV := v_power_mem_l J rk lim δV hP
  obtain ⟨ξ',_,ξe⟩ := map.1.1.2.2 ξ ξV
  obtainₛ e,he := ⟪∅[M]⟫
  let emb := (show Spred_emb_d J ω V e V e j from
    ⟨c,R,c,R,src.empty_pred_l J he,src.empty_pred_l J he,map⟩)
  obtainₛ A,hA := ⟪i ∈ δ | ∃ t, rd_entry0_sat_l(i,t,j) ∧ i ∈ t⟫ using J
  obtainₛ B,hB := ⟪i ∈ δ | i ∉ A⟫
  rcases maximal_decides_d kp hP gult (fun i ia => ((hA i).mp ia).1) hB with AG | BG
  · right
    have rows (i : M.Domain) (iA : M.mem i A) :
        ∃ W, M.mem W K ∧ Ed_filter_d J j i δ W := by
      obtain ⟨id',t,it,ile⟩ := (hA i).mp iA
      obtain ⟨W,wtrace,wult⟩ := ed_ultrafilter_l J z hw emb tr tr hP pV δfix id'
      have wf := derived_filter_reduced_wellfounded z hw rk lim tr src src map δfix id' ξe oξ wtrace
      exact ⟨W,(allK W).mpr ⟨wult.1,wult.2.1,fun η oη =>
        (ketReducedWf_iff z).mpr (test W wult.1.1 wf η oη)⟩,wtrace⟩
    obtainₛ h,hf,hread := ⟪i ∈ A ↦ W ∈ K | Ed_filter_d(j,i,δ,W) ∧ W ∈ K⟫ using J
    case total =>
      intro i iA
      obtain ⟨W,WK,wt⟩ := rows i iA
      exact ⟨W,wt,WK⟩
    case unique =>
      intro i _ W W' wt wt'
      exact ed_filter_unique_l J z.1 wt.1 wt'.1
    refine ⟨A,h,AG,fn0_of_function_l kp hf,?_,?_⟩
    · intro i iA W WK iW
      obtain ⟨id',t,it,ilt⟩ := (hA i).mp iA
      exact (ed_filter_member_l J map.1.1.1 ((hread i W).mp iW).2.1
        (od.transitive i id') it).mpr ilt
    · intro T TU
      have sub := uult.1.1 T TU
      obtain ⟨T',_,TE⟩ := map.1.1.2.2 T (v_subset_mem_l J rk δV sub)
      have TG := (map.member_l J z hw src src TE ue).mp TU
      obtain ⟨C,CG,cA,cT⟩ := gult.1.2.2.2 A T' AG TG
      refine ⟨C,CG,fun i iC => ?_⟩
      obtain ⟨W,WK,iW⟩ := hf.2.2 i (cA i iC)
      exact ⟨W,iW,(ed_filter_member_l J map.1.1.1 ((hread i W).mp iW).2.1 sub TE).mpr (cT i iC)⟩
  · left
    have fix (i : M.Domain) (iB : M.mem i B) : Rd_entry_d i i j := by
      obtain ⟨id',notA⟩ := (hB i).mp iB
      obtain ⟨t,_,it⟩ := map.1.1.2.2 i (tr δ δV i id')
      have oι := od.mem id'
      have ot := map.ordinal_l z hw tr tr src src it oι
      have subset := map.ordinal_le_l z hw tr tr src src it oι
      rcases KP.ordinal_trichotomy_l kp oι ot with eq | lt | gt
      · exact eq.symm ▸ it
      · exact (notA ((hA i).mpr ⟨id',t,it,lt⟩)).elim
      · exact (KP.mem_irrefl_d kp t (subset t gt)).elim
    have sub : M.MemberSubset U G := by
      intro T TU
      have tδ := uult.1.1 T TU
      obtain ⟨T',_,TE⟩ := map.1.1.2.2 T (v_subset_mem_l J rk δV tδ)
      have TG := (map.member_l J z hw src src TE ue).mp TU
      obtain ⟨C,CG,cB,cT⟩ := gult.1.2.2.2 B T' BG TG
      exact gult.1.2.2.1 C T CG (fun i iC =>
        (map.member_l J z hw src src (fix i (cB i iC)) TE).mpr (cT i iC)) tδ
    exact z.1.eq_of_same_members U G (fun T => ⟨sub T,uult.2.2 G gult.1 gult.2.1 sub T⟩)

/-- Equal ranks actually force the original ultrafilter fixed, once
one has the exact actual filter-rank certificate. -/
theorem ketonen_fixed_of_equal_rank
    {ω α V c R j δ ξ K r rel U G a : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (od : M.IsOrdinal δ) (δfix : Rd_entry_d δ δ j)
    (oξ : M.IsOrdinal ξ) (ξV : M.mem ξ V)
    (test : ∀ W, (∀ T, M.mem T W → M.MemberSubset T δ) →
      ReducedWellFoundedOn z δ ξ W → ∀ η, M.IsOrdinal η → ReducedWellFoundedOn z δ η W)
    (allK : ∀ F, M.mem F K ↔ KetWfFilter (M := M) δ F)
    (read : ∀ F G, Rd_entry_d F G rel ↔ M.mem F K ∧ M.mem G K ∧ KetLt (M := M) K F G)
    (wr : Wr_d J K rel r) (UK : M.mem U K) (GK : M.mem G K)
    (ue : Rd_entry_d U G j) (uult : Maximal_d (ℳ := M) δ U)
    (gult : Maximal_d (ℳ := M) δ G)
    (ua : M.PairMember J U a r) (ga : M.PairMember J G a r) : U = G := by
  rcases ketonen_embedding_dichotomy z hw rk lim src map od δfix oξ ξV test allK ue uult gult with eq | lt
  · exact eq
  · exact (KP.mem_irrefl_d (ZF.modelsKP z) a
      (tagged_rank_strict z wr UK ((read U G).mpr ⟨UK,GK,lt⟩) ua ga)).elim

#print axioms ketonen_embedding_dichotomy
#print axioms ketonen_fixed_of_equal_rank

set_predicate KetMaximal / ketMaximal_m (δ U) in M :=
  ⟪IsFilter_d(δ,U) ∧ Proper_d(U) ∧ ∀ W,
    IsFilter_d(δ,W) → Proper_d(W) → U ⊆ W → W ⊆ U⟫

section RankData
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate KetRankData / ketRankData_m[𝒞] (δ K rel r) in M using I :=
  ⟪(∀ F, F ∈ K ↔ KetWfFilter(δ,F)) ∧
    (∀ F G, rd_entry0_sat_l(F,G,rel) ↔ F ∈ K ∧ G ∈ K ∧ KetLt(K,F,G)) ∧
      Wr_d(K,rel,r)⟫

set_predicate KetRankLayer / ketRankLayer_m[𝒞] (δ a L) in M using I :=
  ⟪∃ K rel r, KetRankData(δ,K,rel,r) ∧
    ∀ U, U ∈ L ↔ U ∈ K ∧ KetMaximal(δ,U) ∧ rd_entry0_sat_l(U,a,r)⟫
end RankData

theorem ketonen_rank_layer_exists {δ : M.Domain} (od : M.IsOrdinal δ) (a : M.Domain) :
    ∃ L, KetRankLayer J δ a L := by
  obtain ⟨K,rel,η,r,allK,read,wf,_,_,_,wr⟩ := ketonen_rank_graph z od
  obtainₛ L,hL := ⟪U ∈ K | KetMaximal(δ,U) ∧ rd_entry0_sat_l(U,a,r)⟫ using J
  exact ⟨L,K,rel,r,⟨allK,read,wr⟩,fun U => (hL U).trans Iff.rfl⟩

/-- Actual Ketonen rank data are canonical. Only their represented
relation matters, not the syntactic set coding of an edge. -/
theorem ketonen_rank_data_unique {δ K rel r K' rel' r' : M.Domain}
    (od : M.IsOrdinal δ) (data : KetRankData J δ K rel r)
    (data' : KetRankData J δ K' rel' r') : K = K' ∧ r = r' := by
  have eq := z.1.eq_of_same_members K K' (fun F => (data.1 F).trans (data'.1 F).symm)
  subst K'
  have pair (F G : M.Domain) : Rd_entry_d F G rel ↔ Rd_entry_d F G rel' :=
    (data.2.1 F G).trans (data'.2.1 F G).symm
  obtain ⟨K₀,R₀,allK₀,wf,read⟩ := ketonen_wellfounded z od
  have eqK := z.1.eq_of_same_members K₀ K (fun F => (allK₀ F).trans (data.1 F).symm)
  subst K₀
  have relation (F G : M.Domain) : Rd_entry_d F G R₀ ↔ Rd_entry_d F G rel :=
    (read F G).trans (data.2.1 F G).symm
  have wf' : Wf_rel_d K rel := fun S sub ne => by
    obtain ⟨F,FS,min⟩ := wf S sub ne
    exact ⟨F,FS,fun E ES lt => min E ES ((relation E F).mpr lt)⟩
  have wr' : Wr_d J K rel r' := ⟨data'.2.2.1,data'.2.2.2.1,fun a α ha => by
    obtain ⟨oa,rank⟩ := data'.2.2.2.2 a α ha
    refine ⟨oa,fun β => (rank β).trans ⟨?_,?_⟩⟩
    · rintro ⟨b,γ,bK,e,bγ,h⟩
      exact ⟨b,γ,bK,(pair b a).mpr e,bγ,h⟩
    · rintro ⟨b,γ,bK,e,bγ,h⟩
      exact ⟨b,γ,bK,(pair b a).mp e,bγ,h⟩⟩
  exact ⟨rfl,wr_unique_l J z wf' data.2.2 wr'⟩

theorem ketonen_rank_layer_unique {δ a L L' : M.Domain}
    (od : M.IsOrdinal δ) (layer : KetRankLayer J δ a L)
    (layer' : KetRankLayer J δ a L') : L = L' := by
  obtain ⟨K,rel,r,data,read⟩ := layer
  obtain ⟨K',rel',r',data',read'⟩ := layer'
  obtain ⟨eqK,eqr⟩ := ketonen_rank_data_unique z od data data'
  subst K'
  subst r'
  exact z.1.eq_of_same_members L L' (fun U => (read U).trans (read' U).symm)

noncomputable abbrev ketRankLayerFormula : Formula 1 3 :=
  ketRankLayer_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2)

/-- In a reflecting high rank, fixing the carrier and rank ordinal
fixes every ultrafilter in the actual rank layer. Thus the layer is
pointwise fixed and the graph is full there. -/
theorem ketonen_rank_layer_reflected_fixed
    {ω α V c R j δ a L ξ : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (od : M.IsOrdinal δ) (δfix : Rd_entry_d δ δ j) (afix : Rd_entry_d a a j)
    (oξ : M.IsOrdinal ξ) (ξV : M.mem ξ V)
    (test : ∀ W, (∀ T, M.mem T W → M.MemberSubset T δ) →
      ReducedWellFoundedOn z δ ξ W → ∀ η, M.IsOrdinal η → ReducedWellFoundedOn z δ η W)
    (layer : KetRankLayer J δ a L) (LV : M.mem L V)
    (ref : Lr_reflect_d ketRankLayerFormula V) :
    Rd_entry_d L L j ∧ ∀ U, M.mem U L → Rd_entry_d U U j := by
  have tv := v_transitive_l J rk
  obtain ⟨L',_,Le⟩ := map.1.1.2.2 L LV
  have transfer := graph_reflected_transfer z hw tv src map ketRankLayerFormula (by decide) ref
    (triple M δ a L) (triple M δ a L')
    (Fin.cases δfix (Fin.cases afix (Fin.cases Le (fun i => Fin.elim0 i))))
  rw [ketRankLayer_sat_l J z.1,ketRankLayer_sat_l J z.1] at transfer
  have eq := ketonen_rank_layer_unique z od layer (transfer.mp layer)
  have Lfix : Rd_entry_d L L j := eq.symm ▸ Le
  refine ⟨Lfix,fun U UL => ?_⟩
  obtain ⟨G,_,ue⟩ := map.1.1.2.2 U (tv L LV U UL)
  have GL := (map.member_l J z hw src src ue Lfix).mp UL
  obtain ⟨K,rel,r,data,read⟩ := layer
  obtain ⟨UK,uu,ua⟩ := (read U).mp UL
  obtain ⟨GK,gu,ga⟩ := (read G).mp GL
  have eqUG := ketonen_fixed_of_equal_rank z hw rk lim src map od δfix oξ ξV test
    data.1 data.2.1 data.2.2 UK GK ue uu gu ua ga
  exact eqUG.symm ▸ ue

#print axioms ketonen_rank_layer_exists
#print axioms ketonen_rank_data_unique
#print axioms ketonen_rank_layer_reflected_fixed

section BadLayer
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate KetLayerAt / ketLayerAt_m[𝒞] (ω lam γ V L) in M using I :=
  ⟪∃ c R j k k', smem_sat_l(c,V,R) ∧ smap_sat_l(ω,c,c,V,V,j) ∧
    γ ∈ k ∧ k ∈ lam ∧ rd_entry0_sat_l(k,k',j) ∧ k ∈ k' ∧
    Formula.satisfies_isOrdinal_iff(k) ∧ (∀ t ∈ k, rd_entry0_sat_l(t,t,j)) ∧
    rd_entry0_sat_l(L,L,j) ∧ ∀ U ∈ L, rd_entry0_sat_l(U,U,j)⟫

set_predicate KetLayerBad / ketLayerBad_m[𝒞] (ω lam δ a α γ) in M using I :=
  ⟪OrdinaryRankBerkeley(ω,lam) ∧ Formula.satisfies_isOrdinal_iff(δ) ∧
    Formula.satisfies_isOrdinal_iff(a) ∧ Formula.satisfies_isLimitOrdinal_iff(α) ∧
      lam ∈ α ∧ γ ∈ lam ∧
    ∃ V L, KetRankLayer(δ,a,L) ∧ v_sat_l(α,V) ∧ L ∈ V ∧ ¬ KetLayerAt(ω,lam,γ,V,L)⟫

set_predicate KetLeastLayerBad / ketLeastLayerBad_m[𝒞] (ω lam δ a α γ) in M using I :=
  ⟪KetLayerBad(ω,lam,δ,a,α,γ) ∧
    (∀ l ∈ lam, ¬ ∃ d b v g, KetLayerBad(ω,l,d,b,v,g)) ∧
    (∀ d ∈ δ, ¬ ∃ b v g, KetLayerBad(ω,lam,d,b,v,g)) ∧
    (∀ b ∈ a, ¬ ∃ v g, KetLayerBad(ω,lam,δ,b,v,g)) ∧
    (∀ v ∈ α, ¬ ∃ g, KetLayerBad(ω,lam,δ,a,v,g)) ∧
      ∀ g ∈ γ, ¬ KetLayerBad(ω,lam,δ,a,α,g)⟫
end BadLayer

include z in
private theorem layerLeast_bounded {p : M.Domain → Prop} {a : M.Domain}
    (oa : M.IsOrdinal a) (pa : p a)
    (sep : ∀ u, ∃ S, ∀ x, M.mem x S ↔ M.mem x u ∧ p x) :
    ∃ b, p b ∧ ∀ x, M.mem x b → ¬ p x := by
  obtainₛ u,hu := ⟪succₛ(a)⟫
  have ou := KP.successor_isOrdinal (ZF.modelsKP z) oa hu
  obtain ⟨S,hS⟩ := sep u
  obtain ⟨b,hb,min⟩ := ou.least_eq_l z.1 (fun x hx => ((hS x).mp hx).1)
    ⟨a,(hS a).mpr ⟨hu.predecessor_mem,pa⟩⟩
  obtain ⟨bu,pb⟩ := (hS b).mp hb
  refine ⟨b,pb,fun x xb px => ?_⟩
  rcases min x ((hS x).mpr ⟨ou.transitive b bu x xb,px⟩) with eq | bx
  · exact KP.mem_irrefl_d (ZF.modelsKP z) b (eq.symm ▸ xb)
  · exact KP.mem_irrefl_d (ZF.modelsKP z) b ((ou.mem bu).transitive x xb b bx)

theorem ketLeastLayerBad_exists {ω : M.Domain} (h : ∃ l d b v g, KetLayerBad J ω l d b v g) :
    ∃ l d b v g, KetLeastLayerBad J ω l d b v g := by
  obtain ⟨l₀,d₀,b₀,v₀,g₀,h₀⟩ := h
  obtain ⟨l,⟨d₁,b₁,v₁,g₁,h₁⟩,ml⟩ := layerLeast_bounded z h₀.1.1
    (show ∃ d b v g, KetLayerBad J ω l₀ d b v g from ⟨d₀,b₀,v₀,g₀,h₀⟩) (fun u => by
      obtainₛ S,hS := ⟪l ∈ u | ∃ d b v g, KetLayerBad(ω,l,d,b,v,g)⟫ using J
      exact ⟨S,hS⟩)
  obtain ⟨d,⟨b₂,v₂,g₂,h₂⟩,md⟩ := layerLeast_bounded z h₁.2.1
    (show ∃ b v g, KetLayerBad J ω l d₁ b v g from ⟨b₁,v₁,g₁,h₁⟩) (fun u => by
      obtainₛ S,hS := ⟪d ∈ u | ∃ b v g, KetLayerBad(ω,l,d,b,v,g)⟫ using J
      exact ⟨S,hS⟩)
  obtain ⟨b,⟨v₃,g₃,h₃⟩,mb⟩ := layerLeast_bounded z h₂.2.2.1
    (show ∃ v g, KetLayerBad J ω l d b₂ v g from ⟨v₂,g₂,h₂⟩) (fun u => by
      obtainₛ S,hS := ⟪b ∈ u | ∃ v g, KetLayerBad(ω,l,d,b,v,g)⟫ using J
      exact ⟨S,hS⟩)
  obtain ⟨v,⟨g₄,h₄⟩,mv⟩ := layerLeast_bounded z h₃.2.2.2.1.1
    (show ∃ g, KetLayerBad J ω l d b v₃ g from ⟨g₃,h₃⟩) (fun u => by
      obtainₛ S,hS := ⟪v ∈ u | ∃ g, KetLayerBad(ω,l,d,b,v,g)⟫ using J
      exact ⟨S,hS⟩)
  obtain ⟨g,hg,mg⟩ := layerLeast_bounded z (h₄.1.1.mem h₄.2.2.2.2.2.1)
    h₄ (fun u => by
      obtainₛ S,hS := ⟪g ∈ u | KetLayerBad(ω,l,d,b,v,g)⟫ using J
      exact ⟨S,hS⟩)
  exact ⟨l,d,b,v,g,hg,ml,md,mb,mv,mg⟩

include z in
private theorem layerMinima_equal {p : M.Domain → Prop} {a b : M.Domain}
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (pa : p a) (pb : p b)
    (ma : ∀ x, M.mem x a → ¬ p x) (mb : ∀ x, M.mem x b → ¬ p x) : a = b := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) oa ob with e | ab | ba
  · exact e
  · exact (mb a ab pa).elim
  · exact (ma b ba pb).elim

theorem ketLeastLayerBad_unique {ω l d b v g L D B V G : M.Domain}
    (h : KetLeastLayerBad J ω l d b v g) (t : KetLeastLayerBad J ω L D B V G) :
    l = L ∧ d = D ∧ b = B ∧ v = V ∧ g = G := by
  obtain ⟨h,ml,md,mb,mv,mg⟩ := h
  obtain ⟨t,mL,mD,mB,mV,mG⟩ := t
  obtain rfl := layerMinima_equal z h.1.1 t.1.1 ⟨d,b,v,g,h⟩ ⟨D,B,V,G,t⟩ ml mL
  obtain rfl := layerMinima_equal z h.2.1 t.2.1 ⟨b,v,g,h⟩ ⟨B,V,G,t⟩ md mD
  obtain rfl := layerMinima_equal z h.2.2.1 t.2.2.1 ⟨v,g,h⟩ ⟨V,G,t⟩ mb mB
  obtain rfl := layerMinima_equal z h.2.2.2.1.1 t.2.2.2.1.1 ⟨g,h⟩ ⟨G,t⟩ mv mV
  exact ⟨rfl,rfl,rfl,rfl,layerMinima_equal z (h.1.1.mem h.2.2.2.2.2.1)
    (t.1.1.mem t.2.2.2.2.2.1) h t mg mG⟩

include z in
private theorem layer_pack_parameters (w : M.Domain) (xs : List M.Domain) :
    ∃ p, ∀ H, M.TransitiveSet H → M.mem p H → ∀ x ∈ xs, M.mem x H := by
  induction xs with
  | nil => exact ⟨w,fun _ _ _ _ h => by cases h⟩
  | cons x xs ih =>
    obtain ⟨p,hp⟩ := ih
    obtainₛ t,ht := ⟪{x,p}⟫
    refine ⟨t,fun H tr tH y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | h
    · exact tr t tH y ((ht y).mpr (.inl rfl))
    · exact hp H tr (tr t tH p ((ht p).mpr (.inr rfl))) y h

noncomputable abbrev ketLeastLayerBadFormula : Formula 1 6 :=
  ketLeastLayerBad_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2)
    (.bound 3) (.bound 4) (.bound 5)

private theorem ketLeastLayerBad_closed : ketLeastLayerBadFormula.FreeClosed :=
  ketLeastLayerBad_m_freeClosed kpair_convention_l (.bound 0) (.bound 1) (.bound 2)
    (.bound 3) (.bound 4) (.bound 5) rfl rfl rfl rfl rfl rfl

/-- Goldberg 4.8, no bad prescribed lower limit layer:
choose the least bad ordinal tuple, reflect its actual defining formula
and Ketonen rank-layer uniqueness at a higher rank, then restrict the
fixed self-map back to the specified lower rank. No assumption of a
parameter-fixing Berkeley embedding is made. -/
theorem ketonen_no_layer_bad {ω : M.Domain} (hw : M.IsOmega ω) :
    ¬ ∃ l d b v g, KetLayerBad J ω l d b v g := by
  intro bad
  obtain ⟨l,d,b,v,g,least⟩ := ketLeastLayerBad_exists z bad
  obtain ⟨rb,od,ob,lv,la,gl,V,L,layer,rank,LV,fail⟩ := least.1
  obtain ⟨ξ,oξ,_,test⟩ := uniform_reduced_wellfounded_test_bound z od
  let ps : List M.Domain := [l,d,b,v,g,V,L,ξ]
  obtain ⟨p,hp⟩ := layer_pack_parameters z ω ps
  let qs : Lr_formula := ⟨4,satFormula,by decide⟩
  let qm : Lr_formula := ⟨3,smemFormula,by decide⟩
  let qr : Lr_formula := ⟨2,rankFormula,by decide⟩
  let ql : Lr_formula := ⟨3,ketRankLayerFormula,by decide⟩
  let qb : Lr_formula := ⟨6,ketLeastLayerBadFormula,ketLeastLayerBad_closed⟩
  obtain ⟨β,H,hH,lim,pH,ref⟩ := ZF.lr_finite_l J z [qs,qm,qr,ql,qb] p
  have tr := v_transitive_l J hH
  have loc := hp H tr pH
  have lH : M.mem l H := loc l (by simp [ps])
  have dH : M.mem d H := loc d (by simp [ps])
  have bH : M.mem b H := loc b (by simp [ps])
  have vH : M.mem v H := loc v (by simp [ps])
  have gH : M.mem g H := loc g (by simp [ps])
  have VH : M.mem V H := loc V (by simp [ps])
  have LH : M.mem L H := loc L (by simp [ps])
  have ξH : M.mem ξ H := loc ξ (by simp [ps])
  have lβ := ZF.v_ordinal_height_l z hH rb.1 lH
  have mx : ∃ i, M.mem i l ∧ (ω = i ∨ M.mem ω i) ∧ (g = i ∨ M.mem g i) := by
    rcases rb.1.compare_eq_l z.1 rb.2.1 gl with eq | wg | gw
    · exact ⟨g,gl,.inl eq,.inl rfl⟩
    · exact ⟨g,gl,.inr wg,.inl rfl⟩
    · exact ⟨ω,rb.2.1,.inl rfl,.inr gw⟩
  obtain ⟨i,il,wi,gi⟩ := mx
  obtain ⟨c,R,e,k,k',src,map,ik,kl,crit,moved,ok,fixed⟩ := rb.2.2 i il β H lβ hH
  have wk := wi.elim (fun eq => eq.symm ▸ ik) (fun u => ok.transitive i ik ω u)
  have gk := gi.elim (fun eq => eq.symm ▸ ik) (fun u => ok.transitive i ik g u)
  have we := fixed ω wk
  obtain ⟨l',_,le⟩ := map.1.1.2.2 l lH
  obtain ⟨d',_,de⟩ := map.1.1.2.2 d dH
  obtain ⟨b',_,be⟩ := map.1.1.2.2 b bH
  obtain ⟨v',_,ve⟩ := map.1.1.2.2 v vH
  obtain ⟨g',_,ge⟩ := map.1.1.2.2 g gH
  let env (ll dd bb vv gg : M.Domain) : Env M 6 :=
    ⟨Fin.cases ω (Fin.cases ll (Fin.cases dd (Fin.cases bb (Fin.cases vv (fun _ => gg))))),fun _ => ω⟩
  have move := graph_reflected_transfer z hw tr src map ketLeastLayerBadFormula ketLeastLayerBad_closed (ref qb (by simp))
    (env l d b v g) (env l' d' b' v' g')
    (Fin.cases we (Fin.cases le (Fin.cases de (Fin.cases be (Fin.cases ve (fun _ => ge))))))
  rw [ketLeastLayerBad_sat_l J z.1,ketLeastLayerBad_sat_l J z.1] at move
  obtain ⟨el,ed,eb,ev,eg⟩ := ketLeastLayerBad_unique z least (move.mp least)
  have df : Rd_entry_d d d e := ed.symm ▸ de
  have bf : Rd_entry_d b b e := eb.symm ▸ be
  have vf : Rd_entry_d v v e := ev.symm ▸ ve
  obtain ⟨Lf,pointwise⟩ := ketonen_rank_layer_reflected_fixed z hw hH lim src map od df bf
    oξ ξH test layer LH (ref ql (by simp))
  obtain ⟨W,_,Ve⟩ := map.1.1.2.2 V VH
  have klim := critical_limit z hw tr src map ok ⟨ω,wk⟩ crit moved fixed
  have wV := ZF.v_ordinal_mem_l J z rank (lv.1.transitive l la ω rb.2.1)
  obtain ⟨c₀,c₁,R₀,R₁,j,hW,src₀,src₁,jmap,read⟩ := restrict_rank_of_reflected_satisfaction z hw
    hH lim src map crit klim wk fixed rank ⟨ω,wV⟩ vf Ve (ref qs (by simp)) (ref qm (by simp)) (ref qr (by simp))
  obtain rfl := ZF.v_unique_l J z hW rank
  obtain ⟨cc,rr⟩ := smem_unique_l J z.1 src₁ src₀
  subst c₁
  subst R₁
  have tv := v_transitive_l J rank
  have kV := ZF.v_ordinal_mem_l J z rank (lv.1.transitive l la k kl)
  exact fail ⟨c₀,R₀,j,k,k',src₀,jmap,gk,kl,(read k k').mpr ⟨kV,crit⟩,moved,ok,
    fun t ht => (read t t).mpr ⟨tv k kV t ht,fixed t ht⟩,(read L L).mpr ⟨LV,Lf⟩,
    fun U UL => (read U U).mpr ⟨tv L LV U UL,pointwise U UL⟩⟩

/-- Every prescribed sufficiently high limit rank admits a rank Berkeley
self-embedding fixing the actual set of ultrafilters at a single
Ketonen rank, and each member individually. Stronger than the
tail-closed form needed for the Scott bound. -/
theorem ketonen_layer_at_of_ordinary {ω lam δ a α γ V L : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (od : M.IsOrdinal δ) (oa : M.IsOrdinal a)
    (layer : KetRankLayer J δ a L) (lim : M.IsLimitOrdinal α)
    (la : M.mem lam α) (gl : M.mem γ lam) (rk : V_d J α V)
    (LV : M.mem L V) : KetLayerAt J ω lam γ V L := by
  apply Classical.byContradiction
  intro no
  exact ketonen_no_layer_bad z hw ⟨lam,δ,a,α,γ,rb,od,oa,lim,la,gl,V,L,layer,rk,LV,no⟩

/-- Proposition 4.8 in the tail-closed form used by the verified
Scott-type machinery for almost-extendibility. -/
theorem ketonen_rank_layer_tailClosed {ω lam δ a L : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (od : M.IsOrdinal δ) (oa : M.IsOrdinal a) (layer : KetRankLayer J δ a L) :
    TailClosedRankBerkeley J ω lam L := by
  obtain ⟨ζ,U,hU,_⟩ := ZF.v_cover_l J z L
  refine ⟨ζ,v_ordinal_l J hU,fun γ gl α V za la lim rk LV => ?_⟩
  obtain ⟨c,R,j,k,k',src,map,gk,kl,crit,moved,ok,fixed,Lfix,points⟩ :=
    ketonen_layer_at_of_ordinary z hw rb od oa layer lim la gl rk LV
  exact ⟨c,R,j,L,k,k',src,map,Lfix,fun x hx => ⟨x,hx,points x hx⟩,
    gk,kl,crit,moved,ok,fixed⟩

#print axioms ketLeastLayerBad_exists
#print axioms ketonen_no_layer_bad
#print axioms ketonen_rank_layer_tailClosed
end Goldberg.Internal
