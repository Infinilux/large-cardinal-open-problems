import WOAMAntichain
import YesMetaZFC.SetTheory.Card.CountablePair
import YesMetaZFC.SetTheory.Card.Arithmetic.Equinumerosity

/-! Actual countable-union theorem under WOAM. Instead of selecting
real codes for each well-order, we well-order the full space of
possible injection graphs after showing the union is well-orderable. -/
namespace BanerjeeGopaulsingh
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
open HuMaoShen
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate ExceptionSide_d / exceptionside_m (ω B z E) in M using I :=
  ⟪Finite_d(ω,E) ∧ ((∀ a, a∈E ↔ a∈B ∧ z∈a) ∨ (∀ a, a∈E ↔ a∈B ∧ z∉a))⟫

theorem exception_side_exists {ω B z : M.Domain} (hB : Amorphous_d Z ω B) :
    ∃ E, ExceptionSide_d Z ω B z E := by
  obtainₛ E,hE := ⟪a∈B | z∈a⟫
  rcases finite_or_cofinite Z hB (show M.MemberSubset E B from fun x hx => ((hE x).mp hx).1) with hEf|⟨D,hD,hDf⟩
  · exact ⟨E,hEf,Or.inl hE⟩
  · exact ⟨D,hDf,Or.inr (fun x => (hD x).trans
      ⟨fun ⟨hx,h⟩ => ⟨hx,fun h' => h ((hE x).mpr ⟨hx,h'⟩)⟩,
        fun ⟨hx,h⟩ => ⟨hx,fun h' => h ((hE x).mp h').2⟩⟩)⟩

theorem exception_side_unique {ω B z E E' : M.Domain} (hw : M.IsOmega ω) (hB : Amorphous_d Z ω B)
    (he : ExceptionSide_d Z ω B z E) (he' : ExceptionSide_d Z ω B z E') : E=E' := by
  classical
  rcases he with ⟨hf,he|he⟩ <;> rcases he' with ⟨hf',he'|he'⟩
  · exact Z.1.eq_of_same_members E E' (fun x => (he x).trans (he' x).symm)
  · exact False.elim (hB.1 (union_finite Z hw hf hf' (show UnionEq_d E E' B from fun x => ⟨
      fun hx => if h : M.mem z x then Or.inl ((he x).mpr ⟨hx,h⟩) else Or.inr ((he' x).mpr ⟨hx,h⟩),
      fun h => h.elim (fun h => ((he x).mp h).1) (fun h => ((he' x).mp h).1)⟩)))
  · exact False.elim (hB.1 (union_finite Z hw hf hf' (show UnionEq_d E E' B from fun x => ⟨
      fun hx => if h : M.mem z x then Or.inr ((he' x).mpr ⟨hx,h⟩) else Or.inl ((he x).mpr ⟨hx,h⟩),
      fun h => h.elim (fun h => ((he x).mp h).1) (fun h => ((he' x).mp h).1)⟩)))
  · exact Z.1.eq_of_same_members E E' (fun x => (he x).trans (he' x).symm)

theorem exception_side_sub {ω B z E : M.Domain} (h : ExceptionSide_d Z ω B z E) : M.MemberSubset E B :=
  fun a ha => h.2.elim (fun h => ((h a).mp ha).1) (fun h => ((h a).mp ha).1)

/-- The full power set of any well-orderable carrier has no amorphous
subset. Coordinate-wise membership has a unique finite exceptional side;
their well-orderable family has finite union. -/
theorem no_amorphous_in_wellorderable_power {ω X P B : M.Domain}
    (hw : M.IsOmega ω) (hX : WellOrderable_d Z X) (hP : M.IsPowerSetOf P X)
    (hBP : M.MemberSubset B P) (hB : Amorphous_d Z ω B) : False := by
  obtain ⟨κ,hκ,hXκ⟩ := hX
  obtainₛ Q,hQ := ⟪𝒫(B)⟫
  obtainₛ F,hF := ⟪E∈Q | ∃ z∈X, ExceptionSide_d(ω,B,z,E)⟫ using I
  obtainₛ g,hg,hread := ⟪z∈X ↦ E∈F | ExceptionSide_d(ω,B,z,E)⟫ using I
  case total => exact fun z _ => exception_side_exists Z (z:=z) hB
  case unique => exact fun _ _ _ _ h h' => exception_side_unique Z hw hB h h'
  case bound => exact fun z E hz h => (hF E).mpr ⟨(hQ E).mpr (exception_side_sub Z h),z,hz,h⟩
  have onto : M.IsSetSurjectiveOnto I g X F := fun E hE => by
    obtain ⟨_,z,hz,h⟩ := (hF E).mp hE
    exact ⟨z,hz,(hread z E).mpr ⟨hz,h⟩⟩
  have hFκ := ZF.ordinal_image_bound_l I Z hκ hXκ hg onto
  obtainₛ U,hU := ⟪⋃F⟫
  have hUf := wellorderable_finite_union Z hw hB hκ hFκ
    (fun E hE => by
      obtain ⟨_,z,hz,h⟩ := (hF E).mp hE
      exact ⟨exception_side_sub Z h,h.1⟩) U hU
  obtain ⟨a,ha,haU⟩ : ∃ a, M.mem a B ∧ ¬ M.mem a U := by
    apply Classical.byContradiction
    intro no
    exact hB.1 (ZF.finite_subset_l I Z hUf (fun x hx => Classical.byContradiction (fun h => no ⟨x,hx,h⟩)))
  have same b (hb : M.mem b B) (hbU : ¬ M.mem b U) : b=a := by
    apply Z.1.eq_of_same_members b a
    intro z
    have both (hz : M.mem z X) : M.mem z b ↔ M.mem z a := by
      obtain ⟨E,hEF,hzE⟩ := hg.2.2 z hz
      have ex := ((hread z E).mp hzE).2
      have haE : ¬ M.mem a E := fun h => haU ((hU a).mpr ⟨E,hEF,h⟩)
      have hbE : ¬ M.mem b E := fun h => hbU ((hU b).mpr ⟨E,hEF,h⟩)
      rcases ex.2 with h|h
      · exact ⟨fun hz => False.elim (hbE ((h b).mpr ⟨hb,hz⟩)),fun hz => False.elim (haE ((h a).mpr ⟨ha,hz⟩))⟩
      · exact ⟨fun _ => Classical.byContradiction (fun hz => haE ((h a).mpr ⟨ha,hz⟩)),
        fun _ => Classical.byContradiction (fun hz => hbE ((h b).mpr ⟨hb,hz⟩))⟩
    exact ⟨fun hz => (both ((hP b).mp (hBP b hb) z hz)).mp hz,
      fun hz => (both ((hP a).mp (hBP a ha) z hz)).mpr hz⟩
  obtainₛ U',hU' := ⟪U ∪ {a}⟫
  have hU'f := ZF.finite_insert_l I Z hw hUf hU'
  have sub : M.MemberSubset B U' := fun b hb => by
    classical
    by_cases h : M.mem b U
    · exact (hU' b).mpr (Or.inl h)
    · exact (hU' b).mpr (Or.inr (same b hb h))
  exact hB.1 (ZF.finite_subset_l I Z hU'f sub)

theorem woam_power_wellorderable {ω X P : M.Domain}
    (hw : M.IsOmega ω) (hwoam : WOAM_d Z ω) (hX : WellOrderable_d Z X)
    (hP : M.IsPowerSetOf P X) : WellOrderable_d Z P := by
  rcases hwoam P with h|⟨B,hBP,hB⟩
  · exact h
  · exact False.elim (no_amorphous_in_wellorderable_power Z hw hX hP hBP hB)

theorem woam_countable_union_wellorderable {ω F U : M.Domain}
    (hw : M.IsOmega ω) (hwoam : WOAM_d Z ω) (hF : M.CardinalLessOrEqual I F ω)
    (hU : M.IsUnionOf U F) (hc : ∀ T, M.mem T F → M.CardinalLessOrEqual I T ω) :
    WellOrderable_d Z U := by
  rcases hwoam U with h|⟨B,hBU,hB⟩
  · exact h
  · obtainₛ Q,hQ := ⟪𝒫(B)⟫
    obtainₛ G,hG := ⟪E∈Q | ∃ T∈F, ∀ x, x∈E ↔ x∈B ∧ x∈T⟫ using I
    obtainₛ g,hg,hread := ⟪T∈F ↦ E∈G | ∀ x, x∈E ↔ x∈B ∧ x∈T⟫ using I
    case total =>
      intro T hT
      obtainₛ E,hE := ⟪x∈B | x∈T⟫
      exact ⟨E,hE⟩
    case unique => exact fun _ _ E E' h h' => Z.1.eq_of_same_members E E' (fun x => (h x).trans (h' x).symm)
    case bound => exact fun T E hT hE => (hG E).mpr ⟨(hQ E).mpr (fun x hx => ((hE x).mp hx).1),T,hT,hE⟩
    have onto : M.IsSetSurjectiveOnto I g F G := fun E hE => by
      obtain ⟨_,T,hT,h⟩ := (hG E).mp hE
      exact ⟨T,hT,(hread T E).mpr ⟨hT,h⟩⟩
    have hGω := ZF.ordinal_image_bound_l I Z (hw.isOrdinal (ZF.modelsKP Z)) hF hg onto
    have hGfin : ∀ E, M.mem E G → M.MemberSubset E B ∧ Finite_d I ω E := by
      intro E hE
      obtain ⟨_,T,hT,h⟩ := (hG E).mp hE
      have hEB : M.MemberSubset E B := fun x hx => ((h x).mp hx).1
      obtain ⟨i,hi⟩ := ZF.exists_inclusionInjection Z I (show M.MemberSubset E T from fun x hx => ((h x).mp hx).2)
      obtain ⟨j,hj⟩ := hc T hT
      exact ⟨hEB,amorphous_countable_finite Z hw hB hEB (ZF.exists_compositionInjection Z I hi hj)⟩
    have hBG : M.IsUnionOf B G := by
      intro x
      constructor
      · intro hx
        obtain ⟨T,hT,hxT⟩ := (hU x).mp (hBU x hx)
        obtain ⟨E,hE,hTE⟩ := hg.2.2 T hT
        exact ⟨E,hE,(((hread T E).mp hTE).2 x).mpr ⟨hx,hxT⟩⟩
      · rintro ⟨E,hE,hx⟩
        exact (hGfin E hE).1 x hx
    exact False.elim (hB.1 (wellorderable_finite_union Z hw hB (hw.isOrdinal (ZF.modelsKP Z)) hGω hGfin B hBG))

theorem wellorderable_product_omega {ω U W : M.Domain} (hw : M.IsOmega ω)
    (hU : WellOrderable_d Z U) (hW : M.IsCartesianProduct I W U ω) : WellOrderable_d Z W := by
  obtain ⟨κ,hκ,i,hi⟩ := hU
  have hω := hw.isOrdinal (ZF.modelsKP Z)
  obtainₛ P,hP := ⟪κ × ω⟫ using I
  obtain ⟨j,hj⟩ := ZF.exists_identityBijection Z I ω
  obtain ⟨g,hg⟩ := ZF.exists_cartesianProductInjection Z I hW hP hi hj.1
  obtain ⟨α,hα,_⟩ := ZF.ordinalMultiplication_existsUnique Z I κ hω
  obtain ⟨k,hk⟩ := ZF.equinumerous_cartesianProduct_ordinalMultiplication Z I hκ hω hP hα
  exact ⟨α,ZF.ordinalMultiplication_isOrdinal Z I hκ hω hα,ZF.exists_compositionInjection Z I hg hk.1⟩


set_predicate LeastGraph_d / leastgraph_m (ω κ P j T g) in M using I :=
  ⟪g∈P ∧ Formula.satisfies_isInjectionFromTo_iff(g,T,ω) ∧ ∃ k∈κ,
    Formula.satisfies_orderedPairMem_iff(g,k,j) ∧
    ∀ g'∈P, Formula.satisfies_isInjectionFromTo_iff(g',T,ω) →
      ∀ l, Formula.satisfies_orderedPairMem_iff(g',l,j) → l∉k⟫

theorem least_graph_unique {ω κ P j T g g' : M.Domain}
    (hκ : M.IsOrdinal κ) (hj : M.IsSetInjectionFromTo I j P κ)
    (hg : LeastGraph_d Z ω κ P j T g) (hg' : LeastGraph_d Z ω κ P j T g') : g=g' := by
  obtain ⟨hgP,hginj,k,hk,hgk,hmin⟩ := hg
  obtain ⟨hg'P,hg'inj,l,hl,hg'l,hmin'⟩ := hg'
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (hκ.mem hk) (hκ.mem hl) with e|h|h
  · exact hj.2 g g' k hgk (e.symm ▸ hg'l)
  · exact False.elim (hmin' g hgP hginj k hgk h)
  · exact False.elim (hmin g' hg'P hg'inj l hg'l h)

theorem least_graph_exists {ω κ U W P j T : M.Domain}
    (hκ : M.IsOrdinal κ) (hW : M.IsCartesianProduct I W U ω)
    (hP : M.IsPowerSetOf P W) (hj : M.IsSetInjectionFromTo I j P κ)
    (hTU : M.MemberSubset T U) (hT : M.CardinalLessOrEqual I T ω) :
    ∃ g, LeastGraph_d Z ω κ P j T g := by
  obtain ⟨f,hf⟩ := hT
  have hfP : M.mem f P := (hP f).mpr (by
    intro p hp
    obtain ⟨x,y,hpcode⟩ := hf.1.1.1 p hp
    have hxy : M.PairMember I x y f := ⟨p,hpcode,hp⟩
    exact (hW p).mpr ⟨x,hTU x (hf.1.input_mem_of_pairMember hxy),y,hf.1.output_mem_of_pairMember hxy,hpcode⟩)
  obtain ⟨k,hk,hfk⟩ := hj.1.2.2 f hfP
  obtainₛ L,hL := ⟪l∈κ | ∃ g∈P, Formula.satisfies_isInjectionFromTo_iff(g,T,ω) ∧
    Formula.satisfies_orderedPairMem_iff(g,l,j)⟫ using I
  obtain ⟨l,hl,hmin⟩ := hκ.least_eq_l Z.1 (fun x hx => ((hL x).mp hx).1)
    ⟨k,(hL k).mpr ⟨hk,f,hfP,hf,hfk⟩⟩
  obtain ⟨hlκ,g,hgP,hg,hgl⟩ := (hL l).mp hl
  refine ⟨g,hgP,hg,l,hlκ,hgl,?_⟩
  intro g' hg' hginj m hg'm hm
  have hmκ := hj.1.output_mem_of_pairMember hg'm
  rcases hmin m ((hL m).mpr ⟨hmκ,g',hg',hginj,hg'm⟩) with eq|h
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) l (eq.symm ▸ hm)
  · exact hκ.wellOrder.linear.irrefl l hlκ (hκ.wellOrder.linear.trans l hlκ m hmκ l hlκ h hm)

set_predicate CoverIndex_d / coverindex_m (ω F e x n) in M using I :=
  ⟪n∈ω ∧ (∃ T∈F, Formula.satisfies_orderedPairMem_iff(T,n,e) ∧ x∈T) ∧
    ∀ k∈n, ¬ ∃ T∈F, Formula.satisfies_orderedPairMem_iff(T,k,e) ∧ x∈T⟫

theorem cover_index_unique {ω F e x n m : M.Domain} (hw : M.IsOmega ω)
    (hn : CoverIndex_d Z ω F e x n) (hm : CoverIndex_d Z ω F e x m) : n=m := by
  have o := hw.isOrdinal (ZF.modelsKP Z)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (o.mem hn.1) (o.mem hm.1) with e|h|h
  · exact e
  · exact False.elim (hm.2.2 n h hn.2.1)
  · exact False.elim (hn.2.2 m h hm.2.1)

theorem cover_index_exists {ω F U e x : M.Domain} (hw : M.IsOmega ω)
    (hU : M.IsUnionOf U F) (he : M.IsSetInjectionFromTo I e F ω) (hx : M.mem x U) :
    ∃ n, CoverIndex_d Z ω F e x n := by
  obtain ⟨T,hT,hxT⟩ := (hU x).mp hx
  obtain ⟨n,hn,hnT⟩ := he.1.2.2 T hT
  obtainₛ L,hL := ⟪i∈ω | ∃ T∈F, Formula.satisfies_orderedPairMem_iff(T,i,e) ∧ x∈T⟫ using I
  have o := hw.isOrdinal (ZF.modelsKP Z)
  obtain ⟨l,hl,hmin⟩ := o.least_eq_l Z.1 (fun k hk => ((hL k).mp hk).1)
    ⟨n,(hL n).mpr ⟨hn,T,hT,hnT,hxT⟩⟩
  obtain ⟨hlω,hlex⟩ := (hL l).mp hl
  refine ⟨l,hlω,hlex,?_⟩
  intro k hk h
  have hkω := o.transitive l hlω k hk
  rcases hmin k ((hL k).mpr ⟨hkω,h⟩) with eq|h
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) l (eq.symm ▸ hk)
  · exact o.wellOrder.linear.irrefl l hlω (o.wellOrder.linear.trans l hlω k hkω l hlω h hk)

set_predicate CountableUnionLabel_d / countableunionlabel_m (r e g x p) in M using I :=
  ⟪∃ n k T i, kpair_sat_l(p,n,k) ∧ Formula.satisfies_orderedPairMem_iff(x,n,r) ∧
    Formula.satisfies_orderedPairMem_iff(T,n,e) ∧ Formula.satisfies_orderedPairMem_iff(T,i,g) ∧
    Formula.satisfies_orderedPairMem_iff(x,k,i)⟫

/-- WOAM implies the actual countable-union theorem in arbitrary ZF.
Once U is well-orderable, P(U×ω) is well-orderable. The least injection
graph in this set canonically chooses each countable-member enumeration. -/
theorem woam_countable_union {ω F U : M.Domain}
    (hw : M.IsOmega ω) (hwoam : WOAM_d Z ω) (hF : M.CardinalLessOrEqual I F ω)
    (hU : M.IsUnionOf U F) (hc : ∀ T, M.mem T F → M.CardinalLessOrEqual I T ω) :
    M.CardinalLessOrEqual I U ω := by
  have hUwo := woam_countable_union_wellorderable Z hw hwoam hF hU hc
  obtainₛ W,hW := ⟪U × ω⟫ using I
  obtainₛ P,hP := ⟪𝒫(W)⟫
  have hWwo := wellorderable_product_omega Z hw hUwo hW
  obtain ⟨κ,hκ,j,hj⟩ := woam_power_wellorderable Z hw hwoam hWwo hP
  have ex T (hT : M.mem T F) : ∃ g, LeastGraph_d Z ω κ P j T g :=
    least_graph_exists Z hκ hW hP hj (fun x hx => (hU x).mpr ⟨T,hT,hx⟩) (hc T hT)
  obtainₛ g,hg,hgr := ⟪T∈F ↦ i∈P | LeastGraph_d(ω,κ,P,j,T,i)⟫ using I
  case unique => exact fun _ _ _ _ h h' => least_graph_unique Z hκ hj h h'
  case bound => exact fun _ _ _ h => h.1
  obtain ⟨e,he⟩ := hF
  obtainₛ r,hr,hrr := ⟪x∈U ↦ n∈ω | CoverIndex_d(ω,F,e,x,n)⟫ using I
  case total => exact fun x hx => cover_index_exists Z hw hU he hx
  case unique => exact fun _ _ _ _ h h' => cover_index_unique Z hw h h'
  case bound => exact fun _ _ _ h => h.1
  obtainₛ P₂,hP₂ := ⟪ω × ω⟫ using I
  obtainₛ v,hv,hvr := ⟪x∈U ↦ p∈P₂ | CountableUnionLabel_d(r,e,g,x,p)⟫ using I
  case total =>
    intro x hx
    obtain ⟨n,hn,hxn⟩ := hr.2.2 x hx
    obtain ⟨_,_,⟨T,hT,heT,hxT⟩,_⟩ := (hrr x n).mp hxn
    obtain ⟨i,hi,hTi⟩ := hg.2.2 T hT
    have hInj := ((hgr T i).mp hTi).2.2.1
    obtain ⟨k,hk,hxk⟩ := hInj.1.2.2 x hxT
    obtain ⟨p,hp⟩ := I.total n k
    exact ⟨p,n,k,T,i,hp,hxn,heT,hTi,hxk⟩
  case unique =>
    intro x _ p q hp hq
    obtain ⟨n,k,T,i,hp,hxn,hTn,hTi,hxk⟩ := hp
    obtain ⟨n',k',T',i',hq,hxn',hT'n',hT'i',hxk'⟩ := hq
    have en := hr.1.2 x n n' hxn hxn'
    subst n'
    have eT := he.2 T T' n hTn hT'n'
    subst T'
    have ei := hg.1.2 T i i' hTi hT'i'
    subst i'
    have hInj := ((hgr T i).mp hTi).2.2.1
    have ek := hInj.1.1.2 x k k' hxk hxk'
    subst k'
    exact I.unique hp hq
  case bound =>
    intro x p hx h
    obtain ⟨n,k,T,i,hp,hxn,hTn,hTi,hxk⟩ := h
    exact (hP₂ p).mpr ⟨n,hr.output_mem_of_pairMember hxn,k,
      ((hgr T i).mp hTi).2.2.1.1.output_mem_of_pairMember hxk,hp⟩
  have vinj : M.IsSetInjectionFromTo I v U P₂ := ⟨hv,fun x y p hx hy => by
    obtain ⟨_,n,k,T,i,hp,hxn,hTn,hTi,hxk⟩ := (hvr x p).mp hx
    obtain ⟨_,n',k',T',i',hp',hyn',hT'n',hT'i',hyk'⟩ := (hvr y p).mp hy
    obtain ⟨rfl,rfl⟩ := I.injective hp hp'
    have eT := he.2 T T' n hTn hT'n'
    subst T'
    have ei := hg.1.2 T i i' hTi hT'i'
    subst i'
    exact ((hgr T i).mp hTi).2.2.1.2 x y k hxk hyk'⟩
  obtain ⟨idw,hidw⟩ := ZF.exists_identityBijection Z I ω
  obtain ⟨f,hf⟩ := ZF.countable_product_l I Z hw ⟨idw,hidw.1⟩ ⟨idw,hidw.1⟩ hP₂
  exact ZF.exists_compositionInjection Z I vinj hf

#print axioms woam_countable_union
end BanerjeeGopaulsingh
