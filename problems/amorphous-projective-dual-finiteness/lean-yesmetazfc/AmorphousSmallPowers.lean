import AmorphousSquareConclusion

/-! Actual function-space powers of internal ordinals one and two are
equinumerous with X and its Cartesian square, respectively. Dual
Dedekind infinitude is transferred by conjugating the witnessing
surjection through an actual internal bijection. -/
namespace HuMaoShen
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

theorem ddi_of_bijection {X Y e : M.Domain}
    (he : M.IsSetBijectionFromTo I e X Y) (h : DuallyDedekindInfinite_d Z X) :
    DuallyDedekindInfinite_d Z Y := by
  obtain ⟨f,hf,honto,hninj⟩ := h
  obtain ⟨r,hr,hrread⟩ := ZF.exists_inverseBijectionWithPairs Z I he
  obtain ⟨u,hu,huread⟩ := ZF.exists_compositionFunction Z I hr.1.1 hf
  obtain ⟨g,hg,hgread⟩ := ZF.exists_compositionFunction Z I hu he.1.1
  refine ⟨g,hg,?_,?_⟩
  · intro y hy
    obtain ⟨b,hb,hby⟩ := he.2 y hy
    obtain ⟨a,ha,hab⟩ := honto b hb
    obtain ⟨x,hx,hxa⟩ := hr.2 a ha
    exact ⟨x,hx,(hgread x y).mpr ⟨hx,b,(huread x b).mpr ⟨hx,a,hxa,hab⟩,hby⟩⟩
  · intro hinj
    apply hninj
    intro a a' b hab ha'b
    have ha := hf.input_mem_of_pairMember hab
    have ha' := hf.input_mem_of_pairMember ha'b
    have hb := hf.output_mem_of_pairMember hab
    obtain ⟨x,hx,hax⟩ := he.1.1.2.2 a ha
    obtain ⟨x',hx',ha'x'⟩ := he.1.1.2.2 a' ha'
    obtain ⟨y,_,hby⟩ := he.1.1.2.2 b hb
    have hxa := (hrread x a).mpr hax
    have hx'a' := (hrread x' a').mpr ha'x'
    have hxy := (hgread x y).mpr ⟨hx,b,(huread x b).mpr ⟨hx,a,hxa,hab⟩,hby⟩
    have hx'y := (hgread x' y).mpr ⟨hx',b,(huread x' b).mpr ⟨hx',a',hx'a',ha'b⟩,hby⟩
    exact he.1.2 a a' x hax ((hinj x x' y hxy hx'y).symm ▸ ha'x')

theorem ddi_bijection_iff {X Y e : M.Domain}
    (he : M.IsSetBijectionFromTo I e X Y) :
    DuallyDedekindInfinite_d Z X ↔ DuallyDedekindInfinite_d Z Y := by
  obtain ⟨r,hr⟩ := ZF.exists_inverseBijection Z I he
  exact ⟨ddi_of_bijection Z he,ddi_of_bijection Z hr⟩

/-- Function space over a literal singleton is bijective with the target. -/
theorem singleton_function_space_bijection {X F n z : M.Domain}
    (hn : ∀ i, M.mem i n ↔ i=z) (hF : M.IsFunctionSpace I F n X) :
    ∃ e, M.IsSetBijectionFromTo I e F X := by
  have hz := (hn z).mpr rfl
  obtainₛ e,he,read := ⟪f∈F ↦ a∈X | Formula.satisfies_orderedPairMem_iff(z,a,f)⟫ using I
  case total =>
    intro f hf
    obtain ⟨a,_,hza⟩ := ((hF f).mp hf).2.2 z hz
    exact ⟨a,hza⟩
  case unique =>
    intro f hf a b ha hb
    exact ((hF f).mp hf).1.2 z a b ha hb
  case bound =>
    intro f a hf hza
    exact ((hF f).mp hf).output_mem_of_pairMember hza
  refine ⟨e,⟨he,?_⟩,?_⟩
  · intro f g a hfa hga
    obtain ⟨hf,hfa⟩ := (read f a).mp hfa
    obtain ⟨hg,hga⟩ := (read g a).mp hga
    have hf := (hF f).mp hf
    have hg := (hF g).mp hg
    apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 hf.1.1 hg.1.1
    intro i b
    constructor
    · intro hib
      have eq := (hn i).mp (hf.input_mem_of_pairMember hib)
      subst i
      exact hf.1.2 z a b hfa hib ▸ hga
    · intro hib
      have eq := (hn i).mp (hg.input_mem_of_pairMember hib)
      subst i
      exact hg.1.2 z a b hga hib ▸ hfa
  · intro a ha
    obtain ⟨f,hf,hfr⟩ := ZF.exists_constantFunction Z I (source:=n) ha
    have hfF := (hF f).mpr hf
    exact ⟨f,hfF,(read f a).mpr ⟨hfF,(hfr z a).mpr ⟨hz,rfl⟩⟩⟩

set_predicate TwoFunctionValue_d / twofunctionvalue_m (z o a b i x) in M using Z.1 :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(i,z) ∧ Formula.satisfies_extensionalEq_iff_eq(x,a)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(i,o) ∧ Formula.satisfies_extensionalEq_iff_eq(x,b))⟫

set_predicate PairFunctionValue_d / pairfunctionvalue_m (z o f p) in M using I :=
  ⟪∃ a b, Formula.satisfies_orderedPairMem_iff(z,a,f) ∧
    Formula.satisfies_orderedPairMem_iff(o,b,f) ∧ kpair_sat_l(p,a,b)⟫

/-- The actual two-coordinate function space is bijective with the actual
Cartesian square, with the two distinct domain points ordered. -/
theorem two_function_space_bijection {X F n z o Y : M.Domain}
    (hne : z≠o) (hn : ∀ i, M.mem i n ↔ i=z ∨ i=o)
    (hF : M.IsFunctionSpace I F n X) (hY : M.IsCartesianProduct I Y X X) :
    ∃ e, M.IsSetBijectionFromTo I e F Y := by
  have hz := (hn z).mpr (Or.inl rfl)
  have ho := (hn o).mpr (Or.inr rfl)
  obtainₛ e,he,read := ⟪f∈F ↦ p∈Y | PairFunctionValue_d(z,o,f,p)⟫ using I
  case total =>
    intro f hf
    obtain ⟨a,_,hza⟩ := ((hF f).mp hf).2.2 z hz
    obtain ⟨b,_,hob⟩ := ((hF f).mp hf).2.2 o ho
    obtain ⟨p,hp⟩ := I.total a b
    exact ⟨p,a,b,hza,hob,hp⟩
  case unique =>
    intro f hf p q hp hq
    obtain ⟨a,b,ha,hb,hp⟩ := hp
    obtain ⟨a',b',ha',hb',hq⟩ := hq
    have ea := ((hF f).mp hf).1.2 z a a' ha ha'
    have eb := ((hF f).mp hf).1.2 o b b' hb hb'
    subst a'; subst b'
    exact I.unique hp hq
  case bound =>
    intro f p hf hp
    obtain ⟨a,b,ha,hb,hp⟩ := hp
    exact (hY p).mpr ⟨a,((hF f).mp hf).output_mem_of_pairMember ha,b,((hF f).mp hf).output_mem_of_pairMember hb,hp⟩
  refine ⟨e,⟨he,?_⟩,?_⟩
  · intro f g p hfp hgp
    obtain ⟨hf,a,b,hfa,hfb,hp⟩ := (read f p).mp hfp
    obtain ⟨hg,a',b',hga,hgb,hp'⟩ := (read g p).mp hgp
    obtain ⟨rfl,rfl⟩ := I.injective hp hp'
    have hf := (hF f).mp hf
    have hg := (hF g).mp hg
    apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 hf.1.1 hg.1.1
    intro i x
    constructor
    · intro hix
      rcases (hn i).mp (hf.input_mem_of_pairMember hix) with rfl|rfl
      · exact hf.1.2 i a x hfa hix ▸ hga
      · exact hf.1.2 i b x hfb hix ▸ hgb
    · intro hix
      rcases (hn i).mp (hg.input_mem_of_pairMember hix) with rfl|rfl
      · exact hg.1.2 i a x hga hix ▸ hfa
      · exact hg.1.2 i b x hgb hix ▸ hfb
  · intro p hp
    obtain ⟨a,ha,b,hb,hcode⟩ := (hY p).mp hp
    obtainₛ f,hf,fr := ⟪i∈n ↦ x∈X | TwoFunctionValue_d(z,o,a,b,i,x)⟫
    case total =>
      intro i hi
      rcases (hn i).mp hi with rfl|rfl
      · exact ⟨a,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨b,Or.inr ⟨rfl,rfl⟩⟩
    case unique =>
      intro i _ x y hx hy
      rcases hx with ⟨hi,hx⟩ | ⟨hi,hx⟩ <;> rcases hy with ⟨hi',hy⟩ | ⟨hi',hy⟩
      · exact hx.trans hy.symm
      · exact (hne (hi.symm.trans hi')).elim
      · exact (hne (hi'.symm.trans hi)).elim
      · exact hx.trans hy.symm
    case bound =>
      intro i x _ hx
      exact hx.elim (fun h => h.2.symm ▸ ha) (fun h => h.2.symm ▸ hb)
    have hfF := (hF f).mpr hf
    exact ⟨f,hfF,(read f p).mpr ⟨hfF,a,b,(fr z a).mpr ⟨hz,Or.inl ⟨rfl,rfl⟩⟩,
      (fr o b).mpr ⟨ho,Or.inr ⟨rfl,rfl⟩⟩,hcode⟩⟩

end HuMaoShen

#print axioms HuMaoShen.ddi_bijection_iff
#print axioms HuMaoShen.singleton_function_space_bijection
#print axioms HuMaoShen.two_function_space_bijection
