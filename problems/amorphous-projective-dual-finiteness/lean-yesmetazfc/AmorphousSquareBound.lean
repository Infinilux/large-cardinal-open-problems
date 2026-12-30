import AmorphousSquareOrbit

/-! Compress each of the two coordinates with the same finite label set;
the actual Cartesian square of the code carrier is again finite. -/
namespace HuMaoShen
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

/-- Finite-part supports and label fibre invariance imply an actual
injection on any specified family of subsets of A, even without its
being a single orbit. -/
theorem family_injects_label_code {ω A R C B q K Q Y zero one : M.Domain}
    (hw : M.IsOmega ω) (ha : Amorphous_d Z ω A)
    (hq : M.IsSetFunctionFromTo I q C B)
    (hzero : M.mem zero K) (hone : M.mem one K) (hne : zero ≠ one)
    (hQ : M.IsPowerSetOf Q B) (hY : M.IsCartesianProduct I Y K Q)
    (subV : ∀ V, M.mem V R → M.MemberSubset V A)
    (support : ∀ V W, M.mem V R → FinitePart_d Z ω A V W → M.MemberSubset W C)
    (invariant : ∀ V, M.mem V R → ∀ W, FinitePart_d Z ω A V W →
      ∀ x y b, M.PairMember I x b q → M.PairMember I y b q → (M.mem x W ↔ M.mem y W)) :
    M.CardinalLessOrEqual I R Y := by
  obtainₛ g,hg,reads := ⟪V ∈ R ↦ p ∈ Y | OutputEncoding_d(ω,A,q,zero,one,V,p)⟫ using I
  case total =>
    intro V hV
    obtain ⟨W,hW⟩ := finitePart_exists Z ha (subV V hV)
    obtainₛ E,hE := ⟪b ∈ B | ∃ x ∈ W, ⟨x,b⟩[_] ∈ q⟫ using I
    have image : LabelImage_d Z q W E := fun b => (hE b).trans
      ⟨And.right,fun h => ⟨h.elim fun x hx => hq.output_mem_of_pairMember hx.2,h⟩⟩
    by_cases hfin : Finite_d I ω V
    · obtain ⟨p,hp⟩ := I.total zero E
      exact ⟨p,W,E,zero,hW,image,Or.inl ⟨rfl,hfin⟩,hp⟩
    · obtain ⟨p,hp⟩ := I.total one E
      exact ⟨p,W,E,one,hW,image,Or.inr ⟨rfl,hfin⟩,hp⟩
  case unique =>
    intro V hV p p' hp hp'
    obtain ⟨W,E,i,hW,hE,hi,hp⟩ := hp
    obtain ⟨W',E',j,hW',hE',hj,hp'⟩ := hp'
    have wEq := finitePart_unique Z hw ha (subV V hV) hW hW'
    subst W'
    have eEq := Z.1.eq_of_same_members E E' (fun b => (hE b).trans (hE' b).symm)
    subst E'
    have ij : i = j := by
      rcases hi with ⟨hi,hf⟩ | ⟨hi,hf⟩ <;> rcases hj with ⟨hj,hf'⟩ | ⟨hj,hf'⟩
      · exact hi.trans hj.symm
      · exact (hf' hf).elim
      · exact (hf hf').elim
      · exact hi.trans hj.symm
    subst j
    exact I.unique hp hp'
  case bound =>
    intro V p hV hp
    obtain ⟨W,E,i,hW,hE,hi,hp⟩ := hp
    have hiK : M.mem i K := hi.elim (fun h => h.1.symm ▸ hzero) (fun h => h.1.symm ▸ hone)
    have hEB : M.MemberSubset E B := fun b hb => ((hE b).mp hb).elim fun x hx => hq.output_mem_of_pairMember hx.2
    exact (hY p).mpr ⟨i,hiK,E,(hQ E).mpr hEB,hp⟩
  refine ⟨g,hg,?_⟩
  intro V V' p hVp hV'p
  obtain ⟨hV,W,E,i,hW,hE,hi,hcode⟩ := (reads V p).mp hVp
  obtain ⟨hV',W',E',j,hW',hE',hj,hcode'⟩ := (reads V' p).mp hV'p
  obtain ⟨rfl,rfl⟩ := I.injective hcode hcode'
  have inc (V₁ V₂ W₁ W₂ : M.Domain) (hv₁ : M.mem V₁ R) (hv₂ : M.mem V₂ R)
      (hw₁ : FinitePart_d Z ω A V₁ W₁) (hw₂ : FinitePart_d Z ω A V₂ W₂)
      (he₁ : LabelImage_d Z q W₁ E) (he₂ : LabelImage_d Z q W₂ E) :
      M.MemberSubset W₁ W₂ := by
    intro x hx
    obtain ⟨b,hb,hxb⟩ := hq.2.2 x (support V₁ W₁ hv₁ hw₁ x hx)
    obtain ⟨y,hy,hyb⟩ := (he₂ b).mp ((he₁ b).mpr ⟨x,hx,hxb⟩)
    exact (invariant V₂ hv₂ W₂ hw₂ x y b hxb hyb).mpr hy
  have wEq := Z.1.eq_of_same_members W W' (fun x => ⟨inc V V' W W' hV hV' hW hW' hE hE' x,
    inc V' V W' W hV' hV hW' hW hE' hE x⟩)
  subst W'
  rcases hi with ⟨hi,hfin⟩ | ⟨hi,hfin⟩ <;> rcases hj with ⟨hj,hfin'⟩ | ⟨hj,hfin'⟩
  · have eq₁ := finitePart_unique Z hw ha (subV V hV) hW ⟨subV V hV,hfin,Or.inl rfl⟩
    have eq₂ := finitePart_unique Z hw ha (subV V' hV') hW' ⟨subV V' hV',hfin',Or.inl rfl⟩
    exact eq₁.symm.trans eq₂
  · exact (hne (hi.symm.trans hj)).elim
  · exact (hne (hj.symm.trans hi)).elim
  · have comp₁ := hW.2.2.resolve_left (fun eq => hfin (eq ▸ hW.2.1))
    have comp₂ := hW'.2.2.resolve_left (fun eq => hfin' (eq ▸ hW'.2.1))
    apply Z.1.eq_of_same_members V V'
    intro x
    constructor
    · intro hx
      apply Classical.byContradiction
      intro hx'
      exact ((comp₁ x).mp ((comp₂ x).mpr ⟨subV V hV x hx,hx'⟩)).2 hx
    · intro hx'
      apply Classical.byContradiction
      intro hx
      exact ((comp₂ x).mp ((comp₁ x).mpr ⟨subV V' hV' x hx',hx⟩)).2 hx'

set_predicate SquareCode_d / squarecode_m (g V p) in M using I :=
  ⟪∃ a b c d, kpair_sat_l(V,a,b) ∧ Formula.satisfies_orderedPairMem_iff(a,c,g) ∧
    Formula.satisfies_orderedPairMem_iff(b,d,g) ∧ kpair_sat_l(p,c,d)⟫

/-- An actual injection on the coordinate family gives an actual injection
on pairs whose coordinates belong to that same family. -/
theorem pair_family_injection {R F G H g : M.Domain}
    (hg : M.IsSetInjectionFromTo I g F G) (hH : M.IsCartesianProduct I H G G)
    (hp : ∀ V, M.mem V R → ∃ a b, M.mem a F ∧ M.mem b F ∧ I.Codes V a b) :
    M.CardinalLessOrEqual I R H := by
  obtainₛ p,hpF,pread := ⟪V∈R ↦ z∈H | SquareCode_d(g,V,z)⟫ using I
  case total =>
    intro V hV
    obtain ⟨a,b,ha,hb,hcode⟩ := hp V hV
    obtain ⟨c,_,hac⟩ := hg.1.2.2 a ha
    obtain ⟨d,_,hbd⟩ := hg.1.2.2 b hb
    obtain ⟨z,hz⟩ := I.total c d
    exact ⟨z,a,b,c,d,hcode,hac,hbd,hz⟩
  case unique =>
    intro V _ z z' hz hz'
    obtain ⟨a,b,c,d,hV,hac,hbd,hcode⟩ := hz
    obtain ⟨a',b',c',d',hV',hac',hbd',hcode'⟩ := hz'
    obtain ⟨rfl,rfl⟩ := I.injective hV hV'
    have ec := hg.1.1.2 a c c' hac hac'
    have ed := hg.1.1.2 b d d' hbd hbd'
    subst c'; subst d'
    exact I.unique hcode hcode'
  case bound =>
    intro V z _ hz
    obtain ⟨a,b,c,d,hV,hac,hbd,hcode⟩ := hz
    exact (hH z).mpr ⟨c,hg.1.output_mem_of_pairMember hac,d,hg.1.output_mem_of_pairMember hbd,hcode⟩
  refine ⟨p,hpF,?_⟩
  intro V V' z hVz hV'z
  obtain ⟨_,a,b,c,d,hV,hac,hbd,hcode⟩ := (pread V z).mp hVz
  obtain ⟨_,a',b',c',d',hV',hac',hbd',hcode'⟩ := (pread V' z).mp hV'z
  obtain ⟨rfl,rfl⟩ := I.injective hcode hcode'
  have ea := hg.2 a a' c hac hac'
  have eb := hg.2 b b' d hbd hbd'
  subst a'; subst b'
  exact I.unique hV hV'

set_predicate CoordinateOccurrence_d / coordinateoccurrence_m (R a) in M using Z.1,I :=
  ⟪∃ V∈R, ∃ u v, kpair_sat_l(V,u,v) ∧
    (Formula.satisfies_extensionalEq_iff_eq(a,u) ∨ Formula.satisfies_extensionalEq_iff_eq(a,v))⟫

/-- Uniform finite label carrier for two simultaneous input masks yields
the requisite uniform finite bound on pair-valued forward orbits. -/
theorem surjective_injective_from_square_orbit_labels {ω A X Y f B : M.Domain}
    (hw : M.IsOmega ω) (ha : Amorphous_d Z ω A)
    (hX : M.IsPowerSetOf X A) (hY : M.IsCartesianProduct I Y X X)
    (hf : M.IsSetFunctionFromTo I f Y Y) (onto : M.IsSetSurjectiveOnto I f Y Y)
    (hB : Finite_d I ω B)
    (labels : ∀ U R, M.mem U Y → OrbitRange_d Z ω Y f U R →
      ∃ T q, M.IsSetFunctionFromTo I q T B ∧
        (∀ W, SquareOrbitPart_d Z ω A R W → M.MemberSubset W T) ∧
        ∀ W, SquareOrbitPart_d Z ω A R W →
          ∀ x y b, M.PairMember I x b q → M.PairMember I y b q → (M.mem x W ↔ M.mem y W)) :
    M.IsSetInjective I f := by
  obtainₛ zero,hzero := ⟪∅[M]⟫
  obtainₛ one,hone := ⟪{zero}⟫
  have hne : zero ≠ one := fun eq => hzero zero (eq.symm ▸ (hone zero).mpr rfl)
  obtainₛ K,hK := ⟪one ∪ {one}⟫
  have finOne := ZF.finite_insert_l I Z hw (ZF.finite_empty_l I Z hw hzero)
    (fun x => (hone x).trans (or_iff_right (hzero x)).symm)
  have finK := ZF.finite_insert_l I Z hw finOne hK
  have zeroK := (hK zero).mpr (Or.inl ((hone zero).mpr rfl))
  have oneK := (hK one).mpr (Or.inr rfl)
  obtainₛ Q,hQ := ⟪𝒫(B)⟫
  have finQ := ZF.finite_power_l Z I hw hB hQ
  obtainₛ G,hG := ⟪K × Q⟫ using I
  have finG := ZF.finite_product_l I Z hw finK finQ hG
  obtainₛ H,hH := ⟪G × G⟫ using I
  obtain ⟨N,hN,hcardH⟩ := ZF.finite_product_l I Z hw finG finG hH
  apply bounded_orbits_surjective_injective Z hw hN hf onto
  intro U R hU hR
  obtain ⟨T,q,hq,hsupport,hinv⟩ := labels U R hU hR
  obtainₛ F,hF := ⟪a∈X | coordinateoccurrence_sat_l(R,a)⟫ using I
  have support V W (hV : M.mem V F) (hW : FinitePart_d Z ω A V W) : SquareOrbitPart_d Z ω A R W := by
    obtain ⟨_,U,hU,a,b,hcode,eq|eq⟩ := (hF V).mp hV
    · exact ⟨U,hU,a,b,hcode,Or.inl (eq ▸ hW)⟩
    · exact ⟨U,hU,a,b,hcode,Or.inr (eq ▸ hW)⟩
  obtain ⟨g,hg⟩ := family_injects_label_code Z hw ha hq zeroK oneK hne hQ hG
    (fun V hV => (hX V).mp ((hF V).mp hV).1)
    (fun V W hV hW => hsupport W (support V W hV hW))
    (fun V hV W hW => hinv W (support V W hV hW))
  have pair : ∀ V, M.mem V R → ∃ a b, M.mem a F ∧ M.mem b F ∧ I.Codes V a b := by
    intro V hV
    obtain ⟨a,ha,b,hb,hcode⟩ := (hY V).mp (orbitRange_subset Z hR V hV)
    exact ⟨a,b,(hF a).mpr ⟨ha,V,hV,a,b,hcode,Or.inl rfl⟩,
      (hF b).mpr ⟨hb,V,hV,a,b,hcode,Or.inr rfl⟩,hcode⟩
  obtain ⟨p,hp⟩ := pair_family_injection Z hg hH pair
  obtain ⟨j,hj⟩ := hcardH
  exact ZF.exists_compositionInjection Z I hp hj

end HuMaoShen

#print axioms HuMaoShen.surjective_injective_from_square_orbit_labels
