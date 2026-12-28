import AmorphousConclusion

/-! The necessary converse, source Theorem 3.2, for Question 6.2.
We work with the literal source pregeometry already defined in
AmorphousPregeometry, and construct the surjection inside arbitrary ZF. -/
namespace HuMaoShen
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

theorem geom_value {ω A F f S : M.Domain} (h : Pregeometry_d Z ω A F f)
    (hS : M.MemberSubset S A) (hSf : Finite_d I ω S) :
    ∃ C, M.PairMember I S C f ∧ M.MemberSubset C A ∧ Finite_d I ω C := by
  obtain ⟨C,hC,hSC⟩ := h.2.1.2.2 S ((h.1 S).mpr ⟨hS,hSf⟩)
  exact ⟨C,hSC,((h.1 C).mp hC).1,((h.1 C).mp hC).2⟩

theorem geom_value_finite {ω A F f S C : M.Domain} (h : Pregeometry_d Z ω A F f)
    (hSC : M.PairMember I S C f) : Finite_d I ω C ∧ M.MemberSubset C A := by
  obtain ⟨ha,hf⟩ := (h.1 C).mp (h.2.1.output_mem_of_pairMember hSC)
  exact ⟨hf,ha⟩

theorem geom_closed {ω A F f S C : M.Domain} (h : Pregeometry_d Z ω A F f)
    (hSC : M.PairMember I S C f) : M.PairMember I C C f := by
  obtain ⟨D,_,hCD⟩ := h.2.1.2.2 C (h.2.1.output_mem_of_pairMember hSC)
  exact (h.2.2.1.2.2 S C D hSC hCD).symm ▸ hCD

theorem geom_sandwich {ω A F f S T C D : M.Domain} (h : Pregeometry_d Z ω A F f)
    (hSC : M.PairMember I S C f) (hTD : M.PairMember I T D f)
    (hST : M.MemberSubset S T) (hTC : M.MemberSubset T C) : C=D := by
  exact Z.1.eq_of_same_members C D (fun x => ⟨
    h.2.2.1.2.1 S T C D hST hSC hTD x,
    h.2.2.1.2.1 T C D C hTC hTD (geom_closed Z h hSC) x⟩)

/-- Finite cardinal comparison using actual internal successor ordinals. -/
theorem geom_proper_subset_lt {ω S T m n u v : M.Domain} (hw : M.IsOmega ω)
    (hm : M.mem m ω) (hn : M.mem n ω) (hu : M.IsSetBijectionFromTo I u m S)
    (hv : M.IsSetBijectionFromTo I v n T) (hST : M.MemberSubset S T)
    (hex : ∃ x, M.mem x T ∧ ¬ M.mem x S) : M.mem m n := by
  obtain ⟨a,ha,haS⟩ := hex
  obtainₛ Sa,hSa := ⟪S ∪ {a}⟫
  obtain ⟨k,w,hk,hw',hend⟩ := append_enum Z hw hm hu hST ha haS hSa
  have hks : M.SuccessorOf k m := by
    obtain ⟨k',m',h⟩ := hend
    exact (h.prefix_sequence.2.2.2.eq Z.1 hu.1.1.2.1) ▸
      ((h.source.2.2.2.eq Z.1 hw'.1.1.2.1) ▸ h.length_successor)
  obtain ⟨i,hi⟩ := ZF.exists_inclusionInjection Z I
    (show M.MemberSubset Sa T from fun x hx => ((hSa x).mp hx).elim (hST x) (fun e => e.symm ▸ ha))
  obtain ⟨v',hv'⟩ := ZF.exists_inverseBijection Z I hv
  obtain ⟨j,hj⟩ := ZF.exists_compositionInjection Z I hw'.1 hi
  rcases ordinal_nat_le Z hw hk hn (ZF.exists_compositionInjection Z I hj hv'.1) with h|e
  · exact ((hw.isOrdinal (ZF.modelsKP Z)).mem hn).transitive k h m hks.predecessor_mem
  · exact e ▸ hks.predecessor_mem

set_predicate NondegWitness_d / nondegwitness_m (F f E w) in M using Z,I :=
  ⟪E∈F ∧ (∃ a∈E, a∈E) ∧ ∃ U, Formula.satisfies_orderedPairMem_iff(E,U,f) ∧
    w∈U ∧ ∀ a∈E, ¬ singletonimage_sat_l(f,a,w)⟫

set_predicate NondegSize_d / nondegsize_m (F f n) in M using Z,I :=
  ⟪∃ E w u, nondegwitness_sat_l(F,f,E,w) ∧ Formula.satisfies_isBijectionFromTo_iff(u,n,E)⟫

theorem nondeg_witness_exists {ω A F f : M.Domain} (h : Pregeometry_d Z ω A F f)
    (hn : ¬ MapDegenerate_d Z F f) : ∃ E w, NondegWitness_d Z F f E w := by
  classical
  apply Classical.byContradiction
  intro no
  apply hn
  intro E hE hne C hEC x
  constructor
  · intro hx
    apply Classical.byContradiction
    intro hno
    exact no ⟨E,x,hE,hne,C,hEC,hx,fun a ha hax => hno ⟨a,ha,hax⟩⟩
  · rintro ⟨a,ha,Sa,Ca,hSa,hSaCa,hxCa⟩
    exact h.2.2.1.2.1 Sa E Ca C (fun y hy => ((hSa y).mp hy).symm ▸ ha) hSaCa hEC x hxCa

theorem minimal_nondeg {ω A F f : M.Domain} (hw : M.IsOmega ω)
    (h : Pregeometry_d Z ω A F f) (hn : ¬ MapDegenerate_d Z F f) :
    ∃ E w, NondegWitness_d Z F f E w ∧
      ∀ S, M.MemberSubset S E → (∃ x, M.mem x E ∧ ¬ M.mem x S) →
        ∀ v, ¬ NondegWitness_d Z F f S v := by
  obtain ⟨E,w,hE⟩ := nondeg_witness_exists Z h hn
  obtain ⟨n,u,hn,hu⟩ := finite_enum Z hw ((h.1 E).mp hE.1).2
  obtainₛ L,hL := ⟪k∈ω | NondegSize_d(F,f,k)⟫ using I
  have hne : ∃ k, M.mem k L := ⟨n,(hL n).mpr ⟨hn,E,w,u,hE,hu⟩⟩
  obtain ⟨m,hm,hmin⟩ := (hw.isOrdinal (ZF.modelsKP Z)).least_eq_l Z.1
    (fun k hk => ((hL k).mp hk).1) hne
  obtain ⟨hmω,E',w',u',he',hu'⟩ := (hL m).mp hm
  refine ⟨E',w',he',?_⟩
  intro S hSE hex v hS
  obtain ⟨k,g,hk,hg⟩ := finite_enum Z hw ((h.1 S).mp hS.1).2
  have hkm := geom_proper_subset_lt Z hw hk hmω hg hu' hSE hex
  have hkL := (hL k).mpr ⟨hk,S,v,g,hS,hg⟩
  rcases hmin k hkL with eq|hmk
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) m (eq.symm ▸ hkm)
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) m
      ((hw.isOrdinal (ZF.modelsKP Z)).mem hmω |>.transitive k hkm m hmk)

set_predicate ExcludePair_d / excludepair_m (p q x) in M using Z.1 :=
  ⟪¬ Formula.satisfies_extensionalEq_iff_eq(x,p) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,q)⟫

set_predicate Seed_d / seed_m (F f D p q w) in M using Z,I :=
  ⟪D∈F ∧ ∃ Dp Dq E B Bp Bq U,
    inserteq_sat_l(D,p,Dp) ∧ inserteq_sat_l(D,q,Dq) ∧ inserteq_sat_l(Dp,q,E) ∧
    Formula.satisfies_orderedPairMem_iff(D,B,f) ∧
    Formula.satisfies_orderedPairMem_iff(Dp,Bp,f) ∧
    Formula.satisfies_orderedPairMem_iff(Dq,Bq,f) ∧
    Formula.satisfies_orderedPairMem_iff(E,U,f) ∧ p∉Bq ∧ q∉Bp ∧
    w∈U ∧ w∉Bp ∧ w∉Bq⟫

/-- A minimal nondegenerate finite set already supplies a genuinely
binary interaction over all its other points. No dimension theorem is
needed: subsequent homogeneous permutations transfer this seed. -/
theorem nondeg_seed {ω A F f : M.Domain} (hw : M.IsOmega ω)
    (h : Pregeometry_d Z ω A F f) (hn : ¬ MapDegenerate_d Z F f) :
    ∃ D p q w, M.mem p A ∧ M.mem q A ∧ Seed_d Z F f D p q w := by
  obtain ⟨E,w,hE,hmin⟩ := minimal_nondeg Z hw h hn
  obtain ⟨hEF,⟨p,hp,_⟩,U,hEU,hwU,hws⟩ := hE
  have other : ∃ q, M.mem q E ∧ q≠p := by
    apply Classical.byContradiction
    intro no
    have e : ∀ x, M.mem x E ↔ x=p := fun x => ⟨fun hx => Classical.byContradiction (fun h => no ⟨x,hx,h⟩),fun e => e.symm ▸ hp⟩
    exact hws p hp ⟨E,U,e,hEU,hwU⟩
  obtain ⟨q,hq,hqp⟩ := other
  -- The next separation uses actual disequality (no standardness).
  obtainₛ B,hB := ⟪x∈E | ExcludePair_d(p,q,x)⟫ using I
  obtainₛ Bp,hBp := ⟪B ∪ {p}⟫
  obtainₛ Bq,hBq := ⟪B ∪ {q}⟫
  have hBsub : M.MemberSubset B E := fun x hx => ((hB x).mp hx).1
  have hBpE : M.MemberSubset Bp E := fun x hx => ((hBp x).mp hx).elim (hBsub x) (fun e => e.symm ▸ hp)
  have hBqE : M.MemberSubset Bq E := fun x hx => ((hBq x).mp hx).elim (hBsub x) (fun e => e.symm ▸ hq)
  have qnot : ¬ M.mem q Bp := fun hx => ((hBp q).mp hx).elim (fun h => ((hB q).mp h).2.2 rfl) hqp
  have pnot : ¬ M.mem p Bq := fun hx => ((hBq p).mp hx).elim (fun h => ((hB p).mp h).2.1 rfl) (fun e => hqp e.symm)
  have hExt : InsertEq_d Bp q E := by
    intro x
    refine ⟨?_,fun h => h.elim (hBpE x) (fun e => e.symm ▸ hq)⟩
    intro hx
    classical
    by_cases hxq : x=q
    · exact Or.inr hxq
    · by_cases hxp : x=p
      · exact Or.inl ((hBp x).mpr (Or.inr hxp))
      · exact Or.inl ((hBp x).mpr (Or.inl ((hB x).mpr ⟨hx,hxp,hxq⟩)))
  have getF {S : M.Domain} (hSE : M.MemberSubset S E) : M.mem S F :=
    (h.1 S).mpr ⟨fun x hx => ((h.1 E).mp hEF).1 x (hSE x hx),
      ZF.finite_subset_l I Z ((h.1 E).mp hEF).2 hSE⟩
  have hBF := getF hBsub
  have hBpF := getF hBpE
  have hBqF := getF hBqE
  obtain ⟨C,_,hBC⟩ := h.2.1.2.2 B hBF
  obtain ⟨Cp,_,hBpCp⟩ := h.2.1.2.2 Bp hBpF
  obtain ⟨Cq,_,hBqCq⟩ := h.2.1.2.2 Bq hBqF
  have nwP : ¬ M.mem w Cp := fun hx => hmin Bp hBpE ⟨q,hq,qnot⟩ w
    ⟨hBpF,⟨p,(hBp p).mpr (Or.inr rfl),(hBp p).mpr (Or.inr rfl)⟩,Cp,hBpCp,hx,fun a ha => hws a (hBpE a ha)⟩
  have nwQ : ¬ M.mem w Cq := fun hx => hmin Bq hBqE ⟨p,hp,pnot⟩ w
    ⟨hBqF,⟨q,(hBq q).mpr (Or.inr rfl),(hBq q).mpr (Or.inr rfl)⟩,Cq,hBqCq,hx,fun a ha => hws a (hBqE a ha)⟩
  have nqP : ¬ M.mem q Cp := by
    intro hqCp
    have sub : M.MemberSubset E Cp := fun x hx => ((hExt x).mp hx).elim
      (h.2.2.1.1 Bp Cp hBpCp x) (fun e => e.symm ▸ hqCp)
    exact nwP (h.2.2.1.2.1 E Cp U Cp sub hEU (geom_closed Z h hBpCp) w hwU)
  have npQ : ¬ M.mem p Cq := by
    intro hpCq
    have sub : M.MemberSubset E Cq := fun x hx => by
      classical
      by_cases hxp : x=p
      · exact hxp.symm ▸ hpCq
      · by_cases hxq : x=q
        · exact h.2.2.1.1 Bq Cq hBqCq x ((hBq x).mpr (Or.inr hxq))
        · exact h.2.2.1.1 Bq Cq hBqCq x ((hBq x).mpr (Or.inl ((hB x).mpr ⟨hx,hxp,hxq⟩)))
    exact nwQ (h.2.2.1.2.1 E Cq U Cq sub hEU (geom_closed Z h hBqCq) w hwU)
  exact ⟨B,p,q,w,((h.1 E).mp hEF).1 p hp,((h.1 E).mp hEF).1 q hq,
    hBF,Bp,Bq,E,C,Cp,Cq,U,hBp,hBq,hExt,hBC,hBpCp,hBqCq,hEU,npQ,nqP,hwU,nwP,nwQ⟩


theorem geom_preserve_image {ω A F f T e S S' C C' : M.Domain}
    (h : Pregeometry_d Z ω A F f) (he : PregeomPreserves_d Z F f e T)
    (hST : M.MemberSubset S T) (hSC : M.PairMember I S C f) (hS'C' : M.PairMember I S' C' f)
    (hSS' : ImageEq_d Z e S S') : ImageEq_d Z e C C' := by
  obtain ⟨V,hV,_,himg,U,D,hSU,hVD,hUD⟩ := he.2 S (h.2.1.input_mem_of_pairMember hSC) hST
  have e₀ := Z.1.eq_of_same_members V S' (fun x => (himg x).trans (hSS' x).symm)
  subst V
  have e₁ := h.2.1.1.2 S U C hSU hSC
  have e₂ := h.2.1.1.2 S' D C' hVD hS'C'
  subst U; subst D
  exact hUD

theorem geom_image_member {e S S' T x y : M.Domain}
    (he : M.IsSetBijectionFromTo I e T T) (himg : ImageEq_d Z e S S')
    (hxy : M.PairMember I x y e) : M.mem x S ↔ M.mem y S' := by
  refine ⟨fun hx => (himg y).mpr ⟨x,hx,hxy⟩,?_⟩
  intro hy
  obtain ⟨x',hx',hx'y⟩ := (himg y).mp hy
  exact (he.1.2 x' x y hx'y hxy) ▸ hx'

theorem geom_insert_image {e T D D' p p' S S' : M.Domain}
    (he : M.IsSetBijectionFromTo I e T T) (_hDT : M.MemberSubset D T)
    (hDD' : ImageEq_d Z e D D') (hpp' : M.PairMember I p p' e)
    (hS : InsertEq_d D p S) (hS' : InsertEq_d D' p' S') : ImageEq_d Z e S S' := by
  intro y
  constructor
  · intro hy
    rcases (hS' y).mp hy with hyD|eq
    · obtain ⟨x,hx,hxy⟩ := (hDD' y).mp hyD
      exact ⟨x,(hS x).mpr (Or.inl hx),hxy⟩
    · exact ⟨p,(hS p).mpr (Or.inr rfl),eq.symm ▸ hpp'⟩
  · rintro ⟨x,hx,hxy⟩
    rcases (hS x).mp hx with hxD|eq
    · exact (hS' y).mpr (Or.inl ((hDD' y).mpr ⟨x,hxD,hxy⟩))
    · have hy := he.1.1.1.2 p p' y hpp' (eq ▸ hxy)
      exact (hS' y).mpr (Or.inr hy.symm)

theorem geom_fixed_image {e T D : M.Domain}
    (he : M.IsSetBijectionFromTo I e T T) (fix : ∀ x, M.mem x D → M.PairMember I x x e) :
    ImageEq_d Z e D D := fun y => ⟨fun hy => ⟨y,hy,fix y hy⟩,fun ⟨x,hx,hxy⟩ =>
      (he.1.1.1.2 x x y (fix x hx) hxy) ▸ hx⟩

theorem geom_seed_transport {ω A F f D p q w p' q' w' T e : M.Domain}
    (_hw : M.IsOmega ω) (h : Pregeometry_d Z ω A F f) (hs : Seed_d Z F f D p q w)
    (he : PregeomPreserves_d Z F f e T) (hDT : M.MemberSubset D T)
    (hfix : ∀ x, M.mem x D → M.PairMember I x x e)
    (hpp' : M.PairMember I p p' e) (hqq' : M.PairMember I q q' e) (hww' : M.PairMember I w w' e) :
    Seed_d Z F f D p' q' w' := by
  obtain ⟨hDF,Dp,Dq,E,B,Bp,Bq,U,hDp,hDq,hE,hDB,hDpBp,hDqBq,hEU,hpn,hqn,hwU,hwBp,hwBq⟩ := hs
  have hDpT : M.MemberSubset Dp T := fun x hx => ((hDp x).mp hx).elim (hDT x)
    (fun e' => e'.symm ▸ he.1.1.1.input_mem_of_pairMember hpp')
  have hDqT : M.MemberSubset Dq T := fun x hx => ((hDq x).mp hx).elim (hDT x)
    (fun e' => e'.symm ▸ he.1.1.1.input_mem_of_pairMember hqq')
  have hET : M.MemberSubset E T := fun x hx => ((hE x).mp hx).elim (hDpT x)
    (fun e' => e'.symm ▸ he.1.1.1.input_mem_of_pairMember hqq')
  obtain ⟨Dp',hDp'F,_,hDpimg,Bp₀,Bp',hDpBp₀,hDp'Bp',hBpimg⟩ :=
    he.2 Dp (h.2.1.input_mem_of_pairMember hDpBp) hDpT
  obtain ⟨Dq',hDq'F,_,hDqimg,Bq₀,Bq',hDqBq₀,hDq'Bq',hBqimg⟩ :=
    he.2 Dq (h.2.1.input_mem_of_pairMember hDqBq) hDqT
  obtain ⟨E',hE'F,_,hEimg,U₀,U',hEU₀,hE'U',hUimg⟩ :=
    he.2 E (h.2.1.input_mem_of_pairMember hEU) hET
  have e₁ := h.2.1.1.2 Dp Bp₀ Bp hDpBp₀ hDpBp
  have e₂ := h.2.1.1.2 Dq Bq₀ Bq hDqBq₀ hDqBq
  have e₃ := h.2.1.1.2 E U₀ U hEU₀ hEU
  subst Bp₀; subst Bq₀; subst U₀
  obtainₛ J,hJ := ⟪D ∪ {p'}⟫
  obtainₛ K,hK := ⟪D ∪ {q'}⟫
  have hJimg := geom_insert_image Z he.1 hDT (geom_fixed_image Z he.1 hfix) hpp' hDp hJ
  have hKimg := geom_insert_image Z he.1 hDT (geom_fixed_image Z he.1 hfix) hqq' hDq hK
  have hDp'eq := Z.1.eq_of_same_members Dp' J (fun x => (hDpimg x).trans (hJimg x).symm)
  have hDq'eq := Z.1.eq_of_same_members Dq' K (fun x => (hDqimg x).trans (hKimg x).symm)
  subst J; subst K
  obtainₛ L,hL := ⟪Dp' ∪ {q'}⟫
  have hLimg := geom_insert_image Z he.1 hDpT hDpimg hqq' hE hL
  have hE'eq := Z.1.eq_of_same_members E' L (fun x => (hEimg x).trans (hLimg x).symm)
  subst L
  exact ⟨hDF,Dp',Dq',E',B,Bp',Bq',U',hJ,hK,hL,hDB,hDp'Bp',hDq'Bq',hE'U',
    fun hp => hpn ((geom_image_member Z he.1 hBqimg hpp').mpr hp),
    fun hq => hqn ((geom_image_member Z he.1 hBpimg hqq').mpr hq),
    (geom_image_member Z he.1 hUimg hww').mp hwU,
    fun hw => hwBp ((geom_image_member Z he.1 hBpimg hww').mpr hw),
    fun hw => hwBq ((geom_image_member Z he.1 hBqimg hww').mpr hw)⟩


/-- Homogeneity alone transfers the minimal binary seed to any two
successively independent points over D. The source's general dimension
lemma is unnecessary for this special case. -/
theorem geom_seed_at_pair {ω A F f D p q w b c B Db Cb : M.Domain}
    (hw : M.IsOmega ω) (h : Pregeometry_d Z ω A F f) (hs : Seed_d Z F f D p q w)
    (hb : M.mem b A) (hc : M.mem c A) (hDB : M.PairMember I D B f)
    (hDb : InsertEq_d D b Db) (hDbCb : M.PairMember I Db Cb f)
    (hbB : ¬ M.mem b B) (hcCb : ¬ M.mem c Cb) :
    ∃ v, Seed_d Z F f D b c v := by
  obtain ⟨hDF,Dp,Dq,E,B₀,Bp,Bq,U,hDp,hDq,hE,hDB₀,hDpBp,hDqBq,hEU,hpn,hqn,hwU,hwBp,hwBq⟩ := hs
  have e := h.2.1.1.2 D B₀ B hDB₀ hDB
  subst B₀
  obtainₛ E₁,hE₁ := ⟪E ∪ {b}⟫
  obtainₛ E₂,hE₂ := ⟪E₁ ∪ {c}⟫
  have hEF := h.2.1.input_mem_of_pairMember hEU
  have hEfin := ((h.1 E).mp hEF).2
  have hEA := ((h.1 E).mp hEF).1
  have hE₁f := ZF.finite_insert_l I Z hw hEfin hE₁
  have hE₂f := ZF.finite_insert_l I Z hw hE₁f hE₂
  have hE₁A : M.MemberSubset E₁ A := fun x hx => ((hE₁ x).mp hx).elim (hEA x) (fun eq => eq.symm ▸ hb)
  have hE₂A : M.MemberSubset E₂ A := fun x hx => ((hE₂ x).mp hx).elim (hE₁A x) (fun eq => eq.symm ▸ hc)
  obtain ⟨T,hE₂T,hTA,hTf⟩ := geom_value Z h hE₂A hE₂f
  have hcT := geom_closed Z h hE₂T
  have hE₂sub := h.2.2.1.1 E₂ T hE₂T
  have hET : M.MemberSubset E T := fun x hx => hE₂sub x ((hE₂ x).mpr (Or.inl ((hE₁ x).mpr (Or.inl hx))))
  have hDT : M.MemberSubset D T := fun x hx => hET x ((hE x).mpr (Or.inl ((hDp x).mpr (Or.inl hx))))
  have hpT := hET p ((hE p).mpr (Or.inl ((hDp p).mpr (Or.inr rfl))))
  have hqT := hET q ((hE q).mpr (Or.inr rfl))
  have hbT := hE₂sub b ((hE₂ b).mpr (Or.inl ((hE₁ b).mpr (Or.inr rfl))))
  have hc'T := hE₂sub c ((hE₂ c).mpr (Or.inr rfl))
  have hBT := h.2.2.1.2.1 D T B T hDT hDB hcT
  have hwT := h.2.2.1.2.1 E T U T hET hEU hcT w hwU
  have hpB : ¬ M.mem p B := fun hp => hpn
    (h.2.2.1.2.1 D Dq B Bq (fun x hx => (hDq x).mpr (Or.inl hx)) hDB hDqBq p hp)
  obtain ⟨e,hpres,hfix,hpb,_⟩ := h.2.2.2.2 B T (geom_closed Z h hDB) hcT hBT p hpT b hbT hpB hbB
  obtain ⟨q₁,hq₁,hqq₁⟩ := hpres.1.1.1.2.2 q hqT
  obtain ⟨w₁,hw₁,hww₁⟩ := hpres.1.1.1.2.2 w hwT
  have hDfix x (hx : M.mem x D) := hfix x (h.2.2.1.1 D B hDB x hx)
  have hs₁ := geom_seed_transport Z hw h
    (show Seed_d Z F f D p q w from ⟨hDF,Dp,Dq,E,B,Bp,Bq,U,hDp,hDq,hE,hDB,hDpBp,hDqBq,hEU,hpn,hqn,hwU,hwBp,hwBq⟩)
    hpres hDT hDfix hpb hqq₁ hww₁
  obtain ⟨_,Dp₁,Dq₁,E₁',B₁,Bp₁,Bq₁,U₁,hDp₁,hDq₁,hE₁',hDB₁,hDp₁Bp₁,hDq₁Bq₁,hE₁'U₁,hpn₁,hqn₁,hwU₁,hwBp₁,hwBq₁⟩ := hs₁
  have e := Z.1.eq_of_same_members Dp₁ Db (fun x => (hDp₁ x).trans (hDb x).symm)
  subst Dp₁
  have e := h.2.1.1.2 Db Bp₁ Cb hDp₁Bp₁ hDbCb
  subst Bp₁
  have hDbT : M.MemberSubset Db T := fun x hx => ((hDb x).mp hx).elim (hDT x) (fun eq => eq.symm ▸ hbT)
  have hCbT := h.2.2.1.2.1 Db T Cb T hDbT hDbCb hcT
  obtain ⟨e',hpres',hfix',hq₁c,_⟩ := h.2.2.2.2 Cb T (geom_closed Z h hDbCb) hcT hCbT q₁ hq₁ c hc'T hqn₁ hcCb
  obtain ⟨w₂,_,hw₁w₂⟩ := hpres'.1.1.1.2.2 w₁ hw₁
  have hbCb := h.2.2.1.1 Db Cb hDbCb b ((hDb b).mpr (Or.inr rfl))
  have hDfix' x (hx : M.mem x D) := hfix' x (h.2.2.1.1 Db Cb hDbCb x ((hDb x).mpr (Or.inl hx)))
  exact ⟨w₂,geom_seed_transport Z hw h
    (show Seed_d Z F f D b q₁ w₁ from ⟨hDF,Db,Dq₁,E₁',B₁,Cb,Bq₁,U₁,hDp₁,hDq₁,hE₁',hDB₁,hDp₁Bp₁,hDq₁Bq₁,hE₁'U₁,hpn₁,hqn₁,hwU₁,hwBp₁,hwBq₁⟩)
    hpres' hDT hDfix' (hfix' b hbCb) hq₁c hw₁w₂⟩


set_predicate GrowAway_d / growaway_m (F f D B K n) in M using Z,I :=
  ⟪∃ V g U C, V∈F ∧ Formula.satisfies_isBijectionFromTo_iff(g,n,V) ∧ unioneq_sat_l(D,V,U) ∧
    Formula.satisfies_orderedPairMem_iff(U,C,f) ∧ ∀ x∈C, x∈K → x∈B⟫

/-- Build an internally finite number of fresh points, preserving the
intersection of their closure with a forbidden closed carrier.
Induction is on the model's actual omega, not the host Nat. -/
theorem geom_grow_away {ω A F f D B K n : M.Domain}
    (hw : M.IsOmega ω) (h : Pregeometry_d Z ω A F f) (hInf : ¬ Finite_d I ω A)
    (hDB : M.PairMember I D B f) (hcK : M.PairMember I K K f)
    (hDK : M.MemberSubset D K) (hn : M.mem n ω) : GrowAway_d Z F f D B K n := by
  have hDF := h.2.1.input_mem_of_pairMember hDB
  have hDA := ((h.1 D).mp hDF).1
  have hDfin := ((h.1 D).mp hDF).2
  have hKf := (geom_value_finite Z h hcK).1
  have hKA := (geom_value_finite Z h hcK).2
  have hBK := h.2.2.1.2.1 D K B K hDK hDB hcK
  have all : ∀ n, M.mem n ω → GrowAway_d Z F f D B K n := by
    apply hw.induction
    · obtainₛ L,hL := ⟪n∈ω | GrowAway_d(F,f,D,B,K,n)⟫ using I
      exact ⟨L,hL⟩
    · intro e he
      obtain ⟨g,hg⟩ := ZF.exists_identityBijection Z I e
      have heF := (h.1 e).mpr ⟨fun x hx => False.elim (he x hx),ZF.finite_empty_l I Z hw he⟩
      have hU : UnionEq_d D e D := fun x => ⟨Or.inl,fun h => h.elim id (fun hx => False.elim (he x hx))⟩
      exact ⟨e,g,D,B,heF,hg,hU,hDB,fun x hx _ => hx⟩
    · rintro k hk ⟨V,g,U,C,hVF,hg,hU,hUC,hprev⟩ l hl
      have hUf := (h.1 U).mp (h.2.1.input_mem_of_pairMember hUC)
      have hCf := geom_value_finite Z h hUC
      have hVf := (h.1 V).mp hVF
      obtainₛ M₀,hM₀ := ⟪K ∪ U⟫
      have hM₀f := union_finite Z hw hKf hUf.2 hM₀
      have hM₀A : M.MemberSubset M₀ A := fun x hx => ((hM₀ x).mp hx).elim (hKA x) (hUf.1 x)
      obtain ⟨H,hM₀H,hHA,hHf⟩ := geom_value Z h hM₀A hM₀f
      obtain ⟨a,ha,haH⟩ : ∃ a, M.mem a A ∧ ¬ M.mem a H := by
        apply Classical.byContradiction
        intro no
        exact hInf (ZF.finite_subset_l I Z hHf (fun x hx => Classical.byContradiction (fun h => no ⟨x,hx,h⟩)))
      have hUM : M.MemberSubset U M₀ := fun x hx => (hM₀ x).mpr (Or.inr hx)
      have hCH := h.2.2.1.2.1 U M₀ C H hUM hUC hM₀H
      have haC : ¬ M.mem a C := fun h => haH (hCH a h)
      have haV : ¬ M.mem a V := fun hV => haC
        (h.2.2.1.1 U C hUC a ((hU a).mpr (Or.inr hV)))
      obtainₛ V',hV' := ⟪V ∪ {a}⟫
      obtainₛ U',hU' := ⟪U ∪ {a}⟫
      have hV'f := ZF.finite_insert_l I Z hw hVf.2 hV'
      have hV'A : M.MemberSubset V' A := fun x hx => ((hV' x).mp hx).elim (hVf.1 x) (fun e => e.symm ▸ ha)
      have hU'f := ZF.finite_insert_l I Z hw hUf.2 hU'
      have hU'A : M.MemberSubset U' A := fun x hx => ((hU' x).mp hx).elim (hUf.1 x) (fun e => e.symm ▸ ha)
      have hUV : UnionEq_d D V' U' := fun x => (hU' x).trans
        ⟨fun h => h.elim (fun hx => ((hU x).mp hx).elim Or.inl
           (fun h => Or.inr ((hV' x).mpr (Or.inl h)))) (fun e => Or.inr ((hV' x).mpr (Or.inr e))),
         fun h => h.elim (fun hx => Or.inl ((hU x).mpr (Or.inl hx))) (fun hx =>
           ((hV' x).mp hx).elim (fun hx => Or.inl ((hU x).mpr (Or.inr hx))) Or.inr)⟩
      obtain ⟨m,g',hm,hg',he⟩ := append_enum Z hw hk hg hVf.1 ha haV hV'
      have hms : M.SuccessorOf m k := by
        obtain ⟨m',k',hd⟩ := he
        exact (hd.prefix_sequence.2.2.2.eq Z.1 hg.1.1.2.1) ▸
          ((hd.source.2.2.2.eq Z.1 hg'.1.1.2.1) ▸ hd.length_successor)
      have eq := hms.eq Z.1 hl
      subst m
      obtain ⟨C',hU'C',hC'A,hC'f⟩ := geom_value Z h hU'A hU'f
      refine ⟨V',g',U',C',(h.1 V').mpr ⟨hV'A,hV'f⟩,hg',hUV,hU'C',?_⟩
      intro x hxC' hxK
      classical
      by_cases hxC : M.mem x C
      · exact hprev x hxC hxK
      · obtainₛ Ux,hUx := ⟪U ∪ {x}⟫
        have hUxA : M.MemberSubset Ux A := fun y hy => ((hUx y).mp hy).elim (hUf.1 y) (fun e => e.symm ▸ hKA x hxK)
        obtain ⟨Cx,hUxCx,_,_⟩ := geom_value Z h hUxA (ZF.finite_insert_l I Z hw hUf.2 hUx)
        have haCx := (h.2.2.2.1 U C hUC a ha x (hKA x hxK) haC hxC U' Ux C' Cx hU' hUx hU'C' hUxCx).mp hxC'
        have sub : M.MemberSubset Ux M₀ := fun y hy => ((hUx y).mp hy).elim (hUM y)
          (fun e => (hM₀ y).mpr (Or.inl (e.symm ▸ hxK)))
        exact False.elim (haH (h.2.2.1.2.1 Ux M₀ Cx H sub hUxCx hM₀H a haCx))
  exact all n hn


/-- The rank-two nondegenerate seed prevents a closed set contained in the
union of two closed carriers meeting only in B=cl(D) from having a point
in each carrier outside B. This is the key obstruction in Theorem 3.2. -/
theorem geom_no_mixed {ω A F f D p q w B K U W b c : M.Domain}
    (hw : M.IsOmega ω) (h : Pregeometry_d Z ω A F f) (hs : Seed_d Z F f D p q w)
    (hDB : M.PairMember I D B f)
    (hcK : M.PairMember I K K f) (hcU : M.PairMember I U U f) (hcW : M.PairMember I W W f)
    (hDK : M.MemberSubset D K) (hDU : M.MemberSubset D U) (hDW : M.MemberSubset D W)
    (hKU : ∀ x, M.mem x K → M.mem x U → M.mem x B)
    (hW : ∀ x, M.mem x W → M.mem x K ∨ M.mem x U)
    (hbK : M.mem b K) (hbB : ¬ M.mem b B) (hbW : M.mem b W)
    (hcU' : M.mem c U) (hcB : ¬ M.mem c B) (hcW' : M.mem c W) : False := by
  have hKf := geom_value_finite Z h hcK
  have hUf := geom_value_finite Z h hcU
  have hbA := hKf.2 b hbK
  have hcA := hUf.2 c hcU'
  have hDfin := ((h.1 D).mp (h.2.1.input_mem_of_pairMember hDB)).2
  have hDA := ((h.1 D).mp (h.2.1.input_mem_of_pairMember hDB)).1
  obtainₛ Db,hDb := ⟪D ∪ {b}⟫
  have hDbA : M.MemberSubset Db A := fun x hx => ((hDb x).mp hx).elim (hDA x) (fun e => e.symm ▸ hbA)
  have hDbf := ZF.finite_insert_l I Z hw hDfin hDb
  obtain ⟨Cb,hDbCb,hCbA,hCbf⟩ := geom_value Z h hDbA hDbf
  have hDbK : M.MemberSubset Db K := fun x hx => ((hDb x).mp hx).elim (hDK x) (fun e => e.symm ▸ hbK)
  have hCbK := h.2.2.1.2.1 Db K Cb K hDbK hDbCb hcK
  have hcCb : ¬ M.mem c Cb := fun hx => hcB (hKU c (hCbK c hx) hcU')
  obtain ⟨v,hv⟩ := geom_seed_at_pair Z hw h hs hbA hcA hDB hDb hDbCb hbB hcCb
  obtain ⟨_,Db',Dc,E,B',Cb',Cc,V,hDb',hDc,hE,hDB',hDb'Cb',hDcCc,hEV,hbn,hcn,hvV,hvCb,hvCc⟩ := hv
  have eq := Z.1.eq_of_same_members Db' Db (fun x => (hDb' x).trans (hDb x).symm)
  subst Db'
  have eq := h.2.1.1.2 Db Cb' Cb hDb'Cb' hDbCb
  subst Cb'
  have eq := h.2.1.1.2 D B' B hDB' hDB
  subst B'
  have hDbW : M.MemberSubset Db W := fun x hx => ((hDb x).mp hx).elim (hDW x) (fun e => e.symm ▸ hbW)
  have hEW : M.MemberSubset E W := fun x hx => ((hE x).mp hx).elim (hDbW x) (fun e => e.symm ▸ hcW')
  have hvW := h.2.2.1.2.1 E W V W hEW hEV hcW v hvV
  have hvA := (geom_value_finite Z h hEV).2 v hvV
  rcases hW v hvW with hvK|hvU
  · obtainₛ Dbv,hDbv := ⟪Db ∪ {v}⟫
    have hDbvK : M.MemberSubset Dbv K := fun x hx => ((hDbv x).mp hx).elim (hDbK x) (fun e => e.symm ▸ hvK)
    have hDbvA : M.MemberSubset Dbv A := fun x hx => hKf.2 x (hDbvK x hx)
    obtain ⟨Cv,hDbvCv,_,_⟩ := geom_value Z h hDbvA (ZF.finite_insert_l I Z hw hDbf hDbv)
    have hcCv := (h.2.2.2.1 Db Cb hDbCb c hcA v hvA hcn hvCb E Dbv V Cv hE hDbv hEV hDbvCv).mp hvV
    exact hcB (hKU c (h.2.2.1.2.1 Dbv K Cv K hDbvK hDbvCv hcK c hcCv) hcU')
  · obtainₛ E',hE' := ⟪Dc ∪ {b}⟫
    have Eq : E'=E := by
      apply Z.1.eq_of_same_members E' E
      intro x
      refine ⟨?_,?_⟩
      · intro hx
        rcases (hE' x).mp hx with hxDc|e
        · exact ((hDc x).mp hxDc).elim
            (fun hxD => (hE x).mpr (Or.inl ((hDb x).mpr (Or.inl hxD)))) (fun e => (hE x).mpr (Or.inr e))
        · exact (hE x).mpr (Or.inl ((hDb x).mpr (Or.inr e)))
      · intro hx
        rcases (hE x).mp hx with hxDb|e
        · exact ((hDb x).mp hxDb).elim
            (fun hxD => (hE' x).mpr (Or.inl ((hDc x).mpr (Or.inl hxD)))) (fun e => (hE' x).mpr (Or.inr e))
        · exact (hE' x).mpr (Or.inl ((hDc x).mpr (Or.inr e)))
    subst E'
    obtainₛ Dcv,hDcv := ⟪Dc ∪ {v}⟫
    have hDcU : M.MemberSubset Dc U := fun x hx => ((hDc x).mp hx).elim (hDU x) (fun e => e.symm ▸ hcU')
    have hDcvU : M.MemberSubset Dcv U := fun x hx => ((hDcv x).mp hx).elim (hDcU x) (fun e => e.symm ▸ hvU)
    have hDcvA : M.MemberSubset Dcv A := fun x hx => hUf.2 x (hDcvU x hx)
    have hDcf := ((h.1 Dc).mp (h.2.1.input_mem_of_pairMember hDcCc)).2
    obtain ⟨Cv,hDcvCv,_,_⟩ := geom_value Z h hDcvA (ZF.finite_insert_l I Z hw hDcf hDcv)
    have hbCv := (h.2.2.2.1 Dc Cc hDcCc b hbA v hvA hbn hvCc E Dcv V Cv hE' hDcv hEV hDcvCv).mp hvV
    exact hbB (hKU b hbK (h.2.2.1.2.1 Dcv U Cv U hDcvU hDcvCv hcU b hbCv))

theorem geom_finite_compare {ω S T : M.Domain} (hw : M.IsOmega ω)
    (hS : Finite_d I ω S) (hT : Finite_d I ω T) :
    M.CardinalLessOrEqual I S T ∨ M.CardinalLessOrEqual I T S := by
  obtain ⟨m,u,hm,hu⟩ := finite_enum Z hw hS
  obtain ⟨n,v,hn,hv⟩ := finite_enum Z hw hT
  obtain ⟨u',hu'⟩ := ZF.exists_inverseBijection Z I hu
  obtain ⟨v',hv'⟩ := ZF.exists_inverseBijection Z I hv
  have o := hw.isOrdinal (ZF.modelsKP Z)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (o.mem hm) (o.mem hn) with e|h|h
  · subst n
    exact Or.inl (ZF.exists_compositionInjection Z I hu'.1 hv.1)
  · obtain ⟨i,hi⟩ := ZF.exists_inclusionInjection Z I ((o.mem hn).transitive m h)
    obtain ⟨j,hj⟩ := ZF.exists_compositionInjection Z I hu'.1 hi
    exact Or.inl (ZF.exists_compositionInjection Z I hj hv.1)
  · obtain ⟨i,hi⟩ := ZF.exists_inclusionInjection Z I ((o.mem hm).transitive n h)
    obtain ⟨j,hj⟩ := ZF.exists_compositionInjection Z I hv'.1 hi
    exact Or.inr (ZF.exists_compositionInjection Z I hj hu.1)

theorem geom_finite_proper_not_ge {ω S T : M.Domain} (hw : M.IsOmega ω)
    (hS : Finite_d I ω S) (hT : Finite_d I ω T) (hST : M.MemberSubset S T)
    (hProper : ∃ x, M.mem x T ∧ ¬ M.mem x S) : ¬ M.CardinalLessOrEqual I T S := by
  obtain ⟨m,u,hm,hu⟩ := finite_enum Z hw hS
  obtain ⟨n,v,hn,hv⟩ := finite_enum Z hw hT
  have hmn := geom_proper_subset_lt Z hw hm hn hu hv hST hProper
  rintro ⟨g,hg⟩
  obtain ⟨u',hu'⟩ := ZF.exists_inverseBijection Z I hu
  obtain ⟨t,ht⟩ := ZF.exists_compositionInjection Z I hv.1 hg
  rcases ordinal_nat_le Z hw hn hm (ZF.exists_compositionInjection Z I ht hu'.1) with h|e
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) n ((hw.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.trans n hn m hm n hn h hmn)
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) m (e ▸ hmn)


set_predicate Candidate_d / candidate_m (f B S W) in M using I :=
  ⟪Formula.satisfies_orderedPairMem_iff(W,W,f) ∧ B⊆W ∧ ∀ x∈W, x∉B → x∈S⟫

set_predicate MaxCandidate_d / maxcandidate_m (f B S W) in M using Z,I :=
  ⟪candidate_sat_l(f,B,S,W) ∧ ∀ U, candidate_sat_l(f,B,S,U) →
    Formula.satisfies_cardinalLessOrEqual_iff(U,W)⟫

set_predicate Prune_d / prune_m (f B S Y) in M using Z,I :=
  ⟪∀ x, x∈Y ↔ x∈S ∧ ¬ ∃ W, maxcandidate_sat_l(f,B,S,W) ∧ x∈W⟫

set_predicate ProjectiveMapValue_d / projectivemapvalue_m (F f B S Y) in M using Z,I :=
  ⟪(S∈F ∧ (∀ x∈S, x∉B) ∧ prune_sat_l(f,B,S,Y)) ∨
    ((S∉F ∨ ∃ x∈S, x∈B) ∧ Formula.satisfies_extensionalEq_iff_eq(Y,S))⟫

/-- Every finite target disjoint from B has a distinct finite preimage
under the maximal-candidate pruning operation. -/
theorem geom_pruned_preimage {ω A F f D p q w B Y : M.Domain}
    (hw : M.IsOmega ω) (h : Pregeometry_d Z ω A F f) (hInf : ¬ Finite_d I ω A)
    (hs : Seed_d Z F f D p q w) (hDB : M.PairMember I D B f)
    (hYF : M.mem Y F) (hYB : ∀ x, M.mem x Y → ¬ M.mem x B) :
    ∃ S, M.mem S F ∧ (∀ x, M.mem x S → ¬ M.mem x B) ∧ S≠Y ∧ Prune_d Z f B S Y := by
  have hY := (h.1 Y).mp hYF
  have hD := (h.1 D).mp (h.2.1.input_mem_of_pairMember hDB)
  have hB := geom_value_finite Z h hDB
  obtainₛ DY,hDY := ⟪D ∪ Y⟫
  have hDYf := union_finite Z hw hD.2 hY.2 hDY
  have hDYA : M.MemberSubset DY A := fun x hx => ((hDY x).mp hx).elim (hD.1 x) (hY.1 x)
  obtain ⟨K,hDYK,hKA,hKf⟩ := geom_value Z h hDYA hDYf
  have hcK := geom_closed Z h hDYK
  have hDYsub := h.2.2.1.1 DY K hDYK
  have hDK : M.MemberSubset D K := fun x hx => hDYsub x ((hDY x).mpr (Or.inl hx))
  have hYK : M.MemberSubset Y K := fun x hx => hDYsub x ((hDY x).mpr (Or.inr hx))
  have hBK := h.2.2.1.2.1 D K B K hDK hDB hcK
  obtainₛ M₀,hM₀ := ⟪B ∪ Y⟫
  have hM₀f := union_finite Z hw hB.1 hY.2 hM₀
  obtain ⟨n,e,hn,he⟩ := finite_enum Z hw hM₀f
  obtain ⟨l,hl,hlω⟩ := hw.1.2 n hn
  obtain ⟨V,g,DV,U,hVF,hg,hDV,hDVU,hUK⟩ := geom_grow_away Z hw h hInf hDB hcK hDK hlω
  have hcU := geom_closed Z h hDVU
  have hU := geom_value_finite Z h hDVU
  have hDU : M.MemberSubset D U := fun x hx => h.2.2.1.1 DV U hDVU x ((hDV x).mpr (Or.inl hx))
  have hVU : M.MemberSubset V U := fun x hx => h.2.2.1.1 DV U hDVU x ((hDV x).mpr (Or.inr hx))
  have hBU := h.2.2.1.2.1 D U B U hDU hDB hcU
  have hKU : ∀ x, M.mem x K → M.mem x U → M.mem x B := fun x hx hy => hUK x hy hx
  have noUM : ¬ M.CardinalLessOrEqual I U M₀ := by
    rintro ⟨j,hj⟩
    obtain ⟨i,hi⟩ := ZF.exists_inclusionInjection Z I hVU
    obtain ⟨r,hr⟩ := ZF.exists_compositionInjection Z I hg.1 hi
    obtain ⟨r',hr'⟩ := ZF.exists_compositionInjection Z I hr hj
    obtain ⟨e',he'⟩ := ZF.exists_inverseBijection Z I he
    exact finite_succ_not_le Z hw hn hl (ZF.exists_compositionInjection Z I hr' he'.1)
  obtainₛ J,hJ := ⟪x∈U | x∉B⟫
  obtainₛ S,hS := ⟪Y ∪ J⟫
  have hJf := ZF.finite_subset_l I Z hU.1 (fun x hx => ((hJ x).mp hx).1)
  have hSf := union_finite Z hw hY.2 hJf hS
  have hSA : M.MemberSubset S A := fun x hx => ((hS x).mp hx).elim (hY.1 x) (fun hx => hU.2 x ((hJ x).mp hx).1)
  have hSB : ∀ x, M.mem x S → ¬ M.mem x B := fun x hx => ((hS x).mp hx).elim (hYB x) (fun hx => ((hJ x).mp hx).2)
  have hSUneq : S≠Y := by
    intro e
    have hUM : M.MemberSubset U M₀ := fun x hx => by
      classical
      by_cases hxB : M.mem x B
      · exact (hM₀ x).mpr (Or.inl hxB)
      · exact (hM₀ x).mpr (Or.inr (e ▸ ((hS x).mpr (Or.inr ((hJ x).mpr ⟨hx,hxB⟩)))))
    exact noUM (ZF.exists_inclusionInjection Z I hUM)
  have hUcan : Candidate_d Z f B S U := ⟨hcU,hBU,fun x hx hxB => (hS x).mpr (Or.inr ((hJ x).mpr ⟨hx,hxB⟩))⟩
  have max_unique (W : M.Domain) (hW : Candidate_d Z f B S W) (hUW : M.CardinalLessOrEqual I U W) :
      W=U := by
    classical
    apply Classical.byContradiction
    intro hne
    have hWf := (geom_value_finite Z h hW.1).1
    have hWYU : ∀ x, M.mem x W → M.mem x Y ∨ M.mem x U := by
      intro x hx
      by_cases hxB : M.mem x B
      · exact Or.inr (hBU x hxB)
      · exact ((hS x).mp (hW.2.2 x hx hxB)).elim Or.inl (fun h => Or.inr ((hJ x).mp h).1)
    have exb : ∃ b, M.mem b W ∧ M.mem b Y := by
      apply Classical.byContradiction
      intro no
      have sub : M.MemberSubset W U := fun x hx => (hWYU x hx).elim (fun hy => False.elim (no ⟨x,hx,hy⟩)) id
      have proper : ∃ x, M.mem x U ∧ ¬ M.mem x W := by
        apply Classical.byContradiction
        intro no'
        exact hne (Z.1.eq_of_same_members W U (fun x => ⟨sub x,fun hx =>
          Classical.byContradiction (fun h => no' ⟨x,hx,h⟩)⟩))
      exact geom_finite_proper_not_ge Z hw hWf hU.1 sub proper hUW
    have exc : ∃ c, M.mem c W ∧ M.mem c U ∧ ¬ M.mem c B := by
      apply Classical.byContradiction
      intro no
      have sub : M.MemberSubset W M₀ := by
        intro x hx
        rcases hWYU x hx with hxY|hxU
        · exact (hM₀ x).mpr (Or.inr hxY)
        · exact (hM₀ x).mpr (Or.inl (Classical.byContradiction (fun h => no ⟨x,hx,hxU,h⟩)))
      obtain ⟨i,hi⟩ := ZF.exists_inclusionInjection Z I sub
      obtain ⟨j,hj⟩ := hUW
      exact noUM (ZF.exists_compositionInjection Z I hj hi)
    obtain ⟨b,hbW,hbY⟩ := exb
    obtain ⟨c,hcW,hcU_mem,hcB⟩ := exc
    exact geom_no_mixed Z hw h hs hDB hcK hcU hW.1 hDK hDU
      (fun x hx => hW.2.1 x (h.2.2.1.1 D B hDB x hx)) hKU
      (fun x hx => (hWYU x hx).elim (fun h => Or.inl (hYK x h)) Or.inr)
      (hYK b hbY) (hYB b hbY) hbW hcU_mem hcB hcW
  have hUmax : MaxCandidate_d Z f B S U := ⟨hUcan,fun W hW => by
    rcases geom_finite_compare Z hw (geom_value_finite Z h hW.1).1 hU.1 with h|h
    · exact h
    · have e := max_unique W hW h
      subst W
      exact ZF.exists_inclusionInjection Z I (fun _ hx => hx)⟩
  refine ⟨S,(h.1 S).mpr ⟨hSA,hSf⟩,hSB,hSUneq,?_⟩
  intro x
  constructor
  · intro hx
    exact ⟨(hS x).mpr (Or.inl hx),fun ⟨W,hW,hxW⟩ => by
      have e := max_unique W hW.1 (hW.2 U hUcan)
      subst W
      exact hYB x hx (hKU x (hYK x hx) hxW)⟩
  · rintro ⟨hxS,hno⟩
    rcases (hS x).mp hxS with hxY|hxJ
    · exact hxY
    · exact False.elim (hno ⟨U,hUmax,((hJ x).mp hxJ).1⟩)

theorem projective_map_exists {ω A F f B X : M.Domain} (_h : Pregeometry_d Z ω A F f)
    (hX : M.IsPowerSetOf X A) :
    ∃ g, M.IsSetFunctionFromTo I g X X ∧
      ∀ S Y, M.PairMember I S Y g ↔ M.mem S X ∧ ProjectiveMapValue_d Z F f B S Y := by
  classical
  obtainₛ g,hg,hgread := ⟪S∈X ↦ Y∈X | ProjectiveMapValue_d(F,f,B,S,Y)⟫ using I
  case total =>
    intro S hS
    by_cases hSF : M.mem S F
    · by_cases hSB : ∀ x, M.mem x S → ¬ M.mem x B
      · obtainₛ Y,hY := ⟪x∈S | ¬ ∃ W, maxcandidate_sat_l(f,B,S,W) ∧ x∈W⟫ using I
        exact ⟨Y,Or.inl ⟨hSF,hSB,hY⟩⟩
      · have ex : ∃ x, M.mem x S ∧ M.mem x B := by
          apply Classical.byContradiction
          intro no
          exact hSB (fun x hxS hxB => no ⟨x,hxS,hxB⟩)
        exact ⟨S,Or.inr ⟨Or.inr ex,rfl⟩⟩
    · exact ⟨S,Or.inr ⟨Or.inl hSF,rfl⟩⟩
  case unique =>
    intro S _ Y Y' hY hY'
    rcases hY with ⟨hSF,hSB,hp⟩|⟨ha,eq⟩
    · rcases hY' with ⟨_,_,hp'⟩|⟨ha',_⟩
      · exact Z.1.eq_of_same_members Y Y' (fun x => (hp x).trans (hp' x).symm)
      · exact False.elim (ha'.elim (fun h => h hSF) (fun ⟨x,hx,hxB⟩ => hSB x hx hxB))
    · rcases hY' with ⟨hSF,hSB,_⟩|⟨_,eq'⟩
      · exact False.elim (ha.elim (fun h => h hSF) (fun ⟨x,hx,hxB⟩ => hSB x hx hxB))
      · exact eq.trans eq'.symm
  case bound =>
    intro S Y hSX hY
    rcases hY with ⟨hSF,hSB,hp⟩|⟨_,eq⟩
    · exact (hX Y).mpr (fun x hx => ((hX S).mp hSX) x ((hp x).mp hx).1)
    · exact eq.symm ▸ hSX
  exact ⟨g,hg,hgread⟩

/-- Source Theorem 3.2 in the exact form required by Question 6.2.
The map is defined on the full power set, and fixes its cofinite side.
On finite sets disjoint from B it prunes all largest admissible closed
blocks. Both surjectivity and noninjectivity are actual internal facts. -/
theorem projective_type_implies_power_dually_dedekind_infinite {ω A X : M.Domain}
    (hw : M.IsOmega ω) (hproj : ProjectiveType_d Z ω A) (hX : M.IsPowerSetOf X A) :
    DuallyDedekindInfinite_d Z X := by
  obtain ⟨hA,F,f,h,hn⟩ := hproj
  obtain ⟨D,p,q,w,hp,hq,hs⟩ := nondeg_seed Z hw h hn
  obtain ⟨B,hB,hBA⟩ := h.2.1.2.2 D hs.1
  obtain ⟨g,hg,hgread⟩ := projective_map_exists Z h hX (B:=B)
  have onto : M.IsSetSurjectiveOnto I g X X := by
    intro Y hY
    classical
    by_cases hYF : M.mem Y F
    · by_cases hYB : ∀ x, M.mem x Y → ¬ M.mem x B
      · obtain ⟨S,hSF,hSB,_,hprune⟩ := geom_pruned_preimage Z hw h hA.1 hs hBA hYF hYB
        have hSX := (hX S).mpr ((h.1 S).mp hSF).1
        exact ⟨S,hSX,(hgread S Y).mpr ⟨hSX,Or.inl ⟨hSF,hSB,hprune⟩⟩⟩
      · have ex : ∃ x, M.mem x Y ∧ M.mem x B := by
          apply Classical.byContradiction
          intro no
          exact hYB (fun x hx hy => no ⟨x,hx,hy⟩)
        exact ⟨Y,hY,(hgread Y Y).mpr ⟨hY,Or.inr ⟨Or.inr ex,rfl⟩⟩⟩
    · exact ⟨Y,hY,(hgread Y Y).mpr ⟨hY,Or.inr ⟨Or.inl hYF,rfl⟩⟩⟩
  obtainₛ z,hz := ⟪∅[M]⟫
  have hzF := (h.1 z).mpr ⟨fun x hx => False.elim (hz x hx),ZF.finite_empty_l I Z hw hz⟩
  have hzX := (hX z).mpr (fun x hx => False.elim (hz x hx))
  have hzB : ∀ x, M.mem x z → ¬ M.mem x B := fun x hx => False.elim (hz x hx)
  obtain ⟨S,hSF,hSB,hne,hprune⟩ := geom_pruned_preimage Z hw h hA.1 hs hBA hzF hzB
  have hSX := (hX S).mpr ((h.1 S).mp hSF).1
  have hSz := (hgread S z).mpr ⟨hSX,Or.inl ⟨hSF,hSB,hprune⟩⟩
  have hpz : Prune_d Z f B z z := fun x => ⟨fun hx => False.elim (hz x hx),fun h => h.1⟩
  have hzz := (hgread z z).mpr ⟨hzX,Or.inl ⟨hzF,hzB,hpz⟩⟩
  exact ⟨g,hg,onto,fun hinj => hne (hinj S z z hSz hzz)⟩

#print axioms projective_type_implies_power_dually_dedekind_infinite
end HuMaoShen
