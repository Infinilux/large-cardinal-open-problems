import KYSyntacticCollapseChoice
import KYSyntacticSuccessorSmallness

/-! Actual preparatory collapse closure for internally coded descending
families in arbitrary ZFC models. Assign each point in the union to
its least old row and use that row's selected injection. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open UltrapowerSentence (boundedAll)
open InternalSeed (FunctionCode)
open KYGroundModel.PortableMeasure (NamedChoice CompleteMeasure)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1550000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def FamilyFirst (x i F Q : A) : Prop :=
  FamilyContains R M x i F Q ∧ ∀ j, R j i → ¬ FamilyContains R M x j F Q

def familyFirstAt {n} (x i F Q : Fin n) : Formula n :=
  (familyContainsAt x i F Q).and (boundedAll i (.not (familyContainsAt x.succ 0 F.succ Q.succ)))

theorem realize_familyFirstAt {n} (x i F Q : Fin n) (env : Fin n → A) :
    realize R (familyFirstAt x i F Q) env ↔ FamilyFirst R M (env x) (env i) (env F) (env Q) := by
  simp only [familyFirstAt,FamilyFirst,realize,realize_model_boundedAll R,realize_familyContainsAt R M]
  rfl

theorem family_first_index {a F Q x : A} (ha : CodedOrdinal R a)
    (h : FamilyUnion R M a F Q x) : ∃ i, R i a ∧ FamilyFirst R M x i F Q := by
  let φ : Formula 4 := familyContainsAt 1 0 2 3
  have hφ : Def R (fun i => FamilyContains R M x i F Q) :=
    ⟨3,φ,![x,F,Q],fun i => realize_familyContainsAt R M 1 0 2 3 (extend i ![x,F,Q])⟩
  let C := sep R M a hφ
  have hC (i : A) : R i C ↔ R i a ∧ FamilyContains R M x i F Q := mem_sep R M _ _ _
  obtain ⟨i,hi,hi'⟩ := h
  obtain ⟨j,hj,hjmin⟩ := membership_setWF R M a C
    (fun j hj => ((hC j).1 hj).1) ⟨i,(hC i).2 ⟨hi,hi'⟩⟩
  obtain ⟨hjA,hjContains⟩ := (hC j).1 hj
  exact ⟨j,hjA,hjContains,fun l hl hp => hjmin l ((hC l).2 ⟨ha.1 l j hl hjA,hp⟩) hl⟩

theorem family_first_unique {a F Q x i j : A} (ha : CodedOrdinal R a)
    (hi : R i a) (hj : R j a) (hI : FamilyFirst R M x i F Q)
    (hJ : FamilyFirst R M x j F Q) : i=j := by
  rcases ha.2 i j hi hj with e|h|h
  · exact e
  · exact (hJ.2 i h hI.1).elim
  · exact (hI.2 j h hJ.1).elim

def FirstRowTag (F Q G x t : A) : Prop :=
  ∃ i v I, t=pair R M i v ∧ FamilyFirst R M x i F Q ∧
    ordEdge R M G i I ∧ ordEdge R M I x v

def firstRowTagF : Formula 4 :=
  .ex (.ex (.ex (.ex (.ex ((pairAt 5 4 3).and ((pairAt 3 2 1).and
    ((familyFirstAt 4 2 6 7).and ((pairMemAt 8 2 0).and (pairMemAt 0 4 1)))))))))

theorem realize_firstRowTagF (z F Q G : A) :
    realize R firstRowTagF (extend z ![F,Q,G]) ↔
      ∃ x t, z=pair R M x t ∧ FirstRowTag R M F Q G x t := by
  simp only [firstRowTagF,FirstRowTag,ordEdge,realize,realize_pairAt_any R M,
    realize_familyFirstAt R M,realize_pairMemAt_any R M]
  exact ⟨fun ⟨x,t,i,v,I,hZ,hT,hFirst,hG,hI⟩ => ⟨x,t,hZ,i,v,I,hT,hFirst,hG,hI⟩,
    fun ⟨x,t,hZ,i,v,I,hT,hFirst,hG,hI⟩ => ⟨x,t,i,v,I,hZ,hT,hFirst,hG,hI⟩⟩

theorem coded_injection_of_family_union {a F Q E K V G : A}
    (ha : CodedOrdinal R a)
    (hG : FunctionCode R M G a V)
    (hSelect : ∀ i I p, ordEdge R M G i I → ordEdge R M F i p → CodedInjection R M p K I)
    (hE : ∀ x, R x E ↔ FamilyUnion R M a F Q x) :
    ∃ J, CodedInjection R M E (product R M a K) J := by
  have hφ : Def R (fun z => ∃ x t, z=pair R M x t ∧ FirstRowTag R M F Q G x t) :=
    ⟨3,firstRowTagF,![F,Q,G],fun z => realize_firstRowTagF R M z F Q G⟩
  obtain ⟨J,hJ,hEnt⟩ := owned_graph_trace R M E (product R M a K) _ hφ
  have coord {t i v : A} (ht : R t (product R M a K)) (e : t=pair R M i v) : R i a ∧ R v K :=
    (pair_mem_product R M _ _ _ _).1 (e ▸ ht)
  refine ⟨J,CodedInjection.of_trace R M hJ hEnt ?_ ?_ ?_⟩
  · intro x hx
    obtain ⟨i,hi,hFirst⟩ := family_first_index R M ha ((hE x).1 hx)
    obtain ⟨p,_,hFp,hxp⟩ := hFirst.1
    obtain ⟨I,_,hGI⟩ := hG.total i hi
    obtain ⟨v,hv,hxv⟩ := (hSelect i I p hGI hFp).total x hxp
    exact ⟨_,(pair_mem_product R M _ _ _ _).2 ⟨hi,hv⟩,i,v,I,rfl,hFirst,hGI,hxv⟩
  · rintro x y z _ hy hz ⟨i,v,I,ey,hFi,hIi,hxv⟩ ⟨j,w,J',ez,hFj,hJj,hxw⟩
    have eij := family_first_unique R M ha (coord hy ey).1 (coord hz ez).1 hFi hFj
    subst j
    have eIJ := hG.single i I J' hIi hJj
    subst J'
    obtain ⟨p,_,hFp,_⟩ := hFi.1
    have evw := (hSelect i I p hIi hFp).single _ _ _ hxv hxw
    exact ey.trans ((congrArg (pair R M i) evw).trans ez.symm)
  · rintro x y z _ _ _ ⟨i,v,I,e₁,hFi,hIi,hxv⟩ ⟨j,w,J',e₂,_,hJj,hyw⟩
    obtain ⟨rfl,rfl⟩ := pair_inj R M (e₁.symm.trans e₂)
    have eIJ := hG.single i I J' hIi hJj
    subst J'
    obtain ⟨p,_,hFp,_⟩ := hFi.1
    exact (hSelect i I p hIi hFp).one _ _ _ hxv hyw

theorem coded_collapse_closed_chain (AC : NamedChoice R M)
    {K D B Q a F AtoK Sq : A} (pool : CodedCollapsePool R M K D B Q)
    (ha : CodedOrdinal R a) (hSize : CodedInjection R M a K AtoK)
    (hSq : CodedInjection R M (product R M K K) K Sq)
    (hF : FunctionCode R M F a Q) (desc : CodedDescending R M Q a F) :
    ∃ q, R q Q ∧ (∀ x, R x q ↔ FamilyUnion R M a F Q x) ∧ BelowHistory R M Q F q := by
  obtain ⟨q,hq⟩ := exists_coded_family_union R M a F Q
  obtain ⟨V,G,hG,hSelect⟩ := choose_coded_injections R M AC hF (fun p hp => ((pool p).1 hp).small)
  obtain ⟨J,hJ⟩ := coded_injection_of_family_union R M ha hG hSelect hq
  obtain ⟨I,hI⟩ := coded_inclusion R M (d:=K) (b:=K) (fun _ h => h)
  obtain ⟨P,hP⟩ := coded_product R M hSize hI
  obtain ⟨L,hL⟩ := coded_compose R M hJ hP
  obtain ⟨H,hH⟩ := coded_compose R M hL hSq
  refine ⟨q,(pool q).2 ⟨?_,?_,⟨H,hH⟩⟩,hq,?_⟩
  · intro x hx
    obtain ⟨_,_,p,hp,_,hxp⟩ := (hq x).1 hx
    exact ((pool p).1 hp).bound _ hxp
  · intro u x y hx hy
    obtain ⟨i,hi,p,hp,hFi,hxP⟩ := (hq _).1 hx
    obtain ⟨j,hj,r,hr,hFj,hyR⟩ := (hq _).1 hy
    rcases ha.2 i j hi hj with e|h|h
    · subst j
      have e' := hF.single i p r hFi hFj
      subst r
      exact ((pool p).1 hp).functional u x y hxP hyR
    · exact ((pool r).1 hr).functional u x y (desc i j p r hi hj h hp hr hFi hFj _ hxP) hyR
    · exact ((pool p).1 hp).functional u x y hxP (desc j i r p hj hi h hr hp hFj hFi _ hyR)
  · rintro p hp ⟨i,he⟩ x hx
    obtain ⟨i',p',hi,_,eq⟩ := hF.entries _ he
    obtain ⟨rfl,rfl⟩ := pair_inj R M eq
    exact (hq x).2 ⟨i,hi,p,hp,he,hx⟩

theorem coded_collapse_closed_through (AC : NamedChoice R M)
    {K D B Q Sq : A} (pool : CodedCollapsePool R M K D B Q) (hK : CodedOrdinal R K)
    (hSq : CodedInjection R M (product R M K K) K Sq) :
    CodedClosedThrough R M K Q := by
  intro a F ha hF hd
  have haOrd : CodedOrdinal R a := ha.elim (CodedOrdinal.member R M hK) (fun e => e.symm ▸ hK)
  have haSub : sub R a K := by
    intro x hx
    exact ha.elim (fun h => hK.1 x a hx h) (fun e => e ▸ hx)
  obtain ⟨I,hI⟩ := coded_inclusion R M haSub
  obtain ⟨q,hq,_,hLower⟩ := coded_collapse_closed_chain R M AC pool haOrd hI hSq hF hd
  exact ⟨q,hq,hLower⟩

theorem coded_collapse_closed_below_successor (AC : NamedChoice R M)
    {K D B Q bound θ a F U : A} (pool : CodedCollapsePool R M K D B Q)
    (hSucc : CodedSuccessorCard R M bound K θ) (hU : CompleteMeasure R M K U)
    (ha : R a θ) (hF : FunctionCode R M F a Q) (desc : CodedDescending R M Q a F) :
    ∃ q, R q Q ∧ (∀ x, R x q ↔ FamilyUnion R M a F Q x) ∧ BelowHistory R M Q F q := by
  have hθ := hSucc.2.1.1
  have hK := CodedOrdinal.member R M hθ hSucc.2.2.1
  obtain ⟨Sq,hSq⟩ := coded_square_of_completeMeasure R M hU hK
  obtain ⟨I,hI⟩ := smallness_below_coded_successor R M hSucc ha
  exact coded_collapse_closed_chain R M AC pool (CodedOrdinal.member R M hθ ha) hI hSq hF desc

theorem exists_literal_measured_collapse_closed (AC : NamedChoice R M) (D B : A)
    {K U : A} (hK : CodedOrdinal R K) (hU : CompleteMeasure R M K U) :
    ∃ Q, CodedCollapsePool R M K D B Q ∧ CodedClosedThrough R M K Q := by
  obtain ⟨Q,hQ⟩ := exists_codedCollapsePool R M K D B
  obtain ⟨Sq,hSq⟩ := coded_square_of_completeMeasure R M hU hK
  exact ⟨Q,hQ,coded_collapse_closed_through R M AC hQ hK hSq⟩

#print axioms coded_injection_of_family_union
#print axioms coded_collapse_closed_through
#print axioms coded_collapse_closed_below_successor
#print axioms exists_literal_measured_collapse_closed
end KaragilaYuan.SyntacticForcingModel.InternalZF
