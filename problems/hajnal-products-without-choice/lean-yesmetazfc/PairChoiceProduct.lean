import PairChoiceBipartite

namespace BanerjeeQ62
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate ProductAdjacent_d / productadjacent_m (R S p q) in M using I :=
  ⟪∃ a b c d, kpair_sat_l(p,a,b) ∧ kpair_sat_l(q,c,d) ∧
    Formula.satisfies_orderedPairMem_iff(a,c,R) ∧ Formula.satisfies_orderedPairMem_iff(b,d,S)⟫

set_predicate GraphProduct_d / graphproduct_m (A R B S P T) in M using Z,I :=
  ⟪Formula.satisfies_isCartesianProduct_iff(P,A,B) ∧ Formula.satisfies_isRelation_iff(T) ∧
    ∀ p q, Formula.satisfies_orderedPairMem_iff(p,q,T) ↔
      p∈P ∧ q∈P ∧ productadjacent_sat_l(R,S,p,q)⟫

theorem product_exists {A R B S : M.Domain} :
    ∃ P T, GraphProduct_d Z A R B S P T := by
  obtainₛ P,hP := ⟪A × B⟫ using I
  obtainₛ Q,hQ := ⟪P × P⟫ using I
  obtainₛ T,hT := ⟪s∈Q | ∃ p q, kpair_sat_l(s,p,q) ∧ ProductAdjacent_d(R,S,p,q)⟫ using I
  have read p q : M.PairMember I p q T ↔ M.mem p P ∧ M.mem q P ∧ ProductAdjacent_d Z R S p q := by
    constructor
    · rintro ⟨s,hs,hsT⟩
      obtain ⟨hsQ,p',q',hs',ha⟩ := (hT s).mp hsT
      obtain ⟨u,hu,v,hv,huv⟩ := (hQ s).mp hsQ
      obtain ⟨rfl,rfl⟩ := I.injective hs hs'
      obtain ⟨rfl,rfl⟩ := I.injective hs huv
      exact ⟨hu,hv,ha⟩
    · rintro ⟨hp,hq,ha⟩
      obtain ⟨s,hs⟩ := I.total p q
      exact ⟨s,hs,(hT s).mpr ⟨(hQ s).mpr ⟨p,hp,q,hq,hs⟩,p,q,hs,ha⟩⟩
  exact ⟨P,T,hP,fun s hs => by
    obtain ⟨_,p,q,hs,_⟩ := (hT s).mp hs
    exact ⟨p,q,hs⟩,read⟩

theorem product_graph {A R B S P T : M.Domain} (hR : Graph_d Z A R)
    (hS : Graph_d Z B S) (hP : GraphProduct_d Z A R B S P T) : Graph_d Z P T := by
  refine ⟨hP.2.1,fun p q h => ⟨((hP.2.2 p q).mp h).1,((hP.2.2 p q).mp h).2.1⟩,?_,?_⟩
  · intro p _ hp
    obtain ⟨_,_,a,b,c,d,hp',hq',hac,hbd⟩ := (hP.2.2 p p).mp hp
    obtain ⟨rfl,rfl⟩ := I.injective hp' hq'
    exact hR.2.2.1 a (hR.2.1 a a hac).1 hac
  · intro p q hpq
    obtain ⟨hp,hq,a,b,c,d,hp',hq',hac,hbd⟩ := (hP.2.2 p q).mp hpq
    exact (hP.2.2 q p).mpr ⟨hq,hp,c,d,a,b,hq',hp',hR.2.2.2 a c hac,hS.2.2.2 b d hbd⟩

set_predicate Mark_d / mark_m (C x y) in M using I :=
  ⟪∃ p, kpair_sat_l(p,x,y) ∧ p∈C⟫

theorem mark_iff {C x y p : M.Domain} (hp : I.Codes p x y) :
    Mark_d C x y ↔ M.mem p C := by
  constructor
  · rintro ⟨q,hq,hqC⟩
    exact I.unique hq hp ▸ hqC
  · exact fun h => ⟨p,hp,h⟩

theorem mark_cross {A R B S P T C x x' y y' : M.Domain}
    (hR : Graph_d Z A R) (hS : Graph_d Z B S) (hP : GraphProduct_d Z A R B S P T)
    (hC : Bipartition_d Z P T C)
    (hx : M.PairMember I x x' R) (hy : M.PairMember I y y' S) :
    Mark_d C x y ↔ ¬ Mark_d C x' y' := by
  obtain ⟨p,hp⟩ := I.total x y
  obtain ⟨q,hq⟩ := I.total x' y'
  obtain ⟨hxA,hx'A⟩ := hR.2.1 x x' hx
  obtain ⟨hyB,hy'B⟩ := hS.2.1 y y' hy
  have hpP := (hP.1 p).mpr ⟨x,hxA,y,hyB,hp⟩
  have hqP := (hP.1 q).mpr ⟨x',hx'A,y',hy'B,hq⟩
  exact (mark_iff Z hp).trans ((hC.2 p q ((hP.2.2 p q).mpr
    ⟨hpP,hqP,x,y,x',y',hp,hq,hx,hy⟩)).trans (not_congr (mark_iff Z hq).symm))

set_predicate SameMark_d / samemark_m (C y x z) in M using Z,I :=
  ⟪mark_sat_l(C,x,y) ↔ mark_sat_l(C,z,y)⟫

/-- A column in a product bipartition, provided the other vertex has
a neighbor, is constant on even-equivalence classes. This follows
by taking its equality kernel, an actual equivalence relation. -/
theorem column_even_constant {A R B S P T C x z y y' : M.Domain}
    (hR : Graph_d Z A R) (hS : Graph_d Z B S) (hP : GraphProduct_d Z A R B S P T)
    (hC : Bipartition_d Z P T C) (hy : M.PairMember I y y' S)
    (h : EvenEq_d Z A R x z) : Mark_d C x y ↔ Mark_d C z y := by
  obtainₛ Q,hQ := ⟪A × A⟫ using I
  obtainₛ D,hD := ⟪p∈Q | ∃ a b, kpair_sat_l(p,a,b) ∧ SameMark_d(C,y,a,b)⟫ using I
  have read a b : M.PairMember I a b D ↔ M.mem a A ∧ M.mem b A ∧ SameMark_d C y a b := by
    constructor
    · rintro ⟨p,hp,hpD⟩
      obtain ⟨hpQ,a',b',hp',same⟩ := (hD p).mp hpD
      obtain ⟨u,hu,v,hv,huv⟩ := (hQ p).mp hpQ
      obtain ⟨rfl,rfl⟩ := I.injective hp hp'
      obtain ⟨rfl,rfl⟩ := I.injective hp huv
      exact ⟨hu,hv,same⟩
    · rintro ⟨ha,hb,same⟩
      obtain ⟨p,hp⟩ := I.total a b
      exact ⟨p,hp,(hD p).mpr ⟨(hQ p).mpr ⟨a,ha,b,hb,hp⟩,a,b,hp,same⟩⟩
  have hE : EquivRel_d Z A D := ⟨fun p hp => by
      obtain ⟨_,a,b,hp,_⟩ := (hD p).mp hp
      exact ⟨a,b,hp⟩,
    fun a b h => ⟨((read a b).mp h).1,((read a b).mp h).2.1⟩,
    fun a ha => (read a a).mpr ⟨ha,ha,Iff.rfl⟩,
    fun a b h => (read b a).mpr ⟨((read a b).mp h).2.1,((read a b).mp h).1,
      ((read a b).mp h).2.2.symm⟩,
    fun a b c hab hbc => (read a c).mpr ⟨((read a b).mp hab).1,((read b c).mp hbc).2.1,
      ((read a b).mp hab).2.2.trans ((read b c).mp hbc).2.2⟩⟩
  have htwo : ContainsTwoStep_d Z R D := fun a u b hau hbu =>
    (read a b).mpr ⟨(hR.2.1 a u hau).1,(hR.2.1 b u hbu).1,
      (mark_cross Z hR hS hP hC hau hy).trans (mark_cross Z hR hS hP hC hbu hy).symm⟩
  exact ((read x z).mp (h.2.2 D hE htwo)).2.2

/-- Stronger binary claim: under AC₂, a bipartite direct product
has a bipartite factor. -/
theorem pairChoice_bipartite_product {A R B S P T : M.Domain}
    (hac : PairChoice_d Z) (hR : Graph_d Z A R) (hS : Graph_d Z B S)
    (hP : GraphProduct_d Z A R B S P T) (hPT : Bipartite_d Z P T) :
    Bipartite_d Z A R ∨ Bipartite_d Z B S := by
  classical
  by_cases hA : Bipartite_d Z A R
  · exact Or.inl hA
  · obtain ⟨x,x',hxx',heven⟩ := nonbipartite_even_edge Z hR hac hA
    obtain ⟨C,hC⟩ := hPT
    obtainₛ D,hD := ⟪y∈B | Mark_d(C,x,y)⟫ using I
    refine Or.inr ⟨D,fun y hy => ((hD y).mp hy).1,?_⟩
    intro y z hyz
    obtain ⟨hy,hz⟩ := hS.2.1 y z hyz
    have yi : M.mem y D ↔ Mark_d C x y := (hD y).trans ⟨fun h => h.2,fun h => ⟨hy,h⟩⟩
    have zi : M.mem z D ↔ Mark_d C x z := (hD z).trans ⟨fun h => h.2,fun h => ⟨hz,h⟩⟩
    have same := column_even_constant Z hR hS hP hC (hS.2.2.2 y z hyz) heven
    exact yi.trans ((mark_cross Z hR hS hP hC hxx' hyz).trans (not_congr (same.symm.trans zi.symm)))

#print axioms pairChoice_bipartite_product
end BanerjeeQ62
