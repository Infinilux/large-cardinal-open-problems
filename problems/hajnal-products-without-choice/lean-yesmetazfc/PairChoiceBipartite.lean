import YesMetaZFC.SetTheory.Card.FiniteChoice
import YesMetaZFC.SetTheory.Card.Finite
import YesMetaZFC.Model.SetTheory.ProjectCompleteness

/-! Internal graph coloring and equivalence classes for the explicit
second clause of Banerjee Question 6.2. No host choice supplies a
model-owned family of representatives. -/
namespace BanerjeeQ62
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate Graph_d / graph_m (A R) in M using I :=
  ⟪Formula.satisfies_isRelation_iff(R) ∧
    (∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,R) → x∈A ∧ y∈A) ∧
    (∀ x∈A, ¬ Formula.satisfies_orderedPairMem_iff(x,x,R)) ∧
    ∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,R) → Formula.satisfies_orderedPairMem_iff(y,x,R)⟫

set_predicate TwoMembers_d / twomembers_m (B) in M using Z.1 :=
  ⟪∃ a b, ¬ Formula.satisfies_extensionalEq_iff_eq(a,b) ∧
    ∀ x, x∈B ↔ Formula.satisfies_extensionalEq_iff_eq(x,a) ∨ Formula.satisfies_extensionalEq_iff_eq(x,b)⟫

set_predicate PairChoice_d / pairchoice_m () bound in M using Z,I :=
  ⟪∀ F, (∀ B∈F, twomembers_sat_l(B)) →
    ∃ g, Formula.satisfies_isFunction_iff(g) ∧ Formula.satisfies_isDomain_iff(F,g) ∧
      ∀ B x, Formula.satisfies_orderedPairMem_iff(B,x,g) → x∈B⟫

set_predicate Bipartition_d / bipartition_m (A R C) in M using I :=
  ⟪C⊆A ∧ ∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,R) → (x∈C ↔ y∉C)⟫

set_predicate Bipartite_d / bipartite_m (A R) in M using Z,I :=
  ⟪∃ C, bipartition_sat_l(A,R,C)⟫

set_predicate EquivRel_d / equivrel_m (A E) in M using I :=
  ⟪Formula.satisfies_isRelation_iff(E) ∧
    (∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,E) → x∈A ∧ y∈A) ∧
    (∀ x∈A, Formula.satisfies_orderedPairMem_iff(x,x,E)) ∧
    (∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,E) →
      Formula.satisfies_orderedPairMem_iff(y,x,E)) ∧
    ∀ x y z, Formula.satisfies_orderedPairMem_iff(x,y,E) →
      Formula.satisfies_orderedPairMem_iff(y,z,E) → Formula.satisfies_orderedPairMem_iff(x,z,E)⟫

set_predicate ContainsTwoStep_d / containstwostep_m (R E) in M using I :=
  ⟪∀ x y z, Formula.satisfies_orderedPairMem_iff(x,y,R) →
    Formula.satisfies_orderedPairMem_iff(z,y,R) → Formula.satisfies_orderedPairMem_iff(x,z,E)⟫

/-- The join of all even-step paths, defined as the intersection of
all actual set-coded equivalence relations containing two-step edges. -/
set_predicate EvenEq_d / eveneq_m (A R x z) in M using Z,I :=
  ⟪x∈A ∧ z∈A ∧ ∀ E, equivrel_sat_l(A,E) → containstwostep_sat_l(R,E) →
    Formula.satisfies_orderedPairMem_iff(x,z,E)⟫

theorem even_refl {A R x : M.Domain} (hx : M.mem x A) : EvenEq_d Z A R x x :=
  ⟨hx,hx,fun _E hE _ => hE.2.2.1 x hx⟩

theorem even_symm {A R x y : M.Domain} (h : EvenEq_d Z A R x y) : EvenEq_d Z A R y x :=
  ⟨h.2.1,h.1,fun E hE htwo => hE.2.2.2.1 x y (h.2.2 E hE htwo)⟩

theorem even_trans {A R x y z : M.Domain} (h : EvenEq_d Z A R x y)
    (h' : EvenEq_d Z A R y z) : EvenEq_d Z A R x z :=
  ⟨h.1,h'.2.1,fun E hE htwo => hE.2.2.2.2 x y z (h.2.2 E hE htwo) (h'.2.2 E hE htwo)⟩

theorem even_twoStep {A R x y z : M.Domain} (hR : Graph_d Z A R)
    (hxy : M.PairMember I x y R) (hzy : M.PairMember I z y R) : EvenEq_d Z A R x z :=
  ⟨(hR.2.1 x y hxy).1,(hR.2.1 z y hzy).1,fun _E _ htwo => htwo x y z hxy hzy⟩

/-- The set of even-equivalence classes appearing among the neighbors
of a vertex, expressed without choosing representatives. -/
set_predicate NeighborImage_d / neighborimage_m (A R x t) in M using Z,I :=
  ⟪∃ y, Formula.satisfies_orderedPairMem_iff(x,y,R) ∧ eveneq_sat_l(A,R,y,t)⟫

set_predicate NeighborEq_d / neighboreq_m (A R x z) in M using Z,I :=
  ⟪∀ t, neighborimage_sat_l(A,R,x,t) ↔ neighborimage_sat_l(A,R,z,t)⟫

theorem twoStep_neighborEq {A R x y z : M.Domain} (hR : Graph_d Z A R)
    (hxy : M.PairMember I x y R) (hzy : M.PairMember I z y R) :
    NeighborEq_d Z A R x z := by
  intro t
  constructor
  · rintro ⟨u,hxu,hut⟩
    have huy : EvenEq_d Z A R u y := even_twoStep Z hR
      (hR.2.2.2 x u hxu) (hR.2.2.2 x y hxy)
    exact ⟨y,hzy,even_trans Z (even_symm Z huy) hut⟩
  · rintro ⟨u,hzu,hut⟩
    have huy := even_twoStep Z hR (hR.2.2.2 z u hzu) (hR.2.2.2 z y hzy)
    exact ⟨y,hxy,even_trans Z (even_symm Z huy) hut⟩

theorem even_neighborEq {A R x z : M.Domain} (hR : Graph_d Z A R)
    (h : EvenEq_d Z A R x z) : NeighborEq_d Z A R x z := by
  obtainₛ P,hP := ⟪A × A⟫ using I
  obtainₛ F,hF := ⟪p∈P | ∃ a b, kpair_sat_l(p,a,b) ∧ NeighborEq_d(A,R,a,b)⟫ using I
  have read a b : M.PairMember I a b F ↔ M.mem a A ∧ M.mem b A ∧ NeighborEq_d Z A R a b := by
    constructor
    · rintro ⟨p,hp,hpF⟩
      obtain ⟨hpP,c,d,hcd,heq⟩ := (hF p).mp hpF
      obtain ⟨u,hu,v,hv,huv⟩ := (hP p).mp hpP
      obtain ⟨rfl,rfl⟩ := I.injective hp hcd
      obtain ⟨rfl,rfl⟩ := I.injective hp huv
      exact ⟨hu,hv,heq⟩
    · rintro ⟨ha,hb,h⟩
      obtain ⟨p,hp⟩ := I.total a b
      exact ⟨p,hp,(hF p).mpr ⟨(hP p).mpr ⟨a,ha,b,hb,hp⟩,a,b,hp,h⟩⟩
  have hf : EquivRel_d Z A F := ⟨fun p hp => by
      obtain ⟨_,a,b,hp,_⟩ := (hF p).mp hp
      exact ⟨a,b,hp⟩,
    fun a b h => ⟨((read a b).mp h).1,((read a b).mp h).2.1⟩,
    fun a ha => (read a a).mpr ⟨ha,ha,fun _ => Iff.rfl⟩,
    fun a b h => (read b a).mpr ⟨((read a b).mp h).2.1,((read a b).mp h).1,
      fun t => (((read a b).mp h).2.2 t).symm⟩,
    fun a b c hab hbc => (read a c).mpr ⟨((read a b).mp hab).1,((read b c).mp hbc).2.1,
      fun t => (((read a b).mp hab).2.2 t).trans (((read b c).mp hbc).2.2 t)⟩⟩
  have ht : ContainsTwoStep_d Z R F := fun a b c hab hcb =>
    (read a c).mpr ⟨(hR.2.1 a b hab).1,(hR.2.1 c b hcb).1,twoStep_neighborEq Z hR hab hcb⟩
  exact ((read x z).mp (h.2.2 F hf ht)).2.2

/-- Neighbors of even-equivalent vertices are themselves
even-equivalent. -/
theorem even_neighbors {A R x z y w : M.Domain} (hR : Graph_d Z A R)
    (h : EvenEq_d Z A R x z) (hxy : M.PairMember I x y R) (hzw : M.PairMember I z w R) :
    EvenEq_d Z A R y w := by
  have hyy := even_refl Z (A:=A) (R:=R) (hR.2.1 x y hxy).2
  obtain ⟨v,hzv,hvy⟩ := (even_neighborEq Z hR h y).mp ⟨y,hxy,hyy⟩
  have hvw := even_twoStep Z hR (hR.2.2.2 z v hzv) (hR.2.2.2 z w hzw)
  exact even_trans Z (even_symm Z hvy) hvw

set_predicate Class_d / class_m (A R x C) in M using Z,I :=
  ⟪∀ z, z∈C ↔ eveneq_sat_l(A,R,x,z)⟫

theorem class_exists {A R x : M.Domain} : ∃ C, Class_d Z A R x C := by
  obtainₛ C,hC := ⟪z∈A | EvenEq_d(A,R,x,z)⟫ using I
  exact ⟨C,fun z => (hC z).trans ⟨fun h => h.2,fun h => ⟨h.2.1,h⟩⟩⟩

theorem class_unique {A R x C D : M.Domain}
    (hC : Class_d Z A R x C) (hD : Class_d Z A R x D) : C=D :=
  Z.1.eq_of_same_members C D (fun z => (hC z).trans (hD z).symm)

theorem class_eq_of_even {A R x y C D : M.Domain}
    (hC : Class_d Z A R x C) (hD : Class_d Z A R y D)
    (h : EvenEq_d Z A R x y) : C=D := by
  apply Z.1.eq_of_same_members C D
  intro z
  exact (hC z).trans ((show EvenEq_d Z A R x z ↔ EvenEq_d Z A R y z from
    ⟨fun hz => even_trans Z (even_symm Z h) hz,fun hz => even_trans Z h hz⟩).trans (hD z).symm)

theorem even_of_class_eq {A R x y C : M.Domain}
    (hC : Class_d Z A R x C) (hD : Class_d Z A R y C)
    (hy : M.mem y A) : EvenEq_d Z A R x y := (hC y).mp ((hD y).mpr (even_refl Z hy))


set_predicate UnorderedPair_d / unorderedpair_m (C D P) in M using Z.1 :=
  ⟪∀ S, S∈P ↔ Formula.satisfies_extensionalEq_iff_eq(S,C) ∨ Formula.satisfies_extensionalEq_iff_eq(S,D)⟫

set_predicate EdgeClassPair_d / edgeclasspair_m (A R P) in M using Z,I :=
  ⟪∃ x y C D, Formula.satisfies_orderedPairMem_iff(x,y,R) ∧
    class_sat_l(A,R,x,C) ∧ class_sat_l(A,R,y,D) ∧ unorderedpair_sat_l(C,D,P)⟫

set_predicate Selected_d / selected_m (A R f x) in M using Z,I :=
  ⟪∃ y C D P, Formula.satisfies_orderedPairMem_iff(x,y,R) ∧
    class_sat_l(A,R,x,C) ∧ class_sat_l(A,R,y,D) ∧ unorderedpair_sat_l(C,D,P) ∧
    Formula.satisfies_orderedPairMem_iff(P,C,f)⟫

theorem unorderedPair_exists {C D : M.Domain} : ∃ P, UnorderedPair_d C D P := by
  obtainₛ P,hP := ⟪{C,D}⟫
  exact ⟨P,hP⟩

theorem unorderedPair_unique {C D P P' : M.Domain} (hP : UnorderedPair_d C D P)
    (hP' : UnorderedPair_d C D P') : P=P' :=
  Z.1.eq_of_same_members P P' (fun S => (hP S).trans (hP' S).symm)

theorem unequal_edge_classes {A R x y C D : M.Domain} (hR : Graph_d Z A R)
    (hnone : ∀ a b, M.PairMember I a b R → ¬ EvenEq_d Z A R a b)
    (hxy : M.PairMember I x y R) (hC : Class_d Z A R x C) (hD : Class_d Z A R y D) :
    C≠D := by
  intro eq
  subst D
  exact hnone x y hxy (even_of_class_eq Z hC hD (hR.2.1 x y hxy).2)

theorem selected_iff_endpoint {A R f x y C D P : M.Domain} (hR : Graph_d Z A R)
    (hxy : M.PairMember I x y R) (hC : Class_d Z A R x C) (hD : Class_d Z A R y D)
    (hP : UnorderedPair_d C D P) :
    Selected_d Z A R f x ↔ M.PairMember I P C f := by
  constructor
  · rintro ⟨z,C',D',P',hxz,hC',hD',hP',h⟩
    have eqC := class_unique Z hC hC'
    subst C'
    have hyz := even_twoStep Z hR (hR.2.2.2 x y hxy) (hR.2.2.2 x z hxz)
    have eqD := class_eq_of_even Z hD hD' hyz
    subst D'
    have eqP := unorderedPair_unique Z hP hP'
    subst P'
    exact h
  · exact fun h => ⟨y,C,D,P,hxy,hC,hD,hP,h⟩

/-- If no edge has even-equivalent endpoints, the genuine family of
unordered pairs of adjacent equivalence classes has a choice function
by AC₂. The selected sides give a proper two-coloring. -/
theorem pairChoice_bipartite_if_no_even_edge {A R : M.Domain} (hR : Graph_d Z A R)
    (hac : PairChoice_d Z)
    (hnone : ∀ x y, M.PairMember I x y R → ¬ EvenEq_d Z A R x y) :
    Bipartite_d Z A R := by
  obtainₛ Q,hQ := ⟪𝒫(A)⟫
  obtainₛ W,hW := ⟪𝒫(Q)⟫
  obtainₛ F,hF := ⟪P∈W | EdgeClassPair_d(A,R,P)⟫ using I
  have all B (hB : M.mem B F) : TwoMembers_d B := by
    obtain ⟨_,x,y,C,D,hxy,hC,hD,hP⟩ := (hF B).mp hB
    exact ⟨C,D,unequal_edge_classes Z hR hnone hxy hC hD,hP⟩
  obtain ⟨f,hf,hdom,hpick⟩ := hac F all
  obtainₛ S,hS := ⟪x∈A | Selected_d(A,R,f,x)⟫ using I
  refine ⟨S,fun x hx => ((hS x).mp hx).1,?_⟩
  intro x y hxy
  obtain ⟨hx,hy⟩ := hR.2.1 x y hxy
  obtain ⟨C,hC⟩ := class_exists Z (A:=A) (R:=R) (x:=x)
  obtain ⟨D,hD⟩ := class_exists Z (A:=A) (R:=R) (x:=y)
  obtain ⟨P,hP⟩ := unorderedPair_exists Z (C:=C) (D:=D)
  have hCQ := (hQ C).mpr (fun z hz => ((hC z).mp hz).2.1)
  have hDQ := (hQ D).mpr (fun z hz => ((hD z).mp hz).2.1)
  have hPW : M.mem P W := (hW P).mpr (fun T hT => by
    rcases (hP T).mp hT with rfl|rfl
    · exact hCQ
    · exact hDQ)
  have hPF := (hF P).mpr ⟨hPW,x,y,C,D,hxy,hC,hD,hP⟩
  obtain ⟨T,hPT⟩ := (hdom P).mp hPF
  have hne := unequal_edge_classes Z hR hnone hxy hC hD
  have xiff : M.mem x S ↔ M.PairMember I P C f := (hS x).trans
    ((show M.mem x A ∧ Selected_d Z A R f x ↔ Selected_d Z A R f x from
      ⟨fun h => h.2,fun h => ⟨hx,h⟩⟩).trans (selected_iff_endpoint Z hR hxy hC hD hP))
  have hP' : UnorderedPair_d D C P := fun S => (hP S).trans (or_comm)
  have yiff : M.mem y S ↔ M.PairMember I P D f := (hS y).trans
    ((show M.mem y A ∧ Selected_d Z A R f y ↔ Selected_d Z A R f y from
      ⟨fun h => h.2,fun h => ⟨hy,h⟩⟩).trans
      (selected_iff_endpoint Z hR (hR.2.2.2 x y hxy) hD hC hP'))
  rcases (hP T).mp (hpick P T hPT) with eq|eq
  · subst T
    exact ⟨fun _ hyS => hne (hf.2 P C D hPT (yiff.mp hyS)),fun _ => xiff.mpr hPT⟩
  · subst T
    exact ⟨fun hxS => False.elim (hne (hf.2 P C D (xiff.mp hxS) hPT)),
      fun h => False.elim (h (yiff.mpr hPT))⟩

theorem nonbipartite_even_edge {A R : M.Domain} (hR : Graph_d Z A R)
    (hac : PairChoice_d Z) (hna : ¬ Bipartite_d Z A R) :
    ∃ x y, M.PairMember I x y R ∧ EvenEq_d Z A R x y := by
  apply Classical.byContradiction
  intro no
  exact hna (pairChoice_bipartite_if_no_even_edge Z hR hac
    (fun x y hxy hE => no ⟨x,y,hxy,hE⟩))

#print axioms pairChoice_bipartite_if_no_even_edge
#print axioms nonbipartite_even_edge
end BanerjeeQ62
