import CCC3Base

namespace CCC3Native
open YesMetaZFC.SetTheory Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
include Z

set_predicate Fib_d / fib_m (s n V) in M using Z,I :=
  ⟪∀ a,a∈V ↔ Formula.satisfies_orderedPairMem_iff(n,a,s)⟫
set_predicate Section_d / section_m (ω C s) in M using Z,I :=
  ⟪s⊆C ∧ ∀ n∈ω, ∃ V,Finite_d(ω,V) ∧ Fib_d(s,n,V)⟫
set_predicate SectionLe_d / sectionle_m (ω x y) in M using Z,I :=
  ⟪∃ p q s t,kpair_sat_l(x,p,s) ∧ kpair_sat_l(y,q,t) ∧ (Formula.satisfies_extensionalEq_iff_eq(p,q) ∨ Formula.satisfies_extensionalEq_iff_eq(q,ω)) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(p,ω) ∧ t⊆s) ∨ (p∈ω ∧ ∀ a,Formula.satisfies_orderedPairMem_iff(p,a,t) →
      Formula.satisfies_orderedPairMem_iff(p,a,s)))⟫

theorem sectionle_read {ω x y p q s t : M.Domain} (hx : I.Codes x p s) (hy : I.Codes y q t) :
    SectionLe_d Z ω x y ↔ (p=q ∨ q=ω) ∧
      ((p=ω ∧ M.MemberSubset t s) ∨ (M.mem p ω ∧ ∀ a,M.PairMember I p a t → M.PairMember I p a s)) := by
  constructor
  · rintro ⟨p',q',s',t',hx',hy',h⟩
    obtain ⟨rfl,rfl⟩ := I.injective hx hx'
    obtain ⟨rfl,rfl⟩ := I.injective hy hy'
    exact h
  · exact fun h => ⟨p,q,s,t,hx,hy,h⟩

theorem section_empty {ω C e : M.Domain} (hw : M.IsOmega ω) (he : ∀ a,¬M.mem a e) :
    Section_d Z ω C e := by
  refine ⟨fun a ha => (he a ha).elim,fun n _ => ⟨e,ZF.finite_empty_l I Z hw he,?_⟩⟩
  intro a
  exact iff_of_false (he a) (fun ⟨p,_,hp⟩ => he p hp)

theorem section_union {ω C s t u : M.Domain} (hw : M.IsOmega ω)
    (hs : Section_d Z ω C s) (ht : Section_d Z ω C t)
    (hu : ∀ a,M.mem a u ↔ M.mem a s ∨ M.mem a t) :
    Section_d Z ω C u := by
  refine ⟨fun a ha => ((hu a).mp ha).elim (hs.1 a) (ht.1 a),fun n hn => ?_⟩
  obtain ⟨V,hV,readV⟩ := hs.2 n hn
  obtain ⟨W,hW,readW⟩ := ht.2 n hn
  obtainₛ X,hX := ⟪V ∪ W⟫
  exact ⟨X,ZF.finite_union_l I Z hw hV hW hX,fun a => by
    constructor
    · intro ha
      rcases (hX a).mp ha with ha|ha
      · obtain ⟨p,hp,hps⟩ := (readV a).mp ha
        exact ⟨p,hp,(hu p).mpr (.inl hps)⟩
      · obtain ⟨p,hp,hpt⟩ := (readW a).mp ha
        exact ⟨p,hp,(hu p).mpr (.inr hpt)⟩
    · rintro ⟨p,hp,hpu⟩
      exact (hX a).mpr (((hu p).mp hpu).elim
        (fun h => .inl ((readV a).mpr ⟨p,hp,h⟩))
        (fun h => .inr ((readW a).mpr ⟨p,hp,h⟩)))⟩

theorem section_single {ω X C n a : M.Domain} (hw : M.IsOmega ω)
    (hC : M.IsCartesianProduct I C ω X) (hn : M.mem n ω) (ha : M.mem a X) :
    ∃ s,Section_d Z ω C s ∧ ∀ m b,M.PairMember I m b s ↔ m=n ∧ b=a := by
  obtain ⟨p,hp⟩ := I.total n a
  obtain ⟨s,hs⟩ := KP.exists_singleton K p
  have read m b : M.PairMember I m b s ↔ m=n ∧ b=a := by
    constructor
    · rintro ⟨q,hq,hqs⟩
      exact I.injective (((hs q).mp hqs) ▸ hq) hp
    · rintro ⟨rfl,rfl⟩
      exact ⟨p,hp,(hs p).mpr rfl⟩
  refine ⟨s,⟨fun q hq => ((hs q).mp hq) ▸ (hC p).mpr ⟨n,hn,a,ha,hp⟩,fun m _ => ?_⟩,read⟩
  classical
  by_cases e : m=n
  · obtain ⟨V,hV⟩ := KP.exists_singleton K a
    obtain ⟨z,hz⟩ := KP.exists_empty K
    refine ⟨V,ZF.finite_insert_l I Z hw (ZF.finite_empty_l I Z hw hz)
      (fun b => (hV b).trans ⟨Or.inr,fun h => h.elim (fun h => (hz b h).elim) id⟩),fun b => ?_⟩
    exact (hV b).trans ((read m b).trans (by simp [e])).symm
  · obtain ⟨V,hV⟩ := KP.exists_empty K
    exact ⟨V,ZF.finite_empty_l I Z hw hV,fun b => iff_of_false (hV b) (fun h => e ((read m b).mp h).1)⟩

/-- Sections are exactly subsets of the atom×value graph with finite
fibers. They provide a canonical code for all legal names of a finite
subset of X under the countable atomic forcing; the second-stage
ordering is decided pointwise on the atoms below each first coordinate. -/
theorem section_iteration {ω X P : M.Domain} (hw : M.IsOmega ω)
    (hP : ∀ p,M.mem p P ↔ M.mem p ω ∨ p=ω) :
    ∃ C W J L t,
      M.IsCartesianProduct I C ω X ∧ (∀ s,M.mem s W ↔ Section_d Z ω C s) ∧
      M.IsCartesianProduct I J P W ∧
      (∀ x y,M.PairMember I x y L ↔ M.mem x J ∧ M.mem y J ∧ SectionLe_d Z ω x y) ∧
      Preorder_d Z J L ∧ Max_d Z J L t := by
  obtainₛ C,hC := ⟪ω × X⟫ using I
  obtainₛ W,hW := ⟪s∈𝒫(C) | ∀ n∈ω,∃ V,Finite_d(ω,V) ∧ Fib_d(s,n,V)⟫ using I
  obtainₛ J,hJ := ⟪P × W⟫ using I
  obtainₛ L,_rel,hL := ⟪x,y∈J | SectionLe_d(ω,x,y)⟫ using I
  have elem x (hx : M.mem x J) : ∃ p s,M.mem p P ∧ M.mem s W ∧ I.Codes x p s := by
    obtain ⟨p,hp,s,hs,h⟩ := (hJ x).mp hx
    exact ⟨p,s,hp,hs,h⟩
  have no : ¬ M.mem ω ω := KP.mem_irrefl_d K ω
  have refl : ∀ x,M.mem x J → M.PairMember I x x L := by
    intro x hx
    obtain ⟨p,s,hp,hs,hxs⟩ := elem x hx
    apply (hL x x).mpr
    refine ⟨hx,hx,(sectionle_read Z hxs hxs).mpr ⟨.inl rfl,?_⟩⟩
    rcases (hP p).mp hp with h|rfl
    · exact .inr ⟨h,fun _ h => h⟩
    · exact .inl ⟨rfl,fun _ h => h⟩
  have trans : ∀ x y z,M.PairMember I x y L → M.PairMember I y z L → M.PairMember I x z L := by
    intro x y z hxy hyz
    obtain ⟨hx,hy,hxy⟩ := (hL x y).mp hxy
    obtain ⟨_,hz,hyz⟩ := (hL y z).mp hyz
    obtain ⟨p,s,hp,hs,hxs⟩ := elem x hx
    obtain ⟨q,t,hq,ht,hyt⟩ := elem y hy
    obtain ⟨r,u,hr,hu,hzu⟩ := elem z hz
    obtain ⟨hpq,hs⟩ := (sectionle_read Z hxs hyt).mp hxy
    obtain ⟨hqr,ht⟩ := (sectionle_read Z hyt hzu).mp hyz
    refine (hL x z).mpr ⟨hx,hz,(sectionle_read Z hxs hzu).mpr
      ⟨hqr.elim (fun e => e ▸ hpq) Or.inr,?_⟩⟩
    rcases hs with ⟨hpω,hs⟩|⟨hpn,hs⟩
    · subst p
      have e : q=ω := hpq.elim Eq.symm id
      subst q
      rcases ht with ⟨_,ht⟩|⟨bad,_⟩
      · exact .inl ⟨rfl,fun a ha => hs a (ht a ha)⟩
      · exact (no bad).elim
    · refine .inr ⟨hpn,fun a ha => hs a ?_⟩
      rcases ht with ⟨_,ht⟩|⟨hqn,ht⟩
      · obtain ⟨b,hb,hbu⟩ := ha
        exact ⟨b,hb,ht b hbu⟩
      · have e : p=q := hpq.resolve_right (fun eq => no (eq ▸ hqn))
        exact e.symm ▸ ht a (e ▸ ha)
  obtain ⟨e,he⟩ := KP.exists_empty K
  have heW := (hW e).mpr (section_empty Z hw he)
  have hωP := (hP ω).mpr (.inr rfl)
  obtain ⟨t,ht⟩ := I.total ω e
  have htJ := (hJ t).mpr ⟨ω,hωP,e,heW,ht⟩
  refine ⟨C,W,J,L,t,hC,hW,hJ,hL,⟨refl,fun x y h => ⟨((hL x y).mp h).1,((hL x y).mp h).2.1⟩,trans⟩,htJ,?_⟩
  intro x hx
  obtain ⟨p,s,hp,hs,hxs⟩ := elem x hx
  refine (hL x t).mpr ⟨hx,htJ,(sectionle_read Z hxs ht).mpr ⟨.inr rfl,?_⟩⟩
  rcases (hP p).mp hp with h|rfl
  · exact .inr ⟨h,fun a ⟨b,_,hb⟩ => (he b hb).elim⟩
  · exact .inl ⟨rfl,fun a ha => (he a ha).elim⟩

end CCC3Native
