import Goldberg.Q52KetonenFixed
import YesMetaZFC.SetTheory.Ideal.ClubIntersection

/-! Goldberg 4.9–4.10: actual stationary reflection from a powerset
embedding. The embedding need not preserve arbitrary external
sequences; the closure club comes from a model-internal omega iterate. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- The stationary-cut predicate avoids choosing the cutoff set; in
internal ZF it says exactly that the actual intersection S∩a is stationary. -/
set_predicate StationaryCut / stationaryCut_m (S a) in M :=
  ⟪∀ T, Oc_club_d(a,T) → ∃ x ∈ T, x ∈ S⟫

set_predicate ThinStationary / thinStationary_m (δ S) in M :=
  ⟪Oc_stationary_d(δ,S) ∧ ∃ C, Oc_club_d(δ,C) ∧
    ∀ a ∈ S, a ∈ C → ¬ StationaryCut(S,a)⟫

/-- The powerset of an ordinal is transitive and the ordinal is
the largest predicate by inclusion. -/
theorem power_ordinal_embedding_fixes_carrier {ω δ P c R j : M.Domain}
    (hw : M.IsOmega ω) (od : M.IsOrdinal δ) (pow : M.IsPowerSetOf P δ)
    (src : Smem_d J c P R) (map : Smap_d J ω c c P P j) :
    Rd_entry_d δ δ j := by
  have tr : M.TransitiveSet P := fun a aP x xa => (pow x).mpr
    (od.transitive x ((pow a).mp aP x xa))
  have δP := (pow δ).mpr (fun _ h => h)
  obtain ⟨d,dP,de⟩ := map.1.1.2.2 δ δP
  have sub := map.ordinal_le_l z hw tr tr src src de od
  exact (z.1.eq_of_same_members d δ (fun x => ⟨(pow d).mp dP x,sub x⟩)) ▸ de

/-- Goldberg 4.9. For arbitrary proper club-filter extensions and an
actual elementary powerset map realizing the stated comparison,
either the filters are included, or every source-large set reflects
on a target-positive set. Positivity is given in its exact
intersection form, quantified over every target-large set. -/
theorem ketonen_embedding_stationary_reflection
    {ω δ P c R j F G : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (pow : M.IsPowerSetOf P δ) (src : Smem_d J c P R) (map : Smap_d J ω c c P P j)
    (fil : IsFilter_d (ℳ := M) δ F) (gil : IsFilter_d (ℳ := M) δ G)
    (_proper : Proper_d G) (clubs : ∀ C, Oc_club_d δ C → M.mem C G)
    (cmp : ∀ T, M.mem T F → ∃ T', Rd_entry_d T T' j ∧ M.mem T' G) :
    M.MemberSubset F G ∨ ∀ S D, M.mem S F → M.mem D G →
      ∃ a, M.mem a D ∧ StationaryCut (M := M) S a := by
  let kp := ZF.modelsKP z
  have od := reg.1.1
  have tr : M.TransitiveSet P := fun a aP x xa => (pow x).mpr
    (od.transitive x ((pow a).mp aP x xa))
  have δfix := power_ordinal_embedding_fixes_carrier z hw od pow src map
  have image (a : M.Domain) (aδ : M.mem a δ) : ∃ a', M.mem a' δ ∧ Rd_entry_d a a' j := by
    obtain ⟨a',_,ae⟩ := map.1.1.2.2 a ((pow a).mpr (od.transitive a aδ))
    exact ⟨a',(map.member_l J z hw src src ae δfix).mp aδ,ae⟩
  obtainₛ E,hE := ⟪a ∈ δ | rd_entry0_sat_l(a,a,j)⟫ using J
  by_cases EG : M.mem E G
  · left
    intro S SF
    obtain ⟨S',Se,SG⟩ := cmp S SF
    obtain ⟨T,TG,tE,tS⟩ := gil.2.2.2 E S' EG SG
    exact gil.2.2.1 T S TG (fun a aT =>
      (map.member_l J z hw src src ((hE a).mp (tE a aT)).2 Se).mpr (tS a aT)) (fil.1 S SF)
  · right
    obtainₛ f,ff,fr := ⟪a ∈ δ ↦ b ∈ δ | rd_entry0_sat_l(a,b,j)⟫ using J
    case unique =>
      intro a _ b b' ab ab'
      exact map.1.1.1.2 a b b' ab ab'
    case bound =>
      intro a b aδ ab
      exact (map.member_l J z hw src src ab δfix).mp aδ
    obtain ⟨C,Cclub,cread⟩ := oc_fn_club_l J z hw wd reg (fn0_of_function_l kp ff)
    have CG := clubs C Cclub
    intro S D SF DG
    obtain ⟨S',Se,S'G⟩ := cmp S SF
    obtain ⟨T,TG,tC,tS⟩ := gil.2.2.2 C S' CG S'G
    obtain ⟨L,LG,lT,lD⟩ := gil.2.2.2 T D TG DG
    have movedEx : ∃ a, M.mem a L ∧ ¬ M.mem a E := by
      apply Classical.byContradiction
      intro no
      exact EG (gil.2.2.1 L E LG (fun a aL => Classical.byContradiction fun aE => no ⟨a,aL,aE⟩)
        (fun a aE => ((hE a).mp aE).1))
    obtain ⟨a,aL,aE⟩ := movedEx
    obtain ⟨aδ,al,close⟩ := (cread a).mp (tC a (lT a aL))
    obtain ⟨a',a'δ,ae⟩ := image a aδ
    have aa' : M.mem a a' := by
      have sub := map.ordinal_le_l z hw tr tr src src ae al.1
      rcases od.compare_eq_l z.1 aδ a'δ with eq | lt | gt
      · exact (aE ((hE a).mpr ⟨aδ,eq.symm ▸ ae⟩)).elim
      · exact lt
      · exact (KP.mem_irrefl_d kp a' (sub a' gt)).elim
    refine ⟨a,lD a aL,fun B Bclub => ?_⟩
    have Bδ : M.MemberSubset B δ := fun x xB => od.transitive a aδ x (Bclub.1.1 x xB)
    obtain ⟨B',_,Be⟩ := map.1.1.2.2 B ((pow B).mpr Bδ)
    have bounded : GraphDelta0 j := graphDelta0_of_smap z hw tr tr src src map
    let φ : Formula 1 2 := oc_club_m (.bound 0) (.bound 1)
    let env (x y : M.Domain) : Env M 2 := ⟨Fin.cases x (fun _ => y),fun _ => x⟩
    have transfer := bounded φ (oc_club_delta_l ..) (by decide) (env a B) (env a' B')
      (Fin.cases ae (Fin.cases Be (fun i => Fin.elim0 i)))
    rw [oc_club_sat_l,oc_club_sat_l] at transfer
    have bclub := transfer.mp Bclub
    have aB' : M.mem a B' := bclub.mem_of_limit_subset_l al aa' (fun b ba => by
      obtain ⟨x,xB,bx⟩ := Bclub.2 b ba
      have xa := Bclub.1.1 x xB
      obtain ⟨x',_,xe⟩ := image x (od.transitive a aδ x xa)
      have x'a := close x x' xa ((fr x x').mpr ⟨od.transitive a aδ x xa,xe⟩)
      exact ⟨x',x'a,map.ordinal_le_l z hw tr tr src src xe (al.1.mem xa) b bx,
        (map.member_l J z hw src src xe Be).mp xB⟩)
    let ψ : Formula 1 2 := Formula.existsMem (.bound 0) (.mem .newest (.bound 2))
    have inter := bounded ψ (.existsMem _ (.mem ..)) (by decide) (env B S) (env B' S')
      (Fin.cases Be (Fin.cases Se (fun i => Fin.elim0 i)))
    simp only [ψ,Formula.satisfies_existsMem_iff,Formula.satisfies_mem_iff] at inter
    exact inter.mpr ⟨a,aB',tS a (lT a aL)⟩

/-- Goldberg 4.10, forward implication. A powerset embedding cannot
compare distinct ultrafilter extensions of a thin stationary set.
The conclusion holds even without the extra Ketonen-function property. -/
theorem thin_stationary_embedding_included
    {ω δ P c R j F G S : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (pow : M.IsPowerSetOf P δ) (src : Smem_d J c P R) (map : Smap_d J ω c c P P j)
    (fil : IsFilter_d (ℳ := M) δ F) (gil : IsFilter_d (ℳ := M) δ G)
    (proper : Proper_d G) (clubs : ∀ C, Oc_club_d δ C → M.mem C G)
    (cmp : ∀ T, M.mem T F → ∃ T', Rd_entry_d T T' j ∧ M.mem T' G)
    (SF : M.mem S F) (SG : M.mem S G) (thin : ThinStationary (M := M) δ S) :
    M.MemberSubset F G := by
  rcases ketonen_embedding_stationary_reflection z hw wd reg pow src map fil gil proper clubs cmp with sub | reflect
  · exact sub
  · obtain ⟨C,cc,no⟩ := thin.2
    obtain ⟨D,DG,dS,dC⟩ := gil.2.2.2 S C SG (clubs C cc)
    obtain ⟨a,aD,acut⟩ := reflect S D SF DG
    exact (no a (dS a aD) (dC a aD) acut).elim

#print axioms power_ordinal_embedding_fixes_carrier
#print axioms ketonen_embedding_stationary_reflection
#print axioms thin_stationary_embedding_included
end Goldberg.Internal
