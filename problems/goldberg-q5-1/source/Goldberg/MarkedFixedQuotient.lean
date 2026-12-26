import Goldberg.BoundedPresentation

/-! # Pointwise fixation of the actual filter quotient

A self-embedding of a limit rank fixing an uncountable regular δ
automatically fixes the sample space, the club basis (as a family),
the generated filter, the quotient and each class. The argument does
not assume that it fixes every club or every event. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF

universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- A fixed set has fixed powerset, as a set. -/
theorem smap_fixed_power {ω ρ V c R g A P : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V g)
    (e : Rd_entry_d A A g) (pow : M.IsPowerSetOf P A) : Rd_entry_d P P g := by
  have tr := v_transitive_l J rk
  have av := map.1.1.input_mem_of_pairMember e
  obtain ⟨P',_,ep⟩ := map.1.1.2.2 P (v_power_mem_l J rk lim av pow)
  have rel : ∀ x, M.mem x P ↔ M.mem x V ∧ M.MemberSubset x A := fun x => (pow x).trans
    ⟨fun h => ⟨v_subset_mem_l J rk av h,h⟩,And.right⟩
  have image := map.power_l z hw tr tr src src e ep rel
  have eq := z.1.eq_of_same_members P' P (fun x => (image x).trans (rel x).symm)
  exact eq ▸ ep

/-- The space and generated filter are uniquely determined in the
ambient model by four bounded tables carried along the same graph. -/
theorem smap_fixed_presentation {ω δ ρ V c R g X S F : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V g)
    (fixδ : Rd_entry_d δ δ g) (p : Presentation J ω δ X S F) :
    Rd_entry_d X X g ∧ Rd_entry_d F F g := by
  have tr := v_transitive_l J rk
  have dv := map.1.1.input_mem_of_pairMember fixδ
  have fw := map.omega_l J z hw tr tr src src (tr δ dv ω wd)
  have ord := reg.isCardinal.1
  have wsub := ord.transitive ω wd
  have bd : GraphDelta0 g := graphDelta0_of_smap z hw tr tr src src map
  obtainₛ P,pp := ⟪𝒫(δ)⟫
  obtainₛ T,pt := ⟪𝒫(P)⟫
  obtainₛ H,ph := ⟪𝒫(T)⟫
  have ep := smap_fixed_power z hw rk lim src map fixδ pp
  have et := smap_fixed_power z hw rk lim src map ep pt
  have eh := smap_fixed_power z hw rk lim src map et ph
  have pv := map.1.1.input_mem_of_pairMember ep
  have pool := graphPool_of_power z pp pt ph
  have ex : Rd_entry_d X X g := by
    have code := (spaceCode_iff z wsub pp pool).mpr p.space
    obtain ⟨U,_,eu⟩ := map.1.1.2.2 X (v_subset_mem_l J rk pv code.1)
    have move := bd _ (spaceCode_bdd (.bound 0) (.bound 1) (.bound 2) (.bound 3)) (by decide)
      (quadruple M ω P H X) (quadruple M ω P H U)
      (Fin.cases fw (Fin.cases ep (Fin.cases eh (Fin.cases eu (fun i => Fin.elim0 i)))))
    rw [spaceCode_sat z.1,spaceCode_sat z.1] at move
    have read := (spaceCode_iff z wsub pp pool).mp (move.mp code)
    have eq := z.1.eq_of_same_members U X (fun x => (read x).trans (p.space x).symm)
    exact eq ▸ eu
  obtainₛ Y,cof := ⟪a ∈ δ | Formula.satisfies_hasCofinalOrdinalSequence_iff(ω,a)⟫ using J
  have ey : Rd_entry_d Y Y g := by
    have code := (cofTable_iff z hw wsub ord pool).mpr cof
    obtain ⟨U,_,eu⟩ := map.1.1.2.2 Y (v_subset_mem_l J rk dv code.1)
    have move := bd _ (cofTable_bdd (.bound 0) (.bound 1) (.bound 2) (.bound 3)) (by decide)
      (quadruple M ω δ H Y) (quadruple M ω δ H U)
      (Fin.cases fw (Fin.cases fixδ (Fin.cases eh (Fin.cases eu (fun i => Fin.elim0 i)))))
    rw [cofTable_sat z.1,cofTable_sat z.1] at move
    have read := (cofTable_iff z hw wsub ord pool).mp (move.mp code)
    have eq := z.1.eq_of_same_members U Y (fun a => (read a).trans (cof a).symm)
    exact eq ▸ eu
  obtainₛ D,hD := ⟪C ∈ 𝒫(δ) | OmegaClub(ω,δ,C)⟫ using J
  have clubs C : M.mem C D ↔ OmegaClub J ω δ C :=
    (hD C).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩
  have ed : Rd_entry_d D D g := by
    have code := (clubCode_iff z pp cof).mpr clubs
    obtain ⟨U,_,eu⟩ := map.1.1.2.2 D (v_subset_mem_l J rk pv code.1)
    have move := bd _ (clubCode_bdd (.bound 0) (.bound 1) (.bound 2) (.bound 3)) (by decide)
      (quadruple M δ P Y D) (quadruple M δ P Y U)
      (Fin.cases fixδ (Fin.cases ep (Fin.cases ey (Fin.cases eu (fun i => Fin.elim0 i)))))
    rw [clubCode_sat,clubCode_sat] at move
    have read := (clubCode_iff z pp cof).mp (move.mp code)
    have eq := z.1.eq_of_same_members U D (fun C => (read C).trans (clubs C).symm)
    exact eq ▸ eu
  obtainₛ E,pe := ⟪𝒫(X)⟫
  have ee := smap_fixed_power z hw rk lim src map ex pe
  have code := filterCode_of_presentation z hw wd reg p pe clubs
  obtain ⟨U,_,eu⟩ := map.1.1.2.2 F
    (v_subset_mem_l J rk (map.1.1.input_mem_of_pairMember ee) code.1)
  have move := bd _ (filterCode_bdd (.bound 0) (.bound 1) (.bound 2) (.bound 3)) (by decide)
    (quadruple M X E D F) (quadruple M X E D U)
    (Fin.cases ex (Fin.cases ee (Fin.cases ed (Fin.cases eu (fun i => Fin.elim0 i)))))
  rw [filterCode_sat,filterCode_sat] at move
  have eq := filterCode_unique z.1 (move.mp code) code
  exact ⟨ex,eq ▸ eu⟩

/-- A graph fixing δ fixes every equivalence class of the actual quotient.
Its graph image of Q is precisely Q. -/
theorem smap_fixed_quotient {ω δ ρ V c R g X S F P Q : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V g)
    (fixδ : Rd_entry_d δ δ g) (p : Presentation J ω δ X S F)
    (pow : M.IsPowerSetOf P X) (hq : FilterQuotient (M := M) P F Q) :
    Rd_entry_d Q Q g ∧ (∀ q, M.mem q Q → Rd_entry_d q q g) ∧ GraphFull (M := M) Q Q g := by
  have tr := v_transitive_l J rk
  have bd : GraphDelta0 g := graphDelta0_of_smap z hw tr tr src src map
  obtain ⟨ex,ef⟩ := smap_fixed_presentation z hw wd reg rk lim src map fixδ p
  obtainₛ U,pu := ⟪𝒫(P)⟫
  have ep := smap_fixed_power z hw rk lim src map ex pow
  have eu := smap_fixed_power z hw rk lim src map ep pu
  have code := (boundedQuotient_iff pu).mpr hq
  have qv := v_subset_mem_l J rk (map.1.1.input_mem_of_pairMember eu) code.1
  have eqQ : Rd_entry_d Q Q g := by
    obtain ⟨W,_,ew⟩ := map.1.1.2.2 Q qv
    have move := bd _ (boundedQuotient_bdd (.bound 0) (.bound 1) (.bound 2) (.bound 3)) (by decide)
      (quadruple M P U F Q) (quadruple M P U F W)
      (Fin.cases ep (Fin.cases eu (Fin.cases ef (Fin.cases ew (fun i => Fin.elim0 i)))))
    rw [boundedQuotient_sat,boundedQuotient_sat] at move
    have eq := filterQuotient_unique z ((boundedQuotient_iff pu).mp (move.mp code)) hq
    exact eq ▸ ew
  obtain ⟨K,kf,_,agree⟩ := smap_fixed_samples z hw wd reg rk lim src map fixδ p
  have fixed q (qq : M.mem q Q) : Rd_entry_d q q g := by
    obtain ⟨A,ap,cl⟩ := (hq q).mp qq
    obtain ⟨A',_,ea⟩ := map.1.1.2.2 A (tr P (map.1.1.input_mem_of_pairMember ep) A ap)
    obtain ⟨q',_,eq⟩ := map.1.1.2.2 q (tr Q qv q qq)
    have move := bd _ (boundedClass_bdd (.bound 0) (.bound 1) (.bound 2) (.bound 3)) (by decide)
      (quadruple M P F A q) (quadruple M P F A' q')
      (Fin.cases ep (Fin.cases ef (Fin.cases ea (Fin.cases eq (fun i => Fin.elim0 i)))))
    rw [boundedClass_sat,boundedClass_sat] at move
    have cl' := boundedClass_iff.mp (move.mp (boundedClass_iff.mpr cl))
    have aa : Same M F A A' := ⟨K,kf,agree A A' ea⟩
    have same := z.1.eq_of_same_members q' q (fun B => (cl' B).trans
      (Iff.trans ⟨fun h => ⟨h.1,compose p.filter aa h.2⟩,
        fun h => ⟨h.1,compose p.filter (turn aa) h.2⟩⟩ (cl B).symm))
    exact same ▸ eq
  exact ⟨eqQ,fixed,fun q qq => ⟨q,qq,fixed q qq⟩⟩

end Goldberg.Internal
