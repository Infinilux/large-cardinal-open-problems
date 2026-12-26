import Goldberg.RestrictedWitness

/- The quotient-to-atomicity argument only uses these seven bounded tests. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} {Y E X F K : M.Domain}

inductive FrameTest : Formula 1 3 → Prop
  | member : FrameTest (.mem (.bound 0) (.bound 1))
  | equiv : FrameTest (equiv_m (.bound 0) (.bound 1) (.bound 2))
  | agree : FrameTest (agreeOn_m (.bound 0) (.bound 1) (.bound 2))
  | hasSection : FrameTest (hasSection_m (.bound 0) (.bound 1) (.bound 2))
  | transversal : FrameTest (transversal_m (.bound 0) (.bound 1) (.bound 2))
  | avoidable : FrameTest (avoidable_m (.bound 0) (.bound 1) (.bound 2))
  | avoid : FrameTest (avoid_m (.bound 0) (.bound 1) (.bound 2))

theorem FrameTest.bounded {φ : Formula 1 3} (h : FrameTest φ) : φ.IsDelta0 := by
  cases h
  · exact .mem ..
  · exact equiv_bdd ..
  · exact agreeOn_bdd ..
  · exact hasSection_bdd ..
  · exact transversal_bdd ..
  · exact avoidable_bdd ..
  · exact avoid_bdd ..

theorem FrameTest.closed {φ : Formula 1 3} (h : FrameTest φ) : φ.FreeClosed := by
  cases h <;> decide

set_predicate FrameTestPair / frameTestPair_m (a b c u v w) in M satisfies frameTestPair_sat :=
  ⟪(a ∈ b ↔ u ∈ v) ∧
    (Equivalent(a,b,c) ↔ Equivalent(u,v,w)) ∧
    (AgreeOn(a,b,c) ↔ AgreeOn(u,v,w)) ∧
    (HasSection(a,b,c) ↔ HasSection(u,v,w)) ∧
    (Transversal(a,b,c) ↔ Transversal(u,v,w)) ∧
    (Avoidable(a,b,c) ↔ Avoidable(u,v,w)) ∧
    (Avoid(a,b,c) ↔ Avoid(u,v,w))⟫

set_predicate GraphFrameTests / graphFrameTests_m (L H g) in M satisfies graphFrameTests_sat :=
  ⟪∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ u ∈ H, ∀ v ∈ H, ∀ w ∈ H,
    rd_entry0_sat_l(a,u,g) → rd_entry0_sat_l(b,v,g) → rd_entry0_sat_l(c,w,g) →
    FrameTestPair(a,b,c,u,v,w)⟫

theorem frameTestPair_bdd {n : Nat} (a b c u v w : Term n) :
    Formula.IsDelta0 (frameTestPair_m a b c u v w) :=
  .conj (.iff (.mem ..) (.mem ..))
    (.conj (.iff (equiv_bdd ..) (equiv_bdd ..))
    (.conj (.iff (agreeOn_bdd ..) (agreeOn_bdd ..))
    (.conj (.iff (hasSection_bdd ..) (hasSection_bdd ..))
    (.conj (.iff (transversal_bdd ..) (transversal_bdd ..))
    (.conj (.iff (avoidable_bdd ..) (avoidable_bdd ..))
      (.iff (avoid_bdd ..) (avoid_bdd ..)))))))

theorem graphFrameTests_bdd {n : Nat} (L H g : Term n) :
    Formula.IsDelta0 (graphFrameTests_m L H g) :=
  .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.imp (rd_entry0_delta_l ..) (frameTestPair_bdd ..)))))))))

theorem frameTestPair_iff {a b c u v w : M.Domain} :
    FrameTestPair (M := M) a b c u v w ↔
    ∀ φ : Formula 1 3, FrameTest φ →
      (Formula.satisfies (triple M a b c) φ ↔ Formula.satisfies (triple M u v w) φ) := by
  constructor
  · intro t φ h
    cases h
    · rw [Formula.satisfies_mem_iff,Formula.satisfies_mem_iff]
      exact t.1
    · rw [equiv_sat,equiv_sat]
      exact t.2.1
    · rw [agreeOn_sat,agreeOn_sat]
      exact t.2.2.1
    · rw [hasSection_sat,hasSection_sat]
      exact t.2.2.2.1
    · rw [transversal_sat,transversal_sat]
      exact t.2.2.2.2.1
    · rw [avoidable_sat,avoidable_sat]
      exact t.2.2.2.2.2.1
    · rw [avoid_sat,avoid_sat]
      exact t.2.2.2.2.2.2
  · intro h
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · have q := h _ .member
      rw [Formula.satisfies_mem_iff,Formula.satisfies_mem_iff] at q
      exact q
    · have q := h _ .equiv
      rw [equiv_sat,equiv_sat] at q
      exact q
    · have q := h _ .agree
      rw [agreeOn_sat,agreeOn_sat] at q
      exact q
    · have q := h _ .hasSection
      rw [hasSection_sat,hasSection_sat] at q
      exact q
    · have q := h _ .transversal
      rw [transversal_sat,transversal_sat] at q
      exact q
    · have q := h _ .avoidable
      rw [avoidable_sat,avoidable_sat] at q
      exact q
    · have q := h _ .avoid
      rw [avoid_sat,avoid_sat] at q
      exact q

/-- All seven tests of a restriction follow from bounded elementarity of
the larger graph. Full internal elementarity of the restriction is not
used, and nothing about the other formula codes is asserted. -/
theorem graphFrameTests_restrict {L H g r : M.Domain} (big : GraphDelta0 g)
    (read : ∀ a u, Rd_entry_d a u r → Rd_entry_d a u g) :
    GraphFrameTests (M := M) L H r := by
  intro a _ b _ c _ u _ v _ w _ au bv cw
  exact frameTestPair_iff.mpr fun φ h => big φ h.bounded h.closed
    (triple M a b c) (triple M u v w)
    (Fin.cases (read a u au) (Fin.cases (read b v bv)
      (Fin.cases (read c w cw) (fun i => Fin.elim0 i))))

structure FiniteFrame (M : Structure.{u}) (Y E X F K : M.Domain) where
  j : M.Domain → M.Domain
  P : M.Domain
  U : M.Domain
  power : M.IsPowerSetOf P Y
  twice : M.IsPowerSetOf U P
  power' : M.IsPowerSetOf (j P) X
  twice' : M.IsPowerSetOf (j U) (j P)
  onFilter : j E = F
  graph : M.Domain
  graph_spec : ∀ A, M.MemberSubset A Y → ∀ B,
    (∃ t, M.mem t graph ∧ KPair_d M t A B) ↔ j A = B
  bounded : ∀ a b c, Local M E P U a → Local M E P U b → Local M E P U c →
    ∀ φ : Formula 1 3, FrameTest φ →
    (Formula.satisfies (triple M a b c) φ ↔
      Formula.satisfies (triple M (j a) (j b) (j c)) φ)
  cover : ∀ B, M.MemberSubset B X → ∃ A, M.MemberSubset A Y ∧ Same M F B (j A)
  common : ∀ C, M.mem C E → M.MemberSubset K (j C)

namespace FiniteFrame
variable (p : FiniteFrame M Y E X F K)
abbrev loc (x : M.Domain) := Local M E p.P p.U x
theorem le : p.loc E := .inl rfl
theorem lp : p.loc p.P := .inr (.inl rfl)
theorem lu : p.loc p.U := .inr (.inr (.inl rfl))
theorem basic {C} (hc : M.mem C E) : p.loc C := .inr (.inr (.inr (.inl hc)))
theorem event {A} (a : M.MemberSubset A Y) : p.loc A :=
  .inr (.inr (.inr (.inr (.inl ((p.power _).mpr a)))))
theorem fam {S} (s : ∀ A, M.mem A S → M.MemberSubset A Y) : p.loc S :=
  .inr (.inr (.inr (.inr (.inr ((p.twice _).mpr
    (fun A ha => (p.power _).mpr (s A ha)))))))

theorem member {A B} (a : p.loc A) (b : p.loc B) : M.mem A B ↔ M.mem (p.j A) (p.j B) := by
  have h := p.bounded _ _ _ a b p.le _ .member
  rw [Formula.satisfies_mem_iff,Formula.satisfies_mem_iff] at h
  exact h

def rankMap (z : M.Models ZF) : RankMap M Y E X F K where
  j := p.j
  graph := p.graph
  graph_spec := p.graph_spec
  cover := p.cover
  common := p.common
  map_event A a := (p.power' _).mp ((p.member (p.event a) p.lp).mp ((p.power _).mpr a))
  congr A B a b := by
    have h := p.bounded _ _ _ p.le (p.event a) (p.event b) _
      .equiv
    rw [equiv_sat,equiv_sat] at h
    rw [p.onFilter] at h
    exact h
  on_set A B C a b c := by
    have h := p.bounded _ _ _ (p.basic c) (p.event a) (p.event b) _
      .agree
    rw [agreeOn_sat,agreeOn_sat] at h
    exact h.mp
  down := by
    have h := p.bounded _ _ _ p.lp p.le p.lu _
      .hasSection
    rw [hasSection_sat,hasSection_sat] at h
    rw [← p.onFilter,← exists_iff z p.power p.twice,← exists_iff z p.power' p.twice']
    exact h.mpr
  up S s := by
    have h := p.bounded _ _ _ p.lp p.le (p.fam s.bound) _
      .transversal
    rw [transversal_sat,transversal_sat] at h
    rw [p.onFilter] at h
    exact (section_iff z p.power').mp (h.mp ((section_iff z p.power).mpr s))
  mem _ s _ a := (p.member (p.event a) (p.fam s)).symm
  reflect_miss S D s ds := by
    have h := p.bounded _ _ _ p.le (p.fam s) (p.fam (S := D) (fun A a => s A (ds A a))) _
      .avoidable
    rw [avoidable_sat,avoidable_sat] at h
    rw [p.onFilter] at h
    exact h.mpr
  push_miss S D C s ds c := by
    have h := p.bounded _ _ _ (p.basic c) (p.fam s) (p.fam (S := D) (fun A a => s A (ds A a))) _
      .avoid
    rw [avoid_sat,avoid_sat] at h
    exact h.mp

include p in
theorem atomic (z : M.Models ZF) (em : ∀ P : Prop, P ∨ ¬P)
    (hf : IsFilter_d (ℳ := M) X F) (hk : M.mem K F) : Atomic M X F :=
  (p.rankMap z).atomic z hf hk em

end FiniteFrame

/-- The finite object-language certificate supplies exactly the test
field of FiniteFrame, using the graph's own actual values. -/
theorem finiteFrame_tests_of_graph {L H g P U : M.Domain}
    (z : M.Models ZF) (j : M.Domain → M.Domain)
    (tr : M.TransitiveSet L) (e : M.mem E L) (p : M.mem P L) (u : M.mem U L)
    (fn : Fn0_d L H g) (reads : RealizesGraph z j L g)
    (tests : GraphFrameTests (M := M) L H g)
    (a b c : M.Domain) (ha : Local M E P U a) (hb : Local M E P U b)
    (hc : Local M E P U c) (φ : Formula 1 3) (hφ : FrameTest φ) :
    Formula.satisfies (triple M a b c) φ ↔ Formula.satisfies (triple M (j a) (j b) (j c)) φ := by
  have sa := local_mem_segment tr e p u ha
  have sb := local_mem_segment tr e p u hb
  have sc := local_mem_segment tr e p u hc
  have ga := (reads a sa (j a)).mpr rfl
  have gb := (reads b sb (j b)).mpr rfl
  have gc := (reads c sc (j c)).mpr rfl
  exact frameTestPair_iff.mp
    (tests a sa b sb c sc (j a) (fn.bound_l ga).2 (j b) (fn.bound_l gb).2
      (j c) (fn.bound_l gc).2 ga gb gc) φ hφ

/-- No assertion about arbitrary formula codes occurs in this witness.
It uses only the seven tests consumed by the finite frame. -/
noncomputable def finiteWitnessFormula : Formula 1 6 :=
  witnessFormula (.conj (fn0_m (.bound 1) (.bound 5) (.bound 0))
    (graphFrameTests_m (.bound 1) (.bound 5) (.bound 0)))

theorem graphFrameTests_absolute (z : M.Models ZF) {L : M.Domain}
    (tr : M.TransitiveSet L) (ne : Nonempty {x : M.Domain // M.mem x L})
    (V W g : (rt_model_l L ne).Domain) :
    GraphFrameTests (M := rt_model_l L ne) V W g ↔
      GraphFrameTests (M := M) V.val W.val g.val := by
  have h := rt_model_delta_l tr ne (graphFrameTests_bdd (.bound 0) (.bound 1) (.bound 2))
    (triple (rt_model_l L ne) V W g)
  rw [graphFrameTests_sat (rt_model_ext_l z.1 tr ne),graphFrameTests_sat z.1] at h
  exact h

/-- Reflect the finite-test witness and recover the same actual set graph,
with the closure, the marked fixed point, and all seven finite tests.
No external well-foundedness of the ambient ZF model is assumed. -/
theorem reflect_finite_witness (z : M.Models ZF) {L H : M.Domain}
    {nl : Nonempty {x : M.Domain // M.mem x L}}
    {nh : Nonempty {x : M.Domain // M.mem x H}}
    (tr : M.TransitiveSet L) (j : M.Domain → M.Domain)
    (maps : ∀ a, M.mem a L → M.mem (j a) H)
    (elem : SegmentElementary (s := nl) (t := nh) j maps)
    (ω θ W B γ p : (rt_model_l L nl).Domain)
    (upper : Formula.satisfies
      (image_env_l (segmentMap (s := nl) (t := nh) j maps)
        (witnessEnv (rt_model_l L nl) ω θ W B γ p)) finiteWitnessFormula) :
    ∃ α V g : M.Domain, M.mem α θ.val ∧ M.mem V L ∧ M.mem g L ∧
      Rd_entry_d γ.val γ.val g ∧ (∃ a, M.mem a V ∧ Rd_entry_d a p.val g) ∧
      Fn0_d V W.val g ∧ GraphCloses (M := M) V W.val B.val g ∧
      GraphFrameTests (M := M) V W.val g := by
  have h := (elem finiteWitnessFormula _).mpr upper
  have ex := rt_model_ext_l z.1 tr nl
  simp only [finiteWitnessFormula,witnessFormula,Formula.satisfies_existsMem_iff,
    Formula.satisfies_exists_iff,Formula.satisfies_conj_iff] at h
  obtain ⟨α,ha,V,g,⟨fn,tests⟩,fixed,hasP,closed⟩ := h
  rw [rd_entry0_sat_l ex] at fixed
  rw [graphCloses_sat ex] at closed
  rw [graphFrameTests_sat ex] at tests
  rw [fn0_sat_l ex] at fn
  have fna := rt_model_delta_l tr nl (fn0_delta_l (.bound 0) (.bound 1) (.bound 2))
    (triple (rt_model_l L nl) V W g)
  rw [fn0_sat_l ex,fn0_sat_l z.1] at fna
  obtain ⟨a,haV,ap⟩ := hasP
  rw [rd_entry0_sat_l ex] at ap
  exact ⟨α.val,V.val,g.val,ha,V.property,g.property,
    (graphEntry_absolute z tr nl γ γ g).mp fixed,
    ⟨a.val,haV,(graphEntry_absolute z tr nl a p g).mp ap⟩,
    fna.mp fn,(graphCloses_absolute z tr nl V W B g).mp closed,
    (graphFrameTests_absolute z tr nl V W g).mp tests⟩

section FinalReduction
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- The question can be answered using the finite frame instead of
asking the downward embedding to preserve every bounded formula. -/
def FiniteDataAt (ω δ : M.Domain) :=
  ∀ X S F, Presentation I ω δ X S F →
    Proper_d (ℳ := M) F ∧ ∃ Y E C K, OmegaClub I ω δ C ∧ Samples M X C K ∧
      Nonempty (FiniteFrame M Y E X F K)

theorem question_of_finiteData (z : M.Models ZF) (em : ∀ P : Prop, P ∨ ¬ P)
    (input : ∃ ω δ, M.IsOmega ω ∧ M.mem ω δ ∧ M.IsRegularCardinal I δ ∧ FiniteDataAt I ω δ) :
    ∃ ω δ, M.IsOmega ω ∧ M.mem ω δ ∧ M.IsRegularCardinal I δ ∧ AnswerAt I ω δ := by
  obtain ⟨ω,δ,hw,lt,reg,finite⟩ := input
  refine question_of_reflection I z em ⟨ω,δ,hw,lt,reg,?_⟩
  intro X S F p
  obtain ⟨proper,Y,E,C,K,hC,samples,⟨fr⟩⟩ := finite X S F p
  exact ⟨proper,Y,E,C,K,hC,samples,⟨fr.rankMap z⟩⟩

end FinalReduction

end Goldberg.Internal
