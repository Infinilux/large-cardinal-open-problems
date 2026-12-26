import Goldberg.Bounded
import Goldberg.InternalClubs

/- Reduce the transfer assumptions to bounded elementarity, two powersets,
a graph on the source events, a common set and quotient coverage. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} {Y E X F K : M.Domain}

def Local (M : Structure.{u}) (E P U a : M.Domain) :=
  a = E ∨ a = P ∨ a = U ∨ M.mem a E ∨ M.mem a P ∨ M.mem a U

/-- Only three parameters are needed. P and U are the first and second
powersets of Y. The map is unconstrained outside the indicated ranks. -/
structure Frame (M : Structure.{u}) (Y E X F K : M.Domain) where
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
    ∀ φ : Formula 1 3, Formula.IsDelta0 φ →
    (Formula.satisfies (triple M a b c) φ ↔
      Formula.satisfies (triple M (j a) (j b) (j c)) φ)
  cover : ∀ B, M.MemberSubset B X → ∃ A, M.MemberSubset A Y ∧ Same M F B (j A)
  common : ∀ C, M.mem C E → M.MemberSubset K (j C)

namespace Frame
variable (p : Frame M Y E X F K)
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
  have h := p.bounded _ _ _ a b p.le _ (.mem (.bound 0) (.bound 1))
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
      (equiv_bdd (.bound 0) (.bound 1) (.bound 2))
    rw [equiv_sat,equiv_sat] at h
    rw [p.onFilter] at h
    exact h
  on_set A B C a b c := by
    have h := p.bounded _ _ _ (p.basic c) (p.event a) (p.event b) _
      (agreeOn_bdd (.bound 0) (.bound 1) (.bound 2))
    rw [agreeOn_sat,agreeOn_sat] at h
    exact h.mp
  down := by
    have h := p.bounded _ _ _ p.lp p.le p.lu _
      (hasSection_bdd (.bound 0) (.bound 1) (.bound 2))
    rw [hasSection_sat,hasSection_sat] at h
    rw [← p.onFilter,← exists_iff z p.power p.twice,← exists_iff z p.power' p.twice']
    exact h.mpr
  up S s := by
    have h := p.bounded _ _ _ p.lp p.le (p.fam s.bound) _
      (transversal_bdd (.bound 0) (.bound 1) (.bound 2))
    rw [transversal_sat,transversal_sat] at h
    rw [p.onFilter] at h
    exact (section_iff z p.power').mp (h.mp ((section_iff z p.power).mpr s))
  mem _ s _ a := (p.member (p.event a) (p.fam s)).symm
  reflect_miss S D s ds := by
    have h := p.bounded _ _ _ p.le (p.fam s) (p.fam (S := D) (fun A a => s A (ds A a))) _
      (avoidable_bdd (.bound 0) (.bound 1) (.bound 2))
    rw [avoidable_sat,avoidable_sat] at h
    rw [p.onFilter] at h
    exact h.mpr
  push_miss S D C s ds c := by
    have h := p.bounded _ _ _ (p.basic c) (p.fam s) (p.fam (S := D) (fun A a => s A (ds A a))) _
      (avoid_bdd (.bound 0) (.bound 1) (.bound 2))
    rw [avoid_sat,avoid_sat] at h
    exact h.mp

include p in
theorem atomic (z : M.Models ZF) (em : ∀ P : Prop, P ∨ ¬P)
    (hf : IsFilter_d (ℳ := M) X F) (hk : M.mem K F) : Atomic M X F :=
  (p.rankMap z).atomic z hf hk em

end Frame

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- The original transfer interface. Properness is now supplied by `presentation_proper`
for regular uncountable δ; `FrameDataAt` below isolates the remaining input. -/
def DataAt (ω δ : M.Domain) :=
  ∀ X S F, Presentation I ω δ X S F →
    Proper_d (ℳ := M) F ∧ ∃ Y E C K, OmegaClub I ω δ C ∧ Samples M X C K ∧
      Nonempty (Frame M Y E X F K)

theorem reflect_of_data (z : M.Models ZF) {ω δ : M.Domain}
    (h : DataAt I ω δ) : ReflectionAt I ω δ := by
  intro X S F d
  obtain ⟨proper,Y',E',C,K',hc,k,⟨p⟩⟩ := h X S F d
  exact ⟨proper,Y',E',C,K',hc,k,⟨p.rankMap z⟩⟩

theorem question_of_data (z : M.Models ZF) (em : ∀ P : Prop, P ∨ ¬P)
    (input : ∃ ω δ, M.IsOmega ω ∧ M.mem ω δ ∧ M.IsRegularCardinal I δ ∧ DataAt I ω δ) :
    ∃ ω δ, M.IsOmega ω ∧ M.mem ω δ ∧ M.IsRegularCardinal I δ ∧ AnswerAt I ω δ := by
  obtain ⟨ω,δ,hw,lt,reg,h⟩ := input
  exact question_of_reflection I z em ⟨ω,δ,hw,lt,reg,reflect_of_data I z h⟩

/-- Only the common club and transfer data remain to be constructed at δ. -/
def FrameDataAt (ω δ : M.Domain) :=
  ∀ X S F, Presentation I ω δ X S F →
    ∃ Y E C K, OmegaClub I ω δ C ∧ Samples M X C K ∧
      Nonempty (Frame M Y E X F K)

theorem data_of_frameData (z : M.Models ZF) {ω δ : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal I δ)
    (h : FrameDataAt I ω δ) : DataAt I ω δ := by
  intro X S F p
  exact ⟨presentation_proper I z hw wd reg p,h X S F p⟩

theorem question_of_frameData (z : M.Models ZF) (em : ∀ P : Prop, P ∨ ¬P)
    (input : ∃ ω δ, M.IsOmega ω ∧ M.mem ω δ ∧ M.IsRegularCardinal I δ ∧ FrameDataAt I ω δ) :
    ∃ ω δ, M.IsOmega ω ∧ M.mem ω δ ∧ M.IsRegularCardinal I δ ∧ AnswerAt I ω δ := by
  obtain ⟨ω,δ,hw,wd,reg,h⟩ := input
  exact question_of_data I z em ⟨ω,δ,hw,wd,reg,data_of_frameData I z hw wd reg h⟩

end Goldberg.Internal
