import SortLogicRankedSemantics
import RankedTruthBisimulation

/-!
Truth invariance at every fixed finite source sort-prefix level. The
hypotheses are structural node bijections and assignment correspondences/atomic compatibility and a
back-and-forth on actual new-sort transitions, not a hypothesis about
the global satisfaction predicate.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
theoremₛ sl_level_bisim_l {n : Nat} (expand : BinarySchema n)
    (lower lower' : Option (BinarySchema n)) (ρ ρ' : Env M n)
    {s query s' query' N N' As As' K K' rk rk' Neg Neg' Con Con' Ex Ex'
      WF WF' Q Q' Base Base' SortNodes SortNodes' F G p p' a a'}
    (state : SL_state_d s N As K rk Neg Con Ex WF Q Base SortNodes)
    (state' : SL_state_d s' N' As' K' rk' Neg' Con' Ex' WF' Q' Base' SortNodes')
    (hK : M.IsOrdinal K) (hK' : M.IsOrdinal K')
    (hSyn : RankedWFTruth.Syntax_d I N K rk Neg Con Ex WF)
    (hSyn' : RankedWFTruth.Syntax_d I N' K' rk' Neg' Con' Ex' WF')
    (hq : KPair_d M query p a) (hq' : KPair_d M query' p' a')
    (d : RankedWFTruth.BisimData I N N' As As' Base Base' Neg Neg' Con Con' Ex Ex' WF WF' Q Q' F G)
    (hp : Rd_entry_d p p' F) (ha : Rd_entry_d a a' G)
    (leaves : ∀ x x' b b', Rd_entry_d x x' F → Rd_entry_d b b' G →
      (SLAtomSem expand lower ρ s Base SortNodes x b ↔
       SLAtomSem expand lower' ρ' s' Base' SortNodes' x' b')) :
    (slLevelSchema expand lower).denote ρ s query ↔
      (slLevelSchema expand lower').denote ρ' s' query' := by
  obtain_dep ⟨At,T,hAt,read,hT⟩ := sl_level_truth_exists_l Z expand lower ρ
    (s:=s) (Base:=Base) (SortNodes:=SortNodes) (As:=As) (Q:=Q) hK hSyn
  obtain_dep ⟨At',T',hAt',read',hT'⟩ := sl_level_truth_exists_l Z expand lower' ρ'
    (s:=s') (Base:=Base') (SortNodes:=SortNodes') (As:=As') (Q:=Q') hK' hSyn'
  have atom : ∀ x x' b b', Rd_entry_d x x' F → Rd_entry_d b b' G →
      (Rd_entry_d x b At ↔ Rd_entry_d x' b' At') := by
    intro x x' b b' hx hb
    have hx1 := d.nodes.1.1.input_mem_of_pairMember hx
    have hx2 := d.nodes.1.1.output_mem_of_pairMember hx
    have hb1 := (d.assign_mem b b' hb).1
    have hb2 := (d.assign_mem b b' hb).2
    exact (read x b).trans ⟨fun h => (read' x' b').mpr ⟨hx2,hb2,(leaves x x' b b' hx hb).mp h.2.2⟩,
      fun h => ⟨hx1,hb1,(leaves x x' b b' hx hb).mpr ((read' x' b').mp h).2.2⟩⟩
  let d' : RankedWFTruth.BisimData I N N' As As' At At' Neg Neg' Con Con' Ex Ex' WF WF' Q Q' F G :=
    { nodes:=d.nodes, assign_mem:=d.assign_mem, atom:=atom, neg:=d.neg, ex:=d.ex, wf:=d.wf,
      negDomain':=d.negDomain', exDomain':=d.exDomain', wfDomain':=d.wfDomain',
      con:=d.con, con':=d.con', accessF:=d.accessF, accessB:=d.accessB,
      wfAccessF:=d.wfAccessF, wfAccessB:=d.wfAccessB }
  have src := sl_level_truth_read_l Z expand lower ρ state hq
    (d.nodes.1.1.input_mem_of_pairMember hp) ((d.assign_mem a a' ha).1)
    hK hSyn hAt read hT
  have tgt := sl_level_truth_read_l Z expand lower' ρ' state' hq'
    (d.nodes.1.1.output_mem_of_pairMember hp) ((d.assign_mem a a' ha).2)
    hK' hSyn' hAt' read' hT'
  exact src.trans ((RankedWFTruth.truth_bisimulation I Z d' hK hSyn hT hT' p p' a a' hp ha).trans tgt.symm)

/-- One genuine sort transition. The two query codes are the actual
node/assignment pair codes of the existing and expanded states. -/
def SLBisimTransition {n : Nat} (expand : BinarySchema n) (ρ : Env M n)
    (s p a s' q' : M.Domain) : Prop :=
  ∃ q e e', KPair_d M q p a ∧ KPair_d M e s q ∧ KPair_d M e' s' q' ∧ expand.denote ρ e e'

/-- Structural paired-state witness. The ordinary truth table has no
sort-transition answers in it. For sort nodes the back-and-forth below
must be established by actual domain and assignment extension. -/
structure SLStateBisim {n : Nat} (expand : BinarySchema n) (ρ ρ' : Env M n)
    (related : M.Domain → M.Domain → M.Domain → M.Domain → Prop)
    (s query s' query' : M.Domain) where
  N : M.Domain
  N' : M.Domain
  As : M.Domain
  As' : M.Domain
  K : M.Domain
  K' : M.Domain
  rk : M.Domain
  rk' : M.Domain
  Neg : M.Domain
  Neg' : M.Domain
  Con : M.Domain
  Con' : M.Domain
  Ex : M.Domain
  Ex' : M.Domain
  WF : M.Domain
  WF' : M.Domain
  Q : M.Domain
  Q' : M.Domain
  Base : M.Domain
  Base' : M.Domain
  SortNodes : M.Domain
  SortNodes' : M.Domain
  F : M.Domain
  G : M.Domain
  p : M.Domain
  p' : M.Domain
  a : M.Domain
  a' : M.Domain
  state : SL_state_d s N As K rk Neg Con Ex WF Q Base SortNodes
  state' : SL_state_d s' N' As' K' rk' Neg' Con' Ex' WF' Q' Base' SortNodes'
  ordinal : M.IsOrdinal K
  ordinal' : M.IsOrdinal K'
  syn : RankedWFTruth.Syntax_d I N K rk Neg Con Ex WF
  syn' : RankedWFTruth.Syntax_d I N' K' rk' Neg' Con' Ex' WF'
  queryCode : KPair_d M query p a
  queryCode' : KPair_d M query' p' a'
  data : RankedWFTruth.BisimData I N N' As As' Base Base' Neg Neg' Con Con' Ex Ex' WF WF' Q Q' F G
  node : Rd_entry_d p p' F
  assign : Rd_entry_d a a' G
  sort : ∀ x x', Rd_entry_d x x' F → (M.mem x SortNodes ↔ M.mem x' SortNodes')
  forward : ∀ x x' b b' t r, Rd_entry_d x x' F → Rd_entry_d b b' G → M.mem x SortNodes →
    SLBisimTransition expand ρ s x b t r →
      ∃ t' r', SLBisimTransition expand ρ' s' x' b' t' r' ∧ related t r t' r'
  backward : ∀ x x' b b' t' r', Rd_entry_d x x' F → Rd_entry_d b b' G → M.mem x' SortNodes' →
    SLBisimTransition expand ρ' s' x' b' t' r' →
      ∃ t r, SLBisimTransition expand ρ s x b t r ∧ related t r t' r'

/-- Finite-level truth invariance follows by actual paired-state
back-and-forth. This includes arbitrary ranked Boolean combinations
of the bounded sort prefixes, and arbitrary ordinal formula ranks. -/
theoremₛ sl_fixed_level_bisim_l {n : Nat} (expand : BinarySchema n) (ρ ρ' : Env M n)
    (related : M.Domain → M.Domain → M.Domain → M.Domain → Prop)
    (hmatch : ∀ s q s' q', related s q s' q' →
      Nonempty (SLStateBisim Z expand ρ ρ' related s q s' q')) :
    ∀ k s q s' q', related s q s' q' →
      ((slSortSatSchema expand k).denote ρ s q ↔ (slSortSatSchema expand k).denote ρ' s' q') := by
  intro k
  induction k with
  | zero =>
    intro s q s' q' h
    obtain ⟨d⟩ := hmatch s q s' q' h
    exact sl_level_bisim_l Z expand none none ρ ρ' d.state d.state' d.ordinal d.ordinal'
      d.syn d.syn' d.queryCode d.queryCode' d.data d.node d.assign d.data.atom
  | succ k ih =>
    intro s q s' q' h
    obtain ⟨d⟩ := hmatch s q s' q' h
    apply sl_level_bisim_l Z expand (some (slSortSatSchema expand k))
      (some (slSortSatSchema expand k)) ρ ρ' d.state d.state' d.ordinal d.ordinal'
      d.syn d.syn' d.queryCode d.queryCode' d.data d.node d.assign
    intro x x' b b' hx hb
    constructor
    · rintro (h|⟨hSort,r,e,t,r',e',hr,he,he',hex,hSat⟩)
      · exact Or.inl ((d.data.atom x x' b b' hx hb).mp h)
      · obtain ⟨t',r'',⟨rq,eq,eq',hrq,heq,heq',hex'⟩,hrRel⟩ :=
          d.forward x x' b b' t r' hx hb hSort ⟨r,e,e',hr,he,he',hex⟩
        exact Or.inr ⟨(d.sort x x' hx).mp hSort,rq,eq,t',r'',eq',hrq,heq,heq',hex',
          (ih t r' t' r'' hrRel).mp hSat⟩
    · rintro (h|⟨hSort,r,e,t',r',e',hr,he,he',hex,hSat⟩)
      · exact Or.inl ((d.data.atom x x' b b' hx hb).mpr h)
      · obtain ⟨t,r'',⟨rq,eq,eq',hrq,heq,heq',hex'⟩,hrRel⟩ :=
          d.backward x x' b b' t' r' hx hb hSort ⟨r,e,e',hr,he,he',hex⟩
        exact Or.inr ⟨(d.sort x x' hx).mpr hSort,rq,eq,t,r'',eq',hrq,heq,heq',hex',
          (ih t r'' t' r' hrRel).mpr hSat⟩

#print axioms sl_level_bisim_l
#print axioms sl_fixed_level_bisim_l
end YesMetaZFC.SetTheory.Internal
