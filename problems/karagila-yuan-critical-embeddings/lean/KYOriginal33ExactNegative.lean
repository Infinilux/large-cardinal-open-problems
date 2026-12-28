import KYOriginal33FamilyReads
import KYOriginal33LocalDedekind
import KYOriginal33OldFibers
import KYOriginal33OriginalNoBucketSurjection
import KYOriginal33ActivePreservation
import KYOriginal33HighSurjectionIntegration

/-! A single actual family, in the original source symmetric model,
whose section at every active stage realizes every ordinal minimum.
This is the source side of the published rank-transfer route. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalOmega
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open PortableCohen PortableCohen.Original31 PortableMove PortableCheck
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 750000
universe u
noncomputable section
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {D Cuts : A} (Y : ExactSystem R M D Cuts)
local notation "z₀" => zero R M
local notation "z₁" => succ R M z₀
local notation "d" => nativeValues R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
local notation "P" => Cond R nativeLanguage d
local notation "BP" => codeFrame R nativeLanguage d (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local instance : Preorder P := codePreorder R nativeLanguage d (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local notation "orb" => Y.orbit R M
local notation "rs" => Y.emptySupport R M
local notation "S₀" => Y.action.stageActions R M Y.keyRead Y.supportRead Y.incidenceRead orb
local notation "ck" => literalCheck R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act z₀ (Y.orbit R M).topCondition z₀ rs (Y.orbit R M).topFixed

open FiniteRowTransfer

theorem ExactSystem.negative_original_rank33 [Countable A] {K U CT B bound : A}
    (H : Q42Composition.ActualPrepared R M K U)
    (stage : ExactStageTables R M (omega R M) K D CT Cuts)
    (below : sub R D K)
    (cofinal : ∀ b, R b K → ∃ a, R a D ∧ R b a)
    (hB : CodedSuccessorCard R M bound K B)
    (F : Set P) (f : GenericOver (obligations BP) F)
    (meet : GroundDenseMeeting R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act F)
    (W : WModelOfZF (genericMem BP F f))
    (hK : CodedInitial (genericMem BP F f) W (classOf BP F f (ck K)))
    {X T G : GenericModel BP F f}
    (hX : HierarchyStage (genericMem BP F f) W
      (succ (genericMem BP F f) W (classOf BP F f (ck K))) X)
    (e : {x // genericMem BP F f x X} → {x // genericMem BP F f x T})
    (j : Rank33Map (genericMem BP F f) (classOf BP F f (ck K)) X T G e) :
    ¬ ClosedAt (genericMem BP F f) (fun x => genericMem BP F f x T)
      (omega (genericMem BP F f) W) := by
  let V := genericMem BP F f
  let val := classOf BP F f
  let E := literalCheck_endExtension R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act z₀
    (Y.orbit R M).topCondition (Y.orbit R M).topLargest z₀ rs (Y.orbit R M).topFixed F f meet
  have ho := E.omega_map R V M W
  have hw : V (omega V W) (val (ck K)) := ho ▸ (E.mem_iff _ _).2 H.omega_mem
  intro clos
  obtain ⟨C,subI,shape,minimum,read⟩ := Y.owned_family_with_minima_and_reads R M below F f W meet
  have cof : ∀ b, V b (val (ck K)) → ∃ a, V a (val (ck D)) ∧ V b a := by
    intro b hb
    obtain ⟨b',hb',rfl⟩ := E.lift_member K b hb
    obtain ⟨a,ha,hba⟩ := cofinal b' hb'
    exact ⟨E.map a,(E.mem_iff _ _).2 ha,(E.mem_iff _ _).2 hba⟩
  have card := Y.all_actual_active_stages_initial R M H.choice stage F f meet W
  have succB := Y.actual_successor_cardinal R M H stage F f meet W hB
  obtain ⟨hCX,hIX,a,S,S',g,ha,hBa,haOrd,hS,hSS,hg,hOnto⟩ :=
    PortableGroundUltrapower.original33_candidate_has_high_surjection V W hK hw hX e j
      subI cof card shape minimum succB.2.1.1 (fun _ hx => smallness_below_coded_successor V W succB hx)
  let k := val (ck K)
  let w := omega V W
  have trX : Transitive V (fun x => V x X) :=
    hierarchy_stage_transitive V W (CodedOrdinal.succ V W hK.1) hX
  have wX : V w X := trX hw (ordinal_mem_successor_hierarchy_stage V W hK.1 hX)
  have fix := j.fixes ⟨w,wX⟩ hw
  have next (s : GenericModel BP F f) (hs : V s k) : V (succ V W s) k :=
    PortableCohen.internal_initial_succ_closed V W hK hw hs
  have old : ∀ a', V a' (val (ck D)) → ∃ B', V B' X ∧ IsRowFiber V C a' B' ∧
      ¬∃ g', FragmentInj V g' w B' := by
    intro a' ha'
    obtain ⟨B',hB',fr⟩ := source_row_fibers_owned_at_rank V W hK.1 next hX (subI a' ha') shape
    obtain ⟨s,hs,rfl⟩ := E.lift_member D a' ha'
    have fromRow (x : GenericModel BP F f) (hx : V x B') :
        ∃ ξ, x=val (singleRow R M Y.action.Q D Y.action.G Y.I Y.Inc Y.action.Act
          z₀ z₀ z₁ S₀ s hs ξ) := by
      obtain ⟨t,ht,ξ,eq,ex⟩ := (read _ _).1 ((fr x).1 hx)
      have r : s=t := E.map.injective eq
      subst t
      exact ⟨ξ,ex⟩
    refine ⟨B',hB',fr,?_⟩
    rintro ⟨g',hg'⟩
    exact Y.original_row_no_omega R M H.initial.1 ⟨omega R M,H.omega_mem⟩ below hs F f W meet B'
      fromRow ⟨g',coded_of_fragmentInj V W hg'⟩
  have Sread : IsRowFiber V (e ⟨C,hCX⟩).val a S := fun y =>
    (hS y).trans (rankGraph_edge_iff V W _ _ _).symm
  have noω := closed_target_row_has_no_owned_omega V trX j.transitive e j.elem
    ⟨C,hCX⟩ ⟨val (ck D),hIX⟩ ⟨w,wX⟩ fix old W clos ha Sread
  have noω' : ¬∃ J, CodedInjection V W w S' J := by
    rintro ⟨J,hJ⟩
    obtain ⟨i,hi⟩ := coded_inclusion V W hSS
    exact noω (coded_compose V W hJ hi)
  exact Y.actual_dedekind_image_cannot_cover R M H stage F f meet W hB.2.1 hB.2.2.1
    S' g a noω' hg (fun b hb => hOnto _ (haOrd.1 _ _ ((E.mem_iff _ _).2 hb) hBa))

#print axioms ExactSystem.negative_original_rank33
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
