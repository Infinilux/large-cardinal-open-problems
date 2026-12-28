import SortLogicFullPullback
import ClubBerkeleyCompactnessScheme

/-!
Complete native forward compactness theorem for the actual normalized
fixed-level sort logic. The truth, model-type and syntax predicates
are the concrete first-order schemas above. The pullback hypothesis
of the general frozen-record theorem is discharged by the actual
typed model construction and the world-renaming proof.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate SL_source_legal_d / sl_source_legal_m (ω te tr tv tn tc tx tw ts key φ) in M using I, Z.1, Z :=
  ⟪∃ μ τ L S Vi Vr Conf AI AR CL CT RL RT RC FL FA,
    kpair0_sat_l(key,μ,τ) ∧ SL_vocabcode_d(τ,L,S,Vi,Vr,Conf,AI,AR,CL,CT,RL,RT,RC,FL,FA) ∧
    SL_legal_raw_d(ω,μ,te,tr,tv,tn,tc,tx,tw,ts,L,φ)⟫

def slSourceEnv (ω zero one sort d Nbase Bbase te tr tv tn tc tx tw ts : M.Domain) : Env M 15 :=
  ((((((((((((((⟨fun _ => ω,fun _ => te⟩ : Env M 1).push zero).push one).push sort).push d).push Nbase).push Bbase).push te).push tr).push tv).push tn).push tc).push tx).push tw).push ts

noncomputable def slSourceTypeSchema : BinarySchema 15 where
  code := closedₛ sl_full_modeltype_m (.bound 16) (.bound 15) (.bound 14) (.bound 13)
    (.bound 12) (.bound 11) (.bound 10) (.bound 1) .newest

def slSourceSatParams : TermVector 8 17 :=
  TermVector.ofFn fun i => .bound ⟨i.val+2,by omega⟩

omit Z in theorem slSourceSatParams_closed : slSourceSatParams.FreeClosed := by
  intro i
  simp only [slSourceSatParams,TermVector.get_ofFn]
  rfl

noncomputable def slSourceSatSchema (k : Nat) : BinarySchema 15 where
  code := ClosedFormula.of_open
    (Formula.related (slContextSatSchema k) slSourceSatParams (.bound 1) .newest)
    (by apply Formula.related_freeClosed_of_closed
        · exact slSourceSatParams_closed
        · rfl
        · rfl)

noncomputable def slSourceLegalSchema : BinarySchema 15 where
  code := closedₛ sl_source_legal_m (.bound 16) (.bound 9) (.bound 8) (.bound 7)
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest

theoremₛ sl_source_type_read_l
    (ω zero one sort d Nbase Bbase te tr tv tn tc tx tw ts τ A : M.Domain) :
    slSourceTypeSchema.denote (slSourceEnv ω zero one sort d Nbase Bbase te tr tv tn tc tx tw ts) τ A ↔
      SL_full_modeltype_d Z ω zero one sort d Nbase Bbase τ A := by
  simp only [slSourceTypeSchema,schema_read,sl_full_modeltype_sat_l Z,slSourceEnv]
  rfl

omit Z in theorem sl_source_sat_params_eval
    (ω zero one sort d Nbase Bbase te tr tv tn tc tx tw ts A φ : M.Domain) :
    slSourceSatParams.evalEnv
      (((slSourceEnv ω zero one sort d Nbase Bbase te tr tv tn tc tx tw ts).push A).push φ) =
      slContextEnv te tr tv tn tc tx tw ts := by
  rw [Env.mk.injEq]
  constructor
  · funext i
    have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
        i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
    rcases hi with h|h|h|h|h|h|h|h
    · have e : i = (0 : Fin 8) := Fin.ext h
      subst i
      rfl
    · have e : i = (1 : Fin 8) := Fin.ext h
      subst i
      rfl
    · have e : i = (2 : Fin 8) := Fin.ext h
      subst i
      rfl
    · have e : i = (3 : Fin 8) := Fin.ext h
      subst i
      rfl
    · have e : i = (4 : Fin 8) := Fin.ext h
      subst i
      rfl
    · have e : i = (5 : Fin 8) := Fin.ext h
      subst i
      rfl
    · have e : i = (6 : Fin 8) := Fin.ext h
      subst i
      rfl
    · have e : i = (7 : Fin 8) := Fin.ext h
      subst i
      rfl
  · rfl

/- The context semantics is exactly the fixed-level source semantics. -/
omit Z in theoremₛ sl_source_sat_read_l (k : Nat)
    (ω zero one sort d Nbase Bbase te tr tv tn tc tx tw ts A φ : M.Domain) :
    (slSourceSatSchema k).denote (slSourceEnv ω zero one sort d Nbase Bbase te tr tv tn tc tx tw ts) A φ ↔
      (slContextSatSchema k).denote (slContextEnv te tr tv tn tc tx tw ts) A φ := by
  simp only [slSourceSatSchema,schema_read,Formula.satisfies_related_iff,sl_source_sat_params_eval,
    Term.eval_newest]
  rfl

theoremₛ sl_source_legal_read_l
    (ω zero one sort d Nbase Bbase te tr tv tn tc tx tw ts key φ : M.Domain) :
    slSourceLegalSchema.denote (slSourceEnv ω zero one sort d Nbase Bbase te tr tv tn tc tx tw ts) key φ ↔
      SL_source_legal_d Z ω te tr tv tn tc tx tw ts key φ := by
  simp only [slSourceLegalSchema,schema_read,sl_source_legal_sat_l Z,slSourceEnv]
  rfl

/-- Actual native forward compactness. All eight syntax tags and the
designated relation symbol are internal natural numbers; they may be
the fixed canonical codes. Distinct existential/WF tags ensure
the two access graphs do not interfere. -/
theoremₛ sl_club_berkeley_sort_forward_l (k : Nat)
    {ω zero one sort d Nbase Bbase te tr tv tn tc tx tw ts lam C}
    (hω : M.IsOmega ω) (hCB : CbBerkeley Z ω lam) (hC : CbClub lam C)
    (tags : M.mem te ω ∧ M.mem tr ω ∧ M.mem tv ω ∧ M.mem tn ω ∧
      M.mem tc ω ∧ M.mem tx ω ∧ M.mem tw ω ∧ M.mem ts ω)
    (diff : tx≠tw) (hdnat : M.mem d ω) :
    ∃ μ, M.mem μ C ∧ M.IsUncountableCardinal I ω μ ∧
      CbChainCompact slSourceTypeSchema (slSourceSatSchema k) slSourceLegalSchema
        (slSourceEnv ω zero one sort d Nbase Bbase te tr tv tn tc tx tw ts) μ := by
  apply cb_definable_logic_compact_l Z _ _ _ _ hω hCB hC
  intro U N c R j μ μ' τ τ' key A hU hN hUN hm map card hμLam hμ move fix indexBound hτ hkey hs ht hA
  obtain_dep ⟨A0,hA0⟩ := hs
  have hSource := (sl_source_type_read_l Z ω zero one sort d Nbase Bbase te tr tv tn tc tx tw ts τ A0).mp hA0
  have hTarget := (sl_source_type_read_l Z ω zero one sort d Nbase Bbase te tr tv tn tc tx tw ts τ' A).mp hA
  obtain_dep ⟨B,L,S,Vi,Vr,Conf,AI,AR,CL,CT,RL,RT,RC,FL,FA,typeB,vocab,truth⟩ :=
    sl_full_model_pullback_l Z hω hN hm map hU hUN hCB.1.isCardinal.1 hμLam card
      fix indexBound tags diff hdnat ht hSource hTarget
  refine ⟨B,(sl_source_type_read_l Z ..).mpr typeB,fun φ φ' hφ hlegal hφφ' hsat => ?_⟩
  obtain_dep ⟨μ0,τ0,L0,S0,Vi0,Vr0,C0,AI0,AR0,CL0,CT0,RL0,RT0,RC0,FL0,FA0,hk,vocab0,legal0⟩ :=
    (sl_source_legal_read_l Z ..).mp hlegal
  obtain ⟨em,et⟩ := kpair_injective_l M hk hkey
  subst μ0; subst τ0
  obtain ⟨eL,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := sl_vocabcode_unique_l vocab0 vocab
  subst L0
  exact (sl_source_sat_read_l k ..).mpr
    (truth k φ φ' hφ legal0 hφφ' ((sl_source_sat_read_l k ..).mp hsat))

#print axioms sl_club_berkeley_sort_forward_l
end YesMetaZFC.SetTheory.Internal
