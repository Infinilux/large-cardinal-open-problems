/-
# Fuchs–Gitman–Hamkins, Question 4.12

Relative countermodel theorem in the actual native pure-membership set-theory
semantics of YesMetaZFC. See `q412_native_from_zf` and the paper proof in
`../paper/EhrenfeuchtInternalAlgebraicCounterexample.md`.

Pinned environment: Lean v4.36.0; Mathlib commit
fc4f59e577feb1a4956671bc04ac18aaaf8cd842;
YesMetaZFC commit fdf328e5e071457225cbe981b98f7091b7e341b5.

For reproducibility, use a Mathlib checkout at that revision and an official
Lean-only YesMetaZFC release cache (or build the same revision from source).
Linux x86_64 cache:
https://github.com/lanxinge/YesMetaZFC/releases/download/cache-fdf328e5e071457225cbe981b98f7091b7e341b5/YesMetaZFC-x86_64-unknown-linux-gnu-lean.tar.gz
SHA256: 0066c6ce0cf1c94c8e698799b4cb091f2e97690a8d694636443440391e2098e3

From the Mathlib checkout:
  lake env bash -c 'export LEAN_PATH=/path/to/cache/lib/lean:$LEAN_PATH;
    lean --trust=0 -DwarningAsError=true /path/to/NativeHODCountermodel.lean'

The model-existence hypothesis is essential: no unconditional consistency
of ZF or ZFC is asserted. `q412_native_from_model` also preserves every
given pure-membership theory satisfied by the input ZFC+V=HOD model.
-/
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic
import YesMetaZFC.SetTheory.InnerModel.OD.Definition
import YesMetaZFC.SetTheory.InnerModel.OD.OrderElements
import YesMetaZFC.SetTheory.InnerModel.OD.Relations
import YesMetaZFC.SetTheory.InnerModel.HOD.Definition
import YesMetaZFC.SetTheory.InnerModel.Jensen.ZF.Choice
import YesMetaZFC.Model.SetTheory.ProjectElementary
import YesMetaZFC.Model.Ultrapower
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut.Numeral
import YesMetaZFC.SetTheory.Card.Finite

open YesMetaZFC
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Logic.FirstOrder
open scoped Classical

namespace HamkinsNative

abbrev SM := YesMetaZFC.SetTheory.Structure.{0}
abbrev FM := Logic.FirstOrder.Structure.{0,0,0,0} SetTheory.signature
abbrev US := UnarySchema 0

/-- The exact pure-membership FO structure on a native set-theory model. -/
def expand (M : SM) : FM where
  Carrier := fun _ => M.Domain
  nonempty := fun _ => M.nonempty
  funcInterp f := nomatch f
  relInterp
    | .membership, .cons a (.cons b .nil) => M.mem a b

lemma reduct_expand (M : SM) : reduct (expand M) = M := by
  cases M
  rfl

def singleEnv (M : SM) (x : M.Domain) : SetTheory.Env M 0 :=
  ⟨Fin.elim0,fun _=>x⟩

def unaryTruth (M : SM) (φ : US) (x : M.Domain) : Prop :=
  φ.denote (singleEnv M x) x

noncomputable def standard (M : SM) (Z : M.Models ZF) (n : ℕ) : M.Domain :=
  (Internal.num_exists_l (ZF.modelsKP Z) n).choose

lemma standard_num (M : SM) (Z : M.Models ZF) (n : ℕ) :
    Internal.Num_d n (standard M Z n) :=
  (Internal.num_exists_l (ZF.modelsKP Z) n).choose_spec

lemma finitePair (M : SM) (Z : M.Models ZF) (F : Finset US) :
    ∃ a b : M.Domain, KP.N0_d a ∧ KP.N0_d b ∧ M.mem b a ∧
      ∀ φ ∈ F, unaryTruth M φ a ↔ unaryTruth M φ b := by
  classical
  let color : ℕ → F → Bool := fun n φ => decide (unaryTruth M φ.1 (standard M Z n))
  have hni : ¬ Function.Injective color := by
    intro h
    have : Finite ℕ := Finite.of_injective color h
    exact not_finite ℕ
  obtain ⟨i,j,he,hij⟩ := Function.not_injective_iff.mp hni
  have hφ (φ : US) (h : φ ∈ F) :
      unaryTruth M φ (standard M Z i) ↔ unaryTruth M φ (standard M Z j) := by
    have hc := congrFun he (⟨φ,h⟩ : F)
    by_cases hi : unaryTruth M φ (standard M Z i) <;>
      by_cases hj : unaryTruth M φ (standard M Z j) <;> simp_all [color]
  have hnat (k : ℕ) := Internal.num_natural_l Z.1 (standard_num M Z k)
  rcases lt_or_gt_of_ne hij with h|h
  · exact ⟨standard M Z j,standard M Z i,hnat j,hnat i,
      Internal.num_lt_l Z.1 (standard_num M Z i) (standard_num M Z j) h,
      fun φ hp => (hφ φ hp).symm⟩
  · exact ⟨standard M Z i,standard M Z j,hnat i,hnat j,
      Internal.num_lt_l Z.1 (standard_num M Z j) (standard_num M Z i) h,hφ⟩

abbrev Ix := Finset US
noncomputable def UMath : Ultrafilter Ix := Ultrafilter.of _root_.Filter.atTop

/-- The YesMetaZFC filter on finite lists of test formulas, transported from
Mathlib's certified ultrafilter extending the directed tail filter. -/
noncomputable def U : YesMetaZFC.SetTheory.Filter Ix where
  sets := fun p => {i | p i} ∈ UMath
  univ_mem := by exact Filter.univ_mem
  upward := fun {_ _} hs ht => _root_.Filter.mem_of_superset hs ht
  inter_mem := fun {_ _} hs ht => _root_.Filter.inter_mem hs ht

lemma U_tail (F : Ix) : U.sets (fun G => F ⊆ G) := by
  apply Ultrafilter.of_le (_root_.Filter.atTop : _root_.Filter Ix)
  exact Filter.eventually_atTop.mpr ⟨F,fun _ h => h⟩

lemma U_ultra : U.IsUltrafilter := by
  refine ⟨?_,?_⟩
  · intro h
    exact (_root_.Filter.empty_notMem (UMath : _root_.Filter Ix)) h
  · intro G hExt hProper s hs
    by_contra h
    have hc : U.sets (fun i => ¬s i) :=
      Ultrafilter.compl_mem_iff_notMem.mpr h
    exact hProper (G.upward (G.inter_mem hs (hExt _ hc)) (fun _ hi => hi.2 hi.1))


noncomputable def up (M : SM) : FM := Ultrapower.structure_m (expand M) U
noncomputable def N (M : SM) : SM := reduct (up M)

noncomputable def cls (M : SM) (f : Ix → M.Domain) : (N M).Domain :=
  YesMetaZFC.Model.Germ_l.class_l U f

lemma witness (M : SM) : Ultrapower.Witness_m (expand M) U := by
  apply ReducedProduct.witness_of_choice_m
  intro s P h
  exact ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩

lemma transfer_generic (M : SM) (T : SetTheory.Theory) (h : M.Models T) :
    Logic.FirstOrder.Theory.Models (up M) (fo_theory T) := by
  apply (Ultrapower.models_iff_m (expand M) U U_ultra (witness M) _).mpr
  have hE : Extensional (reduct (expand M)) := reduct_expand M ▸ h.1
  exact (models_iff hE T).mpr (reduct_expand M ▸ h)

lemma transfer_extensional (M : SM) (Z : M.Models ZF) : Extensional (N M) := by
  apply extensional_iff_l.mp
  exact transfer_generic M ZF Z _ ⟨Axioms.extensionality,.extensionality,rfl⟩

lemma transfer_models (M : SM) (Z : M.Models ZF) (T : SetTheory.Theory) (h : M.Models T) :
    (N M).Models T :=
  (models_iff (transfer_extensional M Z) T).mp (transfer_generic M T h)

lemma transfer_sent (M : SM) (Z : M.Models ZF) (s : Sentence) (hs : M.SatisfiesSentence s) :
    (N M).SatisfiesSentence s := by
  apply (sentence_correct (transfer_extensional M Z) s).mp
  have hE : Extensional (reduct (expand M)) := reduct_expand M ▸ Z.1
  have hb : (fo_sentence s).TrueIn (expand M) :=
    (sentence_correct hE s).mpr (reduct_expand M ▸ hs)
  exact ((Ultrapower.diagonal_m (expand M) U U_ultra.1).elementary_models_iff_m
    (Ultrapower.diagonal_elementary_m (expand M) U U_ultra (witness M))
    (fun p => p = fo_sentence s)).mp (fun _ hp => hp.symm ▸ hb) _ rfl

lemma transfer_mem (M : SM) (f g : Ix → M.Domain) :
    (N M).mem (cls M f) (cls M g) ↔ U.sets (fun i => M.mem (f i) (g i)) := by
  exact ReducedProduct.relation_class_m (fun _ : Ix => expand M) U
    (Ultrapower.nonempty_m (expand M)) RelationSymbol.membership (.cons f (.cons g .nil))

set_option backward.isDefEq.respectTransparency false in
/-- The actual native unary formulas transfer on the selected representatives;
the existing native Project-to-FO compiler is used without rewriting syntax. -/
lemma transfer_unary (M : SM) (Z : M.Models ZF) (φ : US) (f : Ix → M.Domain) :
    unaryTruth (N M) φ (cls M f) ↔ U.sets (fun i => unaryTruth M φ (f i)) := by
  let ℳ := expand M
  let μ : Ix → FM := fun _ => ℳ
  let hp := Ultrapower.nonempty_m (I:=Ix) ℳ
  let P := ReducedProduct.product_m μ hp
  let e : SetTheory.Env (reduct P) 1 := ⟨fun _ => f,fun _=> f⟩
  let v := native_env_l e
  have hQ : projectEnv
      (v.map (ReducedProduct.quotient_m μ U hp).map) (fun _ => cls M f) =
        (singleEnv (N M) (cls M f)).push (cls M f) := by
    unfold projectEnv singleEnv SetTheory.Env.push
    rw [SetTheory.Env.mk.injEq]
    refine ⟨?_,rfl⟩
    funext j
    have hj : j = 0 := Fin.eq_zero j
    subst j
    change YesMetaZFC.Model.Germ_l.class_l U (native_assignment_l (ℳ:=P) (fun _ : Fin 1 => f)
      (fo_bound_variable (0 : Fin 1))) = cls M f
    rw [native_bound_l]
    rfl
  have hI (i : Ix) : projectEnv
      (v.map (ReducedProduct.projection_m μ hp i).map) (fun _=> f i) =
        (singleEnv (reduct ℳ) (f i)).push (f i) := by
    rw [SetTheory.Env.mk.injEq]
    refine ⟨?_,rfl⟩
    funext j
    have hj : j = 0 := Fin.eq_zero j
    subst j
    change (native_assignment_l (ℳ:=P) (fun _ : Fin 1 => f) (fo_bound_variable (0 : Fin 1)) : Ix → M.Domain) i = f i
    rw [native_bound_l]
  have hLos := ReducedProduct.los_m μ U hp U_ultra (witness M)
    (fo_formula φ.code.erase φ.code.closed) v
  have hLeft := formula_correct (transfer_extensional M Z) φ.code.erase φ.code.closed
    (v.map (ReducedProduct.quotient_m μ U hp).map) (fun _ => cls M f)
  have hBase : Extensional (reduct ℳ) := by
    change Extensional (reduct (expand M))
    rw [reduct_expand]
    exact Z.1
  have hRight (i : Ix) := formula_correct hBase φ.code.erase φ.code.closed
    (v.map (ReducedProduct.projection_m μ hp i).map) (fun _ => f i)
  have hL : ((fo_formula φ.code.erase φ.code.closed).satisfies
      (v.map (ReducedProduct.quotient_m μ U hp).map)) ↔ unaryTruth (N M) φ (cls M f) :=
    (hLeft.trans (by rw [hQ]; rfl)).trans (UnarySchema.denote_iff φ _ _).symm
  have hR (i : Ix) : ((fo_formula φ.code.erase φ.code.closed).satisfies
      (v.map (ReducedProduct.projection_m μ hp i).map)) ↔ unaryTruth M φ (f i) := by
    have h1 := (hRight i).trans (Iff.trans (by rw [hI i]; rfl) (UnarySchema.denote_iff φ _ _).symm)
    -- Expand/reduct of the same membership structure, with proof-irrelevant
    -- nonemptiness fields.
    exact h1
  exact hL.symm.trans (hLos.trans (U.pointwise_l hR))


noncomputable def natQ : US :=
  { code := closedₛ KP.n0_m .newest }

noncomputable def hodQ : US :=
  { code := closedₛ hod_m .newest }

lemma natTruth {M : SM} (Z : M.Models ZF) (x : M.Domain) :
    unaryTruth M natQ x ↔ KP.N0_d x := by
  simp only [unaryTruth,schema_eval,natQ,KP.n0_sat_l Z.1]
  rfl

lemma hodTruth (M : SM) (x : M.Domain) :
    unaryTruth M hodQ x ↔ Hod_d x := by
  simp only [unaryTruth,schema_eval,hodQ,hod_sat_l]
  rfl

def SameType (M : SM) (a b : M.Domain) : Prop :=
  ∀ φ : US, unaryTruth M φ a ↔ unaryTruth M φ b

/-- The genuine elementary extension has two internal natural numbers,
ordered by membership, with identical complete external parameter-free types. -/
theorem native_type_pair (M : SM) (Z : M.Models ZF) :
    ∃ a b : (N M).Domain, KP.N0_d a ∧ KP.N0_d b ∧ (N M).mem b a ∧
      SameType (N M) a b := by
  let f : Ix → M.Domain := fun F => (finitePair M Z F).choose
  let g : Ix → M.Domain := fun F => (finitePair M Z F).choose_spec.choose
  have h (F : Ix) : KP.N0_d (f F) ∧ KP.N0_d (g F) ∧ M.mem (g F) (f F) ∧
      ∀ φ ∈ F, unaryTruth M φ (f F) ↔ unaryTruth M φ (g F) :=
    (finitePair M Z F).choose_spec.choose_spec
  have ZN := transfer_models M Z ZF Z
  refine ⟨cls M f,cls M g,?_,?_,?_,?_⟩
  · apply (natTruth ZN _).mp
    exact (transfer_unary M Z natQ f).mpr
      (U.upward U.univ_mem (fun F _ => (natTruth Z _).mpr (h F).1))
  · apply (natTruth ZN _).mp
    exact (transfer_unary M Z natQ g).mpr
      (U.upward U.univ_mem (fun F _ => (natTruth Z _).mpr (h F).2.1))
  · exact (transfer_mem M g f).mpr
      (U.upward U.univ_mem (fun F _ => (h F).2.2.1))
  · intro φ
    have hU : U.sets (fun F => unaryTruth M φ (f F) ↔ unaryTruth M φ (g F)) :=
      U.upward (U_tail {φ}) (fun F hF => (h F).2.2.2 φ (hF (Finset.mem_singleton_self φ)))
    exact (transfer_unary M Z φ f).trans
      ((U.congr_l hU).trans (transfer_unary M Z φ g).symm)

lemma transfer_all_hod (M : SM) (Z : M.Models ZF) (h : ∀ a : M.Domain, Hod_d a) :
    ∀ a : (N M).Domain, Hod_d a := by
  intro a
  obtain ⟨f,hf⟩ := YesMetaZFC.Model.Germ_l.exists_rep_l U a
  rw [← hf]
  exact (hodTruth _ _).mp ((transfer_unary M Z hodQ f).mpr
    (U.upward U.univ_mem (fun F _ => (hodTruth M _).mpr (h (f F)))))

/-- A set is described by a standard formula from a single parameter. -/
def DefinableFrom (M : SM) (a s : M.Domain) : Prop :=
  ∃ φ : UnarySchema 1, ∀ x, φ.denote ⟨fun _=>a,fun _=>a⟩ x ↔ x=s

lemma self_definable (M : SM) (E : Extensional M) (a : M.Domain) : DefinableFrom M a a := by
  let φ : UnarySchema 1 := { code := closedₛ Formula.extensionalEq .newest (.bound 1) }
  refine ⟨φ,fun x => ?_⟩
  rw [UnarySchema.denote_iff]
  exact Formula.satisfies_extensionalEq_iff_eq E _ _ _

/-- The source's internal ordinal algebraicity is membership in an OD
set that is finite *as computed in the model*. -/
def OAint (M : SM) {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (ω a : M.Domain) : Prop :=
  ∃ s, Finite_d I ω s ∧ Od_ext_d s ∧ M.mem a s

def AlgInt (M : SM) {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (ω a b : M.Domain) : Prop :=
  ∃ s, Finite_d I ω s ∧ M.mem b s ∧ DefinableFrom M a s

def AELint (M : SM) {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (ω : M.Domain) : Prop :=
  ∀ a b, OAint M I ω a → b ≠ a → AlgInt M I ω a b →
    ∃ φ : US, ¬ (unaryTruth M φ a ↔ unaryTruth M φ b)

lemma f_nat_finite (M : SM) (Z : M.Models ZF) {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) {ω a : M.Domain} (ha : M.mem a ω) :
    Finite_d I ω a := by
  obtain ⟨f,hf⟩ := Structure.Equinumerous.refl Z I a
  exact ⟨a,ha,f,hf.1⟩

lemma all_OA_from_OD (M : SM) (Z : M.Models ZF) {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) {ω : M.Domain} (hw : M.IsOmega ω)
    (hOD : ∀ a : M.Domain, Od_ext_d a) : ∀ a, OAint M I ω a := by
  intro a
  obtain ⟨e,he⟩ := KP.exists_empty (ZF.modelsKP Z)
  obtain ⟨s,hs⟩ := KP.exists_pair (ZF.modelsKP Z) a a
  refine ⟨s,?_,hOD s,?_⟩
  · apply ZF.finite_insert_l I Z (a:=a) hw (ZF.finite_empty_l I Z hw he)
    intro x
    exact (hs x).trans (by simp [he])
  · exact (hs a).mpr (Or.inl rfl)


/-- Actual native first-order V=HOD sentence, not an assumed enumeration. -/
noncomputable def vHOD : Sentence :=
  Sentence.forallClosure (hod_m (.newest : Term 1)) (hod_m_freeClosed _ rfl)

lemma vHOD_iff (M : SM) :
    M.SatisfiesSentence vHOD ↔ ∀ x : M.Domain, Hod_d x := by
  rw [Structure.satisfiesSentence_iff]
  have h (f : FreeVarId → M.Domain) :
      Formula.satisfies (⟨Fin.elim0,f⟩ : SetTheory.Env M 0) vHOD.formula ↔
        ∀ x : M.Domain, Hod_d x := by
    let ρ : SetTheory.Env M 0 := ⟨Fin.elim0,f⟩
    exact (Formula.satisfies_forall_iff ρ (hod_m .newest)).trans
      (forall_congr' fun x => hod_sat_l (ρ.push x) .newest)
  constructor
  · intro H
    obtain ⟨a⟩ := M.nonempty
    exact (h (fun _=>a)).mp (H (fun _=>a))
  · intro H f
    exact (h f).mpr H

/-- Any satisfiable extension of ZFC+V=HOD has a model with OD=OA_int
in which AEL_int fails. Unlike the Mathlib-only conditional core, this uses
literal first-order V=HOD and the actual upstream OD external-definition
theorem, so it has no assumption of ordinal enumeration. -/
theorem q412_native_from_model (M : SM) (Z : M.Models ZFC)
    (hHOD : M.SatisfiesSentence vHOD) (T : SetTheory.Theory) (hT : M.Models T) :
    ∃ W : SM, W.Models T ∧ W.Models ZFC ∧ W.SatisfiesSentence vHOD ∧
      ∃ I : kpair_convention_l.Interpretation W, ∃ ω : W.Domain,
        W.IsOmega ω ∧
        (∀ a : W.Domain, Od_ext_d a) ∧
        (∀ a : W.Domain, OAint W I ω a) ∧
        ¬ AELint W I ω := by
  have ZF0 := ZFC.models_zf_l Z
  let W := N M
  have ZW : W.Models ZFC := transfer_models M ZF0 ZFC Z
  have ZFW := ZFC.models_zf_l ZW
  have hHODW : W.SatisfiesSentence vHOD := transfer_sent M ZF0 _ hHOD
  have hOD : ∀ a : W.Domain, Od_ext_d a :=
    fun a => (od_iff_external_l ZFW).mp (hod_od_l ((vHOD_iff W).mp hHODW a))
  let I := kpair_interpretation_l W ZFW.1 (KP.exists_pair (ZF.modelsKP ZFW))
  obtain ⟨ω,hω,hNat⟩ := KPi.exists_omega_l (ZF.models_kpi_l ZFW)
  have hOA := all_OA_from_OD W ZFW I hω hOD
  obtain ⟨a,b,ha,_hb,hab,ht⟩ := native_type_pair M ZF0
  have hne : b ≠ a := fun e => KP.mem_irrefl_d (ZF.modelsKP ZFW) a (e ▸ hab)
  have hAlg : AlgInt W I ω a b :=
    ⟨a,f_nat_finite W ZFW I ((hNat a).mpr ha),hab,self_definable W ZFW.1 a⟩
  refine ⟨W,transfer_models M ZF0 T hT,ZW,hHODW,I,ω,hω,hOD,hOA,?_⟩
  intro h
  obtain ⟨φ,hφ⟩ := h a b (hOA a) hne hAlg
  exact hφ (ht φ)

#print axioms native_type_pair
#print axioms q412_native_from_model


/-- In a literal native model of ZF+V=L, every element is OD:
its constructible stage is OD from its ordinal level, and so is the
restriction of the parameter-free Jensen well-order to that stage.
The upstream native ordinal-collapse theorem supplies definability of
each element of the stage. -/
theorem vl_all_od (M : SM) (Z : M.Models ZF) (hVL : M.SatisfiesSentence Axioms.vl_axiom) :
    ∀ x : M.Domain, Od_d x := by
  let K := ZF.modelsKP Z
  let KI := ZF.models_kpi_l Z
  let I := kp_pair_l K
  intro x
  let ρ : SetTheory.Env M 0 := singleEnv M x
  have hall' : ∀ y : M.Domain, L_d y :=
    (vl_sat_l K ρ.free).mp ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp hVL ρ.free)
  obtain ⟨a,X,⟨ha,hX⟩,hx⟩ := hall' x
  let ψ : UnarySchema 1 := {code := closedₛ jh_value_m (.bound 1) .newest}
  let η : SetTheory.Env M 1 := ⟨fun _=>a,fun _=>a⟩
  have odX : Od_d X := by
    apply od_of_unique_l Z ψ η (fun _ => ha)
    intro Y
    simp only [schema_eval,ψ,jh_value_sat_l]
    exact ⟨fun hY => jh_value_unique_l KI hY hX,fun e => e.symm ▸ hX⟩
  have hglobal := (gw_sentence_sat_l Z.1 js_less_s.schema ρ).mp
    ((Structure.satisfiesSentence_iff M js_universe_s).mp (js_universe_l KI hVL) ρ.free)
  obtain ⟨ω,hω⟩ := ZF.exists_omega Z
  obtain ⟨R,hR,hrel,law⟩ := ob_relation_l Z ω js_less_s.schema ρ
    (fun i => i.elim0) (ob_of_od_l Z ω odX)
  have odR := (ob_ordinal_parameter_l Z (hω.isOrdinal K)).mp hR
  have hwo : M.IsSetCodedWellOrder I R X := by
    refine ⟨⟨hrel.1,⟨?_,?_⟩,?_⟩,?_⟩
    · intro y hy hyy
      exact hglobal.1 y ((law y y).mp hyy).2.2
    · intro y hy z hz w hw hyz hzw
      exact (law y w).mpr ⟨hy,hw,hglobal.2.1 y z w
        ((law y z).mp hyz).2.2 ((law z w).mp hzw).2.2⟩
    · intro y hy z hz
      rcases hglobal.2.2.1 y z with he|he|he
      · exact Or.inl (fun t => he ▸ Iff.rfl)
      · exact Or.inr (Or.inl ((law y z).mpr ⟨hy,hz,he⟩))
      · exact Or.inr (Or.inr ((law z y).mpr ⟨hz,hy,he⟩))
    · intro S hsub hnon
      obtain ⟨y,hy,hmin⟩ := hglobal.2.2.2.1 S hnon
      refine ⟨y,hy,fun z hz => ?_⟩
      rcases hmin z hz with he|he
      · exact Or.inl (fun t => he ▸ Iff.rfl)
      · exact Or.inr ((law y z).mpr ⟨hsub y hy,hsub z hz,he⟩)
  exact od_order_element_l Z odX odR hwo hx

theorem vl_vhod (M : SM) (Z : M.Models ZF) (hVL : M.SatisfiesSentence Axioms.vl_axiom) :
    M.SatisfiesSentence vHOD := by
  have hOD := vl_all_od M Z hVL
  apply (vHOD_iff M).mpr
  intro x
  let ρ := singleEnv M x
  have hL := (vl_sat_l (ZF.modelsKP Z) ρ.free).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp hVL ρ.free)
  obtain ⟨a,X,⟨ha,hX⟩,hx⟩ := hL x
  exact ⟨X,jh_value_transitive_l (ZF.models_kpi_l Z) hX,hx,fun y _ => hOD y⟩

/-- Exact relative model existence: every ZF model (hence every ZFC
model) gives a ZFC countermodel with full OD=OAint and failure of AELint.
The actual inner L of the model is used; no transitivity or external
well-foundedness premise and no added ordinal-enumeration assumption. -/
theorem q412_native_from_zf (M : SM) (Z : M.Models ZF) :
    ∃ W : SM, W.Models ZFC ∧ W.SatisfiesSentence vHOD ∧
      ∃ I : kpair_convention_l.Interpretation W, ∃ ω : W.Domain,
        W.IsOmega ω ∧ (∀ a : W.Domain, Od_ext_d a) ∧
        (∀ a : W.Domain, OAint W I ω a) ∧ ¬ AELint W I ω := by
  let L := l_model_l (ZF.models_kpi_l Z)
  have ZL : L.Models ZFC := l_model_zfc_l Z
  have VL : L.SatisfiesSentence Axioms.vl_axiom := l_model_vl_l (ZF.models_kpi_l Z)
  have HL : L.SatisfiesSentence vHOD := vl_vhod L (ZFC.models_zf_l ZL) VL
  obtain ⟨W,_,ZW,HW,hW⟩ := q412_native_from_model L ZL HL ZFC ZL
  exact ⟨W,ZW,HW,hW⟩

#print axioms vl_vhod
#print axioms q412_native_from_zf

end HamkinsNative

