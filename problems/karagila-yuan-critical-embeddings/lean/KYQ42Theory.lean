import KYMembershipLanguage
import KYGlobalUltrapowerSentence
import KYPriorGroundWellOrderTransfer
import KYPriorEastonStages
import KYSyntacticForcingModel
import Mathlib.ModelTheory.Satisfiability

/-! Exact standard-syntax source and target theories for Q4.2, with a
binder-correct translation into Mathlib model theory that works over
arbitrary membership structures, including ill-founded ones. -/
namespace KYGroundModel.Q42Theory

open FirstOrder
open KaragilaYuan.InternalLos
open KYFinalRank (memLanguage memRel)
open CriticalSentenceParts (omegaAt realize_omegaAt)
open GlobalUltrapowerSentence
open PriorEastonStages (succCardAt internalPowerAt bijAt SuccCard InternalPower Bij
  realize_succCardAt realize_internalPowerAt realize_bijAt)
open PriorGroundWellOrderTransfer (groundWellOrderingSentence realize_groundWellOrderingSentence)
open PriorGroundUltrapower (GroundWellOrdering)
open UltrapowerSentence (normalMeasureAt NormalOn realize_normalMeasureAt)
open GroundDischarge GroundHS
open scoped FirstOrder Classical

set_option maxHeartbeats 1100000
set_option Elab.async false
set_option linter.style.haveILetI false

universe u
variable {A : Type u}

abbrev StandardTheory := Set (Formula 0)

def membershipRelation [memLanguage.Structure A] (a b : A) : Prop :=
  Language.Structure.RelMap memRel ![a,b]

@[instance_reducible] def membershipStructure (r : A → A → Prop) : memLanguage.Structure A where
  funMap f := Empty.elim f
  RelMap {n} R := by
    have h := R.down
    subst n
    exact fun x => r (x 0) (x 1)

theorem relation_of_structure (r : A → A → Prop) (a b : A) :
    @membershipRelation A (membershipStructure r) a b ↔ r a b := Iff.rfl

def appendSlots {n m} (slots : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.cases (Fin.last m) (fun i => (slots i).castSucc)

/-- InternalLos prepends a quantified value; Mathlib appends it.
The placement argument tracks this difference without a faithfulness
assumption on the membership relation. -/
def compileAt : ∀ {n m}, (Fin n → Fin m) → Formula n → memLanguage.BoundedFormula Empty m
  | _, _, slots, .eq i j => .equal (.var (.inr (slots i))) (.var (.inr (slots j)))
  | _, _, slots, .mem i j => .rel memRel ![.var (.inr (slots i)),.var (.inr (slots j))]
  | _, _, slots, .not φ => (compileAt slots φ).not
  | _, _, slots, .and φ ψ => compileAt slots φ ⊓ compileAt slots ψ
  | _, _, slots, .ex φ => (compileAt (appendSlots slots) φ).ex

def compileSentence (φ : Formula 0) : memLanguage.Sentence :=
  compileAt (m:=0) id φ

theorem appendSlots_realize {n m} (slots : Fin n → Fin m) (xs : Fin m → A) (a : A) :
    Fin.snoc xs a ∘ appendSlots slots = extend a (xs ∘ slots) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · show (@Fin.snoc m (fun _ => A) xs a) (Fin.last m) = a
    simp
  · show (@Fin.snoc m (fun _ => A) xs a) (slots j).castSucc = xs (slots j)
    simp

theorem compileAt_realize [memLanguage.Structure A] {n m} (slots : Fin n → Fin m)
    (φ : Formula n) (v : Empty → A) (xs : Fin m → A) :
    (compileAt slots φ).Realize v xs ↔ realize membershipRelation φ (xs ∘ slots) := by
  induction φ generalizing m with
  | eq i j => rfl
  | mem i j =>
    change Language.Structure.RelMap memRel
      (fun z => (![Language.Term.var (.inr (slots i)),Language.Term.var (.inr (slots j))] z :
        memLanguage.Term (Empty ⊕ Fin m)).realize (Sum.elim v xs)) ↔
      Language.Structure.RelMap memRel ![xs (slots i),xs (slots j)]
    have he : (fun z => (![Language.Term.var (.inr (slots i)),Language.Term.var (.inr (slots j))] z :
        memLanguage.Term (Empty ⊕ Fin m)).realize (Sum.elim v xs)) = ![xs (slots i),xs (slots j)] := by
      funext z
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun i => Fin.elim0 i) j) z
    rw [he]
  | not φ ih =>
    rw [compileAt,Language.BoundedFormula.realize_not,realize]
    exact not_congr (ih slots xs)
  | and φ ψ ihφ ihψ =>
    rw [compileAt,Language.BoundedFormula.realize_inf,realize]
    exact (ihφ slots xs).and (ihψ slots xs)
  | ex φ ih =>
    rw [compileAt,Language.BoundedFormula.realize_ex,realize]
    exact exists_congr fun a => (ih (appendSlots slots) (Fin.snoc xs a)).trans (by rw [appendSlots_realize])

theorem compileSentence_realize [memLanguage.Structure A] (φ : Formula 0) :
    A ⊨ compileSentence φ ↔ realize (membershipRelation (A:=A)) φ Axioms.emptyEnv := by
  unfold Language.Sentence.Realize Language.Formula.Realize compileSentence
  exact (compileAt_realize (A:=A) id φ (default : Empty → A) (default : Fin 0 → A)).trans (by
    rw [show (default : Fin 0 → A) ∘ id = Axioms.emptyEnv from funext (fun i => Fin.elim0 i)])

def mathlibTheory (T : StandardTheory) : memLanguage.Theory := compileSentence '' T

def RealizesTheory (r : A → A → Prop) (T : StandardTheory) : Prop :=
  ∀ φ ∈ T, realize r φ Axioms.emptyEnv

theorem mathlibTheory_models_iff [memLanguage.Structure A] (T : StandardTheory) :
    A ⊨ mathlibTheory T ↔ RealizesTheory (membershipRelation (A:=A)) T := by
  rw [Language.Theory.model_iff]
  constructor
  · intro h φ hφ
    exact (compileSentence_realize φ).mp (h _ ⟨φ,hφ,rfl⟩)
  · rintro h _ ⟨φ,hφ,rfl⟩
    exact (compileSentence_realize φ).mpr (h φ hφ)

theorem mathlibTheory_models_of_relation (r : A → A → Prop) (T : StandardTheory)
    (h : RealizesTheory r T) : @Language.Theory.Model memLanguage A (membershipStructure r) (mathlibTheory T) := by
  letI := membershipStructure r
  exact (mathlibTheory_models_iff T).mpr h

theorem theory_satisfiable_of_relation (r : A → A → Prop) [Nonempty A] (T : StandardTheory)
    (h : RealizesTheory r T) : (mathlibTheory T).IsSatisfiable := by
  letI := membershipStructure r
  letI : A ⊨ mathlibTheory T := mathlibTheory_models_of_relation r T h
  exact Language.Theory.Model.isSatisfiable A

/-- ZF refers to all externally standard Separation and Replacement
instances, not to a model's satisfaction predicate for its own codes. -/
def zfTheory : StandardTheory := {φ | ZFSyntax.IsZFAxiom φ}

def zfcTheory : StandardTheory := insert groundWellOrderingSentence zfTheory

/-- There exists an uncountable cardinal carrying a nonprincipal
κ-complete ultrafilter. No normality or GCH is built into the source. -/
def measurableSentence : Formula 0 :=
  .ex (.ex (.ex ((omegaAt 2).and ((uncountableCardinalAt 1 2).and (measureAt 1 0)))))

def localGCHAt {n} (κ : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex
    ((succCardAt 3 κ.succ.succ.succ.succ 2).and
      ((internalPowerAt κ.succ.succ.succ.succ 1).and (bijAt 0 2 1))))))

/-- The prepared theory asks for normality and local GCH at the *same*
measurable κ; it does not assert global GCH. -/
def normalGCHSentence : Formula 0 :=
  .ex (.ex (.ex ((omegaAt 2).and ((uncountableCardinalAt 1 2).and
    ((normalMeasureAt 1 0).and (localGCHAt 1))))))

def sourceTheory : StandardTheory := insert measurableSentence zfcTheory

def preparedTheory : StandardTheory := insert normalGCHSentence zfcTheory

def targetTheory : StandardTheory := insert (PhiKY false) zfTheory

abbrev Source := mathlibTheory sourceTheory
abbrev Prepared := mathlibTheory preparedTheory
abbrev Target := mathlibTheory targetTheory

variable {P : Type u} (C : CodedGround P) (Z : GroundModelZF C)

def GroundMeasurable : Prop :=
  ∃ Ω κ U : GroundType C, Ω.val = Ordinal.omega0.{u}.toZFSet ∧
    UncountableCardinal C κ Ω ∧ MeasureOn C κ U

def GroundLocalGCH (κ : GroundType C) : Prop :=
  ∃ B Θ Pow F : GroundType C, SuccCard C B κ Θ ∧ InternalPower C κ Pow ∧ Bij C F Θ Pow

def GroundPrepared : Prop :=
  ∃ Ω κ U : GroundType C, Ω.val = Ordinal.omega0.{u}.toZFSet ∧
    UncountableCardinal C κ Ω ∧ NormalOn C κ U ∧ GroundLocalGCH C κ

include Z in
theorem realize_measurableSentence :
    realize GroundMem measurableSentence (Axioms.emptyEnv : Fin 0 → GroundType C) ↔ GroundMeasurable C := by
  simp only [measurableSentence,GroundMeasurable,realize,realize_omegaAt C Z,
    realize_uncountableCardinalAt C Z,realize_measureAt C Z]
  rfl

include Z in
theorem realize_localGCHAt {n} (κ : Fin n) (env : Fin n → GroundType C) :
    realize GroundMem (localGCHAt κ) env ↔ GroundLocalGCH C (env κ) := by
  simp only [localGCHAt,GroundLocalGCH,realize,realize_succCardAt (M:=Z),
    realize_internalPowerAt C,realize_bijAt C Z]
  rfl

include Z in
theorem realize_normalGCHSentence :
    realize GroundMem normalGCHSentence (Axioms.emptyEnv : Fin 0 → GroundType C) ↔ GroundPrepared C := by
  simp only [normalGCHSentence,GroundPrepared,realize,realize_omegaAt C Z,
    realize_uncountableCardinalAt C Z,realize_normalMeasureAt C Z,realize_localGCHAt C Z]
  rfl

theorem realizes_insert (r : A → A → Prop) (T : StandardTheory) (φ : Formula 0) :
    RealizesTheory r (insert φ T) ↔ RealizesTheory r T ∧ realize r φ Axioms.emptyEnv := by
  refine ⟨fun h => ⟨fun θ hθ => h θ (Set.mem_insert_of_mem _ hθ),h _ (Set.mem_insert _ _)⟩,?_⟩
  intro h θ hθ
  rcases Set.mem_insert_iff.mp hθ with e|hθ
  · exact e.symm ▸ h.2
  · exact h.1 θ hθ

theorem realizes_source_iff (r : A → A → Prop) :
    RealizesTheory r sourceTheory ↔ ZFSyntax.WModelOfZF r ∧
      realize r groundWellOrderingSentence Axioms.emptyEnv ∧ realize r measurableSentence Axioms.emptyEnv := by
  unfold sourceTheory zfcTheory zfTheory
  rw [realizes_insert,realizes_insert]
  exact and_assoc

theorem realizes_prepared_iff (r : A → A → Prop) :
    RealizesTheory r preparedTheory ↔ ZFSyntax.WModelOfZF r ∧
      realize r groundWellOrderingSentence Axioms.emptyEnv ∧ realize r normalGCHSentence Axioms.emptyEnv := by
  unfold preparedTheory zfcTheory zfTheory
  rw [realizes_insert,realizes_insert]
  exact and_assoc

include Z in
theorem ground_realizes_source_iff :
    RealizesTheory (GroundMem (C:=C)) sourceTheory ↔
      ZFSyntax.WModelOfZF (GroundMem (C:=C)) ∧ GroundWellOrdering C ∧ GroundMeasurable C :=
  (realizes_source_iff _).trans ((Iff.rfl).and
    ((realize_groundWellOrderingSentence C Z).and (realize_measurableSentence C Z)))

include Z in
theorem ground_realizes_prepared_iff :
    RealizesTheory (GroundMem (C:=C)) preparedTheory ↔
      ZFSyntax.WModelOfZF (GroundMem (C:=C)) ∧ GroundWellOrdering C ∧ GroundPrepared C :=
  (realizes_prepared_iff _).trans ((Iff.rfl).and
    ((realize_groundWellOrderingSentence C Z).and (realize_normalGCHSentence C Z)))

theorem realizes_target_iff (r : A → A → Prop) :
    RealizesTheory r targetTheory ↔ ZFSyntax.WModelOfZF r ∧
      realize r (PhiKY false) Axioms.emptyEnv := by
  unfold RealizesTheory targetTheory zfTheory ZFSyntax.WModelOfZF
  simp only [Set.mem_insert_iff,Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨fun φ hφ => h φ (.inr hφ),h _ (.inl rfl)⟩,fun ⟨h,hΦ⟩ φ hφ =>
    hφ.elim (fun e => e.symm ▸ hΦ) (h φ)⟩

/-- Pure normalization/GCH strengthening erases down to the exact
one-measurable source on any membership structure. -/
theorem normalGCH_implies_measurable (r : A → A → Prop)
    (h : realize r normalGCHSentence Axioms.emptyEnv) :
    realize r measurableSentence Axioms.emptyEnv := by
  obtain ⟨Ω,κ,U,homega,hK,hN,_⟩ := h
  refine ⟨Ω,κ,U,homega,hK,?_⟩
  obtain ⟨hproper,hup,hint,hcomp,hfree,hcomplete,_⟩ := hN
  exact ⟨hproper,hup,hint,hcomp,hfree,hcomplete⟩

theorem source_of_prepared_relation (r : A → A → Prop) (h : RealizesTheory r preparedTheory) :
    RealizesTheory r sourceTheory := by
  obtain ⟨hZF,hC,hM⟩ := (realizes_prepared_iff r).mp h
  exact (realizes_source_iff r).mpr ⟨hZF,hC,normalGCH_implies_measurable r hM⟩

theorem source_satisfiable_of_prepared (h : Prepared.IsSatisfiable) : Source.IsSatisfiable := by
  obtain ⟨M⟩ := h
  have hP : M ⊨ Prepared := inferInstance
  have hS : M ⊨ Source := (mathlibTheory_models_iff sourceTheory).mpr
    (source_of_prepared_relation membershipRelation ((mathlibTheory_models_iff preparedTheory).mp hP))
  letI := hS
  exact Language.Theory.Model.isSatisfiable M

theorem target_satisfiable_of_relation (r : A → A → Prop) [Nonempty A]
    (hZF : ZFSyntax.WModelOfZF r) (hΦ : realize r (PhiKY false) Axioms.emptyEnv) :
    Target.IsSatisfiable :=
  theory_satisfiable_of_relation r targetTheory ((realizes_target_iff r).mpr ⟨hZF,hΦ⟩)

#print axioms compileAt_realize
#print axioms mathlibTheory_models_iff
#print axioms realize_measurableSentence
#print axioms realize_normalGCHSentence
#print axioms target_satisfiable_of_relation
end KYGroundModel.Q42Theory
