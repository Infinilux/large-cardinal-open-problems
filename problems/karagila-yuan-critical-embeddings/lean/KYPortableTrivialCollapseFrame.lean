import KYPortableSelectorOrbitModel
import KYSyntacticCollapsePool
import KYStandardGroundDense
import KYSyntacticCollapseReady
import KYPortableCollapsePrepared

/-! The ordinary preparatory collapse uses the one-element symmetry
system. All its structural data are literal objects of the source model.
With this action the native hereditary guard is exactly proper coding. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTrivial
open InternalLos InternalZF InternalFoundation PortableMove
open KYGroundModel ZFSyntax GroundHS GroundNameAction GroundDischarge
open KYForcingNames.Atomic (GenericOver)
open KYGroundModel.PortableMeasure (NamedChoice CompleteMeasure PressesDown)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1250000

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => InternalOmega.zero R M

def unitGroup : A := single R M z₀
def unitIndex : A := single R M z₀
def unitIncidence : A := product R M (unitIndex R M) (unitGroup R M)
def unitMultiplication : A := single R M (pair R M (pair R M z₀ z₀) z₀)
def unitInverse : A := single R M (pair R M z₀ z₀)
def unitFilter : A := single R M (unitGroup R M)

theorem mem_unitGroup (g : A) : R g (unitGroup R M) ↔ g=z₀ := mem_single R M _ _
theorem mem_unitIndex (i : A) : R i (unitIndex R M) ↔ i=z₀ := mem_single R M _ _
theorem unitIndex_nonempty : R z₀ (unitIndex R M) := (mem_unitIndex R M _).2 rfl
theorem unitGroup_nonempty : R z₀ (unitGroup R M) := (mem_unitGroup R M _).2 rfl

theorem unitIncidence_exact (i g : A) :
    R (pair R M i g) (unitIncidence R M) ↔ R i (unitIndex R M) ∧ R g (unitGroup R M) :=
  pair_mem_product R M _ _ _ _

theorem unitMultiplication_exact (a b c : A) :
    R (pair R M (pair R M a b) c) (unitMultiplication R M) ↔ a=z₀ ∧ b=z₀ ∧ c=z₀ := by
  change R _ (single R M _) ↔ _
  rw [mem_single R M]
  constructor
  · intro e
    obtain ⟨hab,hc⟩ := pair_inj R M e
    exact ⟨(pair_inj R M hab).1,(pair_inj R M hab).2,hc⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

theorem unitInverse_exact (a b : A) :
    R (pair R M a b) (unitInverse R M) ↔ a=z₀ ∧ b=z₀ := by
  change R _ (single R M _) ↔ _
  rw [mem_single R M]
  exact ⟨pair_inj R M,by rintro ⟨rfl,rfl⟩; rfl⟩

/-- The filter consists of all subgroups of the one-element group:
already containment and containing the identity force equality. -/
theorem unitFilter_exact (H : A) :
    R H (unitFilter R M) ↔ sub R H (unitGroup R M) ∧ R z₀ H := by
  change R H (single R M (unitGroup R M)) ↔ _
  rw [mem_single R M]
  constructor
  · rintro rfl
    exact ⟨fun _ h => h,unitGroup_nonempty R M⟩
  · rintro ⟨hsub,hunit⟩
    exact ext R M H _ (fun g => ⟨hsub g,fun hg => ((mem_unitGroup R M g).1 hg).symm ▸ hunit⟩)

private def diagonalDef : Def R (fun v => ∃ p, v=pair R M p p) :=
  ⟨0,.ex (pairAt 1 0 0),Fin.elim0,by
    intro v
    simp only [realize,realize_pairAt_any R M]
    rfl⟩

def conditionDiagonal (Q : A) : A :=
  sep R M (product R M Q Q) (diagonalDef R M)

theorem conditionDiagonal_pair (Q p q : A) :
    R (pair R M p q) (conditionDiagonal R M Q) ↔ R p Q ∧ p=q := by
  refine (mem_sep R M (product R M Q Q) (diagonalDef R M) _).trans ?_
  rw [pair_mem_product R M Q Q p q]
  constructor
  · rintro ⟨hpq,r,he⟩
    obtain ⟨ep,eq⟩ := pair_inj R M he
    exact ⟨hpq.1,ep.trans eq.symm⟩
  · rintro ⟨hp,rfl⟩
    exact ⟨⟨hp,hp⟩,p,rfl⟩

def identityAction (Q : A) : A := product R M (unitGroup R M) (conditionDiagonal R M Q)

theorem identityAction_exact (Q g p q : A) :
    CondMove R M (identityAction R M Q) g p q ↔ R g (unitGroup R M) ∧ R p Q ∧ p=q := by
  unfold CondMove identityAction
  rw [pair_mem_product R M,conditionDiagonal_pair R M]

theorem identityAction_fixed (Q g : A) (hg : R g (unitGroup R M)) (p : A) (hp : R p Q) :
    CondMove R M (identityAction R M Q) g p p :=
  (identityAction_exact R M Q g p p).2 ⟨hg,hp,rfl⟩

theorem identityAction_total (Q g : A) (hg : R g (unitGroup R M)) :
    CondTotal R M Q (identityAction R M Q) g :=
  fun p hp => ⟨p,hp,identityAction_fixed R M Q g hg p hp⟩

theorem identityAction_unique (Q g : A) : CondUnique R M Q (identityAction R M Q) g :=
  fun p q r _ _ _ h₁ h₂ => ((identityAction_exact R M Q g p q).1 h₁).2.2.symm.trans
    ((identityAction_exact R M Q g p r).1 h₂).2.2

private theorem identityAction_compose {Q g h k : A} (hk : R k (unitGroup R M)) :
    CondCompose R M Q (identityAction R M Q) g h k := by
  intro p q r hp _ _ hg hh
  exact (identityAction_exact R M Q k p r).2
    ⟨hk,hp,((identityAction_exact R M Q g p q).1 hg).2.2.trans
      ((identityAction_exact R M Q h q r).1 hh).2.2⟩

private theorem identityAction_triangle {Q g h k : A} (hh : R h (unitGroup R M)) :
    CondTriangle R M Q (identityAction R M Q) g h k := by
  intro p q r _ hq _ hg hk
  exact (identityAction_exact R M Q h q r).2
    ⟨hh,hq,((identityAction_exact R M Q g p q).1 hg).2.2.symm.trans
      ((identityAction_exact R M Q k p r).1 hk).2.2⟩

/-- The coded support really is invariant under the coded group action. -/
theorem identityAction_support_normal {Q g : A} (hg : R g (unitGroup R M)) :
    ConjugatesSupports R M Q (unitGroup R M) (unitIndex R M) (unitIncidence R M)
      (identityAction R M Q) g := by
  intro i hi
  refine ⟨i,hi,fun h hh hInc => ?_⟩
  exact ⟨h,g,hh,hInc,identityAction_compose R M hg,identityAction_triangle R M hh⟩

theorem ordinary_orbitAction (Q top : A) (ht : R top Q) (htop : ∀ p, R p Q → le R p top) :
    OrbitAction R M Q (unitGroup R M) (unitIndex R M) (unitIncidence R M)
      (identityAction R M Q) top :=
  ⟨ht,htop,⟨z₀,unitIndex_nonempty R M⟩,fun g hg => identityAction_fixed R M Q g hg top ht,
    identityAction_total R M Q,fun g _ => identityAction_unique R M Q g,
    fun _ hg => identityAction_support_normal R M hg,
    fun _ hh g hg => ⟨g,hg,identityAction_triangle R M hh⟩,
    fun _ hh k hk => ⟨k,hk,identityAction_triangle R M hh⟩⟩

/-- Identity really moves every coded name to itself. The proof descends
through a model-owned child-closed set by internal Foundation. -/
theorem identityAction_name_self (Q g z a : A) (hg : R g (unitGroup R M)) :
    Moves R M Q (identityAction R M Q) g z a a := by
  let Act := identityAction R M Q
  obtain ⟨D,hD,ha,_⟩ := childCover_of_ZF R M Q a a
  apply inductionOn_def R M (child_setWF R M Q D)
    (show Def R (fun b => ¬ Moves R M Q Act g z b b) from
      ⟨4,.not (moveQueryAt 0 0 1 2 3 4),![Q,Act,g,z],fun b =>
        not_congr (realize_moveQuery R M 0 0 1 2 3 4 (extend b ![Q,Act,g,z]))⟩) _ a ha
  intro b hb ih
  apply (moves_iff_steps R M Q Act g z b b).2
  constructor <;> intro p c hp hc <;>
    exact ⟨p,c,hp,hc,identityAction_fixed R M Q g hg p hp,
      ih c (hD b hb c ⟨p,hp,hc⟩) ⟨p,hp,hc⟩⟩

theorem identityAction_name_exact {Q g z a b : A} (hg : R g (unitGroup R M))
    (ha : Proper R M Q a) (hb : Proper R M Q b) :
    Moves R M Q (identityAction R M Q) g z a b ↔ a=b := by
  refine ⟨fun h => moves_unique R M (identityAction_unique R M Q g) ha hb
    (identityAction_name_self R M Q g z a hg) h,?_⟩
  rintro rfl
  exact identityAction_name_self R M Q g z a hg

/-- The exact native hereditary guard restricts neither the ordinary
proper name pool nor its membership semantics. -/
theorem trivial_closedHS_iff_proper (Q a : A) :
    ClosedHS R M a Q (unitGroup R M) (unitIndex R M) (unitIncidence R M)
      (identityAction R M Q) z₀ ↔ Proper R M Q a := by
  refine ⟨proper_of_closedHS R M,?_⟩
  intro h
  apply (closedHS_iff_every_internal_descendant R M a Q (unitGroup R M) (unitIndex R M)
    (unitIncidence R M) (identityAction R M Q) z₀).2
  intro b hb
  refine ⟨?_,uniformSym_of_full_group_moves R M b Q (unitGroup R M) (unitIndex R M)
    (unitIncidence R M) (identityAction R M Q) z₀ z₀ (unitIndex_nonempty R M)
    (fun g hg => identityAction_name_self R M Q g z₀ b hg)⟩
  exact (realize_labelled R M 0 1 (![b,Q,unitGroup R M,unitIndex R M,unitIncidence R M,
    identityAction R M Q,z₀] : Fin 7 → A)).2
    (h b ((rankedReach_iff_every_owned_closed R M Q a b).2 hb))

theorem empty_condition_top {K D B Q : A} (pool : CodedCollapsePool R M K D B Q) :
    R z₀ Q ∧ ∀ p, R p Q → le R p z₀ := by
  have emptySub (b : A) : sub R z₀ b := fun a ha => (InternalOmega.not_mem_zero R M a ha).elim
  have small := coded_inclusion R M (emptySub K)
  exact ⟨(pool z₀).2 ⟨emptySub _,fun x y _ he _ =>
    (InternalOmega.not_mem_zero R M (pair R M x y) he).elim,small⟩,fun p _ => emptySub p⟩

def ordinaryValues (Q : A) : Fin 9 → A :=
  nativeValues R M Q (unitGroup R M) (unitIndex R M) (unitIncidence R M) (identityAction R M Q)

theorem ordinaryLaws (Q : A) : CodeLaws R nativeLanguage (ordinaryValues R M Q) :=
  native_code_laws R M Q (unitGroup R M) (unitIndex R M) (unitIncidence R M) (identityAction R M Q)

theorem ordinary_guard_exact (Q a : A) :
    realize R nativeLanguage.hs (extend a (ordinaryValues R M Q)) ↔ Proper R M Q a :=
  (realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend a (ordinaryValues R M Q))).trans
    (trivial_closedHS_iff_proper R M Q a)

variable (Q : A)
local notation "d" => ordinaryValues R M Q
local notation "P₀" => Cond R nativeLanguage d
local notation "Laws" => ordinaryLaws R M Q
local notation "B₀" => codeFrame R nativeLanguage d Laws
local instance : Fact (CodeLaws R nativeLanguage d) := ⟨Laws⟩
local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws

/-- A supplied ordinary generic remains that very filter when read in
the exact proper-name quotient; this theorem chooses no new generic. -/
theorem supplied_ordinary_generic (F : Set P₀)
    (hn : F.Nonempty) (up : ∀ {p q : P₀}, p∈F → p≤q → q∈F)
    (dir : ∀ {p q : P₀}, p∈F → q∈F → ∃ r∈F, r≤p ∧ r≤q)
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E) :
    GenericOver (obligations B₀) F :=
  generic_of_internal_dense_meeting R nativeLanguage d M Q (fun p => p.property) F hn up dir meet

/-- Specialization to the actual ordinary collapse data: the top,
old well order, coded closure, and literal identity/group/support
objects are derived. The supplied F and its ZF quotient stay unchanged. -/
theorem ordinary_measured_collapse_realizes_normalGCH (AC : NamedChoice R M)
    {K U D bound : A} (pool : CodedCollapsePool R M K D (power R M K) Q)
    (hU : CompleteMeasure R M K U) (hNormal : PressesDown R M K U)
    (hD : CodedSuccessorCard R M bound K D) (hOK : R (InternalOmega.omega R M) K)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E)
    (N : WModelOfZF (genericMem B₀ F hF)) :
    realize (genericMem B₀ F hF) Q42Theory.normalGCHSentence Axioms.emptyEnv := by
  obtain ⟨ht,htop⟩ := empty_condition_top R M pool
  obtain ⟨W,hW,hLin⟩ := coded_wellOrder_of_namedChoice R M AC Q
  have hK := CodedOrdinal.member R M hD.2.1.1 hD.2.2.1
  obtain ⟨J,hJ⟩ := coded_square_of_completeMeasure R M hU hK
  have closed := coded_collapse_closed_through R M AC pool hK hJ
  exact PortableCheck.literal_measured_collapse_realizes_normalGCH R M Q
    (unitGroup R M) (unitIndex R M) (unitIncidence R M) (identityAction R M Q) z₀
    pool hU hNormal hD hOK hW hLin closed ht htop z₀ (unitIndex_nonempty R M)
    (identityAction_fixed R M Q) F hF meet N

#print axioms ordinary_measured_collapse_realizes_normalGCH
#print axioms identityAction_exact
#print axioms unitFilter_exact
#print axioms ordinary_orbitAction
#print axioms identityAction_name_exact
#print axioms ordinary_guard_exact
#print axioms empty_condition_top
#print axioms supplied_ordinary_generic
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTrivial
