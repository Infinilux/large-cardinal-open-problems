import KYSyntacticLiteralEastonMerge
import KYSyntacticMeasuredSquare

set_option Elab.async false
set_option maxHeartbeats 3850000

/-! The finite packing needed by the actual condition merge follows
from the paper's genuine inaccessible stage and successor cutoff.
The proof operates on model-owned power sets and coded injections. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => InternalOmega.zero R M
local notation "z₁" => InternalOmega.succ R M z₀
local notation "z₂" => InternalOmega.succ R M z₁

def CodedStrongLimit (a : A) : Prop :=
  ∀ β, R β a → ∃ γ F, R γ a ∧ CodedInjection R M (power R M β) γ F

theorem realize_internal_power {k} (b P : Fin k) (ρ : Fin k → A) :
    realize R (PriorEastonStages.internalPowerAt b P) ρ ↔ ρ P=power R M (ρ b) := by
  simp only [PriorEastonStages.internalPowerAt,GroundRelationRecursion.subsetsAt,Axioms.realize_all,
    Axioms.realize_imp,Axioms.realize_equiv,realize]
  change (∀ z, R z (ρ P) ↔ sub R z (ρ b)) ↔ _
  exact ⟨fun h => ext R M _ _ (fun z => (h z).trans (mem_power R M (ρ b) z).symm),
    fun e z => e.symm ▸ mem_power R M (ρ b) z⟩

theorem strongLimit_of_formula {k} (a : Fin k) (ρ : Fin k → A)
    (ha : realize R (PriorEastonStages.strongLimitAt a) ρ) : CodedStrongLimit R M (ρ a) := by
  simp only [PriorEastonStages.strongLimitAt,realize_model_boundedAll R,realize_model_boundedEx R,
    realize,realize_internal_power R M,realize_cardAt_internal R M,realize_bijAt_internal R M] at ha
  intro β hb
  obtain ⟨P,γ,hγ,F,e,_,hF⟩ := ha β hb
  change P=power R M β at e
  subst P
  exact ⟨γ,F,hγ,hF.toCodedInjection⟩

def Image (F X Y : A) : Prop :=
  ∀ y, R y Y ↔ ∃ x, R x X ∧ ordEdge R M F x y

def imageAt {k} (F X Y : Fin k) : Formula k :=
  Axioms.all (Axioms.equiv (Formula.mem 0 Y.succ)
    (.ex ((Formula.mem 0 X.succ.succ).and (pairMemAt F.succ.succ 0 1))))

theorem realize_imageAt {k} (F X Y : Fin k) (ρ : Fin k → A) :
    realize R (imageAt F X Y) ρ ↔ Image R M (ρ F) (ρ X) (ρ Y) := by
  simp only [imageAt,Image,Axioms.realize_all,Axioms.realize_equiv,realize,realize_pairMemAt_any R M,ordEdge]
  rfl

theorem power_injection_of_coded {A₀ B₀ F : A} (h : CodedInjection R M A₀ B₀ F) :
    ∃ J, CodedInjection R M (power R M A₀) (power R M B₀) J := by
  let φ : Formula 2 := .ex (.ex ((pairAt 2 1 0).and (imageAt 3 1 0)))
  have hφ : Def R (fun p => ∃ X Y, p=pair R M X Y ∧ Image R M F X Y) :=
    ⟨1,φ,fun _ => F,fun p => by simp only [φ,realize,realize_pairAt_any R M,realize_imageAt R M]; rfl⟩
  obtain ⟨J,hJ,hEntries⟩ := owned_graph_trace R M (power R M A₀) (power R M B₀) (Image R M F) hφ
  refine ⟨J,CodedInjection.of_trace R M hJ hEntries ?_ ?_ ?_⟩
  · intro X hX
    let w : Def R (fun y => ∃ x, R x X ∧ ordEdge R M F x y) :=
      ⟨2,.ex ((Formula.mem 0 2).and (pairMemAt 3 0 1)),![X,F],fun y => by
        simp only [realize,realize_pairMemAt_any R M,ordEdge];rfl⟩
    let Y := InternalZF.sep R M B₀ w
    have hY (y : A) : R y Y ↔ R y B₀ ∧ ∃ x, R x X ∧ ordEdge R M F x y :=
      mem_sep R M B₀ w y
    refine ⟨Y,(mem_power R M B₀ Y).mpr (fun y hy => ((hY y).mp hy).1),fun y => ?_⟩
    exact (hY y).trans ⟨And.right,fun hy => by
      obtain ⟨x,hx,he⟩ := hy
      exact ⟨(h.read R M he).2,x,hx,he⟩⟩
  · intro X Y Z _ _ _ hY hZ
    exact ext R M Y Z (fun y => (hY y).trans (hZ y).symm)
  · intro X Y Z hX hY _ fX fY
    have incl (X Y : A) (hX : R X (power R M A₀)) (fX : Image R M F X Z) (fY : Image R M F Y Z) :
        sub R X Y := by
      intro x hx
      obtain ⟨y,_,e⟩ := h.total x ((mem_power R M A₀ X).mp hX x hx)
      obtain ⟨x',hx',e'⟩ := (fY y).mp ((fX y).mpr ⟨x,hx,e⟩)
      exact (h.one x x' y e e').symm ▸ hx'
    exact ext R M X Y (fun a => ⟨incl X Y hX fX fY a,incl Y X hY fY fX a⟩)

theorem coded_inclusion_square_into_twice_power (β : A) :
    ∃ F, CodedInjection R M (product R M β β) (power R M (power R M β)) F := by
  apply coded_inclusion R M
  intro p hp
  obtain ⟨x,y,hx,hy,rfl⟩ := (mem_product R M β β p).mp hp
  apply (mem_power R M (power R M β) _).mpr
  intro z hz
  rcases (mem_upair R M (single R M x) (upair R M x y) z).mp hz with h|h
  · subst z
    exact (mem_power R M β _).mpr (fun u hu => ((mem_single R M x u).mp hu).symm ▸ hx)
  · subst z
    exact (mem_power R M β _).mpr (fun u hu =>
      ((mem_upair R M x y u).mp hu).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy))

theorem inaccessible_stage_square {a : A} (ha : CodedInitial R M a)
    (hΩ : R (InternalOmega.omega R M) a) (hStrong : CodedStrongLimit R M a) :
    ∃ F, CodedInjection R M (product R M a a) a F := by
  apply coded_square_of_no_short_square_embedding R M ha.1 (fun β hβ => PortableCohen.internal_initial_succ_closed R M ha hΩ (β:=β) hβ)
  intro β hβ
  rintro ⟨E,hE⟩
  obtain ⟨J,hJ⟩ := coded_inclusion_square_into_twice_power R M β
  obtain ⟨γ,F,hγ,hF⟩ := hStrong β hβ
  obtain ⟨T,hT⟩ := power_injection_of_coded R M hF
  obtain ⟨δ,U,hδ,hU⟩ := hStrong γ hγ
  obtain ⟨W₀,hW₀⟩ := coded_compose R M hE hJ
  obtain ⟨W₁,hW₁⟩ := coded_compose R M hW₀ hT
  exact CodedInitial.no_injection_to_member R M ha hδ (coded_compose R M hW₁ hU)

theorem stagePacks_of_inaccessible_successor {C : A}
    (h : ∀ a L, Edge R C a L → ∃ B, R (InternalOmega.omega R M) a ∧
      CodedInitial R M a ∧ CodedStrongLimit R M a ∧ CodedSuccessorCard R M B a L) : StagePacks R M C := by
  intro a L hL β hβ
  obtain ⟨B,hΩ,ha,hStrong,hSucc⟩ := h a L hL
  obtain ⟨S,hS⟩ := inaccessible_stage_square R M ha hΩ hStrong
  have hOneΩ : R z₁ (InternalOmega.omega R M) :=
    (InternalOmega.omega_inductive R M).2 z₀ (InternalOmega.omega_inductive R M).1
  obtain ⟨F,hF⟩ := coded_inclusion R M
    (CodedOrdinal.succ_sub R M ha.1 (ha.1.1 z₁ (InternalOmega.omega R M) hOneΩ hΩ))
  obtain ⟨J,hJ⟩ := smallness_below_coded_successor R M hSucc hβ
  obtain ⟨T,hT⟩ := coded_product R M hF hJ
  obtain ⟨ret,hRet⟩ := coded_compose R M hT hS
  exact ⟨a,ret,hSucc.2.2.1,hRet⟩

#print axioms inaccessible_stage_square
#print axioms stagePacks_of_inaccessible_successor
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
