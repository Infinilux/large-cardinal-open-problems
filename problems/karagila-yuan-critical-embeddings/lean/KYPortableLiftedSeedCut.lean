import KYPortableDerivedNormalCritical
import KYPortableTailQuotient
import KYPortableTailSeedRead
import KYPortableSameHeadLift

/-! The actual seed of the lifted embedding is still a check name.
The source and target generic quotients cannot add new members to that
checked ordinal: all its genuine root rows are checked predecessors. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation InternalSeed
open KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYForcingNames.Atomic (GenericOver)
open KYGroundModel.PortableMeasure (CompleteMeasure PressesDown)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1000000

universe u v w x y z
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem checked_members_of_rootReader {P : Type v} {T : Type w} [Preorder P]
    (B : Frame P T) (F : Set P) (hF : GenericOver (obligations B) F)
    (p : P → A) (t : T → A) (reader : RootReader R M B F hF p t)
    (top : P) (htop : top∈F) (inject : Function.Injective t)
    (ck : A → T) (exact : ∀ a, PortableCheck.Check R (p top) a (t (ck a)))
    (a : A) (x : GenericModel B F hF) :
    genericMem B F hF x (classOf B F hF (ck a)) ↔
      ∃ b, R b a ∧ x=classOf B F hF (ck b) := by
  constructor
  · intro h
    obtain ⟨q,_,c,hc,ex⟩ := (reader.mem x (ck a)).1 h
    obtain ⟨_,b,hb,hCheck⟩ := (PortableCheck.check_entry_pair R M (exact a) (p q) (t c)).1 hc
    have e : c=ck b := inject (PortableCheck.check_unique R M hCheck (exact b))
    exact ⟨b,hb,ex.trans (congrArg (classOf B F hF) e)⟩
  · rintro ⟨b,hb,ex⟩
    exact (reader.mem x (ck a)).2 ⟨top,htop,ck b,
      (PortableCheck.check_entry_pair R M (exact a) (p top) (t (ck b))).2 ⟨rfl,b,hb,exact b⟩,ex⟩

section Transfer
variable {B : Type v} (S : B → B → Prop) (N : WModelOfZF S) (j₀ : A → B)

include N in
theorem lift_checked_name {X : Type w} {Y : Type x} (he : Elementary R S j₀)
    (tP : A) (np : X → A) (nq : Y → B) (inj : Function.Injective nq)
    (cp : A → X) (cq : B → Y) (move : X → Y)
    (hp : ∀ a, PortableCheck.Check R tP a (np (cp a)))
    (hq : ∀ b, PortableCheck.Check S (j₀ tP) b (nq (cq b)))
    (read : ∀ c, nq (move c)=j₀ (np c)) (a : A) : move (cp a)=cq (j₀ a) := by
  have hr : realize R (PortableCheck.checkAt 0 1 2) (![tP,a,np (cp a)] : Fin 3 → A) :=
    (PortableCheck.realize_checkAt R 0 1 2 _).2 (hp a)
  have ht := (PortableCheck.realize_checkAt S 0 1 2
    (j₀ ∘ (![tP,a,np (cp a)] : Fin 3 → A))).1
      ((he (PortableCheck.checkAt 0 1 2) _).2 hr)
  exact inj (PortableCheck.check_unique S N ((read (cp a)).symm ▸ ht) (hq (j₀ a)))

variable {V : Type y} {W : Type z} (Vmem : V → V → Prop) (Wmem : W → W → Prop)

theorem lifted_checked_cut (K : A) (σ : B) (inside : S σ (j₀ K))
    (cut : ∀ y, S y σ ↔ ∃ b, R b K ∧ y=j₀ b)
    (cp : A → V) (cq : B → W) (lift : V → W)
    (src : ∀ a x, Vmem x (cp a) ↔ ∃ b, R b a ∧ x=cp b)
    (tgt : ∀ a x, Wmem x (cq a) ↔ ∃ b, S b a ∧ x=cq b)
    (commute : ∀ a, lift (cp a)=cq (j₀ a)) :
    Wmem (cq σ) (lift (cp K)) ∧
      (∀ y, Wmem y (cq σ) ↔ ∃ b, Vmem b (cp K) ∧ y=lift b) := by
  refine ⟨(commute K).symm ▸ (tgt (j₀ K) (cq σ)).2 ⟨σ,inside,rfl⟩,?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨a,ha,hy⟩ := (tgt σ y).1 hy
    obtain ⟨b,hb,rfl⟩ := (cut a).1 ha
    exact ⟨cp b,(src K (cp b)).2 ⟨b,hb,rfl⟩,hy.trans (commute b).symm⟩
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (src K b).1 hb
    exact (tgt σ _).2 ⟨j₀ a,(cut (j₀ a)).2 ⟨a,ha,rfl⟩,commute a⟩
end Transfer

open PortableGroundUltrapower

/-- A genuine ground normal-ultrapower identity chart supplies the
entire lifted cut, under the two check readings and transport of check
values. In particular the cut is not asked as a separate premise. -/
theorem literal_lifted_seed_cut
    {K U F : A} (C : PortableCandidate.Certificate R M K U)
    (hU : CompleteMeasure R M K U) (hK : CodedInitial R M K)
    (hω : R (InternalOmega.omega R M) K) (hN : PressesDown R M K U)
    (σ : ChartIdentitySeed R M (K:=K) (U:=U) F)
    {V : Type v} {W : Type w} (Vmem : V → V → Prop) (Wmem : W → W → Prop)
    (cp : A → V) (cq : ChartTarget (K:=K) (U:=U) R → W) (lift : V → W)
    (src : ∀ a x, Vmem x (cp a) ↔ ∃ b, R b a ∧ x=cp b)
    (tgt : ∀ a x, Wmem x (cq a) ↔ ∃ b, FiniteRowTransfer.On R b a ∧ x=cq b)
    (commute : ∀ a, lift (cp a)=cq (PortableCandidate.diagonalMap R M C a)) :
    Wmem (cq (literalK R M σ)) (lift (cp K)) ∧
      (∀ y, Wmem y (cq (literalK R M σ)) ↔ ∃ b, Vmem b (cp K) ∧ y=lift b) := by
  let j₀ := PortableCandidate.diagonalMap R M C
  let seed := literalK R M σ
  have inside : FiniteRowTransfer.On R seed (j₀ K) := actual_diagonal_moves_index R M hU C hK hω hN
  have cut (y : ChartTarget (K:=K) (U:=U) R) :
      FiniteRowTransfer.On R y seed ↔ ∃ b, R b K ∧ y=j₀ b := by
    change R y.val K ↔ _
    constructor
    · intro h
      exact ⟨y.val,h,Subtype.ext (actual_diagonal_literal_below R M hU C hK.1 y.val h).symm⟩
    · rintro ⟨b,h,rfl⟩
      exact (actual_diagonal_literal_below R M hU C hK.1 b h).symm ▸ h
  exact lifted_checked_cut R (FiniteRowTransfer.On R) j₀ Vmem Wmem K seed inside cut cp cq lift src tgt commute

#print axioms checked_members_of_rootReader
#print axioms lift_checked_name
#print axioms literal_lifted_seed_cut
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

