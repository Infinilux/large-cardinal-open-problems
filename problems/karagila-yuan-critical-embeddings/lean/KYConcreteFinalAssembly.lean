
import KYConcreteRankNoClosure
import KYCohenNoChoice

namespace KYFinalRank

open FirstOrder KYForcingNames UniformSupportChoice UniformSupportChoice.ActualNameBridge
open KYGroundModel Cardinal KYEastonCohen KYCohenNames
open KYForcingNames.Atomic
open KYCohenNames.ChoiceTruth
open scoped FirstOrder Classical

universe u

variable {A : Type u} {I D : A → Type u} {ν : A → Cardinal.{u}}
variable {stage : A → Ordinal.{u}} {cutoffs : Set Ordinal.{u}}
local notation "ℙ" => EastonCondition I D ν stage cutoffs

/-- Ground admission of the global family already implies admission of
each constituent local graph, through the actual Kuratowski names. -/
theorem admits_local_of_global (V : GroundArena ℙ) (top : ℙ)
    (code : ∀ a, D a → ZFSet.{u}) (hC : V.admits (globalFamily top code)) (a : A) :
    V.admits (familyName top a (code a)) := by
  let f := familyName top a (code a)
  let i := Name.check top (stageCode stage a)
  have hp : Name.Child (kpairName top i f) (globalFamily top code) :=
    ⟨top,by rw [globalFamily,indexName,Name.entries_ofEntries]; exact ⟨a,rfl⟩⟩
  have hsub : Name.Child (pairSetName top i f) (kpairName top i f) := by
    refine ⟨top,?_⟩
    rw [kpairName,pairSetName,Name.entries_ofEntries]
    exact Or.inr rfl
  have hlast : Name.Child f (pairSetName top i f) := by
    refine ⟨top,?_⟩
    rw [pairSetName,Name.entries_ofEntries]
    exact Or.inr rfl
  exact V.subname (V.subname (V.subname hC hp) hsub) hlast

/-- Actual §4 plus actual §5, using the same evaluated W and the same
Cohen family. The final read of a candidate graph value must occur under
the translated guard; a global choice or an assumed equality is not used. -/
theorem concrete_N_not_countablyClosed_with_truth
    (hν : ∀ a, ℵ₀ ≤ ν a) (hcut : ∀ δ∈cutoffs, ∃ β, β<δ)
    (V : GroundArena ℙ) (Γ : Set ℙ) {κ ζ : Ordinal.{u}}
    (hκ : KYRankGraph.SuccClosed κ) (hStage : ∀ a, stage a<κ)
    (hι : Function.Injective stage) (hκcut : κ∈cutoffs)
    (hω : Ordinal.omega0<κ) (code : ∀ a, D a → ZFSet.{u}) (sel : ∀ a, I a)
    (hI : ∀ a, ν a ≤ #(I a)) (hD : ∀ a, ν a ≤ #(D a))
    (hinj : ∀ a, Function.Injective (code a)) :
    let L := allowedRows I ν stage cutoffs hν hcut
    let H := blockFix I L
    let W := ConcreteW V L Γ
    let top : ℙ := topCondition hν hcut
    ∀ (r : CanonicalReady V L Γ κ top code sel)
      (_checkOrd : ∀ β<κ, V.admits (Name.check top β.toZFSet))
      (_groundPair : ∀ x y, V.admits x → V.admits y → V.admits (pairSetName top x y))
      (_admC : V.admits (globalFamily top code))
      (_generic : GenericOver (FirstOrder.obligations (concretePool hν hcut V) (concretePool hν hcut V)) Γ)
      (N : Set ZFSet.{u}) (_hN : TransitivePart N) (e : rankPart W κ ↪ₑ[memLanguage] N),
      (∀ (b : rankPart W κ) (β : Ordinal.{u}), β<κ → b.val=β.toZFSet → (e b).val=b.val) →
      ∀ (η : N), η.val ∈ (e (⟨coordinateSet stage,r.coord_mem⟩ : rankPart W κ)).val → η.val=ζ.toZFSet → κ≤ζ →
      ∀ (d : ZFSet.{u}), ZFSet.pair η.val d ∈ (e (⟨Name.val Γ (globalFamily top code),r.family_mem⟩ : rankPart W κ)).val →
      ∀ (m : ℕ) (p : ℙ), p∈Γ →
      ∀ z : ℕ → Name ℙ,
        (∀ n, Name.HS (acceptable H) (z n)) →
        V.admits (orbitSeqName H m p top z) →
        (∀ n (g : H m), (g.val : L) • p∈Γ →
          ZFSet.pair η.val (Name.val Γ ((g.val : L) • z n)) ∈ (e ((⟨Name.val Γ (g.val.val • canonicalPick top code sel n),r.translated_mem n g.val⟩ : rankPart W κ))).val) →
        ¬ RelativeCountablyClosed W N := by
  intro L H W top r checkOrd groundPair admC generic N hN e hfix η hη hηOrd high d hd m p hp z hz hAdmit hActive
  have ht : top∈Γ := by
    obtain ⟨x,hx⟩ := generic.nonempty
    exact generic.up hx (top_greatest hν hcut x)
  have old (a : A) :
      ¬∃ g ∈ W, KYRankGraph.ChoiceFor (Name.val Γ (familyName top a (code a))) g :=
    actual_noChoice_truthOnly hν hcut a (hI a) (hD a) (code a) (hinj a) V groundPair
      (admits_local_of_global V top code admC a) Γ generic
  exact concrete_N_not_countablyClosed hν hcut V Γ hκ hStage hι hκcut hω code sel r ht checkOrd
    N hN e hfix old η hη hηOrd high d hd m p hp generic.up generic.directed z hz hAdmit hActive

#print axioms KYFinalRank.concrete_N_not_countablyClosed_with_truth
end KYFinalRank

