import KYGlobalUltrapowerSentence
import KYFinalRankNoClosure

/-! Bridge from the actual global sentence's internally coded closure to
the existing genuine global nonclosure theorem's SeqGraph premise. -/

namespace KYGroundModel.GlobalSequenceBridge

open GroundDischarge GroundHS GroundRank CriticalSentenceParts GlobalUltrapowerSentence
open KYFinalRank (SeqGraph RelativeCountablyClosed natSet ωSet mem_ωSet natSet_inj)
open scoped Classical
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

include M in
theorem owned_omegaGraph {w : ZFSet.{u}} (hw : w∈C.ground) {f : ℕ → ZFSet.{u}}
    (hg : SeqGraph w f) (Ω : GroundType C) (hΩ : Ω.val=ωSet.{u}) :
    OwnedFunction C Ω (⟨w,hw⟩ : GroundType C) := by
  obtain ⟨t,ht⟩ := exists_least_ground_transitive C M ⟨w,hw⟩
  have val_in_t (n : ℕ) : f n∈t.val := by
    have hpair : ZFSet.pair (natSet n) (f n)∈w := (hg _).mpr ⟨n,rfl⟩
    have h₀ := ht.2.1 _ ht.1 hpair
    have h₁ : ({natSet n, f n} : ZFSet.{u})∈t.val :=
      ht.2.1 _ h₀ (ZFSet.mem_pair.mpr (.inr rfl))
    exact ht.2.1 _ h₁ (ZFSet.mem_pair.mpr (.inr rfl))
  refine ⟨t,⟨?_,?_,?_⟩⟩
  · intro i hi
    obtain ⟨n,rfl⟩ := (mem_ωSet i).mp (hΩ ▸ hi)
    exact ⟨f n,val_in_t n,(hg _).mpr ⟨n,rfl⟩⟩
  · intro p hp
    obtain ⟨n,rfl⟩ := (hg p).mp hp
    exact ⟨natSet n,hΩ.symm ▸ (mem_ωSet _).mpr ⟨n,rfl⟩,f n,val_in_t n,rfl⟩
  · intro i y z hy hz
    obtain ⟨n,hn⟩ := (hg _).mp hy
    obtain ⟨m,hm⟩ := (hg _).mp hz
    obtain ⟨han,hyn⟩ := ZFSet.pair_injective hn
    obtain ⟨ham,hzm⟩ := ZFSet.pair_injective hm
    have hnm := natSet_inj (han.symm.trans ham)
    exact hyn.trans ((congrArg f hnm).trans hzm.symm)

include M in
theorem successorClosed_implies_relativeCountablyClosed {κ K U Ω : GroundType C}
    (hΩ : Ω.val=ωSet.{u}) (h : GlobalSuccessorClosed C κ K U Ω) :
    RelativeCountablyClosed C.ground (globalCarrier C K U) := by
  obtain ⟨θ,_,hω,hclosed⟩ := h
  intro w f hw hg hf
  let w' : GroundType C := ⟨w,hw⟩
  apply (mem_globalCarrier_iff C (y:=w')).mpr
  refine hclosed Ω hω w' (owned_omegaGraph C M hw hg Ω hΩ) (fun i hi y hp => ?_)
  obtain ⟨n,he⟩ := (hg _).mp hp
  have hy := (ZFSet.pair_injective he).2
  exact (mem_globalCarrier_iff C (y:=y)).mp (hy.symm ▸ hf n)

#print axioms KYGroundModel.GlobalSequenceBridge.successorClosed_implies_relativeCountablyClosed

end KYGroundModel.GlobalSequenceBridge
