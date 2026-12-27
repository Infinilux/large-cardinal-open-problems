import Families
import UniversalUpper

namespace ClockMortality

open FiniteNFAMortality

variable (X : Params)

def binaryNFA : NFA (BinState X) Bool where
  step := binStep X
  states := binaryStateEnum X
  nodup := binary_state_enum_nodup X
  complete := binary_state_enum_mem X

theorem binaryNFA_run (w : List Bool) (s : BinState X → Prop) :
    FiniteNFAMortality.Run (binaryNFA X) w s = BinRun X w s := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => exact ih _

theorem binaryNFA_mortal (w : List Bool) :
    FiniteNFAMortality.Mortal (binaryNFA X) w ↔ BinMortal X w := by
  unfold FiniteNFAMortality.Mortal FiniteNFAMortality.Kills FiniteNFAMortality.Empty BinMortal
  rw [binaryNFA_run]

theorem binaryNFA_image_bound : ImageBound (binaryNFA X) X.periods.length := by
  intro w q
  obtain ⟨l,_,hL,hm⟩ := binary_image_bounded X w q
  refine ⟨l,hL,?_⟩
  rw [binaryNFA_run]
  exact hm

theorem binaryNFA_connected (u v : BinState X) :
    ∃ w, FiniteNFAMortality.Run (binaryNFA X) w (FiniteNFAMortality.Single u) v := by
  obtain ⟨w,hw⟩ := binary_strongly_connected X u v
  refine ⟨w,?_⟩
  rw [binaryNFA_run]
  exact hw

def exponentFamily (k t : Nat) (hk : 0 < k) (ht : 0 < t) :=
  binaryNFA (family k t hk ht)

/-- The explicit strongly connected binary family has k-image-bounded
    semantics, unbounded state counts, and an optimal shortest-word
    exponent k+1, matching the universal N^(k+1) upper bound. This is a
    quantitative two-sided estimate with constants independent of t. -/
theorem sharp_binary_exponent (k t : Nat) (hk : 0 < k) (ht : 0 < t) :
    let A := exponentFamily k t hk ht
    let n := FiniteNFAMortality.size A
    t ≤ n ∧ ImageBound A k ∧
      (∀ u v, ∃ w, FiniteNFAMortality.Run A w (FiniteNFAMortality.Single u) v) ∧
      ∃ w, FiniteNFAMortality.Mortal A w ∧
        w.length ≤ n^(k+1) ∧
        n^(k+1) ≤ (3*linearConstant k)^(k+1) * w.length ∧
        ∀ v, FiniteNFAMortality.Mortal A v → w.length ≤ v.length := by
  let F := family k t hk ht
  let A := binaryNFA F
  have hn : FiniteNFAMortality.size A = 3*stateCount F := binary_state_enum_length F
  have hbound : ImageBound A k := family_cycles hk ht ▸ binaryNFA_image_bound F
  have hsmall : t ≤ FiniteNFAMortality.size A := by
    rw [hn]
    have h : t ≤ stateCount F := (family_state_growth hk ht).1
    omega
  obtain ⟨⟨w,hw,_⟩,_⟩ := binary_mortality_bounds F
  obtain ⟨v,hv,hU,hmin⟩ := shortest_universal_upper A hbound
    ⟨w,(binaryNFA_mortal F w).mpr hw⟩
  have hL := binary_family_state_lower hk ht ((binaryNFA_mortal F v).mp hv)
  exact ⟨hsmall,hbound,binaryNFA_connected F,v,hv,hU,hL,hmin⟩

#print axioms sharp_binary_exponent

end ClockMortality
