import WeightedPaths

namespace Granular
attribute [local instance] Classical.propDecidable

def rulesOf : {n : Nat} → (Fin n→Nat) → Nat → TailRule n
  | 0,_,r => .last r
  | n+1,w,r => .more (w 0) (rulesOf (fun i : Fin n => w i.succ) r)

theorem tailOK_rules {n : Nat} (w : Fin n→Nat) (r : Nat) (s : Bits (n+1)) :
    tailOK (rulesOf w r) s ↔
      (∀ j : Fin n, Binary (w j) (s j.castSucc) (s j.succ)) ∧ Unary r (s (Fin.last n)) := by
  induction n with
  | zero =>
    change Unary r (firstOf s) ↔ (∀ j : Fin 0, _) ∧ Unary r (s (Fin.last 0))
    constructor
    · intro h; exact ⟨fun j => Fin.elim0 j,h⟩
    · intro h; exact h.2
  | succ n ih =>
    change (Binary (w 0) (firstOf s) (secondOf s) ∧
      tailOK (rulesOf (fun i : Fin n => w i.succ) r) (dropFirst s)) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h0,ht,hr⟩
      refine ⟨?_,hr⟩
      intro j
      by_cases h : j.val=0
      · have he : j=0 := Fin.ext h
        subst j
        exact h0
      · let i : Fin n := ⟨j.val-1,by have := j.isLt; omega⟩
        have he : j=i.succ := Fin.ext (by change j.val=j.val-1+1; omega)
        rw [he]
        exact ht i
    · rintro ⟨h,hr⟩
      exact ⟨h 0,fun i => h i.succ,hr⟩

def interiorWeight {m : Nat} (mu : Fin (m+3)→Nat) : Fin m→Nat :=
  fun j => mu j.succ.succ.castSucc

-- First two bits of a cycle have been removed. The remaining m+1
-- free bits form a path; the neighboring weights become endpoint
-- constraints.
def forcedPath {m : Nat} (mu : Fin (m+3)→Nat) (b : Bool) : Bits (m+1)→Prop :=
  WeightedPath (mu (middleBit m)-bitNat b)
    (rulesOf (interiorWeight mu) (mu (Fin.last (m+2))-bitNat b))

theorem tailIndex_cast {m : Nat} (j : Fin m) :
    tailIndex j.castSucc=j.succ.succ.castSucc := Fin.ext rfl

theorem tail_next_cast {m : Nat} (j : Fin m) :
    nextIndex (tailIndex j.castSucc)=tailIndex j.succ := by
  unfold nextIndex
  rw [dite_eq_left (by change j.val+1+1<m+2; have := j.isLt; omega)]
  apply Fin.ext; rfl

theorem tail_last {m : Nat} : tailIndex (Fin.last m)=Fin.last (m+2) := Fin.ext rfl

theorem binary_fix_right (w : Nat) (a b : Bool) (h : bitNat b≤w) :
    Binary w a b ↔ Unary (w-bitNat b) a := by
  unfold Binary Unary; omega

theorem admissible_binary {n : Nat} (a b : Fin n) (w : Nat) (s : Bits n) :
    Admissible ⟨a,b,w⟩ s ↔ Binary w (s a) (s b) := Iff.rfl

theorem forced_prepend_cycle {m : Nat} (mu : Fin (m+3)→Nat) (b : Bool)
    (h0 : Binary (mu (firstBit m)) b b)
    (hL : bitNat b≤mu (middleBit m)) (hR : bitNat b≤mu (Fin.last (m+2)))
    (s : Bits (m+1)) :
    CyclicValid mu (prependBit b (prependBit b s)) ↔ forcedPath mu b s := by
  let S := prependBit b (prependBit b s)
  have hs0 : S (firstBit m)=b := rfl
  have hs1 : S (middleBit m)=b := rfl
  have hsTail : ∀ j : Fin (m+1), S (tailIndex j)=s j := by
    intro j
    change prependBit b (prependBit b s) j.succ.succ=s j
    rw [prepend_succ,prepend_succ]
  have hsLast : S (Fin.last (m+2))=s (Fin.last m) := by rw [←tail_last]; exact hsTail _
  have hs2 : S (thirdBit m)=firstOf s := hsTail 0
  have hnext0 : nextIndex (firstBit m)=middleBit m := rfl
  have hnext1 : nextIndex (middleBit m)=thirdBit m := rfl
  have hnextLast : nextIndex (Fin.last (m+2))=firstBit m := by unfold nextIndex; rw [dite_eq_right (by simp)]; rfl
  change CyclicValid mu S ↔ _
  unfold forcedPath WeightedPath
  rw [tailOK_rules]
  constructor
  · intro h
    have hl := (admissible_binary _ _ _ S).mp (h (middleBit m))
    rw [hs1,hnext1,hs2] at hl
    have hr := (admissible_binary _ _ _ S).mp (h (Fin.last (m+2)))
    rw [hsLast,hnextLast,hs0] at hr
    refine ⟨(binary_fix _ _ _ hL).mp hl,?_,(binary_fix_right _ _ _ hR).mp hr⟩
    intro j
    have hh := (admissible_binary _ _ _ S).mp (h (tailIndex j.castSucc))
    rw [tail_next_cast,hsTail,hsTail,tailIndex_cast] at hh
    exact hh
  · rintro ⟨hl,hm,hr⟩ i
    apply (admissible_binary _ _ _ S).mpr
    by_cases hi0 : i.val=0
    · have he : i=firstBit m := Fin.ext hi0
      subst i
      rw [hnext0,hs0,hs1]
      exact h0
    · by_cases hi1 : i.val=1
      · have he : i=middleBit m := Fin.ext hi1
        subst i
        rw [hnext1,hs1,hs2]
        exact (binary_fix _ _ _ hL).mpr hl
      · by_cases hiLast : i.val=m+2
        · have he : i=Fin.last (m+2) := Fin.ext hiLast
          subst i
          rw [hnextLast,hsLast,hs0]
          exact (binary_fix_right _ _ _ hR).mpr hr
        · let j : Fin m := ⟨i.val-2,by have := i.isLt; omega⟩
          have he : i=tailIndex j.castSucc := Fin.ext (by change i.val=i.val-2+1+1; omega)
          rw [he,tail_next_cast,hsTail,hsTail,tailIndex_cast]
          exact hm j

theorem forced_cycle_masks {m : Nat} (mu : Fin (m+3)→Nat) (b : Bool)
    (hforce : mu (firstBit m)=if b then 3 else 0)
    {s : Bits (m+3)} (h : CyclicValid mu s) :
    s (firstBit m)=b ∧ s (middleBit m)=b := by
  have hh : Binary (mu (firstBit m)) (s (firstBit m)) (s (middleBit m)) :=
    h (firstBit m)
  rw [hforce] at hh
  cases b with
  | false => exact (binary_zero _ _).mp hh
  | true => exact (binary_three _ _).mp hh

theorem forced_cycle_concentration {K : Type} [Coeff K] {m : Nat} (mu : Fin (m+3)→Nat) (b : Bool)
    (hforce : mu (firstBit m)=if b then 3 else 0) : Concentrated K (CyclicValid mu) := by
  classical
  by_cases hL : bitNat b≤mu (middleBit m)
  · by_cases hR : bitNat b≤mu (Fin.last (m+2))
    · have h0 : Binary (mu (firstBit m)) b b := by rw [hforce]; cases b <;> simp [Binary,bitNat]
      have he : CyclicValid mu=FixedFirst b (FixedFirst b (forcedPath mu b)) := by
        funext s
        apply propext
        constructor
        · intro h
          have hh := forced_cycle_masks mu b hforce h
          have h1 : s=prependBit b (dropFirst s) := by
            have he : s (zeroIndex (m+2))=b := hh.1
            rw [←he,prepend_drop]
          have h2 : dropFirst s=prependBit b (dropFirst (dropFirst s)) := by
            have he : dropFirst s (zeroIndex (m+1))=b := hh.2
            rw [←he]
            exact (prepend_drop _).symm
          refine ⟨hh.1,hh.2,?_⟩
          apply (forced_prepend_cycle mu b h0 hL hR _).mp
          rw [←h2,←h1]
          exact h
        · rintro ⟨h1,h2,hp⟩
          have he1 : prependBit b (dropFirst s)=s := by rw [←h1,prepend_drop]
          have he2 : prependBit b (dropFirst (dropFirst s))=dropFirst s := by rw [←h2,prepend_drop]
          have hh := (forced_prepend_cycle mu b h0 hL hR _).mpr hp
          rwa [he2,he1] at hh
      rw [he]
      exact fixed_first_concentration b _ (fixed_first_concentration b _
        (weighted_path_concentration _ _))
    · apply empty_pred_concentrated
      intro s hs
      have hh := forced_cycle_masks mu b hforce hs
      have hr := hs (Fin.last (m+2))
      have hnextLast : nextIndex (Fin.last (m+2))=firstBit m := by unfold nextIndex; rw [dite_eq_right (by simp)]; rfl
      have hbin := (admissible_binary _ _ _ s).mp hr
      rw [hnextLast,hh.1] at hbin
      unfold Binary at hbin
      omega
  · apply empty_pred_concentrated
    intro s hs
    have hh := forced_cycle_masks mu b hforce hs
    have hbin : Binary (mu (middleBit m)) (s (middleBit m)) (s (thirdBit m)) := hs (middleBit m)
    rw [hh.2] at hbin
    unfold Binary at hbin
    omega

theorem cyclic_weight_concentration {K : Type} [Coeff K] (m : Nat) (mu : Fin (m+3)→Nat) :
    Concentrated K (CyclicValid mu) := by
  classical
  by_cases hm : ∀ i, mu i=1 ∨ mu i=2
  · exact cyclic_12_concentration _ mu hm
  · have hex : ∃ i, ¬(mu i=1 ∨ mu i=2) := by
      apply Classical.byContradiction
      intro h; apply hm
      intro i; exact Classical.byContradiction (fun hi => h ⟨i,hi⟩)
    obtain ⟨i,hi⟩ := hex
    by_cases hgt : 3<mu i
    · apply empty_pred_concentrated
      intro s hs
      have h := hs i
      have ha := bitNat_le_one (s i)
      have hb := bitNat_le_one (s (nextIndex i))
      change Binary (mu i) (s i) (s (nextIndex i)) at h
      unfold Binary at h
      omega
    · obtain ⟨k,hk0,hk1⟩ := shift_pair (by omega : 1≤m+2) mu i
      let nu := shiftIter k mu
      have hnu : nu (firstBit m)=mu i := hk0
      have he : mu i=0 ∨ mu i=3 := by omega
      obtain ⟨j,hj⟩ := forced_cycle_concentration (K := K) nu (decide (mu i=3)) (by
        rcases he with h | h <;> simp [hnu,h])
      exact ⟨j,fun d hd => (shift_iter_vanishing mu k).mpr (hj d hd)⟩

theorem weight_cube_concentration {K : Type} [Coeff K] (m : Nat) (mu : Fin (m+3)→Nat) :
    Concentrated K (WeightValid (cycleConstraints mu)) := by
  have he : WeightValid (cycleConstraints mu)=CyclicValid (fun i => mu (nextIndex i)) := by
    funext s; apply propext
    have hprev : ∀ i : Fin (m+3), cyclePrev i=prevIndex i := by intro i; rfl
    constructor
    · intro h i
      have hh := h ⟨cyclePrev (nextIndex i),nextIndex i,mu (nextIndex i)⟩
        (List.mem_map.mpr ⟨nextIndex i,List.mem_finRange _,rfl⟩)
      rw [hprev,prev_next] at hh
      exact hh
    · intro h c hc
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
      have hh := h (prevIndex i)
      rw [next_prev] at hh
      rw [hprev]
      simpa only [next_prev] using hh
  rw [he]
  exact cyclic_weight_concentration m _

#print axioms weight_cube_concentration
end Granular
