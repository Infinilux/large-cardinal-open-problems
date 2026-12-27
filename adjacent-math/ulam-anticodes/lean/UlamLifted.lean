
import UlamCore
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Support

namespace UlamEndpoint
open Finset

/-- Keep some symbols in the specified alphabet and compare their order.
The original paper calls this the lifted Ulam ball on deleting the free
alphabet, so Ulam changes within the constrained alphabet remain allowed. -/
def Lifted {n : Nat} (free : Finset (Fin n)) (center : Perm n) (r : Nat) (u : Perm n) : Prop :=
  ∃ K ⊆ freeᶜ, freeᶜ.card-r ≤ K.card ∧ SameOrderOn center u K

def OutsideLifted {n : Nat} (d : Nat) (S : Finset (Perm n)) : Prop :=
  ∀ free center r, free.card+2*r=d → ∃ u ∈ S, ¬ Lifted free center r u

/-- The adjacent-pair swap σ=(2,1,4,3,…,2k,2k−1), in 0-based ranks. -/
def pairSwapFn {k : Nat} (a : Fin (2*k)) : Fin (2*k) :=
  ⟨if a.val%2=0 then a.val+1 else a.val-1, by
    have ha := a.isLt
    split <;> omega⟩

theorem pairSwapFn_val {k : Nat} (a : Fin (2*k)) :
    (pairSwapFn a).val = (if a.val%2=0 then a.val+1 else a.val-1) := rfl

theorem pairSwapFn_invol {k : Nat} : Function.Involutive (@pairSwapFn k) := by
  intro a
  apply Fin.ext
  rw [pairSwapFn_val, pairSwapFn_val]
  split <;> split <;> omega

def pairSwap (k : Nat) : Perm (2*k) :=
  Function.Involutive.toPerm pairSwapFn pairSwapFn_invol

theorem pairSwap_div {k : Nat} (a : Fin (2*k)) :
    (pairSwap k a).val/2 = a.val/2 := by
  change (pairSwapFn a).val/2 = a.val/2
  rw [pairSwapFn_val]
  split <;> omega

theorem swap_reverses_in_block {k : Nat} {a b : Fin (2*k)} (hab : a<b)
    (he : a.val/2=b.val/2) : pairSwap k b < pairSwap k a := by
  change (pairSwapFn b).val < (pairSwapFn a).val
  rw [pairSwapFn_val,pairSwapFn_val]
  have hl : a.val < b.val := hab
  split <;> split <;> omega

theorem swap_preserves_cross_block {k : Nat} {a b : Fin (2*k)}
    (hab : a.val/2<b.val/2) : pairSwap k a < pairSwap k b := by
  have h1 := pairSwap_div a
  have h2 := pairSwap_div b
  change (pairSwap k a).val < (pairSwap k b).val
  omega

/-- Rank the constrained alphabet in the center's order and swap each
consecutive pair of ranks. This defines a permutation of the entire
alphabet (the other positions are kept fixed). -/
theorem ball_omits_reverse_pair {n : Nat} (free : Finset (Fin n)) (center : Perm n)
    (r : Nat) (hr : 1 ≤ r) (hm : freeᶜ.card = 2*(r+1)) :
    ∃ u : Perm n, ¬ Lifted free center r u ∧ ¬ Lifted free center r (reverse u) := by
  classical
  let L : Finset (Fin n) := freeᶜ.image center
  have hL : L.card = 2*(r+1) := by
    unfold L
    rw [Finset.card_image_of_injective _ center.injective,hm]
  let E := L.orderIsoOfFin hL
  let sh : Equiv.Perm {x : Fin n // x ∈ L} :=
    E.symm.toEquiv.trans ((pairSwap (r+1)).trans E.toEquiv)
  let u : Perm n := center.trans (Equiv.Perm.ofSubtype sh)
  have hC (a : Fin n) (ha : a ∈ freeᶜ) : center a ∈ L := Finset.mem_image.mpr ⟨a,ha,rfl⟩
  let rank (a : Fin n) (ha : a∈freeᶜ) : Fin (2*(r+1)) := E.symm ⟨center a,hC a ha⟩
  have rank_lt {a b : Fin n} (ha : a∈freeᶜ) (hb : b∈freeᶜ) :
      rank a ha < rank b hb ↔ center a < center b :=
    E.symm.lt_iff_lt
  have rank_move {a b : Fin n} (ha : a∈freeᶜ) (hb : b∈freeᶜ) :
      u a < u b ↔ pairSwap (r+1) (rank a ha) < pairSwap (r+1) (rank b hb) := by
    change Equiv.Perm.ofSubtype sh (center a) < Equiv.Perm.ofSubtype sh (center b) ↔ _
    rw [Equiv.Perm.ofSubtype_apply_of_mem sh (hC a ha),
      Equiv.Perm.ofSubtype_apply_of_mem sh (hC b hb)]
    exact E.lt_iff_lt
  let R (a : Fin n) : Nat := if ha : a∈freeᶜ then (rank a ha).val else 0
  have hR (a : Fin n) (ha : a∈freeᶜ) : R a = (rank a ha).val := by
    simp only [R,dite_eq_left ha]
  have R_inj {a b : Fin n} (ha : a∈freeᶜ) (hb : b∈freeᶜ) (h : R a=R b) : a=b := by
    rw [hR a ha,hR b hb] at h
    have he : rank a ha = rank b hb := Fin.ext h
    exact center.injective (congrArg Subtype.val (E.symm.injective he))
  have aux_forward {K : Finset (Fin n)} (hK : K ⊆ freeᶜ)
      (hs : SameOrderOn center u K) (a b : Fin n) (ha : a∈K) (hb : b∈K)
      (hlt : R a < R b) : R a / 2 ≠ R b / 2 := by
    have ha' := hK ha
    have hb' := hK hb
    rw [hR a ha',hR b hb'] at hlt ⊢
    intro he
    have hh := swap_reverses_in_block (show rank a ha' < rank b hb' from hlt) he
    exact (lt_asymm ((rank_move ha' hb').mp ((hs a ha b hb).mp ((rank_lt ha' hb').mp hlt))) hh)
  have aux_backward {K : Finset (Fin n)} (hK : K ⊆ freeᶜ)
      (hs : SameOrderOn center (reverse u) K) (a b : Fin n) (ha : a∈K) (hb : b∈K)
      (hlt : R a / 2 < R b / 2) : False := by
    have ha' := hK ha
    have hb' := hK hb
    rw [hR a ha',hR b hb'] at hlt
    have hrank : rank a ha' < rank b hb' := by omega
    have hmid := (hs a ha b hb).mp ((rank_lt ha' hb').mp hrank)
    simp only [reverse_apply,Fin.rev_lt_rev] at hmid
    exact lt_asymm (swap_preserves_cross_block hlt) ((rank_move hb' ha').mp hmid)
  refine ⟨u,?_,?_⟩
  · rintro ⟨K,hK,hcard,hs⟩
    have hcard' : K.card ≤ r+1 := by
      apply le_trans (Finset.card_le_card_of_injOn (fun a => R a / 2)
        (t := Finset.range (r+1)) ?_ ?_)
      · rw [Finset.card_range]
      · intro a ha
        change a∈K at ha
        change R a / 2 ∈ Finset.range (r+1)
        rw [Finset.mem_range,hR a (hK ha)]
        have hh := (rank a (hK ha)).isLt
        omega
      · intro a ha b hb he
        change a∈K at ha
        change b∈K at hb
        by_cases hh : R a=R b
        · exact R_inj (hK ha) (hK hb) hh
        · rcases lt_or_gt_of_ne hh with hlt|hlt
          · exact (aux_forward hK hs a b ha hb hlt he).elim
          · exact (aux_forward hK hs b a hb ha hlt he.symm).elim
    omega
  · rintro ⟨K,hK,hcard,hs⟩
    have hcard' : K.card ≤ 2 := by
      apply le_trans (Finset.card_le_card_of_injOn (fun a => R a%2)
        (t := Finset.range 2) ?_ ?_)
      · rw [Finset.card_range]
      · intro a _
        change R a % 2 ∈ Finset.range 2
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb he
        change a∈K at ha
        change b∈K at hb
        change R a%2=R b%2 at he
        have hdiv : R a/2=R b/2 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt|hlt
          · exact aux_backward hK hs a b ha hb hlt
          · exact aux_backward hK hs b a hb ha hlt
        exact R_inj (hK ha) (hK hb) (by omega)
    omega

theorem no_selector_in_positive_ball {n : Nat} (hn : 2 ≤ n) {S : Finset (Perm n)}
    (hs : ReverseSelector S) {free : Finset (Fin n)} {center : Perm n} {r : Nat}
    (hr : 1 ≤ r) (h : free.card+2*r=n-2) :
    ∃ u ∈ S, ¬ Lifted free center r u := by
  have hm : freeᶜ.card=2*(r+1) := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨u,ha,hb⟩ := ball_omits_reverse_pair free center r hr hm
  by_cases hu : u∈S
  · exact ⟨u,hu,ha⟩
  · by_contra hh
    apply hu
    apply (hs u).mpr
    exact fun hmem => hh ⟨reverse u,hmem,hb⟩

theorem lifted_zero_iff {n : Nat} {u c : Perm n} {free : Finset (Fin n)} :
    Lifted free c 0 u ↔ SameOrderOn c u freeᶜ := by
  constructor
  · rintro ⟨K,hK,hc,hs⟩
    have he := Finset.eq_of_subset_of_card_le hK (by simpa using hc)
    simpa [he] using hs
  · intro hs
    exact ⟨_,Finset.Subset.refl _,by simp,hs⟩

theorem sameOrderPair_iff {n : Nat} {center u : Perm n} {a b : Fin n}
    (hab : center a<center b) : SameOrderOn center u {a,b} ↔ u a < u b := by
  classical
  constructor
  · intro h
    exact (h a (by simp) b (by simp)).mp hab
  · intro h x hx y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · simp
    · exact iff_of_true hab h
    · exact iff_of_false (not_lt_of_ge hab.le) (not_lt_of_ge h.le)
    · simp

theorem selector_outside_iff {n : Nat} (hn : 2 ≤ n) {S : Finset (Perm n)}
    (hs : ReverseSelector S) : OutsideLifted (n-2) S ↔
      ∀ a b : Fin n, a ≠ b → S ≠ pairCylinder a b := by
  classical
  constructor
  · intro h a b hab eq
    let free : Finset (Fin n) := ({a,b} : Finset (Fin n))ᶜ
    let center : Perm n := if a<b then Equiv.refl _ else Equiv.swap a b
    have hc : center a < center b := by
      by_cases hlt : a<b
      · simp [center,hlt]
      · have hgt : b<a := lt_of_le_of_ne (le_of_not_gt hlt) hab.symm
        simp [center,hlt,hgt]
    have hfree : free.card+2*0=n-2 := by
      simp only [free,Finset.card_compl,Fintype.card_fin,
        Finset.card_pair_eq_two_iff.mpr hab,Nat.mul_zero,Nat.add_zero]
    obtain ⟨u,hu,hnmem⟩ := h free center 0 hfree
    exact hnmem (lifted_zero_iff.mpr (by
      rw [show freeᶜ={a,b} by simp [free], sameOrderPair_iff hc]
      simpa [eq,pairCylinder] using hu))
  · intro h free center r he
    by_cases hr : r=0
    · subst r
      have hm : freeᶜ.card=2 := by
        rw [Finset.card_compl,Fintype.card_fin]
        omega
      obtain ⟨a,b,hab,hfree⟩ := Finset.card_eq_two.mp hm
      obtain ⟨a',b',hne,hfree',hlt⟩ :
          ∃ a' b', a' ≠ b' ∧ freeᶜ = {a',b'} ∧ center a' < center b' := by
        rcases lt_or_gt_of_ne (fun ee => hab (center.injective ee)) with hl|hl
        · exact ⟨a,b,hab,hfree,hl⟩
        · exact ⟨b,a,hab.symm,hfree.trans (Finset.pair_comm _ _),hl⟩
      by_contra hno
      have hsub : S ⊆ pairCylinder a' b' := by
        intro u hu
        have hyes : Lifted free center 0 u := by_contra (fun hh => hno ⟨u,hu,hh⟩)
        simpa only [pairCylinder,Finset.mem_filter,Finset.mem_univ,true_and] using
          (sameOrderPair_iff hlt).mp (hfree' ▸ lifted_zero_iff.mp hyes)
      have hsc := (endpoint_equicard_iff_selector hn).mpr hs
      have hcc := (endpoint_equicard_iff_selector hn).mpr (pairCylinder_selector hne)
      exact h a' b' hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    · exact no_selector_in_positive_ball hn hs (by omega) he

#print axioms ball_omits_reverse_pair
#print axioms selector_outside_iff
end UlamEndpoint

