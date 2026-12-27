
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Hom.Set
import Std

namespace UlamEndpoint
open Finset

/-- A permutation sends each symbol to its position. -/
abbrev Perm (n : Nat) := Equiv.Perm (Fin n)

def SameOrderOn {n : Nat} (u v : Perm n) (K : Finset (Fin n)) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, u a < u b ↔ v a < v b

noncomputable def commonLength {n : Nat} (u v : Perm n) : Nat := by
  classical
  exact ((univ : Finset (Fin n)).powerset.filter (SameOrderOn u v)).sup Finset.card

/-- Actual number of symbols that have to be deleted from each order.
A subsequence shared by two permutations is exactly a retained alphabet
on which their linear orders agree. -/
noncomputable def ulam {n : Nat} (u v : Perm n) : Nat := n - commonLength u v

theorem commonLength_le {n : Nat} (u v : Perm n) : commonLength u v ≤ n := by
  classical
  apply Finset.sup_le_iff.mpr
  intro K _
  exact (Finset.card_le_univ K).trans_eq (Fintype.card_fin n)

theorem le_commonLength_iff {n : Nat} {k : Nat} (hk : 0 < k) (u v : Perm n) :
    k ≤ commonLength u v ↔ ∃ K : Finset (Fin n), k ≤ K.card ∧ SameOrderOn u v K := by
  classical
  unfold commonLength
  rw [Finset.le_sup_iff (show (⊥ : Nat) < k from hk)]
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨K,h,hk'⟩
    exact ⟨K,hk',h⟩
  · rintro ⟨K,hk',h⟩
    exact ⟨K,h,hk'⟩

def reverse {n : Nat} (u : Perm n) : Perm n := u.trans Fin.revPerm

@[simp] theorem reverse_apply {n : Nat} (u : Perm n) (a : Fin n) :
    reverse u a = (u a).rev := rfl

@[simp] theorem reverse_twice {n : Nat} (u : Perm n) : reverse (reverse u) = u := by
  ext a
  simp

theorem reverse_injective {n : Nat} : Function.Injective (@reverse n) :=
  (show Function.Involutive (@reverse n) from reverse_twice).injective

theorem reverse_ne_self {n : Nat} (hn : 2 ≤ n) (u : Perm n) : reverse u ≠ u := by
  intro h
  let a : Fin n := u.symm ⟨0,by omega⟩
  have he := congrArg (fun w : Perm n => w a) h
  simp only [reverse_apply, a, Equiv.apply_symm_apply] at he
  have hf := congrArg Fin.val he
  change n-(0+1)=0 at hf
  omega

theorem ordered_pair_exists_iff {n : Nat} (u v : Perm n) :
    (∃ a b, u a < u b ∧ v a < v b) ↔ v ≠ reverse u := by
  constructor
  · rintro ⟨a,b,hu,hv⟩ rfl
    simp only [reverse_apply, Fin.rev_lt_rev] at hv
    exact (lt_asymm hu hv)
  · intro hne
    by_contra hn
    have hflip : ∀ a b, u a < u b → v b < v a := by
      intro a b hab
      have hneq : v a ≠ v b := fun hh => (ne_of_lt hab) (congrArg u (v.injective hh))
      exact lt_of_le_of_ne (le_of_not_gt fun h => hn ⟨a,b,hab,h⟩) hneq.symm
    let e : Fin n ≃o Fin n :=
      { toEquiv := u.symm.trans (reverse v)
        map_rel_iff' := by
          intro a b
          change (v (u.symm a)).rev ≤ (v (u.symm b)).rev ↔ a ≤ b
          simp only [Fin.rev_le_rev]
          constructor
          · intro h
            by_contra hn'
            have hh := hflip (u.symm b) (u.symm a) (by simpa using lt_of_not_ge hn')
            exact (not_lt_of_ge h) hh
          · intro h
            rcases lt_or_eq_of_le h with hab|rfl
            · exact le_of_lt (hflip (u.symm a) (u.symm b) (by simpa using hab))
            · rfl }
    have hid : e = OrderIso.refl _ := Subsingleton.elim _ _
    apply hne
    apply Equiv.ext
    intro a
    have he := congrArg (fun f : Fin n ≃o Fin n => f (u a)) hid
    change (v (u.symm (u a))).rev = u a at he
    simpa only [Equiv.symm_apply_apply, Fin.rev_rev, reverse_apply] using congrArg Fin.rev he

theorem commonLength_ge_two_iff {n : Nat} (u v : Perm n) :
    2 ≤ commonLength u v ↔ v ≠ reverse u := by
  classical
  rw [le_commonLength_iff (by decide : 0 < 2), ← ordered_pair_exists_iff]
  constructor
  · rintro ⟨K,hK,hs⟩
    obtain ⟨a,ha,b,hb,hn⟩ := Finset.one_lt_card.mp hK
    rcases lt_or_gt_of_ne (fun h => hn (u.injective h)) with h|h
    · exact ⟨a,b,h,(hs a ha b hb).mp h⟩
    · exact ⟨b,a,h,(hs b hb a ha).mp h⟩
  · rintro ⟨a,b,hu,hv⟩
    have hne : a ≠ b := fun h => (ne_of_lt hu) (congrArg u h)
    refine ⟨{a,b}, by simp [Finset.card_pair_eq_two_iff.mpr hne], ?_⟩
    intro x hx y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · simp
    · exact iff_of_true hu hv
    · exact iff_of_false (not_lt_of_ge hu.le) (not_lt_of_ge hv.le)
    · simp

theorem ulam_le_endpoint_iff {n : Nat} (hn : 2 ≤ n) (u v : Perm n) :
    ulam u v ≤ n-2 ↔ v ≠ reverse u := by
  rw [← commonLength_ge_two_iff]
  unfold ulam
  omega

def Anticode {n : Nat} (d : Nat) (S : Finset (Perm n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ulam u v ≤ d

def ReverseSelector {n : Nat} (S : Finset (Perm n)) : Prop :=
  ∀ u : Perm n, u ∈ S ↔ reverse u ∉ S

theorem endpoint_anticode_iff {n : Nat} (hn : 2 ≤ n) (S : Finset (Perm n)) :
    Anticode (n-2) S ↔ ∀ u ∈ S, reverse u ∉ S := by
  constructor
  · intro h u hu hv
    exact (ulam_le_endpoint_iff hn _ _).mp (h u hu _ hv) rfl
  · intro h u hu v hv
    apply (ulam_le_endpoint_iff hn _ _).mpr
    rintro rfl
    exact h u hu hv

theorem image_reverse_disjoint {n : Nat} {S : Finset (Perm n)}
    (h : ∀ u ∈ S, reverse u ∉ S) : Disjoint S (S.image reverse) := by
  apply Finset.disjoint_left.mpr
  intro u hu hi
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
  exact h v hv hu

theorem endpoint_upper {n : Nat} (hn : 2 ≤ n) {S : Finset (Perm n)}
    (h : Anticode (n-2) S) : 2*S.card ≤ n.factorial := by
  have hc : (S ∪ S.image reverse).card = 2*S.card := by
    rw [Finset.card_union_of_disjoint (image_reverse_disjoint ((endpoint_anticode_iff hn _).mp h)),
      Finset.card_image_of_injective _ reverse_injective]
    omega
  rw [← hc]
  simpa only [Fintype.card_perm, Fintype.card_fin] using Finset.card_le_univ (S ∪ S.image reverse)

theorem endpoint_equicard_iff_selector {n : Nat} (hn : 2 ≤ n) {S : Finset (Perm n)} :
    (Anticode (n-2) S ∧ 2*S.card = n.factorial) ↔ ReverseSelector S := by
  constructor
  · rintro ⟨ha,hcard⟩
    have h := (endpoint_anticode_iff hn _).mp ha
    have hd := image_reverse_disjoint h
    have hu : S ∪ S.image reverse = univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ reverse_injective,
        Fintype.card_perm, Fintype.card_fin]
      omega
    intro u
    refine ⟨h u,?_⟩
    intro hnmem
    have hmu : u ∈ S ∪ S.image reverse := hu.symm ▸ mem_univ u
    rcases Finset.mem_union.mp hmu with hm|hm
    · exact hm
    · obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hm
      have hv' : v = reverse u := by simpa using congrArg reverse he
      exact (hnmem (hv' ▸ hv)).elim
  · intro h
    have hs : ∀ u ∈ S, reverse u ∉ S := fun u hu => (h u).mp hu
    refine ⟨(endpoint_anticode_iff hn _).mpr hs,?_⟩
    have hu : S ∪ S.image reverse = univ := by
      apply Finset.eq_univ_iff_forall.mpr
      intro u
      by_cases hm : u∈S
      · exact Finset.mem_union_left _ hm
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨reverse u,?_ ,reverse_twice u⟩)
        by_contra hnot
        exact hm ((h u).mpr hnot)
    have hc := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint (image_reverse_disjoint hs),
      Finset.card_image_of_injective _ reverse_injective, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin] at hc
    omega

/-- The full cylinder requiring symbol a to precede symbol b. -/
noncomputable def pairCylinder {n : Nat} (a b : Fin n) : Finset (Perm n) := by
  classical
  exact univ.filter (fun u : Perm n => u a < u b)

theorem pairCylinder_selector {n : Nat} {a b : Fin n} (hne : a ≠ b) :
    ReverseSelector (pairCylinder a b) := by
  classical
  intro u
  simp only [pairCylinder, Finset.mem_filter, Finset.mem_univ, true_and, reverse_apply,
    Fin.rev_lt_rev, not_lt]
  exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (fun he => hne (u.injective he))⟩

#print axioms ulam_le_endpoint_iff
#print axioms endpoint_equicard_iff_selector
end UlamEndpoint

