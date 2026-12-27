
import UlamLifted

namespace UlamEndpoint
open Finset

noncomputable def flipPair {n : Nat} (S : Finset (Perm n)) (p : Perm n) : Finset (Perm n) := by
  classical
  exact insert (reverse p) (S.erase p)

theorem flipPair_selector {n : Nat} (hn : 2 ≤ n) {S : Finset (Perm n)} (hs : ReverseSelector S)
    {p : Perm n} (hp : p∈S) : ReverseSelector (flipPair S p) := by
  classical
  have hnp := (hs p).mp hp
  have hne := reverse_ne_self hn p
  intro q
  by_cases hq : q=p
  · subst q
    simp [flipPair, hne.symm]
  · by_cases hqr : q=reverse p
    · subst q
      simp [flipPair,hne.symm]
    · have h1 : reverse q ≠ p := fun h => hqr (by simpa using congrArg reverse h)
      have h2 : reverse q ≠ reverse p := fun h => hq (reverse_injective h)
      simpa [flipPair,hq,hqr,h1,h2] using hs q

theorem adj_swap_respects {n : Nat} {i j a b : Fin n} (hij : j.val=i.val+1)
    (hab : a<b) (hc : ¬ (a=i ∧ b=j)) : Equiv.swap i j a < Equiv.swap i j b := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  have hl : a.val < b.val := hab
  split <;> split <;> (try split) <;> (try split)
  all_goals simp_all only [Fin.lt_def,Fin.ext_iff,and_self,not_true_eq_false]
  all_goals omega

theorem selector_noncylinder_ge_four {n : Nat} (hn : 4 ≤ n) :
    ∃ S : Finset (Perm n), ReverseSelector S ∧ ∀ a b : Fin n, a ≠ b → S ≠ pairCylinder a b := by
  classical
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  let l : Fin n := ⟨3,by omega⟩
  let p : Perm n := Equiv.refl _
  have hij : i<j := by change 0<1; decide
  have hne : i≠j := ne_of_lt hij
  let S := flipPair (pairCylinder i j) p
  have hp : p∈pairCylinder i j := by simpa [p,pairCylinder] using hij
  have hpS : p∉S := by
    simp [S,flipPair,(reverse_ne_self (by omega : 2≤n) p).symm]
  refine ⟨S,flipPair_selector (by omega) (pairCylinder_selector hne) hp,?_⟩
  intro a b hea he
  have hba : b<a := by
    have hna : ¬ a<b := by simpa [he,pairCylinder,p] using hpS
    exact lt_of_le_of_ne (le_of_not_gt hna) hea.symm
  have aux {x y : Fin n} (hxy : x<y) (hnext : y.val=x.val+1)
      (hi : x≠i) (hab : ¬ (b=x ∧ a=y)) : False := by
    let q := Equiv.swap x y
    have hq : q≠p := by
      intro e
      have hxx := congrArg (fun f : Perm n => f x) e
      exact (ne_of_lt hxy) (by simpa [q,p] using hxx.symm)
    have hqC : q ∈ pairCylinder i j := by
      have hh := adj_swap_respects hnext hij (fun h => hi h.1.symm)
      simpa [q,pairCylinder] using hh
    have hqS : q ∈ S := by simp [S,flipPair,hq,hqC]
    have hqa : q a < q b := by simpa [he,pairCylinder] using hqS
    exact lt_asymm hqa (adj_swap_respects hnext hba hab)
  by_cases hh : b=j ∧ a=k
  · apply aux (x := k) (y := l) (show k<l from by change 2<3; decide) rfl
    · intro e
      have ee := congrArg Fin.val e
      change 2=0 at ee
      omega
    · intro ee
      have ee' := congrArg Fin.val (hh.1.symm.trans ee.1)
      change 1=2 at ee'
      omega
  · apply aux (x := j) (y := k) (show j<k from by change 1<2; decide) rfl
    · intro e
      have ee := congrArg Fin.val e
      change 1=0 at ee
      omega
    · exact hh

theorem selector_noncylinder_three :
    ∃ S : Finset (Perm 3), ReverseSelector S ∧ ∀ a b : Fin 3, a ≠ b → S ≠ pairCylinder a b := by
  classical
  let p : Perm 3 := Equiv.swap 1 2
  let idp : Perm 3 := Equiv.refl _
  let q : Perm 3 := (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2)
  let S := flipPair (pairCylinder 0 1) p
  have hp : p∈pairCylinder 0 1 := by
    apply Finset.mem_filter.mpr
    exact ⟨mem_univ _, by decide⟩
  have hi : idp∈S := by
    have hne : idp≠p := by
      intro e
      have hh := congrArg (fun f : Perm 3 => f 1) e
      change (1 : Fin 3) = 2 at hh
      exact (by decide : (1 : Fin 3) ≠ 2) hh
    have ht : idp∈pairCylinder 0 1 := Finset.mem_filter.mpr ⟨mem_univ _, by decide⟩
    simp [S,flipPair,hne,ht]
  have hq : q∈S := by
    have hne : q≠p := by
      intro e
      have hh := congrArg (fun f : Perm 3 => f 0) e
      change (1 : Fin 3) = 0 at hh
      exact (by decide : (1 : Fin 3) ≠ 0) hh
    have ht : q∈pairCylinder 0 1 := Finset.mem_filter.mpr ⟨mem_univ _, by decide⟩
    simp [S,flipPair,hne,ht]
  have hr : reverse p∈S := by simp [S,flipPair]
  refine ⟨S,flipPair_selector (by decide) (pairCylinder_selector (by decide)) hp,?_⟩
  intro a b _ he
  have hab : a<b := by simpa [he,pairCylinder,idp] using hi
  have haa := a.isLt
  have hbb := b.isLt
  have hlt : a.val<b.val := hab
  have hor : (a.val=0 ∧ b.val=1) ∨ (a.val=0 ∧ b.val=2) ∨ (a.val=1 ∧ b.val=2) := by omega
  rcases hor with h|h|h
  · have hlt' : reverse p a < reverse p b := by simpa [he,pairCylinder] using hr
    rw [show a=0 from Fin.ext h.1, show b=1 from Fin.ext h.2] at hlt'
    exact (by decide : ¬ reverse p 0 < reverse p 1) hlt'
  · have hlt' : reverse p a < reverse p b := by simpa [he,pairCylinder] using hr
    rw [show a=0 from Fin.ext h.1, show b=2 from Fin.ext h.2] at hlt'
    exact (by decide : ¬ reverse p 0 < reverse p 2) hlt'
  · have hlt' : q a < q b := by simpa [he,pairCylinder] using hq
    rw [show a=1 from Fin.ext h.1, show b=2 from Fin.ext h.2] at hlt'
    exact (by decide : ¬ q 1 < q 2) hlt'

theorem selector_noncylinder {n : Nat} (hn : 3 ≤ n) :
    ∃ S : Finset (Perm n), ReverseSelector S ∧ ∀ a b : Fin n, a ≠ b → S ≠ pairCylinder a b := by
  by_cases h : n=3
  · subst n
    exact selector_noncylinder_three
  · exact selector_noncylinder_ge_four (by omega)

/-- The sharp maximum outside all prescribed lifted balls is n!/2. -/
theorem exact_outside_endpoint {n : Nat} (hn : 3 ≤ n) :
    (∀ S : Finset (Perm n), Anticode (n-2) S → OutsideLifted (n-2) S → S.card ≤ n.factorial/2) ∧
    ∃ S : Finset (Perm n), Anticode (n-2) S ∧ OutsideLifted (n-2) S ∧ S.card = n.factorial/2 := by
  have hn' : 2≤n := by omega
  constructor
  · intro S ha _
    have hc := endpoint_upper hn' ha
    omega
  · obtain ⟨S,hs,hp⟩ := selector_noncylinder hn
    obtain ⟨ha,hc⟩ := (endpoint_equicard_iff_selector hn').mpr hs
    exact ⟨S,ha,(selector_outside_iff hn' hs).mpr hp,by omega⟩

/-- At the sharp maximum, the eligible families are all reverse
selectors other than the cylinders that fix the order of a pair. -/
theorem classification_outside_endpoint {n : Nat} (hn : 3 ≤ n) (S : Finset (Perm n)) :
    (Anticode (n-2) S ∧ OutsideLifted (n-2) S ∧ S.card=n.factorial/2) ↔
    ReverseSelector S ∧ ∀ a b : Fin n, a ≠ b → S ≠ pairCylinder a b := by
  have hn' : 2≤n := by omega
  obtain ⟨S₀,hs₀,_⟩ := selector_noncylinder hn
  have hc₀ := ((endpoint_equicard_iff_selector hn').mpr hs₀).2
  constructor
  · rintro ⟨ha,ho,hcard⟩
    have hs := (endpoint_equicard_iff_selector hn').mp ⟨ha,by omega⟩
    exact ⟨hs,(selector_outside_iff hn' hs).mp ho⟩
  · rintro ⟨hs,hp⟩
    obtain ⟨ha,hcard⟩ := (endpoint_equicard_iff_selector hn').mpr hs
    exact ⟨ha,(selector_outside_iff hn' hs).mpr hp,by omega⟩

#print axioms exact_outside_endpoint
#print axioms classification_outside_endpoint
end UlamEndpoint

