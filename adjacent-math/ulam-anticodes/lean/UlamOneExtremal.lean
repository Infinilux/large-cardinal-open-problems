
import UlamOneClassification

namespace UlamEndpoint
open Finset

def z₀ {n : Nat} (hn : 3≤n) : Fin n := ⟨0,by omega⟩
def z₁ {n : Nat} (hn : 3≤n) : Fin n := ⟨1,by omega⟩
def z₂ {n : Nat} (hn : 3≤n) : Fin n := ⟨2,by omega⟩

def cycleLeft {n : Nat} (hn : 3≤n) : Perm n :=
  (Equiv.swap (z₀ hn) (z₁ hn)).trans (Equiv.swap (z₁ hn) (z₂ hn))

def cycleRight {n : Nat} (hn : 3≤n) : Perm n :=
  (Equiv.swap (z₁ hn) (z₂ hn)).trans (Equiv.swap (z₀ hn) (z₁ hn))

def rankLeft (x : Nat) : Nat := if x=0 then 2 else if x=1 then 0 else if x=2 then 1 else x
def rankRight (x : Nat) : Nat := if x=0 then 1 else if x=1 then 2 else if x=2 then 0 else x

theorem left_value {n : Nat} (hn : 3≤n) (x : Fin n) :
    (cycleLeft hn x).val = rankLeft x.val := by
  by_cases h0 : x.val=0
  · have hx : x=z₀ hn := Fin.ext h0
    subst x
    simp [cycleLeft,rankLeft,z₀,z₁,z₂]
  · by_cases h1 : x.val=1
    · have hx : x=z₁ hn := Fin.ext h1
      subst x
      simp [cycleLeft,Equiv.swap_apply_def,Fin.ext_iff,rankLeft,z₀,z₁,z₂]
    · by_cases h2 : x.val=2
      · have hx : x=z₂ hn := Fin.ext h2
        subst x
        simp [cycleLeft,Equiv.swap_apply_def,Fin.ext_iff,rankLeft,z₀,z₁,z₂]
      · simp [cycleLeft,Equiv.swap_apply_def,Fin.ext_iff,rankLeft,z₀,z₁,z₂,h0,h1,h2]

theorem right_value {n : Nat} (hn : 3≤n) (x : Fin n) :
    (cycleRight hn x).val = rankRight x.val := by
  by_cases h0 : x.val=0
  · have hx : x=z₀ hn := Fin.ext h0
    subst x
    simp [cycleRight,Equiv.swap_apply_def,Fin.ext_iff,rankRight,z₀,z₁,z₂]
  · by_cases h1 : x.val=1
    · have hx : x=z₁ hn := Fin.ext h1
      subst x
      simp [cycleRight,Equiv.swap_apply_def,Fin.ext_iff,rankRight,z₀,z₁,z₂]
    · by_cases h2 : x.val=2
      · have hx : x=z₂ hn := Fin.ext h2
        subst x
        simp [cycleRight,rankRight,z₀,z₁,z₂]
      · simp [cycleRight,Equiv.swap_apply_def,Fin.ext_iff,rankRight,z₀,z₁,z₂,h0,h1,h2]

theorem left_rank_invs {x y : Nat} (h : x<y) :
    rankLeft y < rankLeft x ↔ x=0 ∧ (y=1 ∨ y=2) := by
  unfold rankLeft
  split <;> split <;> (try split) <;> (try split) <;>
    (try split) <;> (try split)
  all_goals omega

theorem right_rank_invs {x y : Nat} (h : x<y) :
    rankRight y < rankRight x ↔ y=2 ∧ (x=0 ∨ x=1) := by
  unfold rankRight
  split <;> split <;> (try split) <;> (try split) <;>
    (try split) <;> (try split)
  all_goals omega

theorem cycleLeft_inv {n : Nat} (hn : 3≤n) :
    inv (cycleLeft hn) = fork (z₀ hn) (z₂ hn) (z₁ hn) := by
  funext e
  apply propext
  have h : e.val.1.val<e.val.2.val := e.prop
  show (cycleLeft hn e.val.2).val < (cycleLeft hn e.val.1).val ↔ _
  rw [left_value,left_value,left_rank_invs h]
  simp only [fork,hit,Fin.ext_iff,z₀,z₁,z₂]
  omega

theorem cycleRight_inv {n : Nat} (hn : 3≤n) :
    inv (cycleRight hn) = fork (z₂ hn) (z₀ hn) (z₁ hn) := by
  funext e
  apply propext
  have h : e.val.1.val<e.val.2.val := e.prop
  show (cycleRight hn e.val.2).val < (cycleRight hn e.val.1).val ↔ _
  rw [right_value,right_value,right_rank_invs h]
  simp only [fork,hit,Fin.ext_iff,z₀,z₁,z₂]
  omega

theorem cycleTriple_card {n : Nat} {S : Finset (Perm n)} (h : CycleTriple S) : S.card=3 := by
  classical
  obtain ⟨o,p,q,a,c,b,hac,hcb,hP,hQ,rfl⟩ := h
  have hac' : a<c := by change a.val<c.val; omega
  have hcb' : c<b := by change c.val<b.val; omega
  have hab := hac'.trans hcb'
  have hp : inv (rel o p) (edge a c hac') := by rw [hP]; exact ⟨Or.inl rfl,Or.inr (Or.inr rfl)⟩
  have hq : inv (rel o q) (edge c b hcb') := by rw [hQ]; exact ⟨Or.inr rfl,Or.inr (Or.inl rfl)⟩
  have hpo : p≠o := fun he => no_inv_id _ (by simpa [he,rel_self] using hp)
  have hqo : q≠o := fun he => no_inv_id _ (by simpa [he,rel_self] using hq)
  have hpq : p≠q := by
    intro he
    rw [he,hQ] at hp
    exact hp.1.elim (ne_of_lt hab) (ne_of_lt hcb')
  have hnot : o ∉ ({p,q} : Finset (Perm n)) := by simp [hpo.symm,hqo.symm]
  rw [Finset.card_insert_of_notMem hnot,Finset.card_pair_eq_two_iff.mpr hpq]

theorem one_exact_maximum {n : Nat} (hn : 3≤n) :
    (∀ S : Finset (Perm n), Anticode 1 S → OutsideLifted 1 S → S.card=3) ∧
    ∃ S : Finset (Perm n), Anticode 1 S ∧ OutsideLifted 1 S ∧ S.card=3 := by
  classical
  have hn' : 2≤n := by omega
  refine ⟨fun S ha ho => cycleTriple_card ((one_classification hn' _).mp ⟨ha,ho⟩),?_⟩
  let o : Perm n := Equiv.refl _
  let S : Finset (Perm n) := {o,cycleLeft hn,cycleRight hn}
  have hr (u : Perm n) : rel o u=u := by simp [rel,o]
  have hs : CycleTriple S :=
    ⟨o,cycleLeft hn,cycleRight hn,z₀ hn,z₁ hn,z₂ hn,rfl,rfl,
      by rw [hr,cycleLeft_inv],by rw [hr,cycleRight_inv],rfl⟩
  exact ⟨S,((one_classification hn' _).mpr hs).1,((one_classification hn' _).mpr hs).2,cycleTriple_card hs⟩

theorem one_no_small {n : Nat} (hlo : 1≤n) (hhi : n≤2) (S : Finset (Perm n)) :
    ¬ OutsideLifted 1 S := by
  classical
  intro hs
  let a : Fin n := ⟨0,by omega⟩
  obtain ⟨p,_,h⟩ := hs {a} (Equiv.refl _) 0 (by simp)
  apply h
  apply lifted_zero_iff.mpr
  have hc : ({a} : Finset (Fin n))ᶜ.card ≤ 1 := by
    rw [Finset.card_compl,Fintype.card_fin,Finset.card_singleton]
    omega
  intro x hx y hy
  have hxy := Finset.card_le_one.mp hc x hx y hy
  simp [hxy]

#print axioms one_exact_maximum
#print axioms one_no_small
end UlamEndpoint

