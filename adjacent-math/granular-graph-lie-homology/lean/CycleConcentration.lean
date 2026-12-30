import MixedCycles

namespace Granular
attribute [local instance] Classical.propDecidable

def Concentrated (K : Type) [Coeff K] {n : Nat} (P : Bits n→Prop) : Prop :=
  ∃ j : Nat, ∀ d, d≠j → @Vanishes K _ n P d

theorem cyclic_degree_zero {K : Type} [Coeff K] {n : Nat} (mu : Fin (n+1)→Nat)
    (h2 : ∃ i, mu i=2) : @Vanishes K _ (n+1) (CyclicValid mu) 0 := by
  intro x hx hg hc
  have he : x=vzero := by
    funext s
    by_cases hd : edgeDegree s=0
    · have hs := zero_degree_empty hd
      subst s
      obtain ⟨i,hi⟩ := h2
      apply hx
      intro h
      have hh := h i
      rw [hi] at hh
      exact (admissible_two _ _ _).mp hh ⟨rfl,rfl⟩
    · exact hg s hd
  exact ⟨vzero,by intro s hs; rfl,by rw [he]; exact (cubeLinear _).mapZero⟩

theorem all_one_from_step {n : Nat} (mu : Fin (n+1)→Nat)
    (hstep : ∀ i, mu i=1 → mu (nextIndex i)=1)
    {a : Fin (n+1)} (ha : mu a=1) : ∀ i, mu i=1 := by
  have propagate : ∀ b : Fin (n+1), mu b=1 → ∀ k (hk : b.val+k≤n),
      mu ⟨b.val+k,by omega⟩=1 := by
    intro b hb k
    induction k with
    | zero => intro hk; exact hb
    | succ k ih =>
      intro hk
      let j : Fin (n+1) := ⟨b.val+k,by omega⟩
      have hh : mu j=1 := ih (by omega)
      have he := hstep j hh
      have hnext : nextIndex j=⟨b.val+(k+1),by omega⟩ := by
        unfold nextIndex
        rw [dite_eq_left (by change b.val+k<n; omega)]
        rfl
      rwa [hnext] at he
  have hlast : mu (Fin.last n)=1 := by
    have hh := propagate a ha (n-a.val) (by have := a.isLt; omega)
    have he : (⟨a.val+(n-a.val),by have := a.isLt; omega⟩ : Fin (n+1))=Fin.last n :=
      Fin.ext (by change a.val+(n-a.val)=n; have := a.isLt; omega)
    rwa [he] at hh
  have hzero := hstep (Fin.last n) hlast
  have he : nextIndex (Fin.last n)=0 := by unfold nextIndex; rw [dite_eq_right (by simp)]
  rw [he] at hzero
  intro i
  have hh := propagate 0 hzero i.val (by change 0+i.val≤n; have := i.isLt; omega)
  have he : (⟨(0:Fin (n+1)).val+i.val,by change 0+i.val<n+1; have := i.isLt; omega⟩ : Fin (n+1))=i := Fin.ext (by change 0+i.val=i.val; omega)
  rwa [he] at hh

theorem has_mixed_pair {n : Nat} (mu : Fin (n+1)→Nat)
    (hmu : ∀ i, mu i=1 ∨ mu i=2) (h1 : ∃ i, mu i=1) (h2 : ∃ i, mu i=2) :
    ∃ i, mu i=1 ∧ mu (nextIndex i)=2 := by
  classical
  by_cases h : ∃ i, mu i=1 ∧ mu (nextIndex i)=2
  · exact h
  · have hs : ∀ i, mu i=1 → mu (nextIndex i)=1 := by
      intro i hi
      rcases hmu (nextIndex i) with h1 | h2
      · exact h1
      · exact False.elim (h ⟨i,hi,h2⟩)
    obtain ⟨a,ha⟩ := h1
    obtain ⟨b,hb⟩ := h2
    have hh := all_one_from_step mu hs ha b
    omega

theorem shifted_values {n : Nat} (mu : Fin (n+1)→Nat) (hmu : ∀ i, mu i=1 ∨ mu i=2)
    (k : Nat) : ∀ i, shiftIter k mu i=1 ∨ shiftIter k mu i=2 := by
  induction k with
  | zero => exact hmu
  | succ k ih => intro i; exact ih (nextIndex i)

theorem cycle_one_position {K : Type} [Coeff K] (mu : Fin 1→Nat)
    (hm : ∀ i, mu i=1 ∨ mu i=2) : Concentrated K (CyclicValid mu) := by
  let b := if mu 0=1 then 0 else 1
  refine ⟨b,?_⟩
  intro d hd x hx hg hc
  have he : x=vzero := by
    funext s
    by_cases hp : CyclicValid mu s
    · have hh := hp 0
      have hnext : nextIndex (0:Fin 1)=0 := rfl
      rw [hnext] at hh
      have hdeg : edgeDegree s=bitNat (s 0) := by unfold edgeDegree; rw [show List.finRange 1=[0] from rfl]; simp [onesOn]
      rcases hm 0 with h1 | h2
      · rw [h1] at hh
        have hs : s 0=false := by
          by_cases h : s 0=true
          · exact False.elim ((admissible_one _ _ _).mp hh ⟨h,h⟩)
          · cases he : s 0 <;> simp_all
        have h' : edgeDegree s=b := by rw [hdeg,hs]; simp [bitNat,b,h1]
        exact hg _ (by omega)
      · rw [h2] at hh
        have hs : s 0=true := by
          by_cases h : s 0=false
          · exact False.elim ((admissible_two _ _ _).mp hh ⟨h,h⟩)
          · cases he : s 0 <;> simp_all
        have h' : edgeDegree s=b := by rw [hdeg,hs]; simp [bitNat,b,h2]
        exact hg _ (by omega)
    · exact hx s hp
  exact ⟨vzero,by intro s hs; rfl,by rw [he]; exact (cubeLinear _).mapZero⟩

theorem cycle_two_position {K : Type} [Coeff K] (mu : Fin 2→Nat)
    (hm : ∀ i, mu i=1 ∨ mu i=2) : Concentrated K (CyclicValid mu) := by
  have hcases : ∀ i : Fin 2, i=0 ∨ i=1 := by intro i; have hi := i.isLt; by_cases h : i.val=0; exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext (by change i.val=1; omega))
  have hnext0 : nextIndex (0:Fin 2)=1 := rfl
  have hnext1 : nextIndex (1:Fin 2)=0 := rfl
  refine ⟨1,?_⟩
  intro d hd
  rcases hm 0 with h0 | h0 <;> rcases hm 1 with h1 | h1
  · have he : CyclicValid mu=@PathValid 2 := by
      funext s; apply propext
      constructor
      · intro h i j hij
        have hi : i=0 := Fin.ext (by change i.val=0; have hh := j.isLt; omega)
        have hj : j=1 := Fin.ext (by change j.val=1; have hh := j.isLt; omega)
        subst i; subst j
        have hh := h 0; rw [h0,hnext0] at hh
        exact (admissible_one _ _ _).mp hh
      · intro h i
        have hh := h 0 1 rfl
        rcases hcases i with rfl | rfl
        · rw [h0,hnext0]; exact (admissible_one _ _ _).mpr hh
        · rw [h1,hnext1]; exact (admissible_one _ _ _).mpr (fun h' => hh ⟨h'.2,h'.1⟩)
    rw [he]; exact path_two_base d hd
  · -- mixed pair: precisely one bit is selected
    intro x hx hg hc
    have he : x=vzero := by
      funext s
      by_cases hP : CyclicValid mu s
      · have ha := hP 0; rw [h0,hnext0] at ha
        have hb := hP 1; rw [h1,hnext1] at hb
        have hdeg : edgeDegree s=1 := by
          unfold edgeDegree
          rw [show List.finRange 2=[0,1] from rfl]
          have hA := (admissible_one _ _ _).mp ha
          have hB := (admissible_two _ _ _).mp hb
          cases hs0 : s 0 <;> cases hs1 : s 1 <;> simp_all [onesOn,bitNat]
        exact hg s (by omega)
      · exact hx s hP
    exact ⟨vzero,by intro s hs; rfl,by rw [he]; exact (cubeLinear _).mapZero⟩
  · intro x hx hg hc
    have he : x=vzero := by
      funext s
      by_cases hP : CyclicValid mu s
      · have ha := hP 0; rw [h0,hnext0] at ha
        have hb := hP 1; rw [h1,hnext1] at hb
        have hdeg : edgeDegree s=1 := by
          unfold edgeDegree
          rw [show List.finRange 2=[0,1] from rfl]
          have hA := (admissible_two _ _ _).mp ha
          have hB := (admissible_one _ _ _).mp hb
          cases hs0 : s 0 <;> cases hs1 : s 1 <;> simp_all [onesOn,bitNat]
        exact hg s (by omega)
      · exact hx s hP
    exact ⟨vzero,by intro s hs; rfl,by rw [he]; exact (cubeLinear _).mapZero⟩
  · have he : CyclicValid mu=@DualPath 2 := by
      funext s; apply propext
      constructor
      · intro h i j hij
        have hi : i=0 := Fin.ext (by change i.val=0; have hh := j.isLt; omega)
        have hj : j=1 := Fin.ext (by change j.val=1; have hh := j.isLt; omega)
        subst i; subst j
        have hh := h 0; rw [h0,hnext0] at hh
        have hh' := (admissible_two _ _ _).mp hh
        intro hc; exact hh' ⟨by have h := hc.1; unfold flipBits at h; cases hs : s 0 <;> simp_all,
          by have h := hc.2; unfold flipBits at h; cases hs : s 1 <;> simp_all⟩
      · intro h i
        have hh := h 0 1 rfl
        have hh' : ¬(s 0=false ∧ s 1=false) := fun h' => hh ⟨by simp [flipBits,h'.1],by simp [flipBits,h'.2]⟩
        rcases hcases i with rfl | rfl
        · rw [h0,hnext0]; exact (admissible_two _ _ _).mpr hh'
        · rw [h1,hnext1]; exact (admissible_two _ _ _).mpr (fun h' => hh' ⟨h'.2,h'.1⟩)
    rw [he]; exact dual_two_base d hd

-- All cyclic weight constraints of types 1 and 2, in any mixed order,
-- have cohomology supported in at most one degree.
theorem cyclic_12_concentration {K : Type} [Coeff K] (n : Nat) (mu : Fin (n+1)→Nat)
    (hm : ∀ i, mu i=1 ∨ mu i=2) : Concentrated K (CyclicValid mu) := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn0 : n=0
    · subst n; exact cycle_one_position mu hm
    by_cases hn1 : n=1
    · subst n; exact cycle_two_position mu hm
    obtain ⟨m,hmn⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    subst n
    by_cases hall1 : ∀ i, mu i=1
    · rw [uniform_one_cycle mu hall1]
      let j := if (m+3)%3=2 then (m+3)/3+1 else (m+3)/3
      exact ⟨j,fun d hd => uniform_cycle_concentration m d (by unfold j at hd; unfold CycleDegree; split at hd <;> omega)⟩
    by_cases hall2 : ∀ i, mu i=2
    · rw [uniform_two_cycle mu hall2]
      let j := if (m+3)%3=0 then 2*((m+3)/3) else 2*((m+3)/3)+1
      exact ⟨j,fun d hd => uniform_dual_cycle_concentration m d (by unfold j at hd; unfold DualCycleDegree; split at hd <;> omega)⟩
    have h1 : ∃ i, mu i=1 := by
      apply Classical.byContradiction
      intro h; apply hall2; intro i; exact (hm i).resolve_left (fun he => h ⟨i,he⟩)
    have h2 : ∃ i, mu i=2 := by
      apply Classical.byContradiction
      intro h; apply hall1; intro i; exact (hm i).resolve_right (fun he => h ⟨i,he⟩)
    obtain ⟨i,hi,hi'⟩ := has_mixed_pair mu hm h1 h2
    obtain ⟨k,hk0,hk1⟩ := shift_pair (by omega : 1≤m+2) mu i
    let nu := shiftIter k mu
    have hnu0 : nu (firstBit m)=1 := hk0.trans hi
    have hnu1 : nu (middleBit m)=2 := hk1.trans hi'
    have hNu := shifted_values mu hm k
    obtain ⟨j,hj⟩ := ih m (by omega) (shortWeight nu) (fun i => hNu (tailIndex i))
    refine ⟨j+1,fun d hd => (shift_iter_vanishing mu k).mpr ?_⟩
    by_cases h0 : d=0
    · subst d
      exact cyclic_degree_zero nu ⟨middleBit m,hnu1⟩
    · have he : d=(d-1)+1 := by omega
      rw [he]
      exact (mixed_cycle_shift nu hnu0 hnu1).mpr (hj (d-1) (by omega))

#print axioms cyclic_12_concentration
end Granular
