import IndependentPath

namespace Granular
attribute [local instance] Classical.propDecidable

def emptyBits (n : Nat) : Bits n := fun _ => false

def singleBits {n : Nat} (i : Fin n) : Bits n := setBit (emptyBits n) i true

theorem ones_all_false {n : Nat} (s : Bits n) (L : List (Fin n))
    (h : ∀ i∈L, s i=false) : onesOn s L=0 := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [onesOn,bitNat,h a (by simp),ih (fun i hi => h i (by simp [hi]))]

theorem degree_empty (n : Nat) : edgeDegree (emptyBits n)=0 :=
  ones_all_false _ _ (fun _i _hi => rfl)

theorem degree_single {n : Nat} (i : Fin n) : edgeDegree (singleBits i)=1 := by
  rw [singleBits,degree_raise _ _ rfl,degree_empty]

theorem ones_zero_false {n : Nat} (s : Bits n) (L : List (Fin n))
    (h : onesOn s L=0) : ∀ i∈L, s i=false := by
  induction L with
  | nil => simp
  | cons a L ih =>
    intro i hi
    simp only [onesOn] at h
    rcases List.mem_cons.mp hi with rfl | hi
    · cases he : s i <;> simp [bitNat,he] at h ⊢
    · exact ih (by omega) i hi

theorem zero_degree_empty {n : Nat} {s : Bits n} (h : edgeDegree s=0) : s=emptyBits n := by
  funext i
  exact ones_zero_false s _ h i (List.mem_finRange i)

theorem degree_le_length {n : Nat} (s : Bits n) (L : List (Fin n)) :
    onesOn s L≤L.length := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih =>
    have hh := bitNat_le_one (s a)
    simp only [onesOn,List.length_cons]; omega

theorem edgeDegree_le {n : Nat} (s : Bits n) : edgeDegree s≤n := by
  have h := degree_le_length s (List.finRange n)
  simpa [edgeDegree] using h

theorem empty_path (n : Nat) : PathValid (emptyBits n) := by
  intro i j hij h; exact Bool.noConfusion h.1

theorem single_path {n : Nat} (a : Fin n) : PathValid (singleBits a) := by
  intro i j hij h
  have hi : i=a := by by_cases he : i=a; exact he; simp [singleBits,set_other _ he,emptyBits] at h
  have hj : j=a := by by_cases he : j=a; exact he; simp [singleBits,set_other _ he,emptyBits] at h
  rw [hi,hj] at hij; omega

theorem path_degree_zero_vanish {K : Type} [Coeff K] (n : Nat) (hn : 0<n) :
    @Vanishes K _ n PathValid 0 := by
  intro x hS hG hc
  let a : Fin n := ⟨0,hn⟩
  let s := singleBits a
  have he : clear s a=emptyBits n := clear_set_true _ rfl
  have h0 : x (emptyBits n)=0 := by
    have hh := congrFun hc s
    change cubeD PathValid x s=0 at hh
    unfold cubeD at hh
    rw [sumK_single _ _ (List.nodup_finRange _) (List.mem_finRange a)] at hh
    · unfold term at hh
      have hsa : s a=true := set_same _ _ _
      rw [ite_eq_left ⟨single_path a,hsa,by rw [he]; exact empty_path n⟩,he] at hh
      have hp := sign_invol (beforeCount s a) (x (emptyBits n))
      rw [hh,sign_zero] at hp
      exact hp.symm
    · intro i hi hne
      have hh' : s i=false := set_other (emptyBits n) hne true
      simp [term,hh']
  have hx0 : x=vzero := by
    funext t
    by_cases ht : edgeDegree t=0
    · rw [zero_degree_empty ht,h0]; rfl
    · exact hG t ht
  exact ⟨vzero,by intro t ht; rfl,by rw [hx0]; exact (cubeLinear PathValid).mapZero⟩

theorem path_zero_base {K : Type} [Coeff K] (d : Nat) (hd : d≠0) :
    @Vanishes K _ 0 PathValid d := by
  intro x hS hG hc
  have hx : x=vzero := by
    funext s
    exact hG s (by have := edgeDegree_le s; omega)
  exact ⟨vzero,by intro s hs; rfl,by rw [hx]; exact (cubeLinear PathValid).mapZero⟩

theorem path_one_base {K : Type} [Coeff K] (d : Nat) : @Vanishes K _ 1 PathValid d := by
  let P : Bits 1→Prop := PathValid
  let Q : Bits 1→Prop := fun _ => True
  have H : FirstPairData 0 P Q := {
    down := path_down 1
    qDown := fun _ _ _ => trivial
    qRaise := fun _ _ => trivial
    pRaise := fun s hp hq i j hij => by have hi := i.isLt; have hj := j.isLt; omega }
  intro x hx hg hc
  let C : ContractPair K (Bits 1) (cubeDiff P (downward_convex H.down)) := firstCancellation H
  have hp := first_projection_supported H hx
  have hy := C.proj_reduced x
  have he : C.proj x=vzero := by
    funext s
    by_cases hs : P s
    · exact first_h_reduced_pair H hy hs trivial
    · exact hp s hs
  obtain ⟨z,hz⟩ := C.cycle_representative hc
  have hprim : Supported P (firstH P Q x) := by intro s hs; simp [firstH,hs]
  have hh : vsub x (C.proj x)=cubeD P (firstH P Q x) := by
    change vsub x (vsub (vsub x (cubeD P (firstH P Q x))) (firstH P Q (cubeD P x)))=_
    rw [hc,show firstH P Q (vzero : ModuleVec K (Bits 1))=vzero from (firstHLinear _ _).mapZero]
    funext i; simp only [vsub,vzero,Coeff.minus_zero,Coeff.minus_minus_cancel]
  rw [he] at hh
  have hsub : vsub x vzero=x := by funext i; exact Coeff.minus_zero _
  rw [hsub] at hh
  exact ⟨firstH P Q x,hprim,hh.symm⟩

theorem path_two_base {K : Type} [Coeff K] (d : Nat) (hd : d≠1) :
    @Vanishes K _ 2 PathValid d := by
  by_cases h0 : d=0
  · subst d; exact path_degree_zero_vanish _ (by decide)
  · intro x hS hG hc
    have he : x=vzero := by
      funext s
      by_cases hP : PathValid s
      · have hdeg : edgeDegree s≤1 := by
          have hh := hP (⟨0,by decide⟩ : Fin 2) ⟨1,by decide⟩ rfl
          unfold edgeDegree
          have he : List.finRange 2=[0,1] := rfl
          rw [he]
          simp only [onesOn,Nat.add_zero]
          cases h1 : s 0 <;> cases h2 : s 1 <;> simp_all [bitNat]
        exact hG s (by omega)
      · exact hS s hP
    exact ⟨vzero,by intro s hs; rfl,by rw [he]; exact (cubeLinear PathValid).mapZero⟩

def PathDegree (n d : Nat) : Prop :=
  (n%3=0 ∧ d=n/3) ∨ (n%3=2 ∧ d=n/3+1)

theorem path_concentration {K : Type} [Coeff K] (n d : Nat) (h : ¬PathDegree n d) :
    @Vanishes K _ n PathValid d := by
  induction n using Nat.strongRecOn generalizing d with
  | ind n ih =>
    by_cases hn : n<3
    · have he : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases he with rfl | rfl | rfl
      · exact path_zero_base d (by simpa [PathDegree] using h)
      · exact path_one_base d
      · exact path_two_base d (by simpa [PathDegree] using h)
    · obtain ⟨m,hm⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
      subst n
      by_cases hd : d=0
      · subst d; exact path_degree_zero_vanish _ (by omega)
      · have he : d=(d-1)+1 := by omega
        rw [he]
        apply (path_shift_vanishing m (d-1)).mpr
        apply ih m (by omega)
        intro hh
        apply h
        unfold PathDegree at *
        rcases hh with h1 | h2
        · exact Or.inl ⟨by omega,by omega⟩
        · exact Or.inr ⟨by omega,by omega⟩

#print axioms path_concentration
end Granular
