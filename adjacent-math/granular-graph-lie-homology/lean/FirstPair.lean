import ShortenedComplex

namespace Granular
attribute [local instance] Classical.propDecidable

def zeroIndex (n : Nat) : Fin (n+1) := ⟨0,by omega⟩

def Downward {n : Nat} (P : Bits n → Prop) : Prop :=
  ∀ s, P s → ∀ i, P (clear s i)

theorem downward_convex {n : Nat} {P : Bits n → Prop} (h : Downward P) : CubeConvex P := by
  intro s i j hne hi hj hs hl
  exact ⟨h s hs i,h s hs j⟩

structure FirstPairData (n : Nat) (P Q : Bits (n+1) → Prop) : Prop where
  down : Downward P
  qDown : Downward Q
  qRaise : ∀ s, Q s → Q (setBit s (zeroIndex n) true)
  pRaise : ∀ s, P s → Q s → P (setBit s (zeroIndex n) true)

noncomputable def firstH {K : Type} [Coeff K] {n : Nat} (P Q : Bits (n+1) → Prop)
    (x : ModuleVec K (Bits (n+1))) : ModuleVec K (Bits (n+1)) :=
  fun s => if P s ∧ Q s ∧ s (zeroIndex n)=false then x (setBit s (zeroIndex n) true) else 0

noncomputable def firstHLinear {K : Type} [Coeff K] {n : Nat} (P Q : Bits (n+1) → Prop) :
    MapLin K (Bits (n+1)) (Bits (n+1)) where
  toFun := firstH P Q
  mapZero := by funext s; unfold firstH; split <;> rfl
  mapSub := by
    intro x y
    funext s
    by_cases h : P s ∧ Q s ∧ s (zeroIndex n)=false
    · simp [firstH,vsub,h]
    · simp [firstH,vsub,h,Coeff.minus_self]

theorem before_zeroIndex {n : Nat} (s : Bits (n+1)) : beforeCount s (zeroIndex n)=0 := by
  apply countBeforeOn_zero
  intro i hi hlt
  change i.val<0 at hlt; omega

theorem firstH_square {K : Type} [Coeff K] {n : Nat} (P Q : Bits (n+1) → Prop)
    (x : ModuleVec K (Bits (n+1))) : firstH P Q (firstH P Q x)=vzero := by
  funext s
  unfold firstH
  split
  · simp [set_same,vzero]
  · rfl

theorem firstH_d_h {K : Type} [Coeff K] {n : Nat} {P Q : Bits (n+1) → Prop}
    (H : FirstPairData n P Q) (x : ModuleVec K (Bits (n+1))) :
    firstH P Q (cubeD P (firstH P Q x))=firstH P Q x := by
  funext s
  by_cases hs : P s ∧ Q s ∧ s (zeroIndex n)=false
  · let u := setBit s (zeroIndex n) true
    have hu : P u := H.pRaise s hs.1 hs.2.1
    have hq : Q u := H.qRaise s hs.2.1
    have hc : clear u (zeroIndex n)=s := clear_set_true s hs.2.2
    have hU : u (zeroIndex n)=true := set_same _ _ _
    simp only [firstH,ite_eq_left hs]
    change cubeD P (firstH P Q x) u=x u
    unfold cubeD
    rw [sumK_single _ _ (List.nodup_finRange _) (List.mem_finRange (zeroIndex n))]
    · unfold term
      rw [ite_eq_left ⟨hu,hU,by rw [hc]; exact hs.1⟩,hc,before_zeroIndex]
      simp only [signAct,Nat.zero_mod,ite_true,firstH,ite_eq_left hs]
      rfl
    · intro i hi hn
      unfold term
      by_cases h : P u ∧ u i=true ∧ P (clear u i)
      · rw [ite_eq_left h]
        have h' : clear u i (zeroIndex n)=true := by rw [clear_other _ hn.symm,hU]
        simp [firstH,h',sign_zero]
      · rw [ite_eq_right h]
  · simp [firstH,hs]

noncomputable def firstCancellation {K : Type} [Coeff K] {n : Nat} {P Q : Bits (n+1) → Prop}
    (H : FirstPairData n P Q) : ContractPair K (Bits (n+1)) (cubeDiff P (downward_convex H.down)) where
  h := firstHLinear P Q
  hSquare := firstH_square P Q
  hdh := firstH_d_h H

theorem first_h_reduced_U {K : Type} [Coeff K] {n : Nat} {P Q : Bits (n+1) → Prop}
    (H : FirstPairData n P Q) {x : ModuleVec K (Bits (n+1))}
    (hx : firstH P Q x=vzero) {s : Bits (n+1)} (hp : P s) (hq : Q s)
    (hs : s (zeroIndex n)=true) : x s=0 := by
  have he := congrFun hx (clear s (zeroIndex n))
  change firstH P Q x (clear s (zeroIndex n))=0 at he
  rw [firstH,ite_eq_left ⟨H.down s hp _,H.qDown s hq _,clear_same _ _⟩,set_clear_true s hs] at he
  exact he

theorem first_h_reduced_pair {K : Type} [Coeff K] {n : Nat} {P Q : Bits (n+1) → Prop}
    (H : FirstPairData n P Q) {x : ModuleVec K (Bits (n+1))}
    (hx : (firstCancellation (K := K) H).Reduced x) {s : Bits (n+1)} (hp : P s) (hq : Q s) :
    x s=0 := by
  by_cases hs : s (zeroIndex n)=true
  · exact first_h_reduced_U H hx.1 hp hq hs
  · have hs0 : s (zeroIndex n)=false := by cases h : s (zeroIndex n) <;> simp_all
    let u := setBit s (zeroIndex n) true
    have hu : P u := H.pRaise s hp hq
    have hqu : Q u := H.qRaise s hq
    have hc : clear u (zeroIndex n)=s := clear_set_true s hs0
    have hU : u (zeroIndex n)=true := set_same _ _ _
    have hh : firstH P Q (cubeD P x)=vzero := hx.2
    have he := congrFun hh s
    change firstH P Q (cubeD P x) s=0 at he
    rw [firstH,ite_eq_left ⟨hp,hq,hs0⟩] at he
    change cubeD P x u=0 at he
    unfold cubeD at he
    rw [sumK_single _ _ (List.nodup_finRange _) (List.mem_finRange (zeroIndex n))] at he
    · unfold term at he
      rw [ite_eq_left ⟨hu,hU,by rwa [hc]⟩,hc,before_zeroIndex] at he
      simpa [signAct] using he
    · intro i hi hn
      unfold term
      by_cases h : P u ∧ u i=true ∧ P (clear u i)
      · rw [ite_eq_left h,first_h_reduced_U H hx.1 h.2.2 (H.qDown u hqu i)
          (by rw [clear_other _ hn.symm,hU]),sign_zero]
      · rw [ite_eq_right h]

theorem first_reduced_of_zero_pair {K : Type} [Coeff K] {n : Nat} {P Q : Bits (n+1) → Prop}
    (H : FirstPairData n P Q) {x : ModuleVec K (Bits (n+1))}
    (hx : ∀ s, P s → Q s → x s=0) : (firstCancellation (K := K) H).Reduced x := by
  constructor
  · change firstH P Q x=vzero
    funext s; unfold firstH
    split
    · rename_i h
      exact hx _ (H.pRaise _ h.1 h.2.1) (H.qRaise _ h.2.1)
    · rfl
  · change firstH P Q (cubeD P x)=vzero
    funext s
    unfold firstH
    split
    · rename_i h
      have hp := H.pRaise s h.1 h.2.1
      have hq := H.qRaise s h.2.1
      unfold cubeD
      rw [sumK_congr (g := fun _ => (0:K)) _]
      · exact sumK_zero _
      · intro i hi
        unfold term
        split
        · rename_i he
          rw [hx _ he.2.2 (H.qDown _ hq i),sign_zero]
        · rfl
    · rfl

theorem first_projection_supported {K : Type} [Coeff K] {n : Nat} {P Q : Bits (n+1) → Prop}
    (H : FirstPairData n P Q) {x : ModuleVec K (Bits (n+1))} (hx : Supported P x) :
    Supported P ((firstCancellation H).proj x) := by
  have hh : ∀ y : ModuleVec K (Bits (n+1)), Supported P (firstH P Q y) := by
    intro y s hs; simp [firstH,hs]
  exact supported_sub (supported_sub hx (d_supported _ _)) (hh _)

theorem first_projection_degree {K : Type} [Coeff K] {n d : Nat} {P Q : Bits (n+1) → Prop}
    (H : FirstPairData n P Q) {x : ModuleVec K (Bits (n+1))} (hx : Homogeneous d x) :
    Homogeneous d ((firstCancellation H).proj x) := by
  have rankH : ∀ {d' : Nat} {y : ModuleVec K (Bits (n+1))}, Homogeneous d' y →
      ∀ s, edgeDegree s+1≠d' → firstH P Q y s=0 := by
    intro d' y hy s hs
    unfold firstH
    split
    · rename_i he
      have hh := degree_raise s (zeroIndex n) he.2.2
      exact hy _ (by omega)
    · rfl
  intro s hs
  have h1 : cubeD P (firstH P Q x) s=0 := by
    unfold cubeD
    rw [sumK_congr (g := fun _ => (0:K)) _]
    · exact sumK_zero _
    · intro i hi
      unfold term
      split
      · rename_i he
        have hd := degree_clear s i he.2.1
        rw [rankH hx _ (by omega),sign_zero]
      · rfl
  have h2 := rankH (d_homogeneous P hx) s (by omega : edgeDegree s+1≠d+1)
  change Coeff.minus (Coeff.minus (x s) (cubeD P (firstH P Q x) s)) (firstH P Q (cubeD P x) s)=0
  rw [hx s hs,h1,h2,Coeff.minus_self,Coeff.minus_self]

#print axioms first_h_reduced_pair
end Granular
