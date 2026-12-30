import UpperPair
namespace Granular
attribute [local instance] Classical.propDecidable

structure LowerPairData (n : Nat) (P Q : Bits (n+1) → Prop) : Prop where
  convex : CubeConvex P
  qDown : Downward Q
  qRaise : ∀ s, Q s → Q (setBit s (zeroIndex n) true)
  pClear : ∀ s, P s → Q s → P (clear s (zeroIndex n))
  pRaise : ∀ s, P s → Q s → P (setBit s (zeroIndex n) true)

theorem lowerH_d_h {K : Type} [Coeff K] {n : Nat} {P Q : Bits (n+1) → Prop}
    (H : LowerPairData n P Q) (x : ModuleVec K (Bits (n+1))) :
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

noncomputable def lowerCancellation {K : Type} [Coeff K] {n : Nat} {P Q : Bits (n+1) → Prop}
    (H : LowerPairData n P Q) : ContractPair K (Bits (n+1)) (cubeDiff P H.convex) where
  h := firstHLinear P Q
  hSquare := firstH_square P Q
  hdh := lowerH_d_h H

theorem lower_h_reduced_U {K : Type} [Coeff K] {n : Nat} {P Q : Bits (n+1) → Prop}
    (H : LowerPairData n P Q) {x : ModuleVec K (Bits (n+1))}
    (hx : firstH P Q x=vzero) {s : Bits (n+1)} (hp : P s) (hq : Q s)
    (hs : s (zeroIndex n)=true) : x s=0 := by
  have he := congrFun hx (clear s (zeroIndex n))
  change firstH P Q x (clear s (zeroIndex n))=0 at he
  rw [firstH,ite_eq_left ⟨H.pClear s hp hq,H.qDown s hq _,clear_same _ _⟩,set_clear_true s hs] at he
  exact he

theorem lower_h_reduced_pair {K : Type} [Coeff K] {n : Nat} {P Q : Bits (n+1) → Prop}
    (H : LowerPairData n P Q) {x : ModuleVec K (Bits (n+1))}
    (hx : (lowerCancellation (K := K) H).Reduced x) {s : Bits (n+1)} (hp : P s) (hq : Q s) :
    x s=0 := by
  by_cases hs : s (zeroIndex n)=true
  · exact lower_h_reduced_U H hx.1 hp hq hs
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
      · rw [ite_eq_left h,lower_h_reduced_U H hx.1 h.2.2 (H.qDown u hqu i)
          (by rw [clear_other _ hn.symm,hU]),sign_zero]
      · rw [ite_eq_right h]

theorem lower_reduced_of_zero_pair {K : Type} [Coeff K] {n : Nat} {P Q : Bits (n+1) → Prop}
    (H : LowerPairData n P Q) {x : ModuleVec K (Bits (n+1))}
    (hx : ∀ s, P s → Q s → x s=0) : (lowerCancellation (K := K) H).Reduced x := by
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

theorem lower_projection_supported {K : Type} [Coeff K] {n : Nat} {P Q : Bits (n+1) → Prop}
    (H : LowerPairData n P Q) {x : ModuleVec K (Bits (n+1))} (hx : Supported P x) :
    Supported P ((lowerCancellation H).proj x) := by
  have hh : ∀ y : ModuleVec K (Bits (n+1)), Supported P (firstH P Q y) := by
    intro y s hs; simp [firstH,hs]
  exact supported_sub (supported_sub hx (d_supported _ _)) (hh _)

theorem lower_projection_degree {K : Type} [Coeff K] {n d : Nat} {P Q : Bits (n+1) → Prop}
    (H : LowerPairData n P Q) {x : ModuleVec K (Bits (n+1))} (hx : Homogeneous d x) :
    Homogeneous d ((lowerCancellation H).proj x) := by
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


theorem lower_outside_diff {K : Type} [Coeff K] {n : Nat} {P Q : Bits (n+1)→Prop}
    (H : LowerPairData n P Q) {x : ModuleVec K (Bits (n+1))}
    (hx : Supported (outside P Q) x) : cubeD P x=cubeD (outside P Q) x := by
  funext s
  unfold cubeD
  apply sumK_congr
  intro i hi
  unfold term outside
  by_cases hP : P s ∧ s i=true ∧ P (clear s i)
  · rw [ite_eq_left hP]
    by_cases hQ : Q s
    · have hqi := H.qDown s hQ i
      have hn : ¬((P s ∧ ¬Q s) ∧ s i=true ∧ (P (clear s i) ∧ ¬Q (clear s i))) := fun h => h.1.2 hQ
      rw [ite_eq_right hn,hx _ (fun h => h.2 hqi),sign_zero]
    · by_cases hQi : Q (clear s i)
      · have hn : ¬((P s ∧ ¬Q s) ∧ s i=true ∧ (P (clear s i) ∧ ¬Q (clear s i))) := fun h => h.2.2.2 hQi
        rw [ite_eq_right hn,hx _ (fun h => h.2 hQi),sign_zero]
      · rw [ite_eq_left ⟨⟨hP.1,hQ⟩,hP.2.1,hP.2.2,hQi⟩]
  · have hn : ¬((P s ∧ ¬Q s) ∧ s i=true ∧ P (clear s i) ∧ ¬Q (clear s i)) := fun h =>
      hP ⟨h.1.1,h.2.1,h.2.2.1⟩
    rw [ite_eq_right hP,ite_eq_right hn]

theorem lower_pair_vanish_from_outside {K : Type} [Coeff K] {n d : Nat} {P Q : Bits (n+1)→Prop}
    (H : LowerPairData n P Q) (h : @Vanishes K _ (n+1) (outside P Q) d) :
    @Vanishes K _ (n+1) P d := by
  intro x hx hg hc
  let C : ContractPair K (Bits (n+1)) (cubeDiff P H.convex) := lowerCancellation H
  let y := C.proj x
  have hy := lower_projection_supported H hx
  have hyR := C.proj_reduced x
  have hyG := lower_projection_degree H hg
  have hS : Supported (outside P Q) y := by
    intro s hs
    by_cases hp : P s
    · have hq : Q s := Classical.byContradiction (fun hq => hs ⟨hp,hq⟩)
      exact lower_h_reduced_pair H hyR hp hq
    · exact hy s hp
  have hyC : cubeD P y=vzero := C.proj_cycle hc
  rw [lower_outside_diff H hS] at hyC
  obtain ⟨z,hz,hd⟩ := h y hS hyG hyC
  have hD : cubeD P z=y := by rw [lower_outside_diff H hz,hd]
  have hprim : Supported P (firstH P Q x) := by intro s hs; simp [firstH,hs]
  refine ⟨vadd (firstH P Q x) z,supported_add hprim (outside_to_supported hz),?_⟩
  change (cubeLinear P : MapLin K _ _) (vadd _ _)=x
  rw [MapLin.mapAdd]
  change vadd (cubeD P (firstH P Q x)) (cubeD P z)=x
  rw [hD]
  have he : vsub x y=cubeD P (firstH P Q x) := by
    change vsub x (vsub (vsub x (cubeD P (firstH P Q x))) (firstH P Q (cubeD P x)))=_
    rw [hc,show firstH P Q (vzero : ModuleVec K (Bits (n+1)))=vzero from (firstHLinear _ _).mapZero]
    funext s; simp only [vsub,vzero,Coeff.minus_zero,Coeff.minus_minus_cancel]
  rw [←he]
  exact (vsub_eq_add (rfl : vsub x y=vsub x y)).symm

#print axioms lower_pair_vanish_from_outside
end Granular
