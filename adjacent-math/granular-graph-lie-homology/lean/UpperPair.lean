import UniformCycle

namespace Granular
attribute [local instance] Classical.propDecidable

-- Q-selected coordinates form a subcomplex, with an invertible
-- first-bit differential inside that subcomplex. The quotient is
-- obtained by retaining P ∧ ¬Q, even when P is not downward closed.
structure UpperPairData (n : Nat) (P Q : Bits (n+1) → Prop) : Prop where
  convex : CubeConvex P
  qUp : ∀ s i, Q (clear s i) → Q s
  qClear : ∀ s, Q s → Q (clear s (zeroIndex n))
  pClear : ∀ s, P s → Q s → P (clear s (zeroIndex n))
  pRaise : ∀ s, P s → Q s → P (setBit s (zeroIndex n) true)

def outside {n : Nat} (P Q : Bits n → Prop) (s : Bits n) : Prop := P s ∧ ¬Q s

theorem outside_convex {n : Nat} {P Q : Bits (n+1) → Prop} (H : UpperPairData n P Q) :
    CubeConvex (outside P Q) := by
  intro s i j hne hi hj hs hlow
  have h := H.convex s i j hne hi hj hs.1 hlow.1
  exact ⟨⟨h.1,fun hh => hs.2 (H.qUp s i hh)⟩,⟨h.2,fun hh => hs.2 (H.qUp s j hh)⟩⟩

theorem upper_hdh {K : Type} [Coeff K] {n : Nat} {P Q : Bits (n+1) → Prop}
    (H : UpperPairData n P Q) (x : ModuleVec K (Bits (n+1))) :
    firstH P Q (cubeD P (firstH P Q x))=firstH P Q x := by
  funext s
  by_cases hs : P s ∧ Q s ∧ s (zeroIndex n)=false
  · let u := setBit s (zeroIndex n) true
    have hu : P u := H.pRaise s hs.1 hs.2.1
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

noncomputable def upperCancellation {K : Type} [Coeff K] {n : Nat} {P Q : Bits (n+1) → Prop}
    (H : UpperPairData n P Q) : ContractPair K (Bits (n+1)) (cubeDiff P H.convex) where
  h := firstHLinear P Q
  hSquare := firstH_square P Q
  hdh := upper_hdh H

theorem upper_U_zero {K : Type} [Coeff K] {n : Nat} {P Q : Bits (n+1) → Prop}
    (H : UpperPairData n P Q) {x : ModuleVec K (Bits (n+1))}
    (hx : firstH P Q x=vzero) {s : Bits (n+1)} (hp : P s) (hq : Q s)
    (hs : s (zeroIndex n)=true) : x s=0 := by
  have he := congrFun hx (clear s (zeroIndex n))
  change firstH P Q x (clear s (zeroIndex n))=0 at he
  rw [firstH,ite_eq_left ⟨H.pClear s hp hq,H.qClear s hq,clear_same _ _⟩,set_clear_true s hs] at he
  exact he

theorem upper_reduced_zero {K : Type} [Coeff K] {n : Nat} {P Q : Bits (n+1) → Prop}
    (H : UpperPairData n P Q) {x : ModuleVec K (Bits (n+1))}
    (hx : (upperCancellation (K := K) H).Reduced x) (hout : ∀ s, ¬Q s → x s=0)
    {s : Bits (n+1)} (hp : P s) (hq : Q s) : x s=0 := by
  by_cases hs : s (zeroIndex n)=true
  · exact upper_U_zero H hx.1 hp hq hs
  · have hs0 : s (zeroIndex n)=false := by cases h : s (zeroIndex n) <;> simp_all
    let u := setBit s (zeroIndex n) true
    have hu : P u := H.pRaise s hp hq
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
      · rw [ite_eq_left h]
        by_cases hq' : Q (clear u i)
        · rw [upper_U_zero H hx.1 h.2.2 hq' (by rw [clear_other _ hn.symm,hU]),sign_zero]
        · rw [hout _ hq',sign_zero]
      · rw [ite_eq_right h]

noncomputable def cut {K : Type} [Coeff K] {n : Nat} (Q : Bits n → Prop)
    (x : ModuleVec K (Bits n)) : ModuleVec K (Bits n) :=
  fun s => if Q s then 0 else x s

theorem cut_supported {K : Type} [Coeff K] {n : Nat} {P Q : Bits n → Prop}
    {x : ModuleVec K (Bits n)} (hx : Supported P x) : Supported (outside P Q) (cut Q x) := by
  intro s hs
  by_cases hq : Q s
  · simp [cut,hq]
  · have hp : ¬P s := fun h => hs ⟨h,hq⟩
    simp [cut,hq,hx s hp]

theorem cut_grade {K : Type} [Coeff K] {n d : Nat} {Q : Bits n → Prop}
    {x : ModuleVec K (Bits n)} (hx : Homogeneous d x) : Homogeneous d (cut Q x) := by
  intro s hs; simp [cut,hx s hs]

theorem cut_zero {K : Type} [Coeff K] {n : Nat} (Q : Bits n → Prop) :
    cut Q (vzero : ModuleVec K (Bits n))=vzero := by
  funext s; simp [cut,vzero]

theorem cut_commutes {K : Type} [Coeff K] {n : Nat} {P Q : Bits (n+1) → Prop}
    (H : UpperPairData n P Q) (x : ModuleVec K (Bits (n+1))) :
    cut Q (cubeD P x)=cubeD (outside P Q) (cut Q x) := by
  funext s
  by_cases hq : Q s
  · simp only [cut,hq,ite_true]
    exact (d_supported (outside P Q) _ s (fun h => h.2 hq)).symm
  · rw [cut,ite_eq_right hq]
    unfold cubeD
    apply sumK_congr
    intro i hi
    have hn : ¬Q (clear s i) := fun h => hq (H.qUp s i h)
    simp [term,outside,cut,hq,hn]

theorem upper_projection_cut {K : Type} [Coeff K] {n : Nat} {P Q : Bits (n+1) → Prop}
    (H : UpperPairData n P Q) (x : ModuleVec K (Bits (n+1))) :
    cut Q ((upperCancellation H).proj x)=cut Q x := by
  funext s
  by_cases hq : Q s
  · simp [cut,hq]
  · simp only [cut,ite_eq_right hq]
    have h1 : cubeD P (firstH P Q x) s=0 := by
      unfold cubeD
      rw [sumK_congr (g := fun _ => (0:K)) _]
      · exact sumK_zero _
      · intro i hi
        have hn : ¬Q (clear s i) := fun h => hq (H.qUp s i h)
        simp [term,firstH,hn,sign_zero]
    have h2 : firstH P Q (cubeD P x) s=0 := by simp [firstH,hq]
    change Coeff.minus (Coeff.minus (x s) (cubeD P (firstH P Q x) s)) (firstH P Q (cubeD P x) s)=x s
    rw [h1,h2,Coeff.minus_zero,Coeff.minus_zero]

theorem upper_projection_supported {K : Type} [Coeff K] {n : Nat} {P Q : Bits (n+1) → Prop}
    (H : UpperPairData n P Q) {x : ModuleVec K (Bits (n+1))} (hx : Supported P x) :
    Supported P ((upperCancellation H).proj x) := by
  have hh : ∀ y : ModuleVec K (Bits (n+1)), Supported P (firstH P Q y) := by
    intro y s hs; simp [firstH,hs]
  exact supported_sub (supported_sub hx (d_supported _ _)) (hh _)

theorem upper_projection_degree {K : Type} [Coeff K] {n d : Nat} {P Q : Bits (n+1) → Prop}
    (H : UpperPairData n P Q) {x : ModuleVec K (Bits (n+1))} (hx : Homogeneous d x) :
    Homogeneous d ((upperCancellation H).proj x) := by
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

theorem reduced_sub {K : Type} [Coeff K] {n : Nat} {P Q : Bits (n+1)→Prop}
    (H : UpperPairData n P Q) {x y : ModuleVec K (Bits (n+1))}
    (hx : (upperCancellation H).Reduced x) (hy : (upperCancellation H).Reduced y) :
    (upperCancellation H).Reduced (vsub x y) := by
  let C : ContractPair K (Bits (n+1)) (cubeDiff P H.convex) := upperCancellation H
  constructor
  · change C.h (vsub x y)=vzero
    rw [C.h.mapSub,hx.1,hy.1]
    funext s; exact Coeff.minus_self _
  · change C.h ((cubeDiff P H.convex).d (vsub x y))=vzero
    rw [(cubeDiff P H.convex).d.mapSub,C.h.mapSub,hx.2,hy.2]
    funext s; exact Coeff.minus_self _

theorem upper_cut_inj {K : Type} [Coeff K] {n : Nat} {P Q : Bits (n+1)→Prop}
    (H : UpperPairData n P Q) {x y : ModuleVec K (Bits (n+1))}
    (hx : (upperCancellation H).Reduced x) (hy : (upperCancellation H).Reduced y)
    (hxS : Supported P x) (hyS : Supported P y) (he : cut Q x=cut Q y) : x=y := by
  have hzero : ∀ s, ¬Q s → vsub x y s=0 := by
    intro s hs
    have hh := congrFun he s
    simp [cut,hs] at hh
    simp [vsub,hh,Coeff.minus_self]
  funext s
  by_cases hp : P s
  · by_cases hq : Q s
    · exact (Coeff.minus_eq_zero_iff _ _).mp
        (upper_reduced_zero H (reduced_sub H hx hy) hzero hp hq)
    · exact (Coeff.minus_eq_zero_iff _ _).mp (hzero s hq)
  · rw [hxS s hp,hyS s hp]

theorem cut_fixed {K : Type} [Coeff K] {n : Nat} {P Q : Bits n → Prop}
    {x : ModuleVec K (Bits n)} (hx : Supported (outside P Q) x) : cut Q x=x := by
  funext s
  by_cases hq : Q s
  · simp [cut,hq,hx s (fun h => h.2 hq)]
  · simp [cut,hq]

theorem outside_to_supported {K : Type} [Coeff K] {n : Nat} {P Q : Bits n → Prop}
    {x : ModuleVec K (Bits n)} (hx : Supported (outside P Q) x) : Supported P x :=
  fun s h => hx s (fun hh => h hh.1)

theorem upper_pair_vanishing {K : Type} [Coeff K] {n d : Nat} {P Q : Bits (n+1)→Prop}
    (H : UpperPairData n P Q) : @Vanishes K _ (n+1) P d ↔ @Vanishes K _ (n+1) (outside P Q) d := by
  let C : ContractPair K (Bits (n+1)) (cubeDiff P H.convex) := upperCancellation H
  constructor
  · intro h y hy hg hc
    let w := C.proj y
    have hw := upper_projection_supported H (outside_to_supported hy)
    have hwR := C.proj_reduced y
    have hcut : cut Q w=y := (upper_projection_cut H y).trans (cut_fixed hy)
    have hwC : cubeD P w=vzero := by
      refine upper_cut_inj H (C.reduced_closed hwR) ?_ (d_supported _ _) (by intro s hs; rfl) ?_
      · exact (show C.Reduced vzero from ⟨C.h.mapZero,by rw [show (cubeDiff (K := K) P H.convex).d vzero=vzero from (cubeLinear _).mapZero]; exact C.h.mapZero⟩)
      · rw [cut_commutes H,hcut,hc,cut_zero]
    obtain ⟨z,hz,hd⟩ := h w hw (upper_projection_degree H hg) hwC
    exact ⟨cut Q z,cut_supported hz,by rw [←cut_commutes H,hd,hcut]⟩
  · intro h x hx hg hc
    let y := C.proj x
    have hy := upper_projection_supported H hx
    have hyR := C.proj_reduced x
    have hyC : cubeD P y=vzero := C.proj_cycle hc
    have hcutC : cubeD (outside P Q) (cut Q y)=vzero := by rw [←cut_commutes H,hyC,cut_zero]
    obtain ⟨z,hz,hd⟩ := h _ (cut_supported hy) (cut_grade (upper_projection_degree H hg)) hcutC
    let w := C.proj z
    have hw := upper_projection_supported H (outside_to_supported hz)
    have hwR := C.proj_reduced z
    have hD : cubeD P w=y := by
      refine upper_cut_inj H (C.reduced_closed hwR) hyR (d_supported _ _) hy ?_
      rw [cut_commutes H,upper_projection_cut H z,cut_fixed hz,hd]
    have hprim : Supported P (firstH P Q x) := by intro s hs; simp [firstH,hs]
    refine ⟨vadd (firstH P Q x) w,supported_add hprim hw,?_⟩
    change (cubeLinear P : MapLin K _ _) (vadd _ _)=x
    rw [MapLin.mapAdd]
    change vadd (cubeD P (firstH P Q x)) (cubeD P w)=x
    rw [hD]
    have he : vsub x y=cubeD P (firstH P Q x) := by
      change vsub x (vsub (vsub x (cubeD P (firstH P Q x))) (firstH P Q (cubeD P x)))=_
      rw [hc,show firstH P Q (vzero : ModuleVec K (Bits (n+1)))=vzero from (firstHLinear _ _).mapZero]
      funext s; simp only [vsub,vzero,Coeff.minus_zero,Coeff.minus_minus_cancel]
    rw [←he]
    exact (vsub_eq_add (rfl : vsub x y=vsub x y)).symm

#print axioms upper_pair_vanishing
end Granular
