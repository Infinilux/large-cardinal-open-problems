import FirstPair

namespace Granular
attribute [local instance] Classical.propDecidable

def PathValid {n : Nat} (s : Bits n) : Prop :=
  ∀ i j : Fin n, j.val=i.val+1 → ¬(s i=true ∧ s j=true)

theorem clear_true {n : Nat} (s : Bits n) (i j : Fin n) :
    clear s i j=true → s j=true := by
  by_cases h : j=i
  · subst j; simp [clear_same]
  · rw [clear_other _ h]; exact id

theorem path_down (n : Nat) : Downward (@PathValid n) := by
  intro s hs i a b hab h
  exact hs a b hab ⟨clear_true s i a h.1,clear_true s i b h.2⟩

def pathQ (m : Nat) (s : Bits (m+3)) : Prop := s (middleBit m)=false

theorem path_first_pair (m : Nat) : FirstPairData (m+2) PathValid (pathQ m) where
  down := path_down _
  qDown := by
    intro s hs i
    unfold pathQ at *
    by_cases h : middleBit m=i
    · rw [h,clear_same]
    · rwa [clear_other s h]
  qRaise := by
    intro s hs
    change setBit s (firstBit m) true (middleBit m)=false
    rw [set_other _ (Ne.symm (first_ne_middle m))]
    exact hs
  pRaise := by
    intro s hp hq a b hab h
    change setBit s (firstBit m) true a=true ∧ setBit s (firstBit m) true b=true at h
    by_cases ha : a=firstBit m
    · subst a
      have hb : b=middleBit m := Fin.ext (by change b.val=1; simpa [firstBit] using hab)
      subst b
      rw [set_other _ (Ne.symm (first_ne_middle m)),hq] at h
      exact Bool.noConfusion h.2
    · have hb : b≠firstBit m := by
        intro he; subst b; change 0=a.val+1 at hab; omega
      rw [set_other _ ha,set_other _ hb] at h
      exact hp a b hab h

def tailBits {m : Nat} (s : Bits (m+3)) : Bits m := fun i => s (oldExt i)

def pathExpand {m : Nat} (s : Bits m) : Bits (m+3) :=
  fun i => if h : 3≤i.val then s ⟨i.val-3,by have := i.isLt; omega⟩
    else decide (i.val=1)

theorem path_expand_first {m : Nat} (s : Bits m) : pathExpand s (firstBit m)=false := rfl
theorem path_expand_middle {m : Nat} (s : Bits m) : pathExpand s (middleBit m)=true := rfl
theorem path_expand_third {m : Nat} (s : Bits m) : pathExpand s (thirdBit m)=false := rfl

theorem path_expand_ext {m : Nat} (s : Bits m) (i : Fin m) : pathExpand s (oldExt i)=s i := by
  unfold pathExpand
  rw [dite_eq_left (by change 3≤i.val+1+1+1; omega)]
  congr 1

theorem tail_expand {m : Nat} (s : Bits m) : tailBits (pathExpand s)=s := by
  funext i; exact path_expand_ext s i

theorem path_unpaired {m : Nat} {s : Bits (m+3)} (hp : PathValid s) (hq : ¬pathQ m s) :
    s (firstBit m)=false ∧ s (middleBit m)=true ∧ s (thirdBit m)=false := by
  have hm : s (middleBit m)=true := by unfold pathQ at hq; cases h : s (middleBit m) <;> simp_all
  have ha := hp (firstBit m) (middleBit m) rfl
  have hc := hp (middleBit m) (thirdBit m) rfl
  refine ⟨?_,hm,?_⟩
  · cases h : s (firstBit m) <;> simp_all
  · cases h : s (thirdBit m) <;> simp_all

theorem expand_tail_unpaired {m : Nat} {s : Bits (m+3)} (hp : PathValid s) (hq : ¬pathQ m s) :
    pathExpand (tailBits s)=s := by
  have hh := path_unpaired hp hq
  funext i
  by_cases hi : 3≤i.val
  · unfold pathExpand tailBits
    rw [dite_eq_left hi]
    congr 1
    apply Fin.ext
    change i.val-3+1+1+1=i.val; omega
  · have he : i=firstBit m ∨ i=middleBit m ∨ i=thirdBit m := by
      by_cases h1 : i.val=0
      · exact Or.inl (Fin.ext h1)
      · by_cases h2 : i.val=1
        · exact Or.inr (Or.inl (Fin.ext h2))
        · exact Or.inr (Or.inr (Fin.ext (by change i.val=2; omega)))
    rcases he with rfl | rfl | rfl
    · rw [path_expand_first,hh.1]
    · rw [path_expand_middle,hh.2.1]
    · rw [path_expand_third,hh.2.2]

theorem path_expand_valid {m : Nat} (s : Bits m) : PathValid (pathExpand s) ↔ PathValid s := by
  constructor
  · intro h i j hij hpair
    exact h (oldExt i) (oldExt j) (by change j.val+1+1+1=i.val+1+1+1+1; omega)
      (by simpa only [path_expand_ext] using hpair)
  · intro h i j hij hp
    by_cases hi : 3≤i.val
    · have hj : 3≤j.val := by omega
      unfold pathExpand at hp
      rw [dite_eq_left hi,dite_eq_left hj] at hp
      exact h _ _ (by change j.val-3=i.val-3+1; omega) hp
    · by_cases he : i.val=0
      · have h' : i=firstBit m := Fin.ext he
        subst i; rw [path_expand_first] at hp; simp at hp
      · by_cases he' : i.val=1
        · have h' : j=thirdBit m := Fin.ext (by change j.val=2; omega)
          subst j; rw [path_expand_third] at hp; simp at hp
        · have h' : i=thirdBit m := Fin.ext (by change i.val=2; omega)
          subst i; rw [path_expand_third] at hp; simp at hp

theorem pathExpand_q_false {m : Nat} (s : Bits m) : ¬pathQ m (pathExpand s) := by
  unfold pathQ; rw [path_expand_middle]; decide

theorem path_expand_ones {m : Nat} (s : Bits m) (L : List (Fin m)) :
    onesOn (pathExpand s) (L.map oldExt)=onesOn s L := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [List.map_cons,onesOn,path_expand_ext,ih]

theorem path_expand_degree {m : Nat} (s : Bits m) :
    edgeDegree (pathExpand s)=edgeDegree s+1 := by
  unfold edgeDegree
  rw [old_range]
  simp only [onesOn,path_expand_first,path_expand_middle,path_expand_third,path_expand_ones,bitNat]
  simp; omega

theorem path_expand_before_ext {m : Nat} (s : Bits m) (i : Fin m) :
    beforeCount (pathExpand s) (oldExt i)=beforeCount s i+1 := by
  have aux : ∀ L : List (Fin m), countBeforeOn (pathExpand s) (oldExt i) (L.map oldExt)=countBeforeOn s i L := by
    intro L; induction L with
    | nil => rfl
    | cons j L ih =>
      simp only [List.map_cons,countBeforeOn,path_expand_ext,ih]
      have he : oldExt j<oldExt i ↔ j<i := by change j.val+1+1+1<i.val+1+1+1 ↔ j.val<i.val; omega
      simp [he]
  unfold beforeCount; rw [old_range]
  simp only [countBeforeOn,path_expand_first,path_expand_middle,path_expand_third,aux]
  have h : middleBit m<oldExt i := by change 1<i.val+1+1+1; omega
  simp [h]; omega

theorem path_clear_expand_ext {m : Nat} (s : Bits m) (i : Fin m) :
    clear (pathExpand s) (oldExt i)=pathExpand (clear s i) := by
  funext j
  by_cases hj : 3≤j.val
  · unfold clear pathExpand
    rw [dite_eq_left hj]
    have he : (⟨j.val-3,by have := j.isLt; omega⟩ : Fin m)=i ↔ j=oldExt i := by
      constructor
      · intro h; have hh := congrArg Fin.val h; apply Fin.ext; change j.val=i.val+1+1+1; change j.val-3=i.val at hh; omega
      · rintro rfl; apply Fin.ext; rfl
    simp [he,hj]
  · have hn : j≠oldExt i := by intro h; subst j; change ¬3≤i.val+1+1+1 at hj; omega
    simp [clear,pathExpand,hj,hn]

def pathPull {K : Type} [Coeff K] {m : Nat} (x : ModuleVec K (Bits (m+3))) :
    ModuleVec K (Bits m) := fun s => x (pathExpand s)

noncomputable def pathLift {K : Type} [Coeff K] {m : Nat} (y : ModuleVec K (Bits m)) :
    ModuleVec K (Bits (m+3)) := fun s => if PathValid s ∧ ¬pathQ m s then y (tailBits s) else 0

theorem pathLift_supported {K : Type} [Coeff K] {m : Nat} (y : ModuleVec K (Bits m)) :
    Supported PathValid (pathLift y) := by intro s hs; simp [pathLift,hs]

theorem pathLift_reduced {K : Type} [Coeff K] {m : Nat} (y : ModuleVec K (Bits m)) :
    (firstCancellation (K := K) (path_first_pair m)).Reduced (pathLift y) := by
  apply first_reduced_of_zero_pair (path_first_pair m)
  intro s hp hq; simp [pathLift,hq]

theorem pathPull_lift {K : Type} [Coeff K] {m : Nat} {y : ModuleVec K (Bits m)}
    (hy : Supported PathValid y) : pathPull (pathLift y)=y := by
  funext s
  by_cases h : PathValid s
  · simp [pathPull,pathLift,(path_expand_valid s).mpr h,pathExpand_q_false,tail_expand]
  · simp [pathPull,pathLift,show ¬PathValid (pathExpand s) from fun he => h ((path_expand_valid s).mp he),hy s h]

theorem pathPull_inj {K : Type} [Coeff K] {m : Nat} {x y : ModuleVec K (Bits (m+3))}
    (hx : (firstCancellation (K := K) (path_first_pair m)).Reduced x)
    (hy : (firstCancellation (K := K) (path_first_pair m)).Reduced y)
    (hxS : Supported PathValid x) (hyS : Supported PathValid y)
    (he : pathPull x=pathPull y) : x=y := by
  funext s
  by_cases hp : PathValid s
  · by_cases hq : pathQ m s
    · rw [first_h_reduced_pair (path_first_pair m) hx hp hq,
        first_h_reduced_pair (path_first_pair m) hy hp hq]
    · have hh := congrFun he (tailBits s)
      simpa only [pathPull,expand_tail_unpaired hp hq] using hh
  · rw [hxS s hp,hyS s hp]

theorem pathLift_grade {K : Type} [Coeff K] {m d : Nat} {y : ModuleVec K (Bits m)}
    (hy : Homogeneous d y) : Homogeneous (d+1) (pathLift y) := by
  intro s hs; unfold pathLift
  split
  · rename_i h
    have he := path_expand_degree (tailBits s)
    rw [expand_tail_unpaired h.1 h.2] at he
    exact hy _ (by omega)
  · rfl

theorem pathPull_grade {K : Type} [Coeff K] {m d : Nat} {x : ModuleVec K (Bits (m+3))}
    (hx : Homogeneous (d+1) x) : Homogeneous d (pathPull x) := by
  intro s hs; exact hx _ (by rw [path_expand_degree]; omega)

theorem pathPull_supported {K : Type} [Coeff K] {m : Nat} {x : ModuleVec K (Bits (m+3))}
    (hx : Supported PathValid x) : Supported PathValid (pathPull x) := by
  intro s hs; exact hx _ (fun he => hs ((path_expand_valid s).mp he))

def vneg {K X : Type} [Coeff K] (x : ModuleVec K X) : ModuleVec K X := fun s => -(x s)

theorem vneg_neg {K X : Type} [Coeff K] (x : ModuleVec K X) : vneg (vneg x)=x := by
  funext s; exact Coeff.negNeg _

theorem vneg_zero {K X : Type} [Coeff K] : vneg (vzero : ModuleVec K X)=vzero := by
  funext s; exact Coeff.negZero

theorem MapLin.mapNeg {K X Y : Type} [Coeff K] (f : MapLin K X Y) (x : ModuleVec K X) :
    f (vneg x)=vneg (f x) := by
  have h : vneg x=vsub vzero x := by funext s; exact (Coeff.zero_minus _).symm
  rw [h,f.mapSub,f.mapZero]
  funext s; exact Coeff.zero_minus _

theorem path_exterior_term {K : Type} [Coeff K] {m : Nat} (x : ModuleVec K (Bits (m+3)))
    (s : Bits m) (i : Fin m) :
    term PathValid x (pathExpand s) (oldExt i)=-(term PathValid (pathPull x) s i) := by
  unfold term
  rw [path_expand_ext,path_clear_expand_ext,path_expand_before_ext]
  by_cases h : PathValid s ∧ s i=true ∧ PathValid (clear s i)
  · rw [ite_eq_left ⟨(path_expand_valid s).mpr h.1,h.2.1,(path_expand_valid _).mpr h.2.2⟩,
      ite_eq_left h,sign_flip]; rfl
  · have hn : ¬(PathValid (pathExpand s) ∧ s i=true ∧ PathValid (pathExpand (clear s i))) :=
      fun h' => h ⟨(path_expand_valid _).mp h'.1,h'.2.1,(path_expand_valid _).mp h'.2.2⟩
    rw [ite_eq_right hn,ite_eq_right h,Coeff.negZero]

theorem pathPull_diff {K : Type} [Coeff K] {m : Nat} {x : ModuleVec K (Bits (m+3))}
    (hx : (firstCancellation (K := K) (path_first_pair m)).Reduced x) :
    pathPull (cubeD PathValid x)=vneg (cubeD PathValid (pathPull x)) := by
  funext s
  unfold pathPull cubeD vneg
  rw [old_range]
  simp only [sumK]
  have h1 : term PathValid x (pathExpand s) (firstBit m)=0 := by simp [term,path_expand_first]
  have h3 : term PathValid x (pathExpand s) (thirdBit m)=0 := by simp [term,path_expand_third]
  have h2 : term PathValid x (pathExpand s) (middleBit m)=0 := by
    unfold term
    split
    · rename_i he
      rw [first_h_reduced_pair (path_first_pair m) hx he.2.2 (by unfold pathQ; rw [clear_same]),sign_zero]
    · rfl
  rw [h1,h2,h3]
  simp only [Coeff.zeroAdd,sumK_map]
  rw [sumK_congr (g := fun i => -(term PathValid (pathPull x) s i)) _
    (fun i _ => path_exterior_term x s i),sumK_neg]
  rfl

theorem path_shift_vanishing {K : Type} [Coeff K] (m d : Nat) :
    @Vanishes K _ (m+3) PathValid (d+1) ↔ @Vanishes K _ m PathValid d := by
  let C : ContractPair K (Bits (m+3)) (cubeDiff PathValid (downward_convex (path_down (m+3)))) :=
    firstCancellation (path_first_pair m)
  constructor
  · intro h y hy hg hc
    have hcyc : cubeD PathValid (pathLift y)=vzero := by
      refine pathPull_inj (C.reduced_closed (pathLift_reduced y)) ?_
        (d_supported _ _) (by intro s hs; rfl) ?_
      · exact (show C.Reduced vzero from ⟨C.h.mapZero,by rw [show (cubeDiff (K := K) PathValid (downward_convex (path_down (m+3)))).d vzero=vzero from (cubeLinear _).mapZero]; exact C.h.mapZero⟩)
      · rw [pathPull_diff (pathLift_reduced y),pathPull_lift hy,hc,vneg_zero]; rfl
    obtain ⟨z,hz,hd⟩ := h _ (pathLift_supported y) (pathLift_grade hg) hcyc
    let w := pathPull (C.proj z)
    refine ⟨vneg w,?_,?_⟩
    · intro s hs; change -(pathPull (C.proj z) s)=0
      rw [pathPull_supported (first_projection_supported (path_first_pair m) hz) s hs,Coeff.negZero]
    · change (cubeLinear PathValid : MapLin K (Bits m) (Bits m)) (vneg w)=y
      rw [MapLin.mapNeg]
      change vneg (cubeD PathValid (pathPull (C.proj z)))=y
      have he := pathPull_diff (C.proj_reduced z)
      have hp : cubeD PathValid (C.proj z)=C.proj (cubeD _ z) := C.commute z
      rw [hp,hd,C.proj_fixed (pathLift_reduced y),pathPull_lift hy] at he
      exact he.symm
  · intro h x hx hg hc
    let y := C.proj x
    have hy := first_projection_supported (path_first_pair m) hx
    have hyg := first_projection_degree (path_first_pair m) hg
    have hyr := C.proj_reduced x
    have hyc : cubeD PathValid y=vzero := C.proj_cycle hc
    have hp := pathPull_diff hyr
    change pathPull (cubeD PathValid y)=vneg (cubeD PathValid (pathPull y)) at hp
    rw [hyc] at hp
    have hshort : cubeD PathValid (pathPull y)=vzero := by
      have hh := congrArg vneg hp
      rw [vneg_neg] at hh
      exact hh.symm.trans (by funext s; exact Coeff.negZero)
    obtain ⟨z,hz,hzd⟩ := h _ (pathPull_supported hy) (pathPull_grade hyg) hshort
    have hzy : cubeD PathValid (vneg (pathLift z))=y := by
      have hLiftR := pathLift_reduced z
      have hLiftS := pathLift_supported z
      have hNegR : C.Reduced (vneg (pathLift z)) := by
        constructor
        · rw [MapLin.mapNeg,hLiftR.1,vneg_zero]
        · rw [MapLin.mapNeg,MapLin.mapNeg,hLiftR.2,vneg_zero]
      apply pathPull_inj (C.reduced_closed hNegR) hyr (d_supported _ _) hy
      have he := pathPull_diff hLiftR
      rw [pathPull_lift hz,hzd] at he
      change pathPull ((cubeLinear PathValid : MapLin K _ _) (vneg (pathLift z)))=pathPull y
      rw [MapLin.mapNeg]
      change vneg (pathPull (cubeD PathValid (pathLift z)))=pathPull y
      rw [he,vneg_neg]
    have hrep := C.cycle_representative hc
    have hprim : Supported PathValid (firstH PathValid (pathQ m) x) := by
      intro s hs; simp [firstH,hs]
    refine ⟨vadd (firstH PathValid (pathQ m) x) (vneg (pathLift z)),supported_add hprim
      (fun s hs => by simp [vneg,pathLift,hs,Coeff.negZero]),?_⟩
    change (cubeLinear _ : MapLin K _ _) (vadd _ _)=x
    rw [MapLin.mapAdd]
    change vadd (cubeD _ (firstH _ _ x)) (cubeD _ (vneg (pathLift z)))=x
    rw [hzy]
    have hh : vsub x y=cubeD PathValid (firstH PathValid (pathQ m) x) := by
      change vsub x (vsub (vsub x (cubeD _ (firstH _ _ x))) (firstH _ _ (cubeD _ x)))=_
      rw [hc]
      have h0 : firstH PathValid (pathQ m) (vzero : ModuleVec K (Bits (m+3)))=vzero :=
        (firstHLinear _ _).mapZero
      rw [h0]
      funext i; simp only [vsub,vzero,Coeff.minus_zero,Coeff.minus_minus_cancel]
    rw [←hh]
    exact (vsub_eq_add (rfl : vsub x y=vsub x y)).symm

#print axioms path_shift_vanishing
end Granular
