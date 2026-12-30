import UpperPair

namespace Granular
attribute [local instance] Classical.propDecidable

def flipBits {n : Nat} (s : Bits n) : Bits n := fun i => !s i

theorem flip_twice {n : Nat} (s : Bits n) : flipBits (flipBits s)=s := by
  funext i; simp [flipBits]

def DualPath {n : Nat} (s : Bits n) : Prop := PathValid (flipBits s)

theorem dual_path_convex (n : Nat) : CubeConvex (@DualPath n) := by
  intro s i j hne hi hj hs hl
  constructor <;> intro a b hab hh
  · have he := hl a b hab
    apply he
    constructor
    · change !clear (clear s i) j a=true
      by_cases h : a=j
      · subst a; rw [clear_same]; rfl
      · rw [clear_other _ h]; exact hh.1
    · change !clear (clear s i) j b=true
      by_cases h : b=j
      · subst b; rw [clear_same]; rfl
      · rw [clear_other _ h]; exact hh.2
  · rw [clear_swap s i j] at hl
    have he := hl a b hab
    apply he
    constructor
    · change !clear (clear s j) i a=true
      by_cases h : a=i
      · subst a; rw [clear_same]; rfl
      · rw [clear_other _ h]; exact hh.1
    · change !clear (clear s j) i b=true
      by_cases h : b=i
      · subst b; rw [clear_same]; rfl
      · rw [clear_other _ h]; exact hh.2

def dualQ (m : Nat) (s : Bits (m+3)) : Prop := s (middleBit m)=true

theorem dual_upper_pair (m : Nat) : UpperPairData (m+2) DualPath (dualQ m) where
  convex := dual_path_convex _
  qUp := by intro s i h; exact clear_true s i _ h
  qClear := by
    intro s h
    change clear s (firstBit m) (middleBit m)=true
    rwa [clear_other _ (Ne.symm (first_ne_middle m))]
  pClear := by
    intro s hp hq a b hab h
    change !clear s (firstBit m) a=true ∧ !clear s (firstBit m) b=true at h
    by_cases ha : a=firstBit m
    · subst a
      have hb : b=middleBit m := Fin.ext (by change b.val=1; exact hab)
      subst b
      rw [clear_other _ (Ne.symm (first_ne_middle m))] at h
      change s (middleBit m)=true at hq
      rw [hq] at h; simp at h
    · have hb : b≠firstBit m := by intro h; subst b; change 0=a.val+1 at hab; omega
      rw [clear_other _ ha,clear_other _ hb] at h
      exact hp a b hab h
  pRaise := by
    intro s hp hq a b hab h
    change !(setBit s (firstBit m) true a)=true ∧ !(setBit s (firstBit m) true b)=true at h
    by_cases ha : a=firstBit m
    · subst a; rw [set_same] at h; simp at h
    · have hb : b≠firstBit m := by intro h; subst b; change 0=a.val+1 at hab; omega
      rw [set_other _ ha,set_other _ hb] at h
      exact hp a b hab h

def dualExpand {m : Nat} (s : Bits m) : Bits (m+3) := flipBits (pathExpand (flipBits s))

theorem dual_expand_first {m : Nat} (s : Bits m) : dualExpand s (firstBit m)=true := rfl
theorem dual_expand_middle {m : Nat} (s : Bits m) : dualExpand s (middleBit m)=false := rfl
theorem dual_expand_third {m : Nat} (s : Bits m) : dualExpand s (thirdBit m)=true := rfl
theorem dual_expand_ext {m : Nat} (s : Bits m) (i : Fin m) : dualExpand s (oldExt i)=s i := by
  unfold dualExpand flipBits
  rw [path_expand_ext]
  simp

theorem tail_dual_expand {m : Nat} (s : Bits m) : tailBits (dualExpand s)=s := by
  funext i; exact dual_expand_ext s i

theorem dual_expand_outside {m : Nat} (s : Bits m) :
    outside DualPath (dualQ m) (dualExpand s) ↔ DualPath s := by
  unfold outside DualPath dualExpand
  rw [flip_twice,path_expand_valid]
  have h : ¬dualQ m (flipBits (pathExpand (flipBits s))) := by unfold dualQ flipBits; rw [path_expand_middle]; decide
  simp [h]

theorem dual_expand_tail {m : Nat} {s : Bits (m+3)} (h : outside DualPath (dualQ m) s) :
    dualExpand (tailBits s)=s := by
  have hp : PathValid (flipBits s) := h.1
  have hq : ¬pathQ m (flipBits s) := by
    unfold pathQ flipBits
    intro he
    have hn := h.2
    unfold dualQ at hn
    cases hs : s (middleBit m) <;> simp_all
  have he := expand_tail_unpaired hp hq
  have hh : tailBits (flipBits s)=flipBits (tailBits s) := rfl
  rw [hh] at he
  exact (congrArg flipBits he).trans (flip_twice s)

theorem dual_ones_ext {m : Nat} (s : Bits m) (L : List (Fin m)) :
    onesOn (dualExpand s) (L.map oldExt)=onesOn s L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons,onesOn,dual_expand_ext,ih]

theorem dual_expand_degree {m : Nat} (s : Bits m) : edgeDegree (dualExpand s)=edgeDegree s+2 := by
  unfold edgeDegree
  rw [old_range]
  simp only [onesOn,dual_expand_first,dual_expand_middle,dual_expand_third,dual_ones_ext,bitNat]
  simp; omega

theorem dual_before_ext {m : Nat} (s : Bits m) (i : Fin m) :
    beforeCount (dualExpand s) (oldExt i)=beforeCount s i+2 := by
  have aux : ∀ L : List (Fin m), countBeforeOn (dualExpand s) (oldExt i) (L.map oldExt)=
      countBeforeOn s i L := by
    intro L; induction L with
    | nil => rfl
    | cons j L ih =>
      simp only [List.map_cons,countBeforeOn,dual_expand_ext,ih]
      have he : oldExt j<oldExt i ↔ j<i := by change j.val+1+1+1<i.val+1+1+1 ↔ j.val<i.val; omega
      simp [he]
  unfold beforeCount
  rw [old_range]
  simp only [countBeforeOn,dual_expand_first,dual_expand_middle,dual_expand_third,aux]
  have h1 : firstBit m<oldExt i := by change 0<i.val+1+1+1; omega
  have h3 : thirdBit m<oldExt i := by change 2<i.val+1+1+1; omega
  simp [h1,h3]; omega

theorem dual_clear_ext {m : Nat} (s : Bits m) (i : Fin m) :
    clear (dualExpand s) (oldExt i)=dualExpand (clear s i) := by
  funext j
  by_cases hj : 3≤j.val
  · let a : Fin m := ⟨j.val-3,by have := j.isLt; omega⟩
    have he : j=oldExt a := Fin.ext (by change j.val=j.val-3+1+1+1; omega)
    rw [he]
    by_cases ha : a=i
    · rw [ha,clear_same,dual_expand_ext,clear_same]
    · have hn : oldExt a≠oldExt i := by intro he; apply ha; apply Fin.ext; have h := congrArg Fin.val he
                                        change a.val+1+1+1=i.val+1+1+1 at h; omega
      rw [clear_other _ hn,dual_expand_ext,dual_expand_ext,clear_other _ ha]
  · have he : j=firstBit m ∨ j=middleBit m ∨ j=thirdBit m := by
      by_cases h1 : j.val=0
      · exact Or.inl (Fin.ext h1)
      · by_cases h2 : j.val=1
        · exact Or.inr (Or.inl (Fin.ext h2))
        · exact Or.inr (Or.inr (Fin.ext (by change j.val=2; omega)))
    have hn : j≠oldExt i := by intro h; subst j; change ¬3≤i.val+1+1+1 at hj; omega
    rw [clear_other _ hn]
    rcases he with rfl | rfl | rfl
    · rw [dual_expand_first,dual_expand_first]
    · rw [dual_expand_middle,dual_expand_middle]
    · rw [dual_expand_third,dual_expand_third]

def dualPull {K : Type} [Coeff K] {m : Nat} (x : ModuleVec K (Bits (m+3))) :
    ModuleVec K (Bits m) := fun s => x (dualExpand s)

noncomputable def dualLift {K : Type} [Coeff K] {m : Nat} (y : ModuleVec K (Bits m)) :
    ModuleVec K (Bits (m+3)) := fun s => if outside DualPath (dualQ m) s then y (tailBits s) else 0

theorem dualPull_inj {K : Type} [Coeff K] {m : Nat} {x y : ModuleVec K (Bits (m+3))}
    (hx : Supported (outside DualPath (dualQ m)) x) (hy : Supported (outside DualPath (dualQ m)) y)
    (he : dualPull x=dualPull y) : x=y := by
  funext s
  by_cases h : outside DualPath (dualQ m) s
  · have hh := congrFun he (tailBits s)
    simpa only [dualPull,dual_expand_tail h] using hh
  · rw [hx s h,hy s h]

theorem dualPull_lift {K : Type} [Coeff K] {m : Nat} {y : ModuleVec K (Bits m)}
    (hy : Supported DualPath y) : dualPull (dualLift y)=y := by
  funext s
  simp only [dualPull,dualLift,dual_expand_outside,tail_dual_expand]
  split
  · rfl
  · rename_i h; exact (hy _ h).symm

theorem dualLift_supported {K : Type} [Coeff K] {m : Nat} (y : ModuleVec K (Bits m)) :
    Supported (outside DualPath (dualQ m)) (dualLift y) := by intro s hs; simp [dualLift,hs]

theorem dualLift_grade {K : Type} [Coeff K] {m d : Nat} {y : ModuleVec K (Bits m)}
    (hy : Homogeneous d y) : Homogeneous (d+2) (dualLift y) := by
  intro s hs; unfold dualLift
  split
  · rename_i h
    have he := dual_expand_degree (tailBits s)
    rw [dual_expand_tail h] at he
    exact hy _ (by omega)
  · rfl

theorem dualPull_grade {K : Type} [Coeff K] {m d : Nat} {x : ModuleVec K (Bits (m+3))}
    (hx : Homogeneous (d+2) x) : Homogeneous d (dualPull x) := by
  intro s hs; exact hx _ (by rw [dual_expand_degree]; omega)

theorem dualPull_supported {K : Type} [Coeff K] {m : Nat} {x : ModuleVec K (Bits (m+3))}
    (hx : Supported (outside DualPath (dualQ m)) x) : Supported DualPath (dualPull x) :=
  fun s hs => hx _ (fun h => hs ((dual_expand_outside s).mp h))

theorem sign_add_two {K : Type} [Coeff K] (p : Nat) (x : K) :
    signAct (p+2) x=signAct p x := by
  unfold signAct
  have he : (p+2)%2=p%2 := by omega
  rw [he]

theorem dual_exterior_term {K : Type} [Coeff K] {m : Nat} (x : ModuleVec K (Bits (m+3)))
    (s : Bits m) (i : Fin m) :
    term (outside DualPath (dualQ m)) x (dualExpand s) (oldExt i)=
      term DualPath (dualPull x) s i := by
  unfold term
  rw [dual_expand_ext,dual_clear_ext,dual_before_ext,sign_add_two]
  simp only [dual_expand_outside,dualPull]

theorem dualPull_diff {K : Type} [Coeff K] {m : Nat} (x : ModuleVec K (Bits (m+3))) :
    dualPull (cubeD (outside DualPath (dualQ m)) x)=cubeD DualPath (dualPull x) := by
  funext s
  unfold dualPull cubeD
  rw [old_range]
  simp only [sumK]
  have h1 : term (outside DualPath (dualQ m)) x (dualExpand s) (firstBit m)=0 := by
    unfold term
    by_cases h : outside DualPath (dualQ m) (dualExpand s) ∧ dualExpand s (firstBit m)=true ∧
       outside DualPath (dualQ m) (clear (dualExpand s) (firstBit m))
    · have hh := h.2.2.1 (firstBit m) (middleBit m) rfl
      exfalso
      apply hh
      change !clear (dualExpand s) (firstBit m) (firstBit m)=true ∧
        !clear (dualExpand s) (firstBit m) (middleBit m)=true
      rw [clear_same,clear_other _ (Ne.symm (first_ne_middle m)),dual_expand_middle]
      decide
    · rw [ite_eq_right h]
  have h2 : term (outside DualPath (dualQ m)) x (dualExpand s) (middleBit m)=0 := by
    simp [term,dual_expand_middle]
  have h3 : term (outside DualPath (dualQ m)) x (dualExpand s) (thirdBit m)=0 := by
    unfold term
    by_cases h : outside DualPath (dualQ m) (dualExpand s) ∧ dualExpand s (thirdBit m)=true ∧
       outside DualPath (dualQ m) (clear (dualExpand s) (thirdBit m))
    · have hh := h.2.2.1 (middleBit m) (thirdBit m) rfl
      exfalso
      apply hh
      change !clear (dualExpand s) (thirdBit m) (middleBit m)=true ∧
        !clear (dualExpand s) (thirdBit m) (thirdBit m)=true
      rw [clear_same,clear_other _ (Ne.symm (third_ne_middle m)),dual_expand_middle]
      decide
    · rw [ite_eq_right h]
  rw [h1,h2,h3]
  simp only [Coeff.zeroAdd,sumK_map]
  exact sumK_congr _ (fun i _ => dual_exterior_term x s i)

theorem dual_shift_vanishing {K : Type} [Coeff K] (m d : Nat) :
    @Vanishes K _ (m+3) DualPath (d+2) ↔ @Vanishes K _ m DualPath d := by
  rw [upper_pair_vanishing (dual_upper_pair m)]
  constructor
  · intro h y hy hg hc
    have hcyc : cubeD (outside DualPath (dualQ m)) (dualLift y)=vzero := by
      apply dualPull_inj (d_supported _ _) (by intro s hs; rfl)
      rw [dualPull_diff,dualPull_lift hy,hc]; rfl
    obtain ⟨z,hz,hd⟩ := h _ (dualLift_supported y) (dualLift_grade hg) hcyc
    exact ⟨dualPull z,dualPull_supported hz,by rw [←dualPull_diff,hd,dualPull_lift hy]⟩
  · intro h x hx hg hc
    have hh : cubeD DualPath (dualPull x)=vzero := by rw [←dualPull_diff,hc]; rfl
    obtain ⟨z,hz,hd⟩ := h _ (dualPull_supported hx) (dualPull_grade hg) hh
    exact ⟨dualLift z,dualLift_supported z,dualPull_inj (d_supported _ _) hx
      (by rw [dualPull_diff,dualPull_lift hz,hd])⟩

#print axioms dual_shift_vanishing
end Granular
