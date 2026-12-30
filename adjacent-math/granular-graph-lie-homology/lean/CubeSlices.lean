import PathConcentration

namespace Granular
attribute [local instance] Classical.propDecidable

def prependBit {n : Nat} (b : Bool) (s : Bits n) : Bits (n+1) :=
  fun i => if h : i.val=0 then b else s ⟨i.val-1,by have := i.isLt; omega⟩

def dropFirst {n : Nat} (s : Bits (n+1)) : Bits n := fun i => s i.succ

theorem prepend_zero {n : Nat} (b : Bool) (s : Bits n) : prependBit b s (zeroIndex n)=b := rfl

theorem prepend_succ {n : Nat} (b : Bool) (s : Bits n) (i : Fin n) :
    prependBit b s i.succ=s i := by
  unfold prependBit
  rw [dite_eq_right (by change i.val+1≠0; omega)]
  congr 1

theorem prepend_drop {n : Nat} (s : Bits (n+1)) : prependBit (s (zeroIndex n)) (dropFirst s)=s := by
  funext i
  unfold prependBit dropFirst
  by_cases h : i.val=0
  · rw [dite_eq_left h,show i=zeroIndex n from Fin.ext h]
  · rw [dite_eq_right h]
    congr 1
    apply Fin.ext
    change i.val-1+1=i.val; omega

theorem drop_prepend {n : Nat} (b : Bool) (s : Bits n) : dropFirst (prependBit b s)=s := by
  funext i; exact prepend_succ b s i

def sliceP {n : Nat} (P : Bits (n+1) → Prop) (b : Bool) : Bits n → Prop :=
  fun s => P (prependBit b s)

def sliceVec {K : Type} [Coeff K] {n : Nat} (x : ModuleVec K (Bits (n+1))) (b : Bool) :
    ModuleVec K (Bits n) := fun s => x (prependBit b s)

theorem slice_supported {K : Type} [Coeff K] {n : Nat} {P : Bits (n+1)→Prop}
    {x : ModuleVec K (Bits (n+1))} (h : Supported P x) (b : Bool) :
    Supported (sliceP P b) (sliceVec x b) := fun _ hs => h _ hs

theorem prepend_ones {n : Nat} (b : Bool) (s : Bits n) (L : List (Fin n)) :
    onesOn (prependBit b s) (L.map Fin.succ)=onesOn s L := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [List.map_cons,onesOn,prepend_succ,ih]

theorem prepend_degree {n : Nat} (b : Bool) (s : Bits n) :
    edgeDegree (prependBit b s)=bitNat b+edgeDegree s := by
  unfold edgeDegree
  rw [List.finRange_succ]
  simp only [onesOn,prepend_ones]
  rfl

theorem slice_grade {K : Type} [Coeff K] {n d : Nat} {x : ModuleVec K (Bits (n+1))}
    (hx : Homogeneous d x) : Homogeneous d (sliceVec x false) := by
  intro s hs; apply hx
  rw [prepend_degree]; simpa [bitNat] using hs

theorem slice_true_grade {K : Type} [Coeff K] {n d : Nat} {x : ModuleVec K (Bits (n+1))}
    (hx : Homogeneous (d+1) x) : Homogeneous d (sliceVec x true) := by
  intro s hs; apply hx
  rw [prepend_degree]; simp only [bitNat,ite_true]; omega

theorem clear_prepend_succ {n : Nat} (b : Bool) (s : Bits n) (i : Fin n) :
    clear (prependBit b s) i.succ=prependBit b (clear s i) := by
  funext j
  by_cases hj : j.val=0
  · have he : j=zeroIndex n := Fin.ext hj
    subst j
    have hn : zeroIndex n≠i.succ := by intro h; have hh := congrArg Fin.val h; change 0=i.val+1 at hh; omega
    rw [clear_other _ hn,prepend_zero,prepend_zero]
  · let j' : Fin n := ⟨j.val-1,by have := j.isLt; omega⟩
    have he : j=j'.succ := Fin.ext (by change j.val=j.val-1+1; omega)
    rw [he]
    change clear (prependBit b s) i.succ j'.succ=prependBit b (clear s i) j'.succ
    by_cases hi : j'=i
    · rw [hi]; rw [clear_same,prepend_succ,clear_same]
    · rw [clear_other _ (fun h => hi (Fin.succ_inj.mp h)),prepend_succ,prepend_succ,clear_other _ hi]

theorem clear_prepend_zero {n : Nat} (s : Bits n) :
    clear (prependBit true s) (zeroIndex n)=prependBit false s := by
  funext i
  by_cases hi : i=zeroIndex n
  · subst i; rw [clear_same,prepend_zero]
  · have hv : i.val≠0 := fun h => hi (Fin.ext h)
    simp [clear,prependBit,hi,hv]

theorem before_prepend_succ {n : Nat} (b : Bool) (s : Bits n) (i : Fin n) :
    beforeCount (prependBit b s) i.succ=bitNat b+beforeCount s i := by
  have aux : ∀ L : List (Fin n), countBeforeOn (prependBit b s) i.succ (L.map Fin.succ)=countBeforeOn s i L := by
    intro L; induction L with
    | nil => rfl
    | cons j L ih =>
      simp only [List.map_cons,countBeforeOn,prepend_succ,ih]
      have he : j.succ<i.succ ↔ j<i := by change j.val+1<i.val+1 ↔ j.val<i.val; omega
      simp [he]
  unfold beforeCount; rw [List.finRange_succ]
  simp only [countBeforeOn,aux]
  change (if (0:Fin (n+1))<i.succ ∧ prependBit b s 0=true then 1 else 0)+_=_
  have h : (0:Fin (n+1))<i.succ := by change 0<i.val+1; omega
  have he : prependBit b s 0=b := rfl
  rw [he]; cases b <;> simp [h,bitNat]

theorem slice_term_succ {K : Type} [Coeff K] {n : Nat} (P : Bits (n+1)→Prop)
    (x : ModuleVec K (Bits (n+1))) (b : Bool) (s : Bits n) (i : Fin n) :
    term P x (prependBit b s) i.succ=
      signAct (bitNat b) (term (sliceP P b) (sliceVec x b) s i) := by
  unfold term
  rw [prepend_succ,clear_prepend_succ,before_prepend_succ]
  change (if sliceP P b s ∧ s i=true ∧ sliceP P b (clear s i) then
    signAct (bitNat b+beforeCount s i) (sliceVec x b (clear s i)) else 0)=_
  split
  · rw [←sign_compose]
  · rw [sign_zero]

theorem slice_diff_false {K : Type} [Coeff K] {n : Nat} (P : Bits (n+1)→Prop)
    (x : ModuleVec K (Bits (n+1))) :
    sliceVec (cubeD P x) false=cubeD (sliceP P false) (sliceVec x false) := by
  funext s
  unfold sliceVec cubeD
  rw [List.finRange_succ,sumK,sumK_map]
  have h : term P x (prependBit false s) 0=0 := by
    unfold term
    have he : prependBit false s 0=false := rfl
    simp [he]
  rw [h,Coeff.zeroAdd]
  apply sumK_congr
  intro i hi
  rw [slice_term_succ]
  rfl

theorem slice_diff_true_zero {K : Type} [Coeff K] {n : Nat} (P : Bits (n+1)→Prop)
    {x : ModuleVec K (Bits (n+1))} (hx : sliceVec x false=vzero) :
    sliceVec (cubeD P x) true=vneg (cubeD (sliceP P true) (sliceVec x true)) := by
  funext s
  unfold sliceVec cubeD vneg
  rw [List.finRange_succ,sumK,sumK_map]
  have h : term P x (prependBit true s) 0=0 := by
    unfold term
    split
    · have he : x (clear (prependBit true s) 0)=0 := by
        change x (clear (prependBit true s) (zeroIndex n))=0
        rw [clear_prepend_zero]
        exact congrFun hx s
      rw [he,sign_zero]
    · rfl
  rw [h,Coeff.zeroAdd]
  rw [←sumK_neg]
  apply sumK_congr
  intro i hi
  rw [slice_term_succ]; rfl

noncomputable def liftSlice {K : Type} [Coeff K] {n : Nat} (b : Bool)
    (y : ModuleVec K (Bits n)) : ModuleVec K (Bits (n+1)) :=
  fun s => if s (zeroIndex n)=b then y (dropFirst s) else 0

theorem slice_lift_same {K : Type} [Coeff K] {n : Nat} (b : Bool) (y : ModuleVec K (Bits n)) :
    sliceVec (liftSlice b y) b=y := by
  funext s; simp [sliceVec,liftSlice,prepend_zero,drop_prepend]

theorem slice_lift_other {K : Type} [Coeff K] {n : Nat} {b c : Bool} (hne : c≠b)
    (y : ModuleVec K (Bits n)) : sliceVec (liftSlice b y) c=vzero := by
  funext s; simp [sliceVec,liftSlice,prepend_zero,hne,vzero]

theorem liftSlice_supported {K : Type} [Coeff K] {n : Nat} {P : Bits (n+1)→Prop}
    {b : Bool} {y : ModuleVec K (Bits n)} (hy : Supported (sliceP P b) y) :
    Supported P (liftSlice b y) := by
  intro s hs
  unfold liftSlice
  split
  · rename_i h
    have he := prepend_drop s
    rw [h] at he
    have hn : ¬sliceP P b (dropFirst s) := by unfold sliceP; rw [he]; exact hs
    exact hy _ hn
  · rfl

theorem slices_inj {K : Type} [Coeff K] {n : Nat} {x y : ModuleVec K (Bits (n+1))}
    (h0 : sliceVec x false=sliceVec y false) (h1 : sliceVec x true=sliceVec y true) : x=y := by
  funext s
  have he := prepend_drop s
  cases hb : s (zeroIndex n)
  · rw [hb] at he
    simpa only [sliceVec,he] using congrFun h0 (dropFirst s)
  · rw [hb] at he
    simpa only [sliceVec,he] using congrFun h1 (dropFirst s)

theorem slice_sub {K : Type} [Coeff K] {n : Nat} (x y : ModuleVec K (Bits (n+1))) (b : Bool) :
    sliceVec (vsub x y) b=vsub (sliceVec x b) (sliceVec y b) := rfl

-- Short exact sequence for the two slices of a Boolean cube.
theorem slice_vanishing {K : Type} [Coeff K] {n d : Nat} (P : Bits (n+1)→Prop)
    (hc : CubeConvex P) (h0 : @Vanishes K _ n (sliceP P false) (d+1))
    (h1 : @Vanishes K _ n (sliceP P true) d) : @Vanishes K _ (n+1) P (d+1) := by
  intro x hx hg hz
  have hc0 : cubeD (sliceP P false) (sliceVec x false)=vzero := by
    rw [←slice_diff_false P x,hz]; rfl
  obtain ⟨u,hu,hud⟩ := h0 _ (slice_supported hx false) (slice_grade hg) hc0
  -- Restrict the primitive to degree d; all other coordinates are immaterial.
  let u' : ModuleVec K (Bits n) := fun s => if edgeDegree s=d then u s else 0
  have hu'S : Supported (sliceP P false) u' := by intro s hs; simp [u',hu s hs]
  have hu'D : cubeD (sliceP P false) u'=sliceVec x false := by
    funext s
    by_cases hd : edgeDegree s=d+1
    · unfold cubeD
      rw [sumK_congr (g := term (sliceP P false) u s) _]
      · exact congrFun hud s
      · intro i hi
        unfold term
        split
        · rename_i h
          have he := degree_clear s i h.2.1
          simp [u',show edgeDegree (clear s i)=d by omega]
        · rfl
    · have hhu : Homogeneous d u' := by intro t ht; simp [u',ht]
      rw [d_homogeneous _ hhu s hd,slice_grade hg s hd]
  let a := liftSlice false u'
  have ha : Supported P a := liftSlice_supported hu'S
  have haG : Homogeneous d a := by
    intro s hs
    unfold a liftSlice
    split
    · rename_i he
      have hh := prepend_degree false (dropFirst s)
      have hp := prepend_drop s
      rw [he] at hp
      rw [hp] at hh
      simp [bitNat] at hh
      simp [u',show edgeDegree (dropFirst s)≠d by omega]
    · rfl
  let y := vsub x (cubeD P a)
  have hyS : Supported P y := supported_sub hx (d_supported P a)
  have hyG : Homogeneous (d+1) y := by
    intro s hs; unfold y vsub; rw [hg s hs,d_homogeneous P haG s hs,Coeff.minus_self]
  have hyC : cubeD P y=vzero := by
    change (cubeLinear P : MapLin K _ _) (vsub x (cubeD P a))=vzero
    rw [MapLin.mapSub]
    change vsub (cubeD P x) (cubeD P (cubeD P a))=vzero
    rw [hz,cube_square hc]
    funext s; exact Coeff.minus_self _
  have hy0 : sliceVec y false=vzero := by
    unfold y
    rw [slice_sub,slice_diff_false]
    have ha0 : sliceVec a false=u' := slice_lift_same false u'
    rw [ha0,hu'D]
    funext s; exact Coeff.minus_self _
  have hy1 : cubeD (sliceP P true) (sliceVec y true)=vzero := by
    have hh := slice_diff_true_zero P hy0
    rw [hyC] at hh
    have hh' := congrArg vneg hh
    rw [vneg_neg] at hh'
    exact hh'.symm.trans (by funext s; exact Coeff.negZero)
  obtain ⟨w,hw,hwd⟩ := h1 _ (slice_supported hyS true) (slice_true_grade hyG) hy1
  let z := liftSlice true (vneg w)
  have hzS : Supported P z := liftSlice_supported (by intro s hs; simp [vneg,hw s hs,Coeff.negZero])
  have hz0 : sliceVec z false=vzero := slice_lift_other (by decide : false≠true) _
  have hz1 : sliceVec z true=vneg w := slice_lift_same true _
  have hD : cubeD P z=y := by
    apply slices_inj
    · rw [slice_diff_false,hz0,hy0]
      exact (cubeLinear _).mapZero
    · rw [slice_diff_true_zero P hz0,hz1]
      change vneg ((cubeLinear _ : MapLin K _ _) (vneg w))=_
      rw [MapLin.mapNeg,vneg_neg]; exact hwd
  refine ⟨vadd a z,supported_add ha hzS,?_⟩
  change (cubeLinear P : MapLin K _ _) (vadd a z)=x
  rw [MapLin.mapAdd]
  change vadd (cubeD P a) (cubeD P z)=x
  rw [hD]
  have hh : vadd y (cubeD P a)=x := (vsub_eq_add (rfl : vsub x (cubeD P a)=y)).symm
  have hcomm : vadd (cubeD P a) y=vadd y (cubeD P a) := by
    funext s; exact Coeff.comm _ _
  rw [hcomm,hh]

#print axioms slice_vanishing
end Granular
