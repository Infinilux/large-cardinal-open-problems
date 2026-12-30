import CubeSlices

namespace Granular
attribute [local instance] Classical.propDecidable

def EndZero {m : Nat} (s : Bits (m+2)) : Prop :=
  PathValid s ∧ s 0=false ∧ s (Fin.last (m+1))=false

def appendZero {m : Nat} (s : Bits m) : Bits (m+1) :=
  fun i => if h : i.val<m then s ⟨i.val,h⟩ else false

def stripLast {m : Nat} (s : Bits (m+1)) : Bits m := fun i => s i.castSucc

theorem append_cast {m : Nat} (s : Bits m) (i : Fin m) : appendZero s i.castSucc=s i := by
  simp [appendZero,i.isLt]

theorem append_last {m : Nat} (s : Bits m) : appendZero s (Fin.last m)=false := by
  simp [appendZero]

theorem append_strip {m : Nat} {s : Bits (m+1)} (h : s (Fin.last m)=false) :
    appendZero (stripLast s)=s := by
  funext i
  unfold appendZero
  by_cases hi : i.val<m
  · rw [dite_eq_left hi]; rfl
  · rw [dite_eq_right hi]
    have he : i=Fin.last m := Fin.ext (by have := i.isLt; change i.val=m; omega)
    rw [he,h]

theorem strip_append {m : Nat} (s : Bits m) : stripLast (appendZero s)=s := by
  funext i; exact append_cast s i

theorem append_path_valid {m : Nat} (s : Bits m) : PathValid (appendZero s) ↔ PathValid s := by
  constructor
  · intro h i j he hp
    exact h i.castSucc j.castSucc he (by simpa only [append_cast] using hp)
  · intro h i j he hp
    by_cases hj : j.val<m
    · have hi : i.val<m := by omega
      unfold appendZero at hp
      rw [dite_eq_left hi,dite_eq_left hj] at hp
      exact h _ _ he hp
    · unfold appendZero at hp
      rw [dite_eq_right hj] at hp
      exact Bool.noConfusion hp.2

def LastZero {m : Nat} (s : Bits (m+1)) : Prop :=
  PathValid s ∧ s (Fin.last m)=false

theorem append_valid {m : Nat} (s : Bits m) : LastZero (appendZero s) ↔ PathValid s := by
  exact ⟨fun h => (append_path_valid s).mp h.1,fun h => ⟨(append_path_valid s).mpr h,append_last s⟩⟩

theorem append_ones {m : Nat} (s : Bits m) (L : List (Fin m)) :
    onesOn (appendZero s) (L.map Fin.castSucc)=onesOn s L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons,onesOn,append_cast,ih]

theorem append_degree {m : Nat} (s : Bits m) : edgeDegree (appendZero s)=edgeDegree s := by
  have aux : ∀ L M : List (Fin (m+1)), onesOn (appendZero s) (L++M)=onesOn (appendZero s) L+onesOn (appendZero s) M := by
    intro L M; induction L with
    | nil => simp [onesOn]
    | cons a L ih => simp only [List.cons_append,onesOn,ih]; omega
  unfold edgeDegree
  rw [List.finRange_succ_last,aux,append_ones]
  simp [onesOn,append_last,bitNat]

theorem append_before {m : Nat} (s : Bits m) (i : Fin m) :
    beforeCount (appendZero s) i.castSucc=beforeCount s i := by
  have aux : ∀ L : List (Fin m), countBeforeOn (appendZero s) i.castSucc (L.map Fin.castSucc++[Fin.last m])=
      countBeforeOn s i L := by
    intro L; induction L with
    | nil => simp [countBeforeOn,append_last]
    | cons a L ih =>
      simp only [List.map_cons,List.cons_append,countBeforeOn,append_cast,ih]
      have he : a.castSucc<i.castSucc ↔ a<i := Iff.rfl
      simp [he]
  unfold beforeCount
  rw [List.finRange_succ_last,aux]

theorem clear_append {m : Nat} (s : Bits m) (i : Fin m) :
    clear (appendZero s) i.castSucc=appendZero (clear s i) := by
  funext j
  unfold appendZero clear
  by_cases h : j.val<m
  · have he : (⟨j.val,h⟩ : Fin m)=i ↔ j=i.castSucc := by
      constructor
      · intro h; apply Fin.ext; exact congrArg (fun a : Fin m => a.val) h
      · rintro rfl; rfl
    simp [h,he]
  · have hn : j≠i.castSucc := by intro he; subst j; exact h i.isLt
    simp [h,hn]

def lastPull {K : Type} [Coeff K] {m : Nat} (x : ModuleVec K (Bits (m+1))) :
    ModuleVec K (Bits m) := fun s => x (appendZero s)

noncomputable def lastLift {K : Type} [Coeff K] {m : Nat} (y : ModuleVec K (Bits m)) :
    ModuleVec K (Bits (m+1)) := fun s => if LastZero s then y (stripLast s) else 0

theorem lastPull_lift {K : Type} [Coeff K] {m : Nat} {y : ModuleVec K (Bits m)}
    (hy : Supported PathValid y) : lastPull (lastLift y)=y := by
  funext s
  simp only [lastPull,lastLift,append_valid,strip_append]
  split
  · rfl
  · rename_i h; exact (hy _ h).symm

theorem lastPull_inj {K : Type} [Coeff K] {m : Nat} {x y : ModuleVec K (Bits (m+1))}
    (hx : Supported LastZero x) (hy : Supported LastZero y) (he : lastPull x=lastPull y) : x=y := by
  funext s
  by_cases h : LastZero s
  · have hh := congrFun he (stripLast s)
    simpa only [lastPull,append_strip h.2] using hh
  · rw [hx s h,hy s h]

theorem lastPull_diff {K : Type} [Coeff K] {m : Nat} (x : ModuleVec K (Bits (m+1))) :
    lastPull (cubeD LastZero x)=cubeD PathValid (lastPull x) := by
  funext s
  unfold lastPull cubeD
  rw [List.finRange_succ_last]
  have sumApp : ∀ L, sumK (term LastZero x (appendZero s)) (L++[Fin.last m])=
      sumK (term LastZero x (appendZero s)) L := by
    intro L; induction L with
    | nil => simp [sumK,term,append_last,Coeff.zeroAdd]
    | cons a L ih => simp only [List.cons_append,sumK,ih]
  rw [sumApp,sumK_map]
  apply sumK_congr
  intro i hi
  unfold term
  rw [append_cast,clear_append,append_before]
  simp only [append_valid]

theorem lastLift_supported {K : Type} [Coeff K] {m : Nat} (y : ModuleVec K (Bits m)) :
    Supported LastZero (lastLift y) := by intro s hs; simp [lastLift,hs]

theorem lastPull_grade {K : Type} [Coeff K] {m d : Nat} {x : ModuleVec K (Bits (m+1))}
    (hx : Homogeneous d x) : Homogeneous d (lastPull x) := by
  intro s hs; exact hx _ (by rwa [append_degree])

theorem LastZero_vanishing {K : Type} [Coeff K] (m d : Nat)
    (h : @Vanishes K _ m PathValid d) : @Vanishes K _ (m+1) LastZero d := by
  intro x hx hg hc
  have hp : Supported PathValid (lastPull x) := fun s hs => hx _ (fun h => hs ((append_valid s).mp h))
  have hcyc : cubeD PathValid (lastPull x)=vzero := by rw [←lastPull_diff,hc]; rfl
  obtain ⟨z,hz,hd⟩ := h _ hp (lastPull_grade hg) hcyc
  exact ⟨lastLift z,lastLift_supported z,lastPull_inj (d_supported _ _) hx
    (by rw [lastPull_diff,lastPull_lift hz,hd])⟩

theorem prepend_path_false {n : Nat} (s : Bits n) : PathValid (prependBit false s) ↔ PathValid s := by
  constructor
  · intro h i j he hp
    exact h i.succ j.succ (by change j.val+1=i.val+1+1; omega) (by simpa only [prepend_succ] using hp)
  · intro h i j he hp
    by_cases hi : i.val=0
    · have h' : i=zeroIndex n := Fin.ext hi
      subst i; rw [prepend_zero] at hp; simp at hp
    · let a : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
      let b : Fin n := ⟨j.val-1,by have := j.isLt; omega⟩
      have ha : i=a.succ := Fin.ext (by change i.val=i.val-1+1; omega)
      have hb : j=b.succ := Fin.ext (by change j.val=j.val-1+1; omega)
      rw [ha,hb,prepend_succ,prepend_succ] at hp
      exact h a b (by change j.val-1=i.val-1+1; omega) hp

theorem endZero_slice_false {m : Nat} : sliceP (@EndZero m) false=@LastZero m := by
  funext s
  apply propext
  change (PathValid (prependBit false s) ∧ prependBit false s 0=false ∧
    prependBit false s (Fin.last (m+1))=false) ↔ _
  have h : Fin.last (m+1)=(Fin.last m).succ := rfl
  rw [h,prepend_succ,prepend_path_false]
  change PathValid s ∧ false=false ∧ s (Fin.last m)=false ↔ LastZero s
  simp [LastZero]

theorem endZero_vanishing {K : Type} [Coeff K] (m d : Nat)
    (h : @Vanishes K _ m PathValid d) : @Vanishes K _ (m+2) EndZero d := by
  -- First coordinate is forced zero: the full differential is the false
  -- slice, and the true slice is identically zero.
  intro x hx hg hc
  have he : sliceP (@EndZero m) false=@LastZero m := endZero_slice_false
  have hx' : Supported LastZero (sliceVec x false) := by
    rw [←he]; exact slice_supported hx false
  have hc' : cubeD LastZero (sliceVec x false)=vzero := by rw [←he,←slice_diff_false,hc]; rfl
  obtain ⟨z,hz,hd⟩ := LastZero_vanishing m d h _ hx' (slice_grade hg) hc'
  have hz' : Supported (sliceP (@EndZero m) false) z := by rwa [he]
  let w := liftSlice false z
  have hw := liftSlice_supported hz'
  refine ⟨w,hw,slices_inj ?_ ?_⟩
  · rw [slice_diff_false]
    change cubeD (sliceP (@EndZero m) false) (sliceVec (liftSlice false z) false)=_
    rw [slice_lift_same,he,hd]
  · funext s
    have hn : ¬EndZero (prependBit true s) := by intro h; exact Bool.noConfusion h.2.1
    exact (d_supported _ w _ hn).trans (hx _ hn).symm



theorem prepend_path_true {n : Nat} (s : Bits (n+1)) :
    PathValid (prependBit true s) ↔ PathValid s ∧ s 0=false := by
  constructor
  · intro h
    constructor
    · intro i j he hp
      exact h i.succ j.succ (by change j.val+1=i.val+1+1; omega)
        (by simpa only [prepend_succ] using hp)
    · have hh := h (zeroIndex (n+1)) (Fin.succ (zeroIndex n)) rfl
      rw [prepend_zero,prepend_succ] at hh
      change s (zeroIndex n)=false
      cases hs : s (zeroIndex n) <;> simp_all
  · rintro ⟨h,hz⟩ i j he hp
    by_cases hi : i.val=0
    · have h' : j=Fin.succ (zeroIndex n) := Fin.ext (by change j.val=1; omega)
      subst j
      rw [prepend_succ] at hp
      exact Bool.noConfusion (hz.symm.trans hp.2)
    · let a : Fin (n+1) := ⟨i.val-1,by have := i.isLt; omega⟩
      let b : Fin (n+1) := ⟨j.val-1,by have := j.isLt; omega⟩
      have ha : i=a.succ := Fin.ext (by change i.val=i.val-1+1; omega)
      have hb : j=b.succ := Fin.ext (by change j.val=j.val-1+1; omega)
      rw [ha,hb,prepend_succ,prepend_succ] at hp
      exact h a b (by change j.val-1=i.val-1+1; omega) hp

def UniformCycleOne {m : Nat} (s : Bits (m+3)) : Prop :=
  PathValid s ∧ ¬(s 0=true ∧ s (Fin.last (m+2))=true)

theorem uniform_down (m : Nat) : Downward (@UniformCycleOne m) := by
  intro s hs i
  exact ⟨path_down _ s hs.1 i,fun h => hs.2 ⟨clear_true s i _ h.1,clear_true s i _ h.2⟩⟩

theorem cycle_slice_false {m : Nat} :
    sliceP (@UniformCycleOne m) false=@PathValid (m+2) := by
  funext s; apply propext
  unfold sliceP UniformCycleOne
  rw [prepend_path_false]
  have he : prependBit false s 0=false := rfl
  simp [he]

theorem cycle_slice_true {m : Nat} :
    sliceP (@UniformCycleOne m) true=@EndZero m := by
  funext s; apply propext
  unfold sliceP UniformCycleOne EndZero
  rw [prepend_path_true]
  have he : prependBit true s 0=true := rfl
  have he' : Fin.last (m+2)=(Fin.last (m+1)).succ := rfl
  rw [he,he',prepend_succ]
  cases hs : s (Fin.last (m+1)) <;> simp

theorem cycle_single {m : Nat} (i : Fin (m+3)) : UniformCycleOne (singleBits i) := by
  refine ⟨single_path i,?_⟩
  intro h
  have h1 : (0:Fin (m+3))=i := by
    by_cases he : (0:Fin (m+3))=i
    · exact he
    · simp [singleBits,set_other _ he,emptyBits] at h
  have h2 : Fin.last (m+2)=i := by
    by_cases he : Fin.last (m+2)=i
    · exact he
    · simp [singleBits,set_other _ he,emptyBits] at h
  have he := congrArg Fin.val (h1.trans h2.symm)
  change 0=m+2 at he
  omega

theorem uniform_degree_zero {K : Type} [Coeff K] (m : Nat) :
    @Vanishes K _ (m+3) UniformCycleOne 0 := by
  intro x hS hG hc
  let a : Fin (m+3) := 0
  let s := singleBits a
  have he : clear s a=emptyBits (m+3) := clear_set_true _ rfl
  have h0 : x (emptyBits (m+3))=0 := by
    have hh := congrFun hc s
    change cubeD UniformCycleOne x s=0 at hh
    unfold cubeD at hh
    rw [sumK_single _ _ (List.nodup_finRange _) (List.mem_finRange a)] at hh
    · unfold term at hh
      have hsa : s a=true := set_same _ _ _
      have hE : UniformCycleOne (emptyBits (m+3)) := ⟨empty_path _,by simp [emptyBits]⟩
      rw [ite_eq_left ⟨cycle_single a,hsa,by rwa [he]⟩,he] at hh
      have hp := sign_invol (beforeCount s a) (x (emptyBits (m+3)))
      rw [hh,sign_zero] at hp
      exact hp.symm
    · intro i hi hne
      have hh' : s i=false := set_other (emptyBits _) hne true
      simp [term,hh']
  have hx0 : x=vzero := by
    funext t; by_cases ht : edgeDegree t=0
    · rw [zero_degree_empty ht,h0]; rfl
    · exact hG t ht
  exact ⟨vzero,by intro t ht; rfl,by rw [hx0]; exact (cubeLinear UniformCycleOne).mapZero⟩

def CycleDegree (n d : Nat) : Prop :=
  (n%3=0 ∧ d=n/3) ∨ (n%3=1 ∧ d=n/3) ∨ (n%3=2 ∧ d=n/3+1)

theorem uniform_cycle_concentration {K : Type} [Coeff K] (m d : Nat)
    (h : ¬CycleDegree (m+3) d) : @Vanishes K _ (m+3) UniformCycleOne d := by
  by_cases hd : d=0
  · subst d; exact uniform_degree_zero m
  · have he : d=(d-1)+1 := by omega
    rw [he]
    apply slice_vanishing UniformCycleOne (downward_convex (uniform_down m))
    · rw [cycle_slice_false]
      apply path_concentration
      intro hh; apply h
      unfold PathDegree at hh
      unfold CycleDegree
      rcases hh with h1 | h2
      · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
      · exact Or.inl ⟨by omega,by omega⟩
    · rw [cycle_slice_true]
      apply endZero_vanishing
      apply path_concentration
      intro hh; apply h
      unfold PathDegree at hh
      unfold CycleDegree
      rcases hh with h1 | h2
      · exact Or.inl ⟨by omega,by omega⟩
      · exact Or.inr (Or.inr ⟨by omega,by omega⟩)

#print axioms uniform_cycle_concentration
end Granular
