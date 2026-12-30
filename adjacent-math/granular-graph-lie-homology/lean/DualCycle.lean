import DualConcentration

namespace Granular
attribute [local instance] Classical.propDecidable

def appendOne {m : Nat} (s : Bits m) : Bits (m+1) := flipBits (appendZero (flipBits s))

theorem append_one_cast {m : Nat} (s : Bits m) (i : Fin m) :
    appendOne s i.castSucc=s i := by simp [appendOne,flipBits,append_cast]

theorem append_one_last {m : Nat} (s : Bits m) :
    appendOne s (Fin.last m)=true := by simp [appendOne,flipBits,append_last]

theorem append_one_strip {m : Nat} {s : Bits (m+1)} (h : s (Fin.last m)=true) :
    appendOne (stripLast s)=s := by
  unfold appendOne
  have he : flipBits (stripLast s)=stripLast (flipBits s) := rfl
  rw [he,append_strip (show flipBits s (Fin.last m)=false from by simp [flipBits,h]),flip_twice]

theorem strip_append_one {m : Nat} (s : Bits m) :
    stripLast (appendOne s)=s := by funext i; exact append_one_cast s i

def LastOne {m : Nat} (s : Bits (m+1)) : Prop := DualPath s ∧ s (Fin.last m)=true

theorem append_one_valid {m : Nat} (s : Bits m) : LastOne (appendOne s) ↔ DualPath s := by
  unfold LastOne
  rw [append_one_last]; simp only [and_true]
  unfold DualPath appendOne
  rw [flip_twice,append_path_valid]

theorem append_one_degree {m : Nat} (s : Bits m) :
    edgeDegree (appendOne s)=edgeDegree s+1 := by
  have h1 : ∀ L : List (Fin m), onesOn (appendOne s) (L.map Fin.castSucc)=onesOn s L := by
    intro L; induction L with
    | nil => rfl
    | cons a L ih => simp only [List.map_cons,onesOn,append_one_cast,ih]
  have h2 : ∀ L M : List (Fin (m+1)), onesOn (appendOne s) (L++M)=onesOn (appendOne s) L+onesOn (appendOne s) M := by
    intro L M; induction L with
    | nil => simp [onesOn]
    | cons a L ih => simp only [List.cons_append,onesOn,ih]; omega
  unfold edgeDegree
  rw [List.finRange_succ_last,h2,h1]
  simp [onesOn,append_one_last,bitNat]

theorem append_one_before {m : Nat} (s : Bits m) (i : Fin m) :
    beforeCount (appendOne s) i.castSucc=beforeCount s i := by
  have aux : ∀ L : List (Fin m), countBeforeOn (appendOne s) i.castSucc (L.map Fin.castSucc++[Fin.last m])=
      countBeforeOn s i L := by
    intro L; induction L with
    | nil =>
      simp only [List.map_nil,List.nil_append,countBeforeOn,append_one_last,and_true,Nat.add_zero]
      have hn : ¬Fin.last m<i.castSucc := by change ¬m<i.val; have := i.isLt; omega
      simp [hn]
    | cons a L ih =>
      simp only [List.map_cons,List.cons_append,countBeforeOn,append_one_cast,ih]
      have he : a.castSucc<i.castSucc ↔ a<i := Iff.rfl
      simp [he]
  unfold beforeCount
  rw [List.finRange_succ_last,aux]

theorem clear_append_one {m : Nat} (s : Bits m) (i : Fin m) :
    clear (appendOne s) i.castSucc=appendOne (clear s i) := by
  funext j
  by_cases h : j.val<m
  · let j' : Fin m := ⟨j.val,h⟩
    have he : j=j'.castSucc := Fin.ext rfl
    rw [he]
    change clear (appendOne s) i.castSucc j'.castSucc=appendOne (clear s i) j'.castSucc
    by_cases hh : j'=i
    · rw [hh,clear_same,append_one_cast,clear_same]
    · have hn : j'.castSucc≠i.castSucc := fun he => hh (Fin.ext (congrArg (fun a : Fin (m+1) => a.val) he))
      rw [clear_other _ hn,append_one_cast,append_one_cast,clear_other _ hh]
  · have he : j=Fin.last m := Fin.ext (by change j.val=m; have := j.isLt; omega)
    subst j
    have hn : Fin.last m≠i.castSucc := by intro h; have hh := congrArg Fin.val h; change m=i.val at hh; have := i.isLt; omega
    rw [clear_other _ hn,append_one_last,append_one_last]

def lastOnePull {K : Type} [Coeff K] {m : Nat} (x : ModuleVec K (Bits (m+1))) :
    ModuleVec K (Bits m) := fun s => x (appendOne s)

noncomputable def lastOneLift {K : Type} [Coeff K] {m : Nat} (y : ModuleVec K (Bits m)) :
    ModuleVec K (Bits (m+1)) := fun s => if LastOne s then y (stripLast s) else 0

theorem lastOnePull_lift {K : Type} [Coeff K] {m : Nat} {y : ModuleVec K (Bits m)}
    (hy : Supported DualPath y) : lastOnePull (lastOneLift y)=y := by
  funext s
  simp only [lastOnePull,lastOneLift,append_one_valid,strip_append_one]
  split
  · rfl
  · rename_i h; exact (hy _ h).symm

theorem lastOnePull_inj {K : Type} [Coeff K] {m : Nat} {x y : ModuleVec K (Bits (m+1))}
    (hx : Supported LastOne x) (hy : Supported LastOne y) (he : lastOnePull x=lastOnePull y) : x=y := by
  funext s
  by_cases h : LastOne s
  · have hh := congrFun he (stripLast s)
    simpa only [lastOnePull,append_one_strip h.2] using hh
  · rw [hx s h,hy s h]

theorem lastOnePull_diff {K : Type} [Coeff K] {m : Nat} (x : ModuleVec K (Bits (m+1))) :
    lastOnePull (cubeD LastOne x)=cubeD DualPath (lastOnePull x) := by
  funext s
  unfold lastOnePull cubeD
  rw [List.finRange_succ_last]
  have ht : term LastOne x (appendOne s) (Fin.last m)=0 := by
    unfold term
    split
    · rename_i he
      have hh := he.2.2.2
      rw [clear_same] at hh
      contradiction
    · rfl
  have sumApp : ∀ L, sumK (term LastOne x (appendOne s)) (L++[Fin.last m])=
      sumK (term LastOne x (appendOne s)) L := by
    intro L; induction L with
    | nil => simp [sumK,ht,Coeff.zeroAdd]
    | cons a L ih => simp only [List.cons_append,sumK,ih]
  rw [sumApp,sumK_map]
  apply sumK_congr
  intro i hi
  unfold term
  rw [append_one_cast,clear_append_one,append_one_before]
  simp only [append_one_valid]

theorem lastOneLift_supported {K : Type} [Coeff K] {m : Nat} (y : ModuleVec K (Bits m)) :
    Supported LastOne (lastOneLift y) := by intro s hs; simp [lastOneLift,hs]

theorem lastOnePull_grade {K : Type} [Coeff K] {m d : Nat} {x : ModuleVec K (Bits (m+1))}
    (hx : Homogeneous (d+1) x) : Homogeneous d (lastOnePull x) := by
  intro s hs; exact hx _ (by rw [append_one_degree]; omega)

theorem LastOne_vanishing {K : Type} [Coeff K] (m d : Nat)
    (h : @Vanishes K _ m DualPath d) : @Vanishes K _ (m+1) LastOne (d+1) := by
  intro x hx hg hc
  have hp : Supported DualPath (lastOnePull x) := fun s hs => hx _ (fun h => hs ((append_one_valid s).mp h))
  have hcyc : cubeD DualPath (lastOnePull x)=vzero := by rw [←lastOnePull_diff,hc]; rfl
  obtain ⟨z,hz,hd⟩ := h _ hp (lastOnePull_grade hg) hcyc
  exact ⟨lastOneLift z,lastOneLift_supported z,lastOnePull_inj (d_supported _ _) hx
    (by rw [lastOnePull_diff,lastOnePull_lift hz,hd])⟩

theorem LastOne_convex (m : Nat) : CubeConvex (@LastOne m) := by
  intro s i j hne hi hj hs hl
  have hh := dual_path_convex (m+1) s i j hne hi hj hs.1 hl.1
  have hni : i≠Fin.last m := by
    intro he; subst i
    have h' := hl.2
    rw [clear_other _ hne,clear_same] at h'
    contradiction
  have hnj : j≠Fin.last m := by
    intro he; subst j
    have h' := hl.2
    rw [clear_same] at h'
    contradiction
  exact ⟨⟨hh.1,by rw [clear_other _ hni.symm,hs.2]⟩,
    ⟨hh.2,by rw [clear_other _ hnj.symm,hs.2]⟩⟩

def EndOne {m : Nat} (s : Bits (m+2)) : Prop :=
  DualPath s ∧ s 0=true ∧ s (Fin.last (m+1))=true

theorem prepend_dual_true {n : Nat} (s : Bits n) : DualPath (prependBit true s) ↔ DualPath s := by
  have he : flipBits (prependBit true s)=prependBit false (flipBits s) := by
    funext i
    by_cases h : i.val=0
    · unfold flipBits prependBit; simp [h]
    · unfold flipBits prependBit; simp [h]
  unfold DualPath
  rw [he,prepend_path_false]

theorem prepend_dual_false {n : Nat} (s : Bits (n+1)) :
    DualPath (prependBit false s) ↔ DualPath s ∧ s 0=true := by
  have he : flipBits (prependBit false s)=prependBit true (flipBits s) := by
    funext i; by_cases h : i.val=0 <;> simp [flipBits,prependBit,h]
  unfold DualPath
  rw [he,prepend_path_true]
  simp [flipBits]

theorem endOne_slice_true {m : Nat} : sliceP (@EndOne m) true=@LastOne m := by
  funext s; apply propext
  change (DualPath (prependBit true s) ∧ prependBit true s 0=true ∧
    prependBit true s (Fin.last (m+1))=true) ↔ _
  have he : Fin.last (m+1)=(Fin.last m).succ := rfl
  rw [he,prepend_succ,prepend_dual_true]
  change DualPath s ∧ true=true ∧ s (Fin.last m)=true ↔ LastOne s
  simp [LastOne]

theorem endOne_convex (m : Nat) : CubeConvex (@EndOne m) := by
  intro s i j hne hi hj hs hl
  have hh := dual_path_convex (m+2) s i j hne hi hj hs.1 hl.1
  have aux : ∀ a, s a=true → clear (clear s i) j a=true →
      clear s i a=true ∧ clear s j a=true := by
    intro a ha hlow
    by_cases he : a=i
    · subst a
      rw [clear_other _ hne,clear_same] at hlow; contradiction
    by_cases he' : a=j
    · subst a; rw [clear_same] at hlow; contradiction
    exact ⟨by rwa [clear_other _ he],by rwa [clear_other _ he']⟩
  have h1 := aux 0 hs.2.1 hl.2.1
  have h2 := aux (Fin.last (m+1)) hs.2.2 hl.2.2
  exact ⟨⟨hh.1,h1.1,h2.1⟩,⟨hh.2,h1.2,h2.2⟩⟩

theorem endOne_vanishing {K : Type} [Coeff K] (m d : Nat)
    (h : @Vanishes K _ m DualPath d) : @Vanishes K _ (m+2) EndOne (d+2) := by
  apply slice_vanishing EndOne (endOne_convex m)
  · intro x hx hg hc
    have he : x=vzero := by
      funext s; exact hx s (fun h => Bool.noConfusion h.2.1)
    exact ⟨vzero,by intro s hs; rfl,by rw [he]; exact (cubeLinear _).mapZero⟩
  · rw [endOne_slice_true]
    exact LastOne_vanishing m d h

theorem endOne_low {K : Type} [Coeff K] (m d : Nat) (hd : d<2) :
    @Vanishes K _ (m+2) EndOne d := by
  intro x hx hg hc
  have he : x=vzero := by
    funext s
    by_cases h : EndOne s
    · have hh := prepend_drop s
      have h0 : s (zeroIndex (m+1))=true := h.2.1
      rw [h0] at hh
      have hLast : dropFirst s (Fin.last m)=true := h.2.2
      have hh2 := append_one_strip hLast
      have hdeg : edgeDegree s=edgeDegree (stripLast (dropFirst s))+2 := by
        have h1 := congrArg edgeDegree hh
        have h2 := congrArg edgeDegree hh2
        rw [prepend_degree] at h1
        rw [append_one_degree] at h2
        simp only [bitNat,ite_true] at h1
        omega
      exact hg s (by omega)
    · exact hx s h
  exact ⟨vzero,by intro s hs; rfl,by rw [he]; exact (cubeLinear _).mapZero⟩

def UniformCycleTwo {m : Nat} (s : Bits (m+3)) : Prop := UniformCycleOne (flipBits s)

theorem dual_cycle_convex (m : Nat) : CubeConvex (@UniformCycleTwo m) := by
  intro s i j hne hi hj hs hl
  have hh := dual_path_convex (m+3) s i j hne hi hj hs.1 hl.1
  have aux : ∀ a, clear (clear s i) j a=true → clear s i a=true ∧ clear s j a=true := by
    intro a he
    constructor
    · exact clear_true (clear s i) j a he
    · rw [clear_swap] at he
      exact clear_true (clear s j) i a he
  have hh2 : clear (clear s i) j 0=true ∨ clear (clear s i) j (Fin.last (m+2))=true := by
    have he := hl.2; unfold flipBits at he
    cases h1 : clear (clear s i) j 0 <;> cases h2 : clear (clear s i) j (Fin.last (m+2)) <;> simp_all
  rcases hh2 with h | h
  · have h' := aux _ h
    exact ⟨⟨hh.1,by simp [flipBits,h'.1]⟩,⟨hh.2,by simp [flipBits,h'.2]⟩⟩
  · have h' := aux _ h
    exact ⟨⟨hh.1,by simp [flipBits,h'.1]⟩,⟨hh.2,by simp [flipBits,h'.2]⟩⟩

theorem dual_cycle_slice_true {m : Nat} :
    sliceP (@UniformCycleTwo m) true=@DualPath (m+2) := by
  funext s; apply propext
  change DualPath (prependBit true s) ∧ ¬(!prependBit true s 0=true ∧
    !prependBit true s (Fin.last (m+2))=true) ↔ DualPath s
  rw [prepend_dual_true]
  have he : prependBit true s 0=true := rfl
  simp [he]

theorem dual_cycle_slice_false {m : Nat} :
    sliceP (@UniformCycleTwo m) false=@EndOne m := by
  funext s; apply propext
  change DualPath (prependBit false s) ∧ ¬(!prependBit false s 0=true ∧
    !prependBit false s (Fin.last (m+2))=true) ↔ EndOne s
  have he : prependBit false s 0=false := rfl
  have hlast : Fin.last (m+2)=(Fin.last (m+1)).succ := rfl
  rw [prepend_dual_false,he,hlast,prepend_succ]
  cases h : s (Fin.last (m+1)) <;> simp [EndOne,h]

def DualCycleDegree (n d : Nat) : Prop :=
  (n%3=0 ∧ d=2*(n/3)) ∨ (n%3=1 ∧ d=2*(n/3)+1) ∨ (n%3=2 ∧ d=2*(n/3)+1)

theorem uniform_dual_cycle_concentration {K : Type} [Coeff K] (m d : Nat)
    (h : ¬DualCycleDegree (m+3) d) : @Vanishes K _ (m+3) UniformCycleTwo d := by
  by_cases h0 : d=0
  · subst d
    intro x hx hg hc
    have hx0 : x=vzero := by
      funext s
      by_cases hd : edgeDegree s=0
      · have he := zero_degree_empty hd
        subst s
        apply hx
        intro h
        have hh := h.1 (firstBit m) (middleBit m) rfl
        exact hh ⟨rfl,rfl⟩
      · exact hg s hd
    exact ⟨vzero,by intro s hs; rfl,by rw [hx0]; exact (cubeLinear _).mapZero⟩
  · have he : d=(d-1)+1 := by omega
    rw [he]
    apply slice_vanishing UniformCycleTwo (dual_cycle_convex m)
    · rw [dual_cycle_slice_false]
      by_cases h2 : d<2
      · exact endOne_low m _ (by omega)
      · have hh : d-1+1=(d-2)+2 := by omega
        rw [hh]
        apply endOne_vanishing
        apply dual_path_concentration
        intro hh'
        apply h; unfold DualPathDegree at hh'; unfold DualCycleDegree
        rcases hh' with h1 | h2
        · exact Or.inl ⟨by omega,by omega⟩
        · exact Or.inr (Or.inr ⟨by omega,by omega⟩)
    · rw [dual_cycle_slice_true]
      apply dual_path_concentration
      intro hh; apply h
      unfold DualPathDegree at hh; unfold DualCycleDegree
      rcases hh with h1 | h2
      · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
      · exact Or.inl ⟨by omega,by omega⟩

#print axioms uniform_dual_cycle_concentration
end Granular
