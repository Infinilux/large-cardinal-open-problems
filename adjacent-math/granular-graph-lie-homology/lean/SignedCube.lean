import AdditiveCancellation

namespace Granular

attribute [local instance] Classical.propDecidable

def sumK {K X : Type} [Coeff K] (f : X → K) : List X → K
  | [] => 0
  | a::L => f a+sumK f L

theorem sumK_congr {K X : Type} [Coeff K] {f g : X → K} (L : List X)
    (h : ∀ a∈L, f a=g a) : sumK f L=sumK g L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [sumK,h a (by simp),ih (fun x hx => h x (by simp [hx]))]

theorem sumK_zero {K X : Type} [Coeff K] (L : List X) :
    sumK (fun _ => (0:K)) L=0 := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [sumK,ih,Coeff.zeroAdd]

theorem sumK_add {K X : Type} [Coeff K] (f g : X → K) (L : List X) :
    sumK (fun a => f a+g a) L=sumK f L+sumK g L := by
  induction L with
  | nil => simp [sumK,Coeff.zeroAdd]
  | cons a L ih =>
    simp only [sumK,ih]
    ac_rfl

theorem sumK_neg {K X : Type} [Coeff K] (f : X → K) (L : List X) :
    sumK (fun a => -f a) L=-(sumK f L) := by
  induction L with
  | nil => simp [sumK,Coeff.negZero]
  | cons a L ih => simp only [sumK,ih,Coeff.negAdd]

theorem sumK_sub {K X : Type} [Coeff K] (f g : X → K) (L : List X) :
    sumK (fun a => Coeff.minus (f a) (g a)) L=Coeff.minus (sumK f L) (sumK g L) := by
  unfold Coeff.minus
  rw [sumK_add,sumK_neg]

theorem sumK_skew {K X : Type} [Coeff K] (L : List X) (F : X → X → K)
    (hzero : ∀ a∈L, F a a=0) (hskew : ∀ a∈L, ∀ b∈L, F a b=-(F b a)) :
    sumK (fun a => sumK (F a) L) L=0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have h := ih (fun b hb => hzero b (by simp [hb]))
      (fun b hb c hc => hskew b (by simp [hb]) c (by simp [hc]))
    simp only [sumK]
    rw [hzero a (by simp),Coeff.zeroAdd,sumK_add,h,Coeff.add_zero]
    have hin := sumK_congr (f := fun b => F a b) (g := fun b => -(F b a)) L
        (fun b hb => hskew a (by simp) b (by simp [hb]))
    rw [hin,sumK_neg,Coeff.comm,Coeff.addNeg]

def signAct {K : Type} [Coeff K] (p : Nat) (x : K) : K := if p%2=0 then x else -x

theorem sign_zero {K : Type} [Coeff K] (p : Nat) : signAct p (0:K)=0 := by
  unfold signAct; split; rfl; exact Coeff.negZero

theorem sign_sub {K : Type} [Coeff K] (p : Nat) (x y : K) :
    signAct p (Coeff.minus x y)=Coeff.minus (signAct p x) (signAct p y) := by
  unfold signAct
  split
  · rfl
  · simp [Coeff.minus,Coeff.negAdd,Coeff.negNeg]

theorem sign_sum {K X : Type} [Coeff K] (p : Nat) (f : X → K) (L : List X) :
    signAct p (sumK f L)=sumK (fun x => signAct p (f x)) L := by
  unfold signAct
  split
  · rfl
  · exact (sumK_neg f L).symm

theorem sign_compose {K : Type} [Coeff K] (p q : Nat) (x : K) :
    signAct p (signAct q x)=signAct (p+q) x := by
  unfold signAct
  by_cases hp : p%2=0 <;> by_cases hq : q%2=0
  · have h : (p+q)%2=0 := by omega
    simp [hp,hq,h]
  · have h : (p+q)%2≠0 := by omega
    simp [hp,hq,h]
  · have h : (p+q)%2≠0 := by omega
    simp [hp,hq,h]
  · have h : (p+q)%2=0 := by omega
    simp [hp,hq,h,Coeff.negNeg]

theorem sign_flip {K : Type} [Coeff K] (p : Nat) (x : K) :
    signAct (p+1) x=-(signAct p x) := by
  unfold signAct
  by_cases h : p%2=0
  · have h' : (p+1)%2≠0 := by omega
    simp [h,h']
  · have h' : (p+1)%2=0 := by omega
    simp [h,h',Coeff.negNeg]

abbrev Bits (n : Nat) := Fin n → Bool

def clear {n : Nat} (s : Bits n) (i : Fin n) : Bits n :=
  fun j => if j=i then false else s j

theorem clear_same {n : Nat} (s : Bits n) (i : Fin n) : clear s i i=false := by simp [clear]
theorem clear_other {n : Nat} (s : Bits n) {i j : Fin n} (h : j≠i) :
    clear s i j=s j := by simp [clear,h]

theorem clear_swap {n : Nat} (s : Bits n) (i j : Fin n) :
    clear (clear s i) j=clear (clear s j) i := by
  funext a
  unfold clear
  by_cases h1 : a=i <;> by_cases h2 : a=j <;> simp [h1,h2]

def countBeforeOn {n : Nat} (s : Bits n) (j : Fin n) : List (Fin n) → Nat
  | [] => 0
  | i::L => (if i<j ∧ s i=true then 1 else 0)+countBeforeOn s j L

def beforeCount {n : Nat} (s : Bits n) (j : Fin n) : Nat :=
  countBeforeOn s j (List.finRange n)

theorem count_clear_missing {n : Nat} (s : Bits n) (i j : Fin n) (L : List (Fin n))
    (h : i∉L) : countBeforeOn (clear s i) j L=countBeforeOn s j L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have h' : a≠i := fun he => h (List.mem_cons.mpr (Or.inl he.symm))
    simp only [countBeforeOn,clear_other s h',ih (fun e => h (List.mem_cons.mpr (Or.inr e)))]

theorem count_clear_present {n : Nat} (s : Bits n) (i j : Fin n) (L : List (Fin n))
    (hL : L.Nodup) (hm : i∈L) (hi : s i=true) :
    countBeforeOn s j L=countBeforeOn (clear s i) j L+(if i<j then 1 else 0) := by
  induction L with
  | nil => simp at hm
  | cons a L ih =>
    obtain ⟨ha,hL'⟩ := List.nodup_cons.mp hL
    rcases List.mem_cons.mp hm with he | hm
    · subst a
      rw [countBeforeOn,countBeforeOn,clear_same, count_clear_missing s i j L ha]
      simp [hi]
      omega
    · have hne : a≠i := fun he => ha (he.symm ▸ hm)
      simp only [countBeforeOn,clear_other s hne,ih hL' hm]
      omega

theorem before_clear {n : Nat} (s : Bits n) (i j : Fin n) (hi : s i=true) :
    beforeCount s j=beforeCount (clear s i) j+(if i<j then 1 else 0) :=
  count_clear_present s i j _ (List.nodup_finRange n) (List.mem_finRange i) hi

theorem sign_pair_skew {K : Type} [Coeff K] {n : Nat} (s : Bits n) {i j : Fin n}
    (hi : s i=true) (hj : s j=true) (hne : i≠j) (x : K) :
    signAct (beforeCount s i) (signAct (beforeCount (clear s i) j) x) =
    -(signAct (beforeCount s j) (signAct (beforeCount (clear s j) i) x)) := by
  rw [sign_compose,sign_compose]
  have h1 := before_clear s i j hi
  have h2 := before_clear s j i hj
  rcases Fin.lt_or_lt_of_ne hne with hij | hji
  · rw [ite_eq_left hij] at h1
    rw [ite_eq_right (by omega : ¬j<i)] at h2
    have he : beforeCount s j+beforeCount (clear s j) i =
        (beforeCount s i+beforeCount (clear s i) j)+1 := by omega
    rw [he,sign_flip,Coeff.negNeg]
  · rw [ite_eq_left hji] at h2
    rw [ite_eq_right (by omega : ¬i<j)] at h1
    have he : beforeCount s i+beforeCount (clear s i) j =
        (beforeCount s j+beforeCount (clear s j) i)+1 := by omega
    rw [he,sign_flip]

-- Admissibility needs only this two-dimensional interval-convexity.
-- In a cycle weight complex, each incident-edge sum lies in an interval.
def CubeConvex {n : Nat} (P : Bits n → Prop) : Prop :=
  ∀ s i j, i≠j → s i=true → s j=true →
    P s → P (clear (clear s i) j) → P (clear s i) ∧ P (clear s j)

noncomputable def term {K : Type} [Coeff K] {n : Nat} (P : Bits n → Prop)
    (x : ModuleVec K (Bits n)) (s : Bits n) (i : Fin n) : K := by
  classical
  exact if P s ∧ s i=true ∧ P (clear s i) then
    signAct (beforeCount s i) (x (clear s i)) else 0

noncomputable def cubeD {K : Type} [Coeff K] {n : Nat} (P : Bits n → Prop)
    (x : ModuleVec K (Bits n)) : ModuleVec K (Bits n) :=
  fun s => sumK (term P x s) (List.finRange n)

theorem term_sub {K : Type} [Coeff K] {n : Nat} (P : Bits n → Prop)
    (x y : ModuleVec K (Bits n)) (s : Bits n) (i : Fin n) :
    term P (vsub x y) s i=Coeff.minus (term P x s i) (term P y s i) := by
  classical
  unfold term
  split
  · exact sign_sub _ _ _
  · exact (Coeff.minus_self (0:K)).symm

noncomputable def cubeLinear {K : Type} [Coeff K] {n : Nat} (P : Bits n → Prop) :
    MapLin K (Bits n) (Bits n) where
  toFun := cubeD P
  mapZero := by
    funext s
    unfold cubeD
    rw [sumK_congr _ _ (g := fun _ => (0:K))]
    · exact sumK_zero _
    · intro i hi; unfold term; split; exact sign_zero _; rfl
  mapSub := by
    intro x y
    funext s; unfold cubeD vsub
    rw [sumK_congr _ _ (g := fun i => Coeff.minus (term P x s i) (term P y s i))]
    · exact sumK_sub _ _ _
    · intro i hi; exact term_sub _ _ _ _ _

noncomputable def pairTerm {K : Type} [Coeff K] {n : Nat} (P : Bits n → Prop)
    (x : ModuleVec K (Bits n)) (s : Bits n) (i j : Fin n) : K := by
  classical
  exact if P s ∧ s i=true ∧ P (clear s i) then
    signAct (beforeCount s i) (term P x (clear s i) j) else 0

theorem pair_diag {K : Type} [Coeff K] {n : Nat} (P : Bits n → Prop)
    (x : ModuleVec K (Bits n)) (s : Bits n) (i : Fin n) : pairTerm P x s i i=0 := by
  classical
  unfold pairTerm term
  simp [clear_same,sign_zero]

theorem pair_formula {K : Type} [Coeff K] {n : Nat} {P : Bits n → Prop}
    (hc : CubeConvex P) (x : ModuleVec K (Bits n)) (s : Bits n) {i j : Fin n}
    (hne : i≠j) :
    pairTerm P x s i j =
      if P s ∧ s i=true ∧ s j=true ∧ P (clear (clear s i) j) then
        signAct (beforeCount s i) (signAct (beforeCount (clear s i) j)
          (x (clear (clear s i) j))) else 0 := by
  classical
  unfold pairTerm term
  rw [clear_other s (Ne.symm hne)]
  by_cases h : P s ∧ s i=true ∧ s j=true ∧ P (clear (clear s i) j)
  · have hi := (hc s i j hne h.2.1 h.2.2.1 h.1 h.2.2.2).1
    simp [h,hi]
  · rw [ite_eq_right h]
    split
    · rename_i hi
      split
      · rename_i hj
        exact False.elim (h ⟨hi.1,hi.2.1,hj.2.1,hj.2.2⟩)
      · exact sign_zero _
    · rfl

theorem pair_skew {K : Type} [Coeff K] {n : Nat} {P : Bits n → Prop}
    (hc : CubeConvex P) (x : ModuleVec K (Bits n)) (s : Bits n) (i j : Fin n) :
    pairTerm P x s i j=-(pairTerm P x s j i) := by
  classical
  by_cases he : i=j
  · subst j; simp [pair_diag,Coeff.negZero]
  · rw [pair_formula hc x s he,pair_formula hc x s (Ne.symm he)]
    by_cases h : P s ∧ s i=true ∧ s j=true ∧ P (clear (clear s i) j)
    · have h' : P s ∧ s j=true ∧ s i=true ∧ P (clear (clear s j) i) :=
        ⟨h.1,h.2.2.1,h.2.1,clear_swap s i j ▸ h.2.2.2⟩
      rw [ite_eq_left h,ite_eq_left h',←clear_swap s i j]
      exact sign_pair_skew s h.2.1 h.2.2.1 he _
    · have h' : ¬(P s ∧ s j=true ∧ s i=true ∧ P (clear (clear s j) i)) :=
        fun hh => h ⟨hh.1,hh.2.2.1,hh.2.1,(clear_swap s j i) ▸ hh.2.2.2⟩
      rw [ite_eq_right h,ite_eq_right h',Coeff.negZero]

theorem cube_square {K : Type} [Coeff K] {n : Nat} {P : Bits n → Prop}
    (hc : CubeConvex P) (x : ModuleVec K (Bits n)) :
    cubeD P (cubeD P x)=vzero := by
  classical
  funext s
  unfold cubeD
  rw [sumK_congr _ _ (g := fun i => sumK (pairTerm P x s i) (List.finRange n))]
  · exact sumK_skew _ _ (fun i _ => pair_diag P x s i) (fun i _ j _ => pair_skew hc x s i j)
  · intro i hi
    unfold term pairTerm
    split
    · rw [sign_sum]
      rfl
    · rw [sumK_zero]

noncomputable def cubeDiff {K : Type} [Coeff K] {n : Nat} (P : Bits n → Prop)
    (hc : CubeConvex P) : Diff K (Bits n) where
  d := cubeLinear P
  square := cube_square hc

#print axioms cube_square
end Granular
