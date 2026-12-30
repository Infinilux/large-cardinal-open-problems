import DualCycle

namespace Granular
attribute [local instance] Classical.propDecidable

def snocBit {n : Nat} (s : Bits n) (b : Bool) : Bits (n+1) :=
  fun i => if h : i.val<n then s ⟨i.val,h⟩ else b

theorem snoc_cast {n : Nat} (s : Bits n) (b : Bool) (i : Fin n) :
    snocBit s b i.castSucc=s i := by simp [snocBit,i.isLt]

theorem snoc_last {n : Nat} (s : Bits n) (b : Bool) :
    snocBit s b (Fin.last n)=b := by simp [snocBit]

theorem strip_snoc {n : Nat} (s : Bits n) (b : Bool) : stripLast (snocBit s b)=s := by
  funext i; exact snoc_cast s b i

theorem snoc_strip {n : Nat} (s : Bits (n+1)) : snocBit (stripLast s) (s (Fin.last n))=s := by
  funext i
  unfold snocBit
  by_cases h : i.val<n
  · rw [dite_eq_left h]; rfl
  · rw [dite_eq_right h]
    have he : i=Fin.last n := Fin.ext (by have := i.isLt; change i.val=n; omega)
    rw [he]

def rotate {n : Nat} (s : Bits (n+1)) : Bits (n+1) :=
  snocBit (dropFirst s) (s (zeroIndex n))

def unrotate {n : Nat} (s : Bits (n+1)) : Bits (n+1) :=
  prependBit (s (Fin.last n)) (stripLast s)

theorem unrotate_rotate {n : Nat} (s : Bits (n+1)) : unrotate (rotate s)=s := by
  unfold unrotate rotate
  rw [snoc_last,strip_snoc,prepend_drop]

theorem rotate_unrotate {n : Nat} (s : Bits (n+1)) : rotate (unrotate s)=s := by
  unfold rotate unrotate
  rw [drop_prepend,prepend_zero,snoc_strip]

theorem strip_degree {n : Nat} (s : Bits (n+1)) :
    edgeDegree s=edgeDegree (stripLast s)+bitNat (s (Fin.last n)) := by
  have h1 : ∀ L : List (Fin n), onesOn s (L.map Fin.castSucc)=onesOn (stripLast s) L := by
    intro L; induction L with
    | nil => rfl
    | cons a L ih => simp only [List.map_cons,onesOn,stripLast,ih]
  have h2 : ∀ L M : List (Fin (n+1)), onesOn s (L++M)=onesOn s L+onesOn s M := by
    intro L M; induction L with
    | nil => simp [onesOn]
    | cons a L ih => simp only [List.cons_append,onesOn,ih]; omega
  conv => lhs; unfold edgeDegree; rw [List.finRange_succ_last,h2,h1]
  simp [onesOn,edgeDegree]

theorem unrotate_degree {n : Nat} (s : Bits (n+1)) : edgeDegree (unrotate s)=edgeDegree s := by
  unfold unrotate
  rw [prepend_degree,strip_degree s]
  omega

theorem rotate_degree {n : Nat} (s : Bits (n+1)) : edgeDegree (rotate s)=edgeDegree s := by
  have h := unrotate_degree (rotate s)
  rw [unrotate_rotate] at h
  exact h.symm

theorem strip_before_cast {n : Nat} (s : Bits (n+1)) (i : Fin n) :
    beforeCount s i.castSucc=beforeCount (stripLast s) i := by
  have aux : ∀ L : List (Fin n), countBeforeOn s i.castSucc (L.map Fin.castSucc++[Fin.last n])=
      countBeforeOn (stripLast s) i L := by
    intro L; induction L with
    | nil =>
      have hn : ¬Fin.last n<i.castSucc := by change ¬n<i.val; have := i.isLt; omega
      simp [countBeforeOn,hn]
    | cons a L ih =>
      simp only [List.map_cons,List.cons_append,countBeforeOn,stripLast,ih]
      have he : a.castSucc<i.castSucc ↔ a<i := Iff.rfl
      simp [he] <;> rfl
  unfold beforeCount
  rw [List.finRange_succ_last,aux]

theorem before_last_eq {n : Nat} (s : Bits (n+1)) :
    beforeCount s (Fin.last n)=edgeDegree (stripLast s) := by
  have aux : ∀ L : List (Fin n), countBeforeOn s (Fin.last n) (L.map Fin.castSucc++[Fin.last n])=
      onesOn (stripLast s) L := by
    intro L; induction L with
    | nil => simp [countBeforeOn,onesOn]
    | cons a L ih =>
      simp only [List.map_cons,List.cons_append,countBeforeOn,onesOn,stripLast,ih]
      have he : a.castSucc<Fin.last n := a.isLt
      simp [he,bitNat]
  unfold beforeCount edgeDegree
  rw [List.finRange_succ_last,aux]

theorem clear_strip_cast {n : Nat} (s : Bits (n+1)) (i : Fin n) :
    stripLast (clear s i.castSucc)=clear (stripLast s) i := by
  funext j
  unfold stripLast clear
  by_cases h : j=i
  · subst j; simp
  · have h' : j.castSucc≠i.castSucc := fun he => h (Fin.ext (congrArg (fun a : Fin (n+1) => a.val) he))
    simp [h,h']

theorem clear_strip_last {n : Nat} (s : Bits (n+1)) :
    stripLast (clear s (Fin.last n))=stripLast s := by
  funext i
  unfold stripLast
  exact clear_other _ (fun h => by have he := congrArg Fin.val h; change i.val=n at he; have := i.isLt; omega)

theorem clear_unrotate_cast {n : Nat} (s : Bits (n+1)) (i : Fin n) :
    unrotate (clear s i.castSucc)=clear (unrotate s) i.succ := by
  unfold unrotate
  have hn : Fin.last n≠i.castSucc := by intro h; have he := congrArg Fin.val h; change n=i.val at he; have := i.isLt; omega
  rw [clear_other _ hn,clear_strip_cast,clear_prepend_succ]

theorem clear_unrotate_last {n : Nat} (s : Bits (n+1)) (h : s (Fin.last n)=true) :
    unrotate (clear s (Fin.last n))=clear (unrotate s) (zeroIndex n) := by
  unfold unrotate
  rw [clear_same,clear_strip_last,h,clear_prepend_zero]

def rotateSign {n : Nat} (s : Bits (n+1)) : Nat :=
  bitNat (s (Fin.last n))*edgeDegree (stripLast s)

def rotatedP {n : Nat} (P : Bits (n+1)→Prop) (s : Bits (n+1)) : Prop := P (unrotate s)

def rotateVec {K : Type} [Coeff K] {n : Nat} (x : ModuleVec K (Bits (n+1))) :
    ModuleVec K (Bits (n+1)) := fun s => signAct (rotateSign s) (x (unrotate s))

theorem rotation_term_cast {K : Type} [Coeff K] {n : Nat} (P : Bits (n+1)→Prop)
    (x : ModuleVec K (Bits (n+1))) (s : Bits (n+1)) (i : Fin n) :
    term (rotatedP P) (rotateVec x) s i.castSucc=
      signAct (rotateSign s) (term P x (unrotate s) i.succ) := by
  unfold term rotatedP rotateVec
  rw [clear_unrotate_cast]
  have hbit : unrotate s i.succ=s i.castSucc := prepend_succ _ _ _
  rw [hbit]
  by_cases h : P (unrotate s) ∧ s i.castSucc=true ∧ P (clear (unrotate s) i.succ)
  · rw [ite_eq_left h,ite_eq_left h,sign_compose,sign_compose,strip_before_cast]
    have he : beforeCount (unrotate s) i.succ=bitNat (s (Fin.last n))+beforeCount (stripLast s) i :=
      before_prepend_succ _ _ _
    rw [he]
    have hn : Fin.last n≠i.castSucc := by intro h; have hh := congrArg Fin.val h; change n=i.val at hh; have := i.isLt; omega
    have hd := degree_clear (stripLast s) i h.2.1
    unfold rotateSign
    rw [clear_other _ hn,clear_strip_cast]
    by_cases hb : s (Fin.last n)=true
    · simp only [hb,bitNat,ite_true,Nat.one_mul]
      have hpar : (beforeCount (stripLast s) i+edgeDegree (clear (stripLast s) i))%2=
          (edgeDegree (stripLast s)+(1+beforeCount (stripLast s) i))%2 := by omega
      unfold signAct
      rw [hpar]
    · simp [bitNat,hb]
  · rw [ite_eq_right h,ite_eq_right h,sign_zero]

theorem rotation_term_last {K : Type} [Coeff K] {n : Nat} (P : Bits (n+1)→Prop)
    (x : ModuleVec K (Bits (n+1))) (s : Bits (n+1)) :
    term (rotatedP P) (rotateVec x) s (Fin.last n)=
      signAct (rotateSign s) (term P x (unrotate s) (zeroIndex n)) := by
  unfold term rotatedP rotateVec
  have he : unrotate s (zeroIndex n)=s (Fin.last n) := rfl
  rw [he]
  by_cases hs : s (Fin.last n)=true
  · rw [clear_unrotate_last s hs]
    by_cases h : P (unrotate s) ∧ s (Fin.last n)=true ∧ P (clear (unrotate s) (zeroIndex n))
    · rw [ite_eq_left h,ite_eq_left h,sign_compose,sign_compose,before_last_eq,before_zeroIndex]
      unfold rotateSign
      rw [clear_same,clear_strip_last,hs]
      simp [bitNat]
    · rw [ite_eq_right h,ite_eq_right h,sign_zero]
  · simp [hs,sign_zero]

theorem rotate_commutes {K : Type} [Coeff K] {n : Nat} (P : Bits (n+1)→Prop)
    (x : ModuleVec K (Bits (n+1))) :
    cubeD (rotatedP P) (rotateVec x)=rotateVec (cubeD P x) := by
  funext s
  change sumK (term (rotatedP P) (rotateVec x) s) (List.finRange (n+1)) = signAct (rotateSign s) (sumK (term P x (unrotate s)) (List.finRange (n+1)))
  have hsum : ∀ L M : List (Fin (n+1)),
      sumK (term (rotatedP P) (rotateVec x) s) (L++M)=
      sumK (term (rotatedP P) (rotateVec x) s) L+sumK (term (rotatedP P) (rotateVec x) s) M := by
    intro L M; induction L with
    | nil => simp [sumK,Coeff.zeroAdd]
    | cons a L ih => simp only [List.cons_append,sumK,ih,Coeff.assoc]
  conv => lhs; rw [List.finRange_succ_last,hsum,sumK_map]
  conv => rhs; rw [List.finRange_succ,sumK,sumK_map]
  have sign_add : ∀ a b : K, signAct (rotateSign s) (a+b)=signAct (rotateSign s) a+signAct (rotateSign s) b := by
    intro a b; unfold signAct; split; rfl; exact Coeff.negAdd a b
  rw [sign_add,sign_sum]
  simp only [sumK,Coeff.add_zero,rotation_term_last]
  rw [sumK_congr (g := fun i => signAct (rotateSign s) (term P x (unrotate s) i.succ)) _
    (fun i _ => rotation_term_cast P x s i)]
  exact Coeff.comm _ _

theorem rotate_supported {K : Type} [Coeff K] {n : Nat} {P : Bits (n+1)→Prop}
    {x : ModuleVec K (Bits (n+1))} (h : Supported P x) :
    Supported (rotatedP P) (rotateVec x) := by
  intro s hs; unfold rotateVec; rw [h _ hs,sign_zero]

theorem rotate_homogeneous {K : Type} [Coeff K] {n d : Nat} {x : ModuleVec K (Bits (n+1))}
    (h : Homogeneous d x) : Homogeneous d (rotateVec x) := by
  intro s hs; unfold rotateVec; rw [h _ (by rwa [unrotate_degree]),sign_zero]

def inverseRotateVec {K : Type} [Coeff K] {n : Nat} (x : ModuleVec K (Bits (n+1))) :
    ModuleVec K (Bits (n+1)) := fun s => signAct (rotateSign (rotate s)) (x (rotate s))

theorem inverse_rotate {K : Type} [Coeff K] {n : Nat} (x : ModuleVec K (Bits (n+1))) :
    inverseRotateVec (rotateVec x)=x := by
  funext s; simp only [inverseRotateVec,rotateVec,unrotate_rotate,sign_invol]

theorem rotate_inverse {K : Type} [Coeff K] {n : Nat} (x : ModuleVec K (Bits (n+1))) :
    rotateVec (inverseRotateVec x)=x := by
  funext s; simp only [inverseRotateVec,rotateVec,rotate_unrotate,sign_invol]

theorem rotate_inj {K : Type} [Coeff K] {n : Nat} {x y : ModuleVec K (Bits (n+1))}
    (h : rotateVec x=rotateVec y) : x=y := by
  have he := congrArg inverseRotateVec h
  rwa [inverse_rotate,inverse_rotate] at he

theorem rotate_zero {K : Type} [Coeff K] {n : Nat} :
    rotateVec (vzero : ModuleVec K (Bits (n+1)))=vzero := by
  funext s; exact sign_zero _

theorem inverse_rotate_supported {K : Type} [Coeff K] {n : Nat} {P : Bits (n+1)→Prop}
    {x : ModuleVec K (Bits (n+1))} (h : Supported (rotatedP P) x) : Supported P (inverseRotateVec x) := by
  intro s hs
  unfold inverseRotateVec
  rw [h _ (by unfold rotatedP; rwa [unrotate_rotate]),sign_zero]

theorem inverse_rotate_grade {K : Type} [Coeff K] {n d : Nat} {x : ModuleVec K (Bits (n+1))}
    (h : Homogeneous d x) : Homogeneous d (inverseRotateVec x) := by
  intro s hs; unfold inverseRotateVec; rw [h _ (by rwa [rotate_degree]),sign_zero]

theorem rotation_vanishing {K : Type} [Coeff K] {n d : Nat} (P : Bits (n+1)→Prop) :
    @Vanishes K _ (n+1) P d ↔ @Vanishes K _ (n+1) (rotatedP P) d := by
  constructor
  · intro h x hx hg hc
    have hcyc : cubeD P (inverseRotateVec x)=vzero := by
      apply rotate_inj
      rw [←rotate_commutes,rotate_inverse,hc,rotate_zero]
    obtain ⟨z,hz,hd⟩ := h _ (inverse_rotate_supported hx) (inverse_rotate_grade hg) hcyc
    exact ⟨rotateVec z,rotate_supported hz,by rw [rotate_commutes,hd,rotate_inverse]⟩
  · intro h x hx hg hc
    have hh : cubeD (rotatedP P) (rotateVec x)=vzero := by rw [rotate_commutes,hc,rotate_zero]
    obtain ⟨z,hz,hd⟩ := h _ (rotate_supported hx) (rotate_homogeneous hg) hh
    exact ⟨inverseRotateVec z,inverse_rotate_supported hz,rotate_inj (by rw [←rotate_commutes,rotate_inverse,hd])⟩

#print axioms rotation_vanishing
end Granular
