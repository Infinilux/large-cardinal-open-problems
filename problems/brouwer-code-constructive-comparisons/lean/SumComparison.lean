import StandardOmega

namespace BrouwerComparison

def bitCode : Bool → BCode
  | false => .Z
  | true => .S .Z

def bitPoint (a : Bool) (h : a = true) : stdSum (bitCode a) := h.symm ▸ (succTop emptyOrd)

theorem point_bit_true {a : Bool} (x : stdSum (bitCode a)) : a = true := by
  cases a
  · exact nomatch x
  · rfl

theorem bit_no_lt (a : Bool) (x y : stdSum (bitCode a)) : ¬ (stdSum (bitCode a)).lt x y := by
  cases a
  · exact nomatch x
  · cases x with
    | inl z => exact nomatch z
    | inr z => exact fun h => False.elim h

theorem bit_subsingleton (a : Bool) (x y : stdSum (bitCode a)) : x = y := by
  cases a
  · exact nomatch x
  · cases x with
    | inl z => exact nomatch z
    | inr z =>
      cases y with
      | inl y => exact nomatch y
      | inr y => cases z; cases y; rfl

abbrev dCode (u : Conat) : BCode := .L (fun n => bitCode (u.bits n))
abbrev dOrd (u : Conat) := stdSum (dCode u)

def dPoint (u : Conat) (i : ℕ) (h : u.bits i = true) : dOrd u :=
  ⟨i,bitPoint _ h⟩

theorem dIndex_true {u : Conat} (x : dOrd u) : u.bits x.1 = true :=
  point_bit_true x.2

theorem dLt_iff {u : Conat} {x y : dOrd u} : (dOrd u).lt x y ↔ x.1 < y.1 := by
  constructor
  · intro h
    rcases x with ⟨i,x⟩
    rcases y with ⟨j,y⟩
    rcases h with h | ⟨he,h⟩
    · exact h
    · cases he
      exact False.elim (bit_no_lt _ _ _ h)
  · exact Or.inl

def dToFin {u : Conat} (n : FiniteFiber u) : SimOnto (dOrd u) (finOrd n.val) := by
  let f (x : dOrd u) : Fin n.val := ⟨x.1, by
    apply (underline_true n.val x.1).mp
    exact (congrArg (fun v : Conat => v.bits x.1) n.2).trans (dIndex_true x)⟩
  let hf : Sim (dOrd u) (finOrd n.val) :=
    ⟨f, fun h => dLt_iff.mp h, by
      intro x y h
      have hy : u.bits y.val = true := (congrArg (fun v : Conat => v.bits y.val) n.2).symm.trans ((underline_true _ _).mpr y.isLt)
      exact ⟨dPoint u y.val hy,Or.inl h,Fin.ext rfl⟩⟩
  exact ⟨hf,fun y => by
    have hy : u.bits y.val = true := (congrArg (fun v : Conat => v.bits y.val) n.2).symm.trans ((underline_true _ _).mpr y.isLt)
    exact ⟨dPoint u y.val hy,Fin.ext rfl⟩⟩

abbrev innerCode (u : Conat) := BCode.S (.S (dCode u))

def outerCodes (u : Conat) : ℕ → BCode
  | 0 => .L (fun _ => .Z)
  | 1 => innerCode u
  | _+2 => .Z

abbrev bCode (u : Conat) := BCode.L (outerCodes u)

abbrev stdB (u : Conat) := stdSum (bCode u)
abbrev compB (u : Conat) := compactSum (bCode u)

def xPoint (u : Conat) : stdB u := ⟨(1 : ℕ), .inl (.inr ())⟩
def yPoint (u : Conat) : stdB u := ⟨(1 : ℕ), .inr ()⟩

theorem xy_order (u : Conat) : (stdB u).lt (xPoint u) (yPoint u) :=
  Or.inr ⟨rfl,True.intro⟩

def oldPoint (u : Conat) (i : ℕ) (h : u.bits i = true) : stdB u :=
  ⟨(1 : ℕ),.inl (.inl (dPoint u i h))⟩

theorem old_lt_x (u : Conat) (i : ℕ) (h : u.bits i = true) :
    (stdB u).lt (oldPoint u i h) (xPoint u) :=
  Or.inr ⟨rfl,True.intro⟩

theorem old_lt_old (u : Conat) {i j : ℕ} (hi : u.bits i = true) (hj : u.bits j = true)
    (h : i < j) : (stdB u).lt (oldPoint u i hi) (oldPoint u j hj) :=
  Or.inr ⟨rfl,Or.inl h⟩

theorem only_main_index (u : Conat) (x : stdB u) : x.1 = (1 : ℕ) := by
  rcases x with ⟨i,x⟩
  cases i with
  | zero =>
    rcases x with ⟨j,z⟩
    exact nomatch z
  | succ i =>
    cases i with
    | zero => rfl
    | succ i => exact nomatch x

def getMain (u : Conat) (x : stdB u) : stdSum (innerCode u) :=
  Eq.mp (congrArg (fun n : ℕ => (stdSum (outerCodes u n)).Carrier) (only_main_index u x)) x.2

theorem getMain_mk (u : Conat) (p : stdSum (innerCode u)) :
    getMain u ⟨(1 : ℕ),p⟩ = p := rfl

theorem restoreMain (u : Conat) (x : stdB u) : (⟨(1 : ℕ),getMain u x⟩ : stdB u) = x := by
  rcases x with ⟨i,x⟩
  have he := only_main_index u ⟨i,x⟩
  change i = (1 : ℕ) at he
  cases he
  rfl

def outerToMain (u : Conat) : SimOnto (stdB u) (stdSum (innerCode u)) := by
  have hmono {x y : stdB u} (h : (stdB u).lt x y) :
      (stdSum (innerCode u)).lt (getMain u x) (getMain u y) := by
    rw [← restoreMain u x,← restoreMain u y] at h
    rcases h with h | ⟨_,h⟩
    · exact False.elim (Nat.lt_irrefl _ h)
    · exact h
  let f : Sim (stdB u) (stdSum (innerCode u)) :=
    ⟨getMain u,hmono,fun x z h => ⟨⟨(1 : ℕ),z⟩,by
      rw [← restoreMain u x]; exact Or.inr ⟨rfl,h⟩,rfl⟩⟩
  exact ⟨f,fun z => ⟨⟨(1 : ℕ),z⟩,rfl⟩⟩

def mainToFin {u : Conat} (n : FiniteFiber u) :
    SimOnto (stdSum (innerCode u)) (finOrd (n.val+2)) :=
  composeOnto ⟨succToFin (n.val+1),succToFin_surj _⟩
    (succOnto (composeOnto ⟨succToFin n.val,succToFin_surj _⟩ (succOnto (dToFin n))))

def finToCon (n : ℕ) : Sim (finOrd n) conOrd where
  toFun x := underline x.val
  mono h := ⟨_,rfl,(underline_true _ _).mpr h⟩
  initial x z h := by
    obtain ⟨m,rfl,hm⟩ := h
    have hmx := (underline_true _ _).mp hm
    exact ⟨⟨m,Nat.lt_trans hmx x.isLt⟩,hmx,rfl⟩

/-- The first compact outer block is a conatural-indexed sum of singleton fibers. -/
abbrev firstCode : BCode := .L (fun _ => .Z)
abbrev firstOrd := compactSum firstCode

def firstInnerPoint (v : Conat) : firstOrd := ⟨v,fun _ => ⟨0,by decide⟩⟩

theorem firstInner_eq (z : firstOrd) : z = firstInnerPoint z.1 := by
  rcases z with ⟨v,p⟩
  apply congrArg (Sigma.mk v)
  funext n
  apply Fin.ext
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (p n).isLt)

theorem firstInner_no_same (v : Conat)
    (x y : extendOrd (fun _ => finOrd 1) v) : ¬ (extendOrd (fun _ => finOrd 1) v).lt x y := by
  rintro ⟨n,h⟩
  change (x n).val < (y n).val at h
  exact Nat.not_lt_zero (x n).val (by
    have hy := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (y n).isLt)
    rwa [hy] at h)

def conToFirstInner : Sim conOrd firstOrd where
  toFun := firstInnerPoint
  mono := Or.inl
  initial x z h := by
    rcases z with ⟨v,p⟩
    rcases h with h | ⟨he,h⟩
    · exact ⟨v,h,(firstInner_eq ⟨v,p⟩).symm⟩
    · cases he
      exact False.elim (firstInner_no_same _ _ _ h)

theorem conToFirstInner_surj : Function.Surjective conToFirstInner :=
  fun x => ⟨x.1,(firstInner_eq x).symm⟩

abbrev outerFamily (u : Conat) (v : Conat) :=
  extendOrd (fun n => compactSum (outerCodes u n)) v

def outerFamilyPoint (u : Conat) (v : Conat) : outerFamily u v :=
  fun n => (compactSumPointed (outerCodes u n.val)).point

theorem noPredZero (v : Conat) : ¬ conLt v (underline 0) := by
  rintro ⟨n,_,hn⟩
  exact Nat.not_lt_zero _ ((underline_true 0 n).mp hn)

abbrev outerZeroIn (u : Conat) : Sim (outerFamily u (underline 0)) (compB u) :=
  firstIn conOrd (outerFamily u) (Or.inr fun v => ⟨outerFamilyPoint u v⟩)
    (underline 0) noPredZero

def firstBlock (u : Conat) : Sim conOrd (compB u) :=
  (outerZeroIn u).comp ((finiteToExtend (fun n => compactSum (outerCodes u n)) 0).comp conToFirstInner)

theorem firstBlock_index (u : Conat) (v : Conat) : (firstBlock u v).1 = underline 0 := rfl

theorem firstBlock_cover (u : Conat) (z : compB u) (h : z.1 = underline 0) :
    ∃ v, firstBlock u v = z := by
  rcases z with ⟨w,z⟩
  change w = underline 0 at h
  cases h
  obtain ⟨y,hy⟩ := finiteToExtend_surj (fun n => compactSum (outerCodes u n)) 0 z
  obtain ⟨v,hv⟩ := conToFirstInner_surj y
  refine ⟨v,?_⟩
  change (⟨underline 0,(finiteToExtend (fun n => compactSum (outerCodes u n)) 0)
    (conToFirstInner v)⟩ : compB u) = ⟨underline 0,z⟩
  rw [hv,hy]

theorem finite_when_first (u : Conat) (f : Sim (stdB u) (compB u))
    (h : (f (yPoint u)).1 = underline 0) : IsFinite u := by
  obtain ⟨v,hv⟩ := firstBlock_cover u (f (yPoint u)) h
  have hxy := f.mono (xy_order u)
  rw [← hv] at hxy
  obtain ⟨w,hw,hwe⟩ := (firstBlock u).initial v _ hxy
  obtain ⟨m,hm,ht⟩ := hw
  have hxm : f (xPoint u) = firstBlock u (underline m) := hwe.symm.trans (congrArg (firstBlock u).toFun hm)
  have lift_old (k : ℕ) (hk : u.bits k = true) :
      ∃ l < m, f (oldPoint u k hk) = firstBlock u (underline l) := by
    have hh := f.mono (old_lt_x u k hk)
    rw [hxm] at hh
    obtain ⟨z,hz,hze⟩ := (firstBlock u).initial (underline m) _ hh
    obtain ⟨l,hl,hlt⟩ := hz
    exact ⟨l,(underline_true m l).mp hlt,hze.symm.trans (congrArg (firstBlock u).toFun hl)⟩
  have bound (k : ℕ) (hk : u.bits k = true) (l : ℕ)
      (hl : f (oldPoint u k hk) = firstBlock u (underline l)) : k ≤ l := by
    induction k generalizing l with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' := u.decreasing (Nat.le_succ k) hk
      obtain ⟨j,hj,hje⟩ := lift_old k hk'
      have hh := f.mono (old_lt_old u hk' hk (Nat.lt_succ_self k))
      rw [hje,hl] at hh
      have hjl := (firstBlock u).reflect hh
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih hk' j hje)
        ((underline_true l j).mp ((conLt_under _ _).mp hjl)))
  have hz : u.bits m = false := by
    cases hmb : u.bits m
    · rfl
    · obtain ⟨l,hl,he⟩ := lift_old m hmb
      exact False.elim (Nat.not_lt_of_ge (bound m hmb l he) hl)
  exact finite_of_zero hz

theorem not_finite_when_not_first (u : Conat) (f : Sim (stdB u) (compB u))
    (h : (f (yPoint u)).1 ≠ underline 0) : ¬ IsFinite u := by
  rintro ⟨n⟩
  let g := (firstBlock u).comp ((finToCon (n.val+2)).comp
    ((mainToFin n).1.comp (outerToMain u).1))
  have he := Sim.eq_point f g (yPoint u)
  exact h (congrArg Sigma.fst he)

theorem question6_18_sum
    (h : ∀ b : BCode, Nonempty (Sim (stdSum b) (compactSum b))) : LPO := by
  apply lpo_of_finite_cases
  intro u
  obtain ⟨f⟩ := h (bCode u)
  cases hb : (f (yPoint u)).1.bits 0
  · exact Or.inl (finite_when_first u f ((zero_index_iff _).mp hb))
  · exact Or.inr (not_finite_when_not_first u f (fun hz =>
      Bool.noConfusion (hb.symm.trans ((zero_index_iff _).mpr hz))))

#print axioms question6_18_sum

end BrouwerComparison
