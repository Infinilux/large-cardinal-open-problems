import SumComparison

namespace BrouwerComparison

/-- Supremum of zero-or-one ordinals determined by the zero bits of u. -/
abbrev aCode (u : Conat) := BCode.L (fun n => bitCode (!(u.bits n)))
abbrev AO (u : Conat) := stdSup (aCode u)
abbrev aFamily (u : Conat) (n : ℕ) := stdSup (bitCode (!(u.bits n)))

def bitSupPoint (a : Bool) (h : a = true) : stdSup (bitCode a) :=
  h.symm ▸ (succTop emptyOrd)

theorem bitSup_true {a : Bool} (x : stdSup (bitCode a)) : a = true := by
  cases a
  · exact nomatch x
  · rfl

theorem bitSup_no_lt (a : Bool) (x y : stdSup (bitCode a)) :
    ¬ (stdSup (bitCode a)).lt x y := by
  cases a
  · exact nomatch x
  · cases x with
    | inl z => exact nomatch z
    | inr z => exact fun h => False.elim h

theorem a_nonempty_iff (u : Conat) : Nonempty (AO u) ↔ IsFinite u := by
  constructor
  · rintro ⟨x⟩
    obtain ⟨n,y,_⟩ := sup_joint (aFamily u) x
    have hy := bitSup_true y
    rw [bool_not_true] at hy
    exact finite_of_zero hy
  · rintro ⟨n⟩
    have hf : u.bits n.val = false :=
      (congrArg (fun v : Conat => v.bits n.val) n.2).symm.trans
        ((underline_false _ _).mpr (Nat.le_refl _))
    have ht : (!(u.bits n.val)) = true := (bool_not_true _).mpr hf
    exact ⟨supIn (aFamily u) n.val (bitSupPoint _ ht)⟩

theorem a_no_pred (u : Conat) (x y : AO u) : ¬ (AO u).lt x y := by
  intro h
  obtain ⟨i,z,hz⟩ := sup_joint (aFamily u) y
  rw [← hz] at h
  obtain ⟨w,hw,_⟩ := (supIn (aFamily u) i).initial z x h
  exact bitSup_no_lt _ _ _ hw

def cFamilyCodes (u : Conat) : ℕ → BCode
  | 0 => .S (aCode u)
  | 1 => numerals 2
  | _+2 => .Z

abbrev cCode (u : Conat) : BCode := .L (cFamilyCodes u)
abbrev CO (u : Conat) := stdSup (cCode u)
abbrev cFamily (u : Conat) (n : ℕ) := stdSup (cFamilyCodes u n)

def cTopA (u : Conat) : CO u := supIn (cFamily u) 0 (succTop (AO u))
def cTopOne (u : Conat) : CO u := supIn (cFamily u) 1 (succTop (succOrd emptyOrd))
def cLowOne (u : Conat) : CO u := supIn (cFamily u) 1 (.inl (.inr ()))

theorem cLowOne_lt (u : Conat) : (CO u).lt (cLowOne u) (cTopOne u) :=
  (supIn (cFamily u) 1).mono True.intro

theorem cLowOne_no_pred (u : Conat) (z : CO u) : ¬ (CO u).lt z (cLowOne u) := by
  intro h
  obtain ⟨x,hx,_⟩ := (supIn (cFamily u) 1).initial (.inl (.inr ())) z h
  cases x with
  | inl x =>
    cases x with
    | inl x => exact nomatch x
    | inr x => exact False.elim hx
  | inr x => exact False.elim hx

theorem cLiftA_no_pred (u : Conat) (a : AO u) (z : CO u) :
    ¬ (CO u).lt z (supIn (cFamily u) 0 (.inl a)) := by
  intro h
  obtain ⟨x,hx,_⟩ := (supIn (cFamily u) 0).initial (.inl a) z h
  cases x with
  | inl x => exact a_no_pred u x a hx
  | inr x => exact False.elim hx

theorem cPredA_low (u : Conat) {z : CO u} (h : (CO u).lt z (cTopA u)) :
    z = cLowOne u := by
  obtain ⟨x,hx,hxe⟩ := (supIn (cFamily u) 0).initial (succTop (AO u)) z h
  cases x with
  | inl a =>
    rw [← hxe]
    apply (CO u).ext
    intro q
    exact ⟨fun h => False.elim (cLiftA_no_pred u a q h),
      fun h => False.elim (cLowOne_no_pred u q h)⟩
  | inr x => exact False.elim hx

theorem cPredOne_low (u : Conat) {z : CO u} (h : (CO u).lt z (cTopOne u)) :
    z = cLowOne u := by
  obtain ⟨x,hx,hxe⟩ := (supIn (cFamily u) 1).initial (succTop (succOrd emptyOrd)) z h
  cases x with
  | inl a =>
    cases a with
    | inl a => exact nomatch a
    | inr a => cases a; exact hxe.symm
  | inr x => exact False.elim hx

theorem cTop_eq_iff (u : Conat) : cTopA u = cTopOne u ↔ IsFinite u := by
  constructor
  · intro he
    have h := cLowOne_lt u
    rw [← he] at h
    obtain ⟨x,hx,_⟩ := (supIn (cFamily u) 0).initial (succTop (AO u)) _ h
    cases x with
    | inl a => exact (a_nonempty_iff u).mp ⟨a⟩
    | inr x => exact False.elim hx
  · intro h
    obtain ⟨a⟩ := (a_nonempty_iff u).mpr h
    apply (CO u).ext
    intro z
    constructor
    · intro hz
      rw [cPredA_low u hz]
      exact cLowOne_lt u
    · intro hz
      rw [cPredOne_low u hz,← cPredA_low u
        ((supIn (cFamily u) 0).mono (x := .inl a) (y := succTop _) True.intro)]
      exact (supIn (cFamily u) 0).mono True.intro

/-- The source's discreteness premise, expressed by (propositionally) available
decidable equality for each actual standard interpretation. -/
theorem remark6_5 (h : ∀ b : BCode, Nonempty (DecidableEq (stdSup b).Carrier)) : LPO := by
  apply lpo_of_finite_cases
  intro u
  obtain ⟨d⟩ := h (cCode u)
  cases d (cTopA u) (cTopOne u) with
  | isTrue he => exact Or.inl ((cTop_eq_iff u).mp he)
  | isFalse hn => exact Or.inr fun hf => hn ((cTop_eq_iff u).mpr hf)

/-- Both comparisons in the paper's Question 6.18 imply the constructive taboo LPO. -/
theorem question6_18 :
    ((∀ b : BCode, Nonempty (Sim (stdSup b) (compactSup b))) → LPO) ∧
    ((∀ b : BCode, Nonempty (Sim (stdSum b) (compactSum b))) → LPO) :=
  ⟨question6_18_sup,question6_18_sum⟩

#print axioms question6_18
#print axioms remark6_5

end BrouwerComparison
