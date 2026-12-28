import BrouwerInterpretations

namespace BrouwerComparison

/-- The ordinal rank of a point in a family of finite ordinal segments. -/
structure NatRank {I : Type} (A : I → COrd) where
  rank : Raw I A → ℕ
  increasing : ∀ {x y}, rawLt A x y → rank x < rank y
  complete : ∀ x n, n < rank x → ∃ y, rawLt A y x ∧ rank y = n

theorem NatRank.correct {I : Type} {A : I → COrd} (r : NatRank A) (x y : Raw I A) :
    sameRank A x y ↔ r.rank x = r.rank y := by
  induction x using (rawLt_wf A).induction generalizing y with
  | h x ih =>
    constructor
    · intro h
      have hh := (sameRank_unfold A x y).mp h
      rcases Nat.lt_trichotomy (r.rank x) (r.rank y) with hl | he | hg
      · obtain ⟨v,hv,hvr⟩ := r.complete y (r.rank x) hl
        obtain ⟨u,hu,huv⟩ := hh.2 v hv
        have hux := r.increasing hu
        rw [(ih u hu v).mp huv,hvr] at hux
        exact False.elim (Nat.lt_irrefl _ hux)
      · exact he
      · obtain ⟨u,hu,hur⟩ := r.complete x (r.rank y) hg
        obtain ⟨v,hv,huv⟩ := hh.1 u hu
        have hvy := r.increasing hv
        rw [← (ih u hu v).mp huv,hur] at hvy
        exact False.elim (Nat.lt_irrefl _ hvy)
    · intro he
      apply (sameRank_unfold A x y).mpr
      constructor
      · intro u hu
        have hur : r.rank u < r.rank y := he ▸ r.increasing hu
        obtain ⟨v,hv,hve⟩ := r.complete y (r.rank u) hur
        exact ⟨v,hv,(ih u hu v).mpr hve.symm⟩
      · intro v hv
        have hvr : r.rank v < r.rank x := he.symm ▸ r.increasing hv
        obtain ⟨u,hu,hue⟩ := r.complete x (r.rank v) hvr
        exact ⟨u,hu,(ih u hu v).mpr hue⟩

def natToSup {I : Type} {A : I → COrd} (r : NatRank A)
    (select : ℕ → Raw I A) (hs : ∀ n, r.rank (select n) = n) : Sim natOrd (supOrd A) where
  toFun n := Quotient.mk _ (select n)
  mono := by
    intro m n h
    have hh : Nat.lt m (r.rank (select n)) := by rw [hs n]; exact h
    obtain ⟨u,hu,he⟩ := r.complete (select n) m hh
    exact ⟨u,hu,(r.correct _ _).mpr ((hs m).trans he.symm)⟩
  initial n z h := by
    induction z using Quotient.inductionOn with
    | h z =>
      obtain ⟨u,hu,he⟩ := h
      have hh := r.increasing hu
      have hu' := (r.correct z u).mp he
      rw [← hu',hs n] at hh
      exact ⟨r.rank z,hh,Quotient.sound ((r.correct _ _).mpr (hs _))⟩

theorem natToSup_surj {I : Type} {A : I → COrd} (r : NatRank A)
    (select : ℕ → Raw I A) (hs : ∀ n, r.rank (select n) = n) :
    Function.Surjective (natToSup r select hs) := by
  intro z
  induction z using Quotient.inductionOn with
  | h z => exact ⟨r.rank z,Quotient.sound ((r.correct _ _).mpr (hs _))⟩

abbrev stdFamily (n : ℕ) := stdSup (numerals (n+1))

def stdRawRank : NatRank stdFamily where
  rank x := ((stdNumeralToFin (x.1+1)).1 x.2).val
  increasing := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨he,h⟩
    cases he
    exact (stdNumeralToFin (i+1)).1.mono h
  complete := by
    rintro ⟨i,x⟩ n h
    let f := (stdNumeralToFin (i+1))
    have hni : n < i+1 := Nat.lt_trans h (f.1 x).isLt
    obtain ⟨y,hy⟩ := f.2 ⟨n,hni⟩
    have hylt : (stdFamily i).lt y x := f.1.reflect (by
      change (f.1 y).val < (f.1 x).val
      rw [hy]; exact h)
    exact ⟨⟨i,y⟩,⟨rfl,hylt⟩,congrArg Fin.val hy⟩

def stdSelect (n : ℕ) : Raw ℕ stdFamily :=
  ⟨n,(finToStdNumeral (n+1)).1 ⟨n,Nat.lt_succ_self _⟩⟩

theorem stdSelect_rank (n : ℕ) : stdRawRank.rank (stdSelect n) = n := by
  let x : finOrd (n+1) := ⟨n,Nat.lt_succ_self _⟩
  have he := Sim.eq_point
    ((stdNumeralToFin (n+1)).1.comp (finToStdNumeral (n+1)).1) (Sim.id _) x
  exact congrArg Fin.val he

abbrev omegaCode : BCode := .L (fun n => numerals (n+1))

def standardOmega : SimOnto natOrd (stdSup omegaCode) :=
  ⟨natToSup stdRawRank stdSelect stdSelect_rank,
    natToSup_surj stdRawRank stdSelect stdSelect_rank⟩

abbrev compactFamily (u : Conat) : COrd :=
  extendOrd (fun n => compactSup (numerals (n+1))) u

def compactOne (u : Conat) : compactFamily u :=
  fun n => (finToCompactNumeral (n.val+1)).1 ⟨1,by omega⟩

def compactZero (u : Conat) : compactFamily u :=
  fun n => (finToCompactNumeral (n.val+1)).1 ⟨0,by omega⟩

theorem compactOne_pred (u : Conat) :
    (∃ z, (compactSup omegaCode).lt z (supIn compactFamily u (compactOne u))) ↔ IsFinite u := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨x,hx,_⟩ := (supIn compactFamily u).initial _ z hz
    obtain ⟨n,_⟩ := hx
    exact ⟨n⟩
  · rintro ⟨n⟩
    refine ⟨supIn compactFamily u (compactZero u),(supIn compactFamily u).mono ?_⟩
    exact ⟨n,(finToCompactNumeral (n.val+1)).1.mono (show (0:ℕ) < 1 by decide)⟩

/-- Any image of the top of omega+1 in the compact successor is the added point.
If it lay in an extended summand, its predecessor of zero would force that summand
to be finite; successive images of naturals have strictly increasing finite ranks. -/
theorem top_fixed (i : Sim (succOrd natOrd) (succOrd (compactSup omegaCode))) :
    i (succTop natOrd) = succTop (compactSup omegaCode) := by
  cases ht : i (succTop natOrd) with
  | inr x =>
    cases x
    exact rfl
  | inl z =>
    have hpre (m : ℕ) : ∃ w : compactSup omegaCode,
        i (.inl m) = .inl w ∧ (compactSup omegaCode).lt w z := by
      have hh := i.mono (x := .inl m) (y := succTop natOrd) True.intro
      rw [ht] at hh
      cases hw : i (.inl m) with
      | inl w => rw [hw] at hh; exact ⟨w,rfl,hh⟩
      | inr w => rw [hw] at hh; exact False.elim hh
    obtain ⟨u,x,hx⟩ := sup_joint compactFamily z
    have hlift (m : ℕ) : ∃ y : compactFamily u,
        i (.inl m) = .inl (supIn compactFamily u y) ∧ (compactFamily u).lt y x := by
      obtain ⟨w,hw,h⟩ := hpre m
      rw [← hx] at h
      obtain ⟨y,hy,hey⟩ := (supIn compactFamily u).initial x w h
      exact ⟨y,hw.trans (congrArg Sum.inl hey.symm),hy⟩
    obtain ⟨y,_,hy⟩ := hlift 0
    obtain ⟨n,_⟩ := hy
    let rank (w : compactFamily u) : ℕ :=
      ((compactNumeralToFin (n.val+1)).1 (w n)).val
    have hlt {a b : compactFamily u} (h : (compactFamily u).lt a b) :
        rank a < rank b := (compactNumeralToFin (n.val+1)).1.mono
          ((partialLt_eval (fun k => compactSup (numerals (k+1))) n a b).mp h)
    have bound (m : ℕ) (w : compactFamily u)
        (hw : i (.inl m) = .inl (supIn compactFamily u w)) : m ≤ rank w := by
      induction m generalizing w with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        obtain ⟨v,hv,_⟩ := hlift m
        have hmon := i.mono (x := .inl m) (y := .inl (Nat.succ m)) (show (m : ℕ) < Nat.succ m from Nat.lt_succ_self m)
        simp only [hv,hw] at hmon
        have hvw := (supIn compactFamily u).reflect hmon
        exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih v hv) (hlt hvw))
    obtain ⟨w,hw,_⟩ := hlift (n.val+2)
    exact False.elim (Nat.not_lt_of_ge (bound _ w hw)
      ((compactNumeralToFin (n.val+1)).1 (w n)).isLt)

/-- A simulation of these successors therefore covers the whole compact limit. -/
theorem cover_compact (i : Sim (succOrd natOrd) (succOrd (compactSup omegaCode)))
    (z : compactSup omegaCode) : ∃ m : ℕ, i (.inl m) = .inl z := by
  have hh : (succOrd (compactSup omegaCode)).lt (.inl z) (i (succTop natOrd)) := by
    rw [top_fixed i]
    exact True.intro
  obtain ⟨w,hw,he⟩ := i.initial (succTop natOrd) (.inl z) hh
  cases w with
  | inl m => exact ⟨m,he⟩
  | inr m => exact False.elim hw

theorem decide_has_pred (i : Sim (succOrd natOrd) (succOrd (compactSup omegaCode)))
    (z : compactSup omegaCode) :
    (∃ y, (compactSup omegaCode).lt y z) ∨ ¬ (∃ y, (compactSup omegaCode).lt y z) := by
  obtain ⟨m,hm⟩ := cover_compact i z
  cases m with
  | zero =>
    right
    rintro ⟨y,hy⟩
    have hh : (succOrd (compactSup omegaCode)).lt (.inl y) (i (.inl (0 : ℕ))) := by rwa [hm]
    obtain ⟨w,hw,_⟩ := i.initial (.inl (0 : ℕ)) (.inl y) hh
    cases w with
    | inl w => exact Nat.not_lt_zero _ hw
    | inr w => exact False.elim hw
  | succ m =>
    left
    have hh := i.mono (x := .inl m) (y := .inl (Nat.succ m)) (show (m : ℕ) < Nat.succ m from Nat.lt_succ_self m)
    simp only [hm] at hh
    cases hw : i (.inl m) with
    | inl y => rw [hw] at hh; exact ⟨y,hh⟩
    | inr y => rw [hw] at hh; exact False.elim hh

theorem question6_18_sup
    (h : ∀ b : BCode, Nonempty (Sim (stdSup b) (compactSup b))) : LPO := by
  obtain ⟨f⟩ := h (.S omegaCode)
  let i := f.comp (succSim standardOmega.1 standardOmega.2)
  apply lpo_of_finite_cases
  intro u
  let z := supIn compactFamily u (compactOne u)
  rcases decide_has_pred i z with h | h
  · exact Or.inl ((compactOne_pred u).mp h)
  · exact Or.inr fun hf => h ((compactOne_pred u).mpr hf)

#print axioms question6_18_sup

end BrouwerComparison
