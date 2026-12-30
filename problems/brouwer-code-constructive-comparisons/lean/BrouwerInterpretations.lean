import ConaturalOrdinals

namespace BrouwerComparison

def sumLt (I : COrd) (A : I → COrd) (x y : Raw I A) : Prop :=
  I.lt x.1 y.1 ∨ rawLt A x y

theorem sumLt_trans (I : COrd) (A : I → COrd) {x y z : Raw I A}
    (h : sumLt I A x y) (g : sumLt I A y z) : sumLt I A x z := by
  rcases h with hx | hx <;> rcases g with hy | hy
  · exact Or.inl (I.trans hx hy)
  · obtain ⟨he,_⟩ := hy; exact Or.inl (he ▸ hx)
  · obtain ⟨he,_⟩ := hx; exact Or.inl (he.symm ▸ hy)
  · exact Or.inr (rawLt_trans hx hy)

theorem sumLt_irrefl (I : COrd) (A : I → COrd) (x : Raw I A) :
    ¬ sumLt I A x x := by
  rintro (h | h)
  · exact I.irrefl _ h
  · obtain ⟨he,hh⟩ := h; exact (A x.1).irrefl _ hh

theorem sumLt_wf (I : COrd) (A : I → COrd) : WellFounded (sumLt I A) := by
  constructor
  rintro ⟨i,x⟩
  induction i using I.wf.induction with
  | h i ih =>
    induction x using (A i).wf.induction with
    | h x jh =>
      constructor
      rintro ⟨j,y⟩ (h | ⟨he,hy⟩)
      · exact ih j h y
      · cases he
        exact jh y hy

theorem sumLt_ext (I : COrd) (A : I → COrd)
    (hc : (∀ i j : I, I.lt i j ∨ i = j ∨ I.lt j i) ∨ ∀ i, Nonempty (A i))
    (x y : Raw I A) (h : ∀ z, sumLt I A z x ↔ sumLt I A z y) : x = y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  have hnij : ¬ I.lt i j := fun hij =>
    sumLt_irrefl I A ⟨i,x⟩ ((h ⟨i,x⟩).mpr (Or.inl hij))
  have hnji : ¬ I.lt j i := fun hji =>
    sumLt_irrefl I A ⟨j,y⟩ ((h ⟨j,y⟩).mp (Or.inl hji))
  have he : i = j := by
    rcases hc with hc | hc
    · rcases hc i j with ha | he | ha
      · exact False.elim (hnij ha)
      · exact he
      · exact False.elim (hnji ha)
    · apply I.ext
      intro k
      obtain ⟨z⟩ := hc k
      constructor
      · intro hk
        rcases (h ⟨k,z⟩).mp (Or.inl hk) with hh | ⟨he,_⟩
        · exact hh
        · change k = j at he; cases he; exact False.elim (hnji hk)
      · intro hk
        rcases (h ⟨k,z⟩).mpr (Or.inl hk) with hh | ⟨he,_⟩
        · exact hh
        · change k = i at he; cases he; exact False.elim (hnij hk)
  cases he
  apply congrArg (Sigma.mk i)
  apply (A i).ext
  intro z
  constructor
  · intro hz
    rcases (h ⟨i,z⟩).mp (Or.inr ⟨rfl,hz⟩) with hh | ⟨_,hh⟩
    · exact False.elim (I.irrefl _ hh)
    · exact hh
  · intro hz
    rcases (h ⟨i,z⟩).mpr (Or.inr ⟨rfl,hz⟩) with hh | ⟨_,hh⟩
    · exact False.elim (I.irrefl _ hh)
    · exact hh

/-- Actual lexicographic sum. Trichotomy of indices or inhabited fibers suffices for
extensionality; neither alternative requires excluded middle. -/
def sumOrd (I : COrd) (A : I → COrd)
    (hc : (∀ i j : I, I.lt i j ∨ i = j ∨ I.lt j i) ∨ ∀ i, Nonempty (A i)) : COrd where
  Carrier := Raw I A
  lt := sumLt I A
  trans := sumLt_trans I A
  wf := sumLt_wf I A
  ext := sumLt_ext I A hc

def natSum (A : ℕ → COrd) : COrd :=
  sumOrd natOrd A (Or.inl Nat.lt_trichotomy)

def conSum (A : Conat → COrd) (h : ∀ u, Nonempty (A u)) : COrd :=
  sumOrd conOrd A (Or.inr h)

/-- A first fiber of a sum is an initial segment, if the index has no predecessor. -/
def firstIn (I : COrd) (A : I → COrd)
    (hc : (∀ i j : I, I.lt i j ∨ i = j ∨ I.lt j i) ∨ ∀ i, Nonempty (A i))
    (i : I) (hi : ∀ j, ¬ I.lt j i) : Sim (A i) (sumOrd I A hc) where
  toFun x := ⟨i,x⟩
  mono h := Or.inr ⟨rfl,h⟩
  initial x z h := by
    rcases z with ⟨j,z⟩
    rcases h with h | ⟨he,hh⟩
    · exact False.elim (hi j h)
    · cases he
      exact ⟨z,hh,rfl⟩

/-- The original Brouwer codes, not codes for classically linearized ranks. -/
inductive BCode : Type where
  | Z : BCode
  | S : BCode → BCode
  | L : (ℕ → BCode) → BCode

def stdSup : BCode → COrd
  | .Z => emptyOrd
  | .S b => succOrd (stdSup b)
  | .L b => supOrd (fun n => stdSup (b n))

def stdSum : BCode → COrd
  | .Z => emptyOrd
  | .S b => succOrd (stdSum b)
  | .L b => natSum (fun n => stdSum (b n))

def compactSup : BCode → COrd
  | .Z => finOrd 1
  | .S b => succOrd (compactSup b)
  | .L b => supOrd (fun u : Conat => extendOrd (fun n => compactSup (b n)) u)

/-- Nonempty compact-sum ordinal together with an actual distinguished point. -/
structure PointedOrd where
  obj : COrd
  point : obj

def compactSumPointed : BCode → PointedOrd
  | .Z => ⟨finOrd 1, ⟨0,by decide⟩⟩
  | .S b => ⟨succOrd (compactSumPointed b).obj, succTop _⟩
  | .L b =>
      let A : ℕ → PointedOrd := fun n => compactSumPointed (b n)
      let B : Conat → COrd := fun u => extendOrd (fun n => (A n).obj) u
      let p (u : Conat) : B u := fun n => (A n.val).point
      ⟨conSum B (fun u => ⟨p u⟩), ⟨underline 0,p (underline 0)⟩⟩

def compactSum (b : BCode) : COrd := (compactSumPointed b).obj

@[simp] theorem compactSum_Z : compactSum .Z = finOrd 1 := rfl
@[simp] theorem compactSum_S (b : BCode) : compactSum (.S b) = succOrd (compactSum b) := rfl
theorem compactSum_L (b : ℕ → BCode) : compactSum (.L b) =
    conSum (fun u => extendOrd (fun n => compactSum (b n)) u)
    (fun _u => ⟨fun n => (compactSumPointed (b n.val)).point⟩) := rfl

def numerals : ℕ → BCode
  | 0 => .Z
  | n+1 => .S (numerals n)

def emptyToFinZero : Sim emptyOrd (finOrd 0) where
  toFun x := nomatch x
  mono := fun {x} => nomatch x
  initial x := nomatch x

theorem emptyToFinZero_surj : Function.Surjective emptyToFinZero := by
  intro x; exact False.elim (Nat.not_lt_zero _ x.isLt)

def finZeroToEmpty : Sim (finOrd 0) emptyOrd where
  toFun x := False.elim (Nat.not_lt_zero _ x.isLt)
  mono := fun {x} => False.elim (Nat.not_lt_zero _ x.isLt)
  initial x := False.elim (Nat.not_lt_zero _ x.isLt)

def finToSucc (n : ℕ) : Sim (finOrd (n+1)) (succOrd (finOrd n)) where
  toFun x := if h : x.val < n then .inl ⟨x.val,h⟩ else .inr ()
  mono := by
    intro x y h
    change x.val < y.val at h
    change succLt (finOrd n) (if hx : x.val < n then .inl ⟨x.val,hx⟩ else .inr ())
      (if hy : y.val < n then .inl ⟨y.val,hy⟩ else .inr ())
    by_cases hy : y.val < n
    · have hx : x.val < n := Nat.lt_trans h hy
      rw [dite_eq_left hx,dite_eq_left hy]
      exact h
    · have hx : x.val < n := Nat.lt_of_lt_of_le h (by omega)
      rw [dite_eq_left hx,dite_eq_right hy]
      trivial
  initial := by
    intro x z h
    change succLt (finOrd n) z (if hx : x.val < n then .inl ⟨x.val,hx⟩ else .inr ()) at h
    by_cases hx : x.val < n
    · rw [dite_eq_left hx] at h
      cases z with
      | inl z =>
        have hz : z.val < x.val := h
        refine ⟨⟨z.val, by omega⟩,hz,?_⟩
        change (if h : z.val < n then Sum.inl (⟨z.val,h⟩ : Fin n) else Sum.inr ()) = .inl z
        rw [dite_eq_left z.isLt]
      | inr z => exact False.elim h
    · have hxe : x.val = n := by omega
      rw [dite_eq_right hx] at h
      cases z with
      | inl z =>
        refine ⟨⟨z.val,by omega⟩,by change z.val < x.val; omega,?_⟩
        change (if h : z.val < n then Sum.inl (⟨z.val,h⟩ : Fin n) else Sum.inr ()) = .inl z
        rw [dite_eq_left z.isLt]
      | inr z => exact False.elim h

def succToFin (n : ℕ) : Sim (succOrd (finOrd n)) (finOrd (n+1)) where
  toFun
    | .inl x => ⟨x.val,by omega⟩
    | .inr _ => ⟨n,Nat.lt_succ_self _⟩
  mono := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact h
      | inr y => exact x.isLt
    | inr x => exact False.elim h
  initial x z h := by
    cases x with
    | inl x =>
      have hz : z.val < x.val := h
      exact ⟨.inl ⟨z.val,by omega⟩,hz,Fin.ext rfl⟩
    | inr x =>
      have hz : z.val < n := h
      exact ⟨.inl ⟨z.val,hz⟩,True.intro,Fin.ext rfl⟩

theorem finToSucc_surj (n : ℕ) : Function.Surjective (finToSucc n) := by
  intro x
  cases x with
  | inl x =>
    refine ⟨⟨x.val,by omega⟩,?_⟩
    change (if h : x.val < n then Sum.inl (⟨x.val,h⟩ : Fin n) else Sum.inr ()) = .inl x
    rw [dite_eq_left x.isLt]
  | inr x =>
    cases x
    refine ⟨⟨n,Nat.lt_succ_self _⟩,?_⟩
    change (if h : n < n then Sum.inl (⟨n,h⟩ : Fin n) else Sum.inr ()) = .inr ()
    rw [dite_eq_right (Nat.lt_irrefl n)]

theorem succToFin_surj (n : ℕ) : Function.Surjective (succToFin n) := by
  intro x
  by_cases hx : x.val < n
  · exact ⟨.inl ⟨x.val,hx⟩,Fin.ext rfl⟩
  · refine ⟨.inr (),Fin.ext ?_⟩
    change n = x.val
    omega

/-- Surjective simulations in both directions for numerals. -/
def SimOnto (A B : COrd) := {f : Sim A B // Function.Surjective f}

def composeOnto {A B C : COrd} (g : SimOnto B C) (f : SimOnto A B) : SimOnto A C :=
  ⟨g.1.comp f.1, g.2.comp f.2⟩

def succOnto {A B : COrd} (f : SimOnto A B) : SimOnto (succOrd A) (succOrd B) :=
  ⟨succSim f.1 f.2, succSim_surj f.1 f.2⟩

def stdNumeralToFin : (n : ℕ) → SimOnto (stdSup (numerals n)) (finOrd n)
  | 0 => ⟨emptyToFinZero,emptyToFinZero_surj⟩
  | n+1 => composeOnto ⟨succToFin n,succToFin_surj n⟩ (succOnto (stdNumeralToFin n))

def finToStdNumeral : (n : ℕ) → SimOnto (finOrd n) (stdSup (numerals n))
  | 0 => ⟨finZeroToEmpty,fun z => nomatch z⟩
  | n+1 => composeOnto (succOnto (finToStdNumeral n)) ⟨finToSucc n,finToSucc_surj n⟩

def compactNumeralToFin : (n : ℕ) → SimOnto (compactSup (numerals n)) (finOrd (n+1))
  | 0 => ⟨Sim.id _,fun x => ⟨x,rfl⟩⟩
  | n+1 => composeOnto ⟨succToFin (n+1),succToFin_surj (n+1)⟩ (succOnto (compactNumeralToFin n))

def finToCompactNumeral : (n : ℕ) → SimOnto (finOrd (n+1)) (compactSup (numerals n))
  | 0 => ⟨Sim.id _,fun x => ⟨x,rfl⟩⟩
  | n+1 => composeOnto (succOnto (finToCompactNumeral n)) ⟨finToSucc (n+1),finToSucc_surj (n+1)⟩

end BrouwerComparison
