import Cores.Oscillation

/-! # Finite modifications, density-one points and an explicit null obstruction -/

namespace RandomPart.Coin
open Classical

variable {μ : Probability X} {x y z : X} {A B : Event X} {i k l : Nat}

def change (k : Nat) (x : X) : X := fun i => if k = i then !(x i) else x i

def AgreeFrom (k : Nat) (x y : X) := ∀ i, k ≤ i → x i = y i

def hull (A : Event X) : Nat → Event X
  | 0 => A
  | k+1 => fun x => hull A k x ∨ hull A k (change k x)

def Sat (A : Event X) : Event X := fun x => ∃ k, hull A k x

theorem hull_iff : hull A k x ↔ ∃ y, A y ∧ AgreeFrom k x y := by
  induction k generalizing x with
  | zero =>
    rw [hull]
    refine ⟨fun a => ⟨x,a,fun _ _ => rfl⟩,?_⟩
    rintro ⟨y,hy,e⟩
    exact (show x = y from funext (fun i => e i (Nat.zero_le _))).symm ▸ hy
  | succ k ih =>
    simp only [hull,ih]
    constructor
    · rintro (⟨y,h,e⟩|⟨y,h,e⟩)
      · exact ⟨y,h,fun i hi => e i (by omega)⟩
      · refine ⟨y,h,fun i hi => ?_⟩
        simpa [change,show k ≠ i by omega] using e i (by omega)
    · rintro ⟨y,h,e⟩
      by_cases a : x k = y k
      · refine .inl ⟨y,h,fun i hi => ?_⟩
        rcases Nat.eq_or_lt_of_le hi with he|lt
        · subst i; exact a
        · exact e i lt
      · refine .inr ⟨y,h,fun i hi => ?_⟩
        rcases Nat.eq_or_lt_of_le hi with he|lt
        · subst i
          simp only [change,ite_true]
          cases ex : x k <;> cases ey : y k <;> simp_all
        · simpa [change, Nat.ne_of_lt lt] using e i lt

theorem sat_iff : Sat A x ↔ ∃ y, A y ∧ ∃ k, AgreeFrom k x y := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨y,hy,e⟩ := hull_iff.mp h
    exact ⟨y,hy,k,e⟩
  · rintro ⟨y,hy,k,e⟩
    exact ⟨k,hull_iff.mpr ⟨y,hy,e⟩⟩

theorem transport (e : AgreeFrom k x y) (h : Sat A y) : Sat A x := by
  obtain ⟨z,hz,l,g⟩ := sat_iff.mp h
  exact sat_iff.mpr ⟨z,hz,max k l,fun i hi =>
    (e i (by omega)).trans (g i (by omega))⟩

theorem invariant (k : Nat) (x y : X) (e : AgreeFrom k x y) :
    Sat A x ↔ Sat A y :=
  ⟨transport (k := k) (fun i hi => (e i hi).symm),transport e⟩

def One (μ : Probability X) (A : Event X) : Event X :=
  fun x => ∀ n, ∃ m, ∀ k, m ≤ k → μ.small (n+k) 1 (Error A true k x)

/-- Fair-coin laws, dyadic differentiation and the zero-one law.
The density theorem only concerns agreement almost everywhere. -/
structure Laws (μ : Probability X) : Prop extends Regular μ where
  conull : ∀ A, (∀ x, A x) → μ.ae A
  countable : ∀ A : Nat → Event X, (∀ i, Null μ (A i)) → Null μ (fun x => ∃ i, A i x)
  negChange : ∀ A k, Null μ A → Null μ (fun x => A (change k x))
  measChange : ∀ A k, μ.borel A → μ.borel (fun x => A (change k x))
  dichotomy : ∀ A, μ.borel A → (∀ k x y, AgreeFrom k x y → (A x ↔ A y)) →
    Null μ A ∨ Null μ (fun x => ¬ A x)
  dyadic : ∀ A, μ.borel A → μ.ae (fun x => A x ↔ One μ A x)
  mass : ∀ k x, ¬ μ.small k 3 (Cylinder k x)

theorem sat_null (L : Laws μ) (a : Null μ A) : Null μ (Sat A) := by
  apply L.countable
  intro i
  induction i with
  | zero => exact a
  | succ i ih =>
    apply μ.ae_mono (μ.ae_and ih (L.negChange _ i ih))
    rintro x ⟨f,g⟩ (h|h)
    · exact f h
    · exact g h

theorem sat_borel (L : Laws μ) (a : μ.borel A) : μ.borel (Sat A) := by
  apply μ.count
  intro i
  induction i with
  | zero => exact a
  | succ i ih =>
    have e : hull A (i+1) = fun x => ¬(¬hull A i x ∧ ¬hull A i (change i x)) := by
      funext x; apply propext; rw [hull]; grind
    rw [e]
    exact μ.neg _ (μ.inter _ _ (μ.neg _ ih) (μ.neg _ (L.measChange _ i ih)))

theorem cylinder_eq (e : Cylinder k x y) : Cylinder k x = Cylinder k y := by
  funext z; apply propext
  exact ⟨trans (symm e),trans e⟩

theorem measurable_one (L : Laws μ) (A : Event X) : μ.borel (One μ A) := by
  apply μ.over
  intro n
  apply μ.count
  intro m
  apply μ.over
  intro k
  apply L.measurable
  intro x h
  refine ⟨k,fun y e => ?_⟩
  intro hk
  unfold Error at *
  rw [← cylinder_eq e]
  exact h hk

theorem sat_full (L : Laws μ) (m : μ.borel A) (a : ¬ Null μ A) :
    Null μ (fun x => ¬ Sat (One μ A) x) := by
  rcases L.dichotomy _ (sat_borel L (measurable_one L A)) invariant with no|yes
  · exfalso
    apply a
    apply μ.ae_mono (μ.ae_and (L.dyadic A m) no)
    rintro x ⟨h,g⟩ hx
    exact g ⟨0,h.mp hx⟩
  · exact yes

def BelowSide (μ : Probability X) (r c : Event X) (b : Bool) :=
  μ.ae (fun y => r y → (c y ↔ b = true))

theorem null_small (L : Laws μ) (a : Null μ A) (n : Nat) : μ.small n 1 A := by
  obtain ⟨U,_,sub,h⟩ := L.cover A a n
  exact μ.mono _ _ _ _ _ h (Nat.le_refl _) sub

theorem incompatible (L : Laws μ) (h : One μ A x) (o : Osc μ B x)
    (b : Bool) (s : BelowSide μ A B b) : False := by
  obtain ⟨m,hm⟩ := h 0
  obtain ⟨k,hk,low⟩ := o (!b) m
  have a : μ.small k 1 (Error A true k x) := precision (by omega) (hm k hk)
  have c : μ.small k 1 (Error B (!b) k x) := precision (by omega) low
  have d : μ.small k 1 (fun y => A y ∧ ¬ (B y ↔ b = true)) :=
    null_small L (μ.ae_mono s (fun y e g => g.2 (e g.1))) k
  apply L.mass k x
  apply μ.mono _ _ _ _ _ (μ.add _ _ _ _ _ (μ.add _ _ _ _ _ a c) d) (Nat.le_refl _)
  intro y hy
  unfold Error
  cases b <;> simp only [Bool.not_true,Bool.not_false] <;> grind

abbrev Positive (μ : Probability X) := {r : Borel μ // ¬ Null μ r.val}
def Reaps (μ : Probability X) (c : Borel μ) (r : Positive μ) :=
  ∃ b : Bool, BelowSide μ r.val.val c.val b

def obstruction (μ : Probability X) (r : Borel μ) : Event X :=
  fun x => ¬ Sat (One μ r.val) x

theorem exclude (L : Laws μ) {N : NullSet μ} {c : Borel μ}
    (hc : ∀ x, Sat N.val x → Osc μ c.val x)
    {r : Positive μ} (hr : Reaps μ c r) :
    ∀ x, N.val x → obstruction μ r.val x := by
  obtain ⟨b,h⟩ := hr
  intro x hx g
  obtain ⟨y,hy,k,e⟩ := sat_iff.mp g
  have sy : Sat N.val y := (invariant k x y e).mp ⟨0,hx⟩
  exact incompatible L hy (hc y sy) b h

/-- The output depends on the positive element alone. -/
theorem null_to_reap (L : Laws μ) : Tukey (@Included μ) (Reaps μ) := by
  have choice := fun (N : NullSet μ) => oscillation L.toRegular (sat_null L N.property)
  refine ⟨fun N => (choice N).choose,
    fun r => ⟨obstruction μ r.val, sat_full L r.val.property r.property⟩,?_⟩
  exact fun N r h => exclude L (N := N) (choice N).choose_spec (r := r) h

end RandomPart.Coin
