import Std

namespace TraceQuotient

abbrev SetN := Nat → Prop
def Inter (P Q : SetN) : SetN := fun n => P n ∧ Q n
def Compl (P : SetN) : SetN := fun n => ¬P n
def Eventually (P : SetN) : Prop := ∃ N, ∀ n ≥ N, P n

-- The usual free ultrafilter on the index omega. These are defining
-- properties, not axioms: all subsequent theorems quantify over U.
structure FreeUltrafilter where
  large : SetN → Prop
  univ : large (fun _ => True)
  proper : ¬large (fun _ => False)
  mono : ∀ {P Q}, large P → (∀ n, P n → Q n) → large Q
  inter : ∀ {P Q}, large P → large Q → large (Inter P Q)
  ultra : ∀ P, large P ∨ large (Compl P)
  cofinite : ∀ {P}, Eventually P → large P

theorem FreeUltrafilter.not_compl {U : FreeUltrafilter} {P : SetN}
    (h : U.large P) : ¬ U.large (Compl P) :=
  fun hh => U.proper (U.mono (U.inter h hh) (fun _ h => h.2 h.1))

theorem FreeUltrafilter.compl_of_not {U : FreeUltrafilter} {P : SetN}
    (h : ¬ U.large P) : U.large (Compl P) :=
  (U.ultra P).resolve_left h

theorem eventually_mono {P Q : SetN} (h : Eventually P) (hf : ∀ n, P n → Q n) :
    Eventually Q := by
  obtain ⟨N,hN⟩ := h
  exact ⟨N,fun n hn => hf n (hN n hn)⟩

theorem eventually_inter {P Q : SetN} (hP : Eventually P) (hQ : Eventually Q) :
    Eventually (Inter P Q) := by
  obtain ⟨N,hN⟩ := hP
  obtain ⟨M,hM⟩ := hQ
  exact ⟨max N M,fun n hn => ⟨hN n (by omega),hM n (by omega)⟩⟩

-- A bounded Boolean lattice interface. The order/meet/complement
-- characterization x <= y iff x meet not y = 0 is an elementary
-- Boolean-algebra identity. We isolate precisely the algebraic operations
-- needed for the quotient calculation.
structure BoolAlgebra (B : Type) where
  le : B → B → Prop
  zero : B
  one : B
  meet : B → B → B
  neg : B → B
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  antisymm : ∀ {x y}, le x y → le y x → x = y
  zero_le : ∀ x, le zero x
  le_one : ∀ x, le x one
  nontriv : one ≠ zero
  meet_left : ∀ x y, le (meet x y) x
  meet_right : ∀ x y, le (meet x y) y
  le_meet : ∀ {x y z}, le z x → le z y → le z (meet x y)
  le_iff : ∀ x y, le x y ↔ meet x (neg y) = zero

variable {B : Type} (A : BoolAlgebra B)
abbrev Seq (B : Type) := Nat → B

theorem BoolAlgebra.meet_comm (x y : B) : A.meet x y = A.meet y x :=
  A.antisymm (A.le_meet (A.meet_right x y) (A.meet_left x y))
    (A.le_meet (A.meet_right y x) (A.meet_left y x))

theorem BoolAlgebra.meet_assoc (x y z : B) :
    A.meet (A.meet x y) z = A.meet x (A.meet y z) :=
  A.antisymm
    (A.le_meet (A.trans (A.meet_left _ _) (A.meet_left _ _))
      (A.le_meet (A.trans (A.meet_left _ _) (A.meet_right _ _)) (A.meet_right _ _)))
    (A.le_meet (A.le_meet (A.meet_left _ _) (A.trans (A.meet_right _ _) (A.meet_left _ _)))
      (A.trans (A.meet_right _ _) (A.meet_right _ _)))

theorem BoolAlgebra.meet_zero (x : B) : A.meet x A.zero = A.zero :=
  A.antisymm (A.meet_right x A.zero) (A.zero_le _)

theorem BoolAlgebra.zero_meet (x : B) : A.meet A.zero x = A.zero := by
  rw [A.meet_comm,A.meet_zero]

theorem BoolAlgebra.meet_of_le {x y : B} (h : A.le x y) : A.meet x y = x :=
  A.antisymm (A.meet_left _ _) (A.le_meet (A.refl _) h)

theorem BoolAlgebra.meet_neg (x : B) : A.meet x (A.neg x) = A.zero :=
  (A.le_iff x x).mp (A.refl x)

def Support (x : Seq B) : SetN := fun n => x n ≠ A.zero

def Positive (U : FreeUltrafilter) (x : Seq B) : Prop := U.large (Support A x)

def LeFin (x y : Seq B) : Prop := Eventually (fun n => A.le (x n) (y n))
def LeU (U : FreeUltrafilter) (x y : Seq B) : Prop := U.large (fun n => A.le (x n) (y n))
def EqU (U : FreeUltrafilter) (x y : Seq B) : Prop := U.large (fun n => x n = y n)
def meetSeq (x y : Seq B) : Seq B := fun n => A.meet (x n) (y n)
def diffSeq (x y : Seq B) : Seq B := fun n => A.meet (x n) (A.neg (y n))

theorem leFin_refl (x : Seq B) : LeFin A x x := ⟨0,fun n _ => A.refl (x n)⟩

theorem leFin_trans {x y z : Seq B} (hxy : LeFin A x y) (hyz : LeFin A y z) :
    LeFin A x z :=
  eventually_mono (eventually_inter hxy hyz) (fun _ h => A.trans h.1 h.2)

theorem leU_refl (U : FreeUltrafilter) (x : Seq B) : LeU A U x x :=
  U.mono U.univ (fun n _ => A.refl (x n))

theorem leU_trans {U : FreeUltrafilter} {x y z : Seq B}
    (hxy : LeU A U x y) (hyz : LeU A U y z) : LeU A U x z :=
  U.mono (U.inter hxy hyz) (fun _ h => A.trans h.1 h.2)

theorem leFin_leU {U : FreeUltrafilter} {x y : Seq B} (h : LeFin A x y) : LeU A U x y :=
  U.cofinite h

theorem eqU_refl (U : FreeUltrafilter) (x : Seq B) : EqU U x x :=
  U.mono U.univ (fun _ _ => rfl)

theorem eqU_symm {U : FreeUltrafilter} {x y : Seq B} (h : EqU U x y) : EqU U y x :=
  U.mono h (fun _ h => h.symm)

theorem eqU_trans {U : FreeUltrafilter} {x y z : Seq B}
    (hxy : EqU U x y) (hyz : EqU U y z) : EqU U x z :=
  U.mono (U.inter hxy hyz) (fun _ h => h.1.trans h.2)

theorem eqU_iff_le {U : FreeUltrafilter} {x y : Seq B} :
    EqU U x y ↔ LeU A U x y ∧ LeU A U y x := by
  constructor
  · intro h
    exact ⟨U.mono h (fun n h => by rw [h]; exact A.refl _),
      U.mono h (fun n h => by rw [h]; exact A.refl _)⟩
  · intro h
    exact U.mono (U.inter h.1 h.2) (fun _ h => A.antisymm h.1 h.2)

theorem positive_upward {U : FreeUltrafilter} {x y : Seq B}
    (hx : Positive A U x) (hxy : LeU A U x y) : Positive A U y := by
  apply U.mono (U.inter hx hxy)
  intro n h hn
  exact h.1 (A.antisymm (by have ht := h.2; change A.le (x n) (y n) at ht; rw [hn] at ht; exact ht) (A.zero_le _))

theorem positive_eqU {U : FreeUltrafilter} {x y : Seq B}
    (h : EqU U x y) : Positive A U x ↔ Positive A U y :=
  ⟨fun hx => positive_upward A hx ((eqU_iff_le A).mp h).1,
    fun hy => positive_upward A hy ((eqU_iff_le A).mp h).2⟩

-- Positive conditions of the induced quotient forcing before taking its
-- separative quotient: sequences whose support is in the generic U,
-- ordered modulo finite.
def Conditions (U : FreeUltrafilter) := {x : Seq B // Positive A U x}

def Compatible (U : FreeUltrafilter) (x y : Seq B) : Prop :=
  ∃ z : Seq B, Positive A U z ∧ LeFin A z x ∧ LeFin A z y

theorem compatible_iff_meet {U : FreeUltrafilter} {x y : Seq B} :
    Compatible A U x y ↔ Positive A U (meetSeq A x y) := by
  constructor
  · rintro ⟨z,hz,hx,hy⟩
    have hle : LeFin A z (meetSeq A x y) :=
      eventually_mono (eventually_inter hx hy) (fun _ h => A.le_meet h.1 h.2)
    exact positive_upward A hz (leFin_leU A hle)
  · intro h
    exact ⟨meetSeq A x y,h,⟨0,fun n _ => A.meet_left _ _⟩,⟨0,fun n _ => A.meet_right _ _⟩⟩

def SepLe (U : FreeUltrafilter) (x y : Seq B) : Prop :=
  ∀ z, Positive A U z → LeFin A z x → Compatible A U z y

-- Main algebraic statement: the separative order of the original
-- mod-finite quotient conditions is exactly the ultraproduct order.
theorem separative_iff_ultra {U : FreeUltrafilter} {x y : Seq B} :
    SepLe A U x y ↔ LeU A U x y := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hh
    have hbad : Positive A U (diffSeq A x y) := by
      apply U.mono (U.compl_of_not hh)
      intro n hn
      exact fun he => hn ((A.le_iff _ _).mpr he)
    have hc := h (diffSeq A x y) hbad ⟨0,fun n _ => A.meet_left _ _⟩
    obtain ⟨z,hz,hzx,hzy⟩ := hc
    have hzero : LeFin A z (fun _ => A.zero) := by
      apply eventually_mono (eventually_inter hzx hzy)
      intro n hn
      have hneg := A.trans hn.1 (A.meet_right (x n) (A.neg (y n)))
      have hmeet := A.le_meet hn.2 hneg
      rw [A.meet_neg] at hmeet
      exact hmeet
    have : Positive A U (fun _ => A.zero) := positive_upward A hz (leFin_leU A hzero)
    exact U.proper (U.mono this (fun n hn => hn rfl))
  · intro h z hz hzx
    have hzy := leU_trans A (leFin_leU A hzx) h
    have hm : Positive A U (meetSeq A z y) := by
      apply U.mono (U.inter hz hzy)
      intro n hn
      change A.meet (z n) (y n) ≠ A.zero
      rw [A.meet_of_le hn.2]
      exact hn.1
    exact (compatible_iff_meet A).mpr hm

theorem separative_eq_iff_ultra_eq {U : FreeUltrafilter} {x y : Seq B} :
    (SepLe A U x y ∧ SepLe A U y x) ↔ EqU U x y := by
  rw [separative_iff_ultra A,separative_iff_ultra A,eqU_iff_le A]

-- Explicit zeroing outside a large set gives an actual mod-finite
-- strengthening whenever the ultraproduct order holds.
noncomputable def trim (P : SetN) (x : Seq B) : Seq B := by
  classical
  exact fun n => if P n then x n else A.zero

theorem exact_lift {U : FreeUltrafilter} {x y : Seq B} (hx : Positive A U x)
    (hxy : LeU A U x y) :
    ∃ z, Positive A U z ∧ LeFin A z x ∧ LeFin A z y ∧ EqU U z x := by
  classical
  let P := fun n => A.le (x n) (y n)
  let z := trim A P x
  have he : EqU U z x := U.mono hxy (fun n hn => by simp [z,trim,P,hn])
  have h1 : ∀ n, A.le (z n) (x n) := by
    intro n
    by_cases hn : P n
    · simpa [z,trim,hn] using A.refl (x n)
    · simpa [z,trim,hn] using A.zero_le (x n)
  have h2 : ∀ n, A.le (z n) (y n) := by
    intro n
    by_cases hn : P n
    · change A.le (trim A P x n) (y n); rw [trim,ite_eq_left hn]; exact hn
    · simpa [z,trim,hn] using A.zero_le (y n)
  exact ⟨z,(positive_eqU A he).mpr hx,⟨0,fun n _ => h1 n⟩,⟨0,fun n _ => h2 n⟩,he⟩

def ultraSetoid (U : FreeUltrafilter) : Setoid (Seq B) :=
  ⟨EqU U,⟨eqU_refl U,eqU_symm,eqU_trans⟩⟩

def UltraProduct (U : FreeUltrafilter) := Quotient (ultraSetoid (B := B) U)

def ultraClass (U : FreeUltrafilter) (x : Seq B) : UltraProduct (B := B) U :=
  Quotient.mk _ x

def ultraLe (U : FreeUltrafilter) : UltraProduct (B := B) U → UltraProduct (B := B) U → Prop :=
  Quotient.lift₂ (LeU A U) (by
    intro x y x' y' hx hy
    apply propext
    have h1 := (eqU_iff_le A).mp hx
    have h2 := (eqU_iff_le A).mp hy
    exact ⟨fun h => leU_trans A h1.2 (leU_trans A h h2.1),
      fun h => leU_trans A h1.1 (leU_trans A h h2.2)⟩)

def ultraPositive (U : FreeUltrafilter) : UltraProduct (B := B) U → Prop :=
  Quotient.lift (Positive A U) (fun _ _ h => propext (positive_eqU A h))

def PositiveUltraProduct (U : FreeUltrafilter) :=
  {x : UltraProduct (B := B) U // ultraPositive A U x}

def quotientMap (U : FreeUltrafilter) (x : Conditions A U) : PositiveUltraProduct A U :=
  ⟨ultraClass U x.val,x.property⟩

theorem quotientMap_surjective (U : FreeUltrafilter) (q : PositiveUltraProduct A U) :
    ∃ x : Conditions A U, quotientMap A U x = q := by
  obtain ⟨q,hq⟩ := q
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  exact ⟨⟨x,hq⟩,rfl⟩

theorem quotientMap_order {U : FreeUltrafilter} {x y : Conditions A U} :
    ultraLe A U (quotientMap A U x).val (quotientMap A U y).val ↔ SepLe A U x.val y.val :=
  (separative_iff_ultra A).symm

theorem quotientMap_eq {U : FreeUltrafilter} {x y : Conditions A U} :
    quotientMap A U x = quotientMap A U y ↔
      SepLe A U x.val y.val ∧ SepLe A U y.val x.val := by
  constructor
  · intro h
    have hh : ultraClass U x.val = ultraClass U y.val := congrArg Subtype.val h
    exact (separative_eq_iff_ultra_eq A).mpr (Quotient.exact hh)
  · intro h
    exact Subtype.ext (Quotient.sound ((separative_eq_iff_ultra_eq A).mp h))


theorem ultraLe_refl (U : FreeUltrafilter) (q : UltraProduct (B := B) U) :
    ultraLe A U q q := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  exact leU_refl A U x

theorem ultraLe_trans {U : FreeUltrafilter} {p q r : UltraProduct (B := B) U}
    (hpq : ultraLe A U p q) (hqr : ultraLe A U q r) : ultraLe A U p r := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep p
  obtain ⟨y,rfl⟩ := Quotient.exists_rep q
  obtain ⟨z,rfl⟩ := Quotient.exists_rep r
  exact leU_trans A hpq hqr

theorem ultraLe_antisymm {U : FreeUltrafilter} {p q : UltraProduct (B := B) U}
    (hpq : ultraLe A U p q) (hqp : ultraLe A U q p) : p = q := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep p
  obtain ⟨y,rfl⟩ := Quotient.exists_rep q
  exact Quotient.sound ((eqU_iff_le A).mpr ⟨hpq,hqp⟩)

theorem ultraPositive_iff_ne_zero {U : FreeUltrafilter} {q : UltraProduct (B := B) U} :
    ultraPositive A U q ↔ q ≠ ultraClass U (fun _ => A.zero) := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  constructor
  · intro h he
    exact U.not_compl (Quotient.exact he) h
  · intro h
    apply U.compl_of_not
    intro he
    exact h (Quotient.sound he)

def sepSetoid (U : FreeUltrafilter) : Setoid (Conditions A U) where
  r x y := SepLe A U x.val y.val ∧ SepLe A U y.val x.val
  iseqv := by
    refine ⟨fun x => ?_,fun h => ⟨h.2,h.1⟩,fun h1 h2 => ?_⟩
    · exact (separative_eq_iff_ultra_eq A).mpr (eqU_refl U x.val)
    · exact (separative_eq_iff_ultra_eq A).mpr
        (eqU_trans ((separative_eq_iff_ultra_eq A).mp h1) ((separative_eq_iff_ultra_eq A).mp h2))

def SeparativeQuotient (U : FreeUltrafilter) := Quotient (sepSetoid A U)

def sepOrder (U : FreeUltrafilter) :
    SeparativeQuotient A U → SeparativeQuotient A U → Prop :=
  Quotient.lift₂ (fun (x y : Conditions A U) => SepLe A U x.val y.val) (by
    intro x y x' y' hx hy
    have h1 := (eqU_iff_le A).mp ((separative_eq_iff_ultra_eq A).mp hx)
    have h2 := (eqU_iff_le A).mp ((separative_eq_iff_ultra_eq A).mp hy)
    apply propext
    rw [separative_iff_ultra A,separative_iff_ultra A]
    exact ⟨fun h => leU_trans A h1.2 (leU_trans A h h2.1),
      fun h => leU_trans A h1.1 (leU_trans A h h2.2)⟩)

def sepToUltra (U : FreeUltrafilter) :
    SeparativeQuotient A U → PositiveUltraProduct A U :=
  Quotient.lift (quotientMap A U) (fun _ _ h => (quotientMap_eq A).mpr h)

theorem sepToUltra_surjective (U : FreeUltrafilter) (q : PositiveUltraProduct A U) :
    ∃ x : SeparativeQuotient A U, sepToUltra A U x = q := by
  obtain ⟨x,hx⟩ := quotientMap_surjective A U q
  exact ⟨Quotient.mk _ x,hx⟩

theorem sepToUltra_injective (U : FreeUltrafilter) :
    ∀ {x y : SeparativeQuotient A U}, sepToUltra A U x = sepToUltra A U y → x = y := by
  intro x y h
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  obtain ⟨y,rfl⟩ := Quotient.exists_rep y
  exact Quotient.sound ((quotientMap_eq A).mp h)

theorem sepToUltra_order {U : FreeUltrafilter} (x y : SeparativeQuotient A U) :
    sepOrder A U x y ↔ ultraLe A U (sepToUltra A U x).val (sepToUltra A U y).val := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  obtain ⟨y,rfl⟩ := Quotient.exists_rep y
  exact (quotientMap_order A).symm

-- An actual order isomorphism, with no quotient-order hypothesis.
structure PosetIso (P Q : Type) (leP : P → P → Prop) (leQ : Q → Q → Prop) where
  toFun : P → Q
  invFun : Q → P
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  order_iff : ∀ x y, leP x y ↔ leQ (toFun x) (toFun y)

noncomputable def quotient_forcing_iso (U : FreeUltrafilter) :
    PosetIso (SeparativeQuotient A U) (PositiveUltraProduct A U)
      (sepOrder A U) (fun x y => ultraLe A U x.val y.val) where
  toFun := sepToUltra A U
  invFun := fun q => Classical.choose (sepToUltra_surjective A U q)
  left_inv := fun _x => sepToUltra_injective A U (Classical.choose_spec (sepToUltra_surjective A U _))
  right_inv := fun q => Classical.choose_spec (sepToUltra_surjective A U q)
  order_iff := sepToUltra_order A

theorem finite_inter_large (U : FreeUltrafilter) (P : Nat → SetN) (k : Nat)
    (h : ∀ j ≤ k, U.large (P j)) :
    U.large (fun n => ∀ j ≤ k, P j n) := by
  induction k with
  | zero =>
    exact U.mono (h 0 (by omega)) (fun n hn j hj => by
      have h0 : j = 0 := by omega
      subst j
      exact hn)
  | succ k ih =>
    apply U.mono (U.inter (ih (fun j hj => h j (by omega))) (h (k+1) (by omega)))
    intro n hn j hj
    by_cases he : j = k+1
    · rw [he]; exact hn.2
    · exact hn.1 j (by omega)

theorem leU_chain {U : FreeUltrafilter} (a : Nat → Seq B)
    (h : ∀ j, LeU A U (a (j+1)) (a j)) :
    ∀ i j, i ≤ j → LeU A U (a j) (a i) := by
  intro i j hij
  induction j with
  | zero =>
    have he : i = 0 := by omega
    subst i
    exact leU_refl A U _
  | succ j ih =>
    by_cases he : i = j+1
    · subst i; exact leU_refl A U _
    · exact leU_trans A (h j) (ih (by omega))

def DiagGood (a : Nat → Seq B) (k n : Nat) : Prop :=
  a k n ≠ A.zero ∧ ∀ j ≤ k, A.le (a k n) (a j n)

theorem diagGood_large {U : FreeUltrafilter} (a : Nat → Seq B)
    (hp : ∀ j, Positive A U (a j)) (h : ∀ j, LeU A U (a (j+1)) (a j)) :
    ∀ k, U.large (DiagGood A a k) := by
  intro k
  exact U.inter (hp k) (finite_inter_large U (fun j n => A.le (a k n) (a j n)) k
    (fun j hj => leU_chain A a h j k hj))

theorem bounded_maximum (P : Nat → Prop) (n : Nat) (h : ∃ i ≤ n, P i) :
    ∃ k ≤ n, P k ∧ ∀ j ≤ n, P j → j ≤ k := by
  classical
  induction n with
  | zero =>
    obtain ⟨i,hi,hp⟩ := h
    have he : i = 0 := by omega
    subst i
    exact ⟨0,Nat.le_refl _,hp,fun j hj _ => hj⟩
  | succ n ih =>
    by_cases he : P (n+1)
    · exact ⟨n+1,Nat.le_refl _,he,fun j hj _ => hj⟩
    · obtain ⟨i,hi,hp⟩ := h
      have hne : i ≠ n+1 := fun hh => he (hh ▸ hp)
      obtain ⟨k,hk,hP,hm⟩ := ih ⟨i,by omega,hp⟩
      refine ⟨k,by omega,hP,fun j hj hp => ?_⟩
      have hj' : j ≠ n+1 := fun hh => he (hh ▸ hp)
      exact hm j (by omega) hp

noncomputable def diagonal (a : Nat → Seq B) (n : Nat) : B := by
  classical
  exact if h : ∃ k ≤ n, DiagGood A a k n then
    a (Classical.choose (bounded_maximum (fun k => DiagGood A a k n) n h)) n else A.zero

theorem diagonal_spec (a : Nat → Seq B) {j n : Nat} (hj : j ≤ n)
    (hg : DiagGood A a j n) :
    diagonal A a n ≠ A.zero ∧ A.le (diagonal A a n) (a j n) := by
  classical
  have he : ∃ k ≤ n, DiagGood A a k n := ⟨j,hj,hg⟩
  let k := Classical.choose (bounded_maximum (fun k => DiagGood A a k n) n he)
  have hk := Classical.choose_spec (bounded_maximum (fun k => DiagGood A a k n) n he)
  have hle := hk.2.2 j hj hg
  unfold diagonal
  rw [dite_eq_left he]
  exact ⟨hk.2.1.1,hk.2.1.2 j hle⟩

-- Nonzero ultraproduct conditions are genuinely countably closed.
theorem countably_closed_sequences {U : FreeUltrafilter} (a : Nat → Seq B)
    (hp : ∀ j, Positive A U (a j)) (h : ∀ j, LeU A U (a (j+1)) (a j)) :
    ∃ b : Seq B, Positive A U b ∧ ∀ j, LeU A U b (a j) := by
  have hg := diagGood_large A a hp h
  refine ⟨diagonal A a,?_,fun j => ?_⟩
  · exact U.mono (hg 0) (fun n hn => (diagonal_spec A a (Nat.zero_le n) hn).1)
  · have htail : U.large (fun n => j ≤ n) :=
      U.cofinite ⟨j,fun n hn => hn⟩
    exact U.mono (U.inter htail (hg j)) (fun n hn => (diagonal_spec A a hn.1 hn.2).2)

theorem ultra_countably_closed (U : FreeUltrafilter) (a : Nat → PositiveUltraProduct A U)
    (h : ∀ j, ultraLe A U (a (j+1)).val (a j).val) :
    ∃ b : PositiveUltraProduct A U, ∀ j, ultraLe A U b.val (a j).val := by
  let repr := fun j => Classical.choose (quotientMap_surjective A U (a j))
  have hrepr := fun j => Classical.choose_spec (quotientMap_surjective A U (a j))
  let x := fun j => (repr j).val
  have hp : ∀ j, Positive A U (x j) := fun j => (repr j).property
  have hd : ∀ j, LeU A U (x (j+1)) (x j) := by
    intro j
    change ultraLe A U (quotientMap A U (repr (j+1))).val (quotientMap A U (repr j)).val
    rw [hrepr,hrepr]
    exact h j
  obtain ⟨b,hb,hbelow⟩ := countably_closed_sequences A x hp hd
  refine ⟨⟨ultraClass U b,hb⟩,fun j => ?_⟩
  rw [← hrepr j]
  exact hbelow j


def Atomless : Prop :=
  ∀ x, x ≠ A.zero → ∃ y, y ≠ A.zero ∧ A.le y x ∧ y ≠ x

theorem split_exists (ha : Atomless A) {x : B} (hx : x ≠ A.zero) :
    ∃ p q, p ≠ A.zero ∧ q ≠ A.zero ∧ A.le p x ∧ A.le q x ∧ A.meet p q = A.zero := by
  obtain ⟨p,hp,hpx,hne⟩ := ha x hx
  let q := A.meet x (A.neg p)
  have hq : q ≠ A.zero := fun he => hne (A.antisymm hpx ((A.le_iff x p).mpr he))
  refine ⟨p,q,hp,hq,hpx,A.meet_left x _,?_⟩
  change A.meet p (A.meet x (A.neg p)) = A.zero
  rw [← A.meet_assoc,A.meet_of_le hpx,A.meet_neg]

noncomputable def splitPair (ha : Atomless A) (x : B) : B × B := by
  classical
  exact if h : x ≠ A.zero then
    let h' := split_exists A ha h
    (Classical.choose h',Classical.choose (Classical.choose_spec h'))
  else (A.zero,A.zero)

theorem splitPair_spec (ha : Atomless A) {x : B} (hx : x ≠ A.zero) :
    (splitPair A ha x).1 ≠ A.zero ∧ (splitPair A ha x).2 ≠ A.zero ∧
      A.le (splitPair A ha x).1 x ∧ A.le (splitPair A ha x).2 x ∧
        A.meet (splitPair A ha x).1 (splitPair A ha x).2 = A.zero := by
  unfold splitPair
  rw [dite_eq_left hx]
  exact Classical.choose_spec (Classical.choose_spec (split_exists A ha hx))

theorem splitPair_le (ha : Atomless A) (x : B) :
    A.le (splitPair A ha x).1 x ∧ A.le (splitPair A ha x).2 x := by
  classical
  by_cases hx : x ≠ A.zero
  · exact ⟨(splitPair_spec A ha hx).2.2.1,(splitPair_spec A ha hx).2.2.2.1⟩
  · unfold splitPair
    rw [dite_eq_right hx]
    exact ⟨A.zero_le x,A.zero_le x⟩

theorem splitPair_disjoint (ha : Atomless A) (x : B) :
    A.meet (splitPair A ha x).1 (splitPair A ha x).2 = A.zero := by
  classical
  by_cases hx : x ≠ A.zero
  · exact (splitPair_spec A ha hx).2.2.2.2
  · unfold splitPair
    rw [dite_eq_right hx]
    exact A.meet_zero A.zero

theorem meet_mono {x x' y y' : B} (hx : A.le x x') (hy : A.le y y') :
    A.le (A.meet x y) (A.meet x' y') :=
  A.le_meet (A.trans (A.meet_left _ _) hx) (A.trans (A.meet_right _ _) hy)

theorem disjoint_down {x x' y y' : B} (hx : A.le x x') (hy : A.le y y')
    (h : A.meet x' y' = A.zero) : A.meet x y = A.zero := by
  have hle := meet_mono A hx hy
  rw [h] at hle
  exact A.antisymm hle (A.zero_le _)

theorem positive_disjoint_incompatible {U : FreeUltrafilter} {x y : Seq B}
    (hd : U.large (fun n => A.meet (x n) (y n) = A.zero)) :
    ¬ Compatible A U x y := by
  intro h
  have hpair := (compatible_iff_meet A).mp h
  have hc : U.large (Compl (Support A (meetSeq A x y))) :=
    U.mono hd (fun n hn he => he hn)
  exact U.not_compl hpair hc

theorem no_common_ultra_lower {U : FreeUltrafilter} {x y z : Seq B}
    (hd : U.large (fun n => A.meet (x n) (y n) = A.zero))
    (hz : Positive A U z) (hzx : LeU A U z x) (hzy : LeU A U z y) : False := by
  apply U.proper
  apply U.mono (U.inter hz (U.inter (U.inter hzx hzy) hd))
  intro n hn
  have hle := A.le_meet hn.2.1.1 hn.2.1.2
  rw [hn.2.2] at hle
  exact hn.1 (A.antisymm hle (A.zero_le _))

def IncompatibleUltra (U : FreeUltrafilter) (x y : PositiveUltraProduct A U) : Prop :=
  ¬ ∃ z : PositiveUltraProduct A U, ultraLe A U z.val x.val ∧ ultraLe A U z.val y.val

theorem ultra_disjoint_incompatible {U : FreeUltrafilter} {x y : Seq B}
    (hx : Positive A U x) (hy : Positive A U y)
    (hd : U.large (fun n => A.meet (x n) (y n) = A.zero)) :
    IncompatibleUltra A U ⟨ultraClass U x,hx⟩ ⟨ultraClass U y,hy⟩ := by
  rintro ⟨z,hzx,hzy⟩
  obtain ⟨z',hz⟩ := z
  obtain ⟨w,rfl⟩ := Quotient.exists_rep z'
  exact no_common_ultra_lower A hd hz hzx hzy

theorem ultra_atomless (U : FreeUltrafilter) (ha : Atomless A)
    (x : PositiveUltraProduct A U) :
    ∃ y z : PositiveUltraProduct A U, ultraLe A U y.val x.val ∧
      ultraLe A U z.val x.val ∧ IncompatibleUltra A U y z := by
  obtain ⟨a,ha'⟩ := x
  obtain ⟨w,rfl⟩ := Quotient.exists_rep a
  let p := fun n => (splitPair A ha (w n)).1
  let q := fun n => (splitPair A ha (w n)).2
  have hp : Positive A U p := U.mono ha' (fun n hn => (splitPair_spec A ha hn).1)
  have hq : Positive A U q := U.mono ha' (fun n hn => (splitPair_spec A ha hn).2.1)
  refine ⟨⟨ultraClass U p,hp⟩,⟨ultraClass U q,hq⟩,?_,?_,?_⟩
  · exact U.mono U.univ (fun n _ => (splitPair_le A ha (w n)).1)
  · exact U.mono U.univ (fun n _ => (splitPair_le A ha (w n)).2)
  · exact ultra_disjoint_incompatible A hp hq
      (U.mono U.univ (fun n _ => splitPair_disjoint A ha (w n)))

abbrev RealCode := Nat → Bool

noncomputable def piece (ha : Atomless A) (x : B) (z : RealCode) : Nat → B
  | 0 => x
  | n+1 => if z n then (splitPair A ha (piece ha x z n)).1
                  else (splitPair A ha (piece ha x z n)).2

theorem piece_step_le (ha : Atomless A) (x : B) (z : RealCode) (n : Nat) :
    A.le (piece A ha x z (n+1)) (piece A ha x z n) := by
  rw [piece]
  split
  · exact (splitPair_le A ha _).1
  · exact (splitPair_le A ha _).2

theorem piece_le (ha : Atomless A) (x : B) (z : RealCode) (n : Nat) :
    A.le (piece A ha x z n) x := by
  induction n with
  | zero => exact A.refl x
  | succ n ih => exact A.trans (piece_step_le A ha x z n) ih

theorem piece_nonzero (ha : Atomless A) {x : B} (hx : x ≠ A.zero) (z : RealCode) (n : Nat) :
    piece A ha x z n ≠ A.zero := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [piece]
    split
    · exact (splitPair_spec A ha ih).1
    · exact (splitPair_spec A ha ih).2.1

theorem piece_prefix_eq (ha : Atomless A) (x : B) {z w : RealCode} {n : Nat}
    (h : ∀ j < n, z j = w j) : piece A ha x z n = piece A ha x w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [piece,piece,h n (by omega),ih (fun j hj => h j (by omega))]

theorem piece_disjoint_of_diff (ha : Atomless A) (x : B) {z w : RealCode} {n : Nat}
    (h : ∃ j < n, z j ≠ w j) :
    A.meet (piece A ha x z n) (piece A ha x w n) = A.zero := by
  classical
  induction n with
  | zero => obtain ⟨j,hj,_⟩ := h; omega
  | succ n ih =>
    by_cases he : ∃ j < n, z j ≠ w j
    · exact disjoint_down A (piece_step_le A ha x z n) (piece_step_le A ha x w n) (ih he)
    · have hpre : ∀ j < n, z j = w j := fun j hj =>
        Classical.byContradiction (fun h => he ⟨j,hj,h⟩)
      have hn : z n ≠ w n := by
        obtain ⟨j,hj,hd⟩ := h
        have heq : j = n := by
          apply Classical.byContradiction
          intro hne
          exact he ⟨j,by omega,hd⟩
        simpa [heq] using hd
      have hh := piece_prefix_eq A ha x hpre
      rw [piece,piece,hh]
      cases hz : z n <;> cases hw : w n <;> simp [hz,hw] at hn ⊢
      · rw [A.meet_comm]
        exact splitPair_disjoint A ha _
      · exact splitPair_disjoint A ha _

def continuumAntichain (U : FreeUltrafilter) (x : PositiveUltraProduct A U) : Prop :=
  ∃ f : RealCode → PositiveUltraProduct A U,
    (∀ z, ultraLe A U (f z).val x.val) ∧
    (∀ z w, z ≠ w → IncompatibleUltra A U (f z) (f w)) ∧
    (∀ z w, f z = f w → z = w)

-- Every cone contains an antichain indexed injectively by all binary reals.
-- Distinct reals eventually choose disjoint coordinatewise pieces.
theorem ultra_continuum_antichain (U : FreeUltrafilter) (ha : Atomless A)
    (x : PositiveUltraProduct A U) : continuumAntichain A U x := by
  obtain ⟨q,hq⟩ := x
  obtain ⟨a,rfl⟩ := Quotient.exists_rep q
  let seq := fun z n => piece A ha (a n) z n
  have hp : ∀ z, Positive A U (seq z) :=
    fun z => U.mono hq (fun n hn => piece_nonzero A ha hn z n)
  let f := fun z : RealCode => (⟨ultraClass U (seq z),hp z⟩ : PositiveUltraProduct A U)
  have hincompat : ∀ z w, z ≠ w → IncompatibleUltra A U (f z) (f w) := by
    intro z w hne
    have hex : ∃ j, z j ≠ w j := by
      apply Classical.byContradiction
      intro hn
      exact hne (funext fun j => Classical.byContradiction fun h => hn ⟨j,h⟩)
    obtain ⟨j,hj⟩ := hex
    apply ultra_disjoint_incompatible A (hp z) (hp w)
    exact U.cofinite ⟨j+1,fun n hn => piece_disjoint_of_diff A ha (a n) ⟨j,by omega,hj⟩⟩
  refine ⟨f,fun z => U.mono U.univ (fun n _ => piece_le A ha (a n) z n),hincompat,?_⟩
  intro z w he
  apply Classical.byContradiction
  intro hn
  exact hincompat z w hn ⟨f z,ultraLe_refl A U (f z).val,
    by rw [← he]; exact ultraLe_refl A U (f z).val⟩


def Infinite (P : SetN) : Prop := ∀ n, ∃ m ≥ n, P m

theorem FreeUltrafilter.infinite {U : FreeUltrafilter} {P : SetN} (h : U.large P) :
    Infinite P := by
  intro n
  apply Classical.byContradiction
  intro hh
  have hc : U.large (Compl P) := U.cofinite ⟨n,fun m hm hp => hh ⟨m,hm,hp⟩⟩
  exact U.not_compl h hc

theorem infinite_mono {P Q : SetN} (h : Infinite P) (hf : ∀ n, P n → Q n) :
    Infinite Q := fun n => by obtain ⟨m,hm,hp⟩ := h n; exact ⟨m,hm,hf m hp⟩

theorem infinite_eventual {P Q : SetN} (h : Infinite P)
    (hf : Eventually (fun n => P n → Q n)) : Infinite Q := by
  obtain ⟨N,hN⟩ := hf
  intro n
  obtain ⟨m,hm,hp⟩ := h (max n N)
  exact ⟨m,by omega,hN m (by omega) hp⟩

def ModFinPositive (x : Seq B) : Prop := Infinite (Support A x)

def BaseLe (P Q : SetN) : Prop := Eventually (fun n => P n → Q n)

noncomputable def baseEmbed (P : SetN) : Seq B := trim A P (fun _ => A.one)

theorem support_baseEmbed (P : SetN) : ∀ n, Support A (baseEmbed A P) n ↔ P n := by
  classical
  intro n
  by_cases hn : P n
  · refine ⟨fun _ => hn,fun _ => ?_⟩
    change trim A P (fun _ => A.one) n ≠ A.zero
    rw [trim,ite_eq_left hn]
    exact A.nontriv
  · exact ⟨fun h => False.elim (h (by simp [baseEmbed,trim,hn])),fun h => False.elim (hn h)⟩

theorem support_mono_fin {x y : Seq B} (h : LeFin A x y) :
    BaseLe (Support A x) (Support A y) := by
  apply eventually_mono h
  intro n hn hx hy
  exact hx (A.antisymm (by change A.le (x n) (y n) at hn; rw [hy] at hn; exact hn) (A.zero_le _))

theorem baseEmbed_order {P Q : SetN} : LeFin A (baseEmbed A P) (baseEmbed A Q) ↔ BaseLe P Q := by
  constructor
  · intro h
    exact eventually_mono (support_mono_fin A h) (fun n hn hp =>
      (support_baseEmbed A Q n).mp (hn ((support_baseEmbed A P n).mpr hp)))
  · intro h
    classical
    apply eventually_mono h
    intro n hn
    change A.le (trim A P (fun _ => A.one) n) (trim A Q (fun _ => A.one) n)
    by_cases hp : P n
    · rw [trim,ite_eq_left hp,trim,ite_eq_left (hn hp)]
      exact A.refl _
    · rw [trim,ite_eq_right hp]
      exact A.zero_le _

theorem support_trim (P : SetN) (x : Seq B) (n : Nat) :
    Support A (trim A P x) n ↔ P n ∧ Support A x n := by
  classical
  by_cases hp : P n
  · simp [Support,trim,hp]
  · simp [Support,trim,hp]

-- The support map is the projection onto P(omega)/Fin; trimming is
-- the exact lifting that witnesses the forcing projection property.
theorem support_projection {x : Seq B} {P : SetN} (hp : Infinite P)
    (hle : BaseLe P (Support A x)) :
    ∃ y, ModFinPositive A y ∧ LeFin A y x ∧
      LeFin A y (baseEmbed A P) ∧ BaseLe (Support A y) P := by
  classical
  let y := trim A P x
  refine ⟨y,?_,?_,?_,⟨0,fun n _ hn => ((support_trim A P x n).mp hn).1⟩⟩
  · have h : Infinite (Inter P (Support A x)) :=
      infinite_eventual hp (eventually_mono hle (fun _ h hp => ⟨hp,h hp⟩))
    exact infinite_mono h (fun n hn => (support_trim A P x n).mpr hn)
  · refine ⟨0,fun n _ => ?_⟩
    change A.le (trim A P x n) (x n)
    by_cases hn : P n
    · rw [trim,ite_eq_left hn]; exact A.refl _
    · rw [trim,ite_eq_right hn]; exact A.zero_le _
  · refine ⟨0,fun n _ => ?_⟩
    change A.le (trim A P x n) (trim A P (fun _ => A.one) n)
    by_cases hn : P n
    · rw [trim,ite_eq_left hn,trim,ite_eq_left hn]; exact A.le_one _
    · rw [trim,ite_eq_right hn,trim,ite_eq_right hn]; exact A.refl _

def CompatibleFin (x y : Seq B) : Prop :=
  ∃ z, ModFinPositive A z ∧ LeFin A z x ∧ LeFin A z y

theorem compatibleFin_iff_support {x : Seq B} {P : SetN} :
    CompatibleFin A x (baseEmbed A P) ↔ Infinite (Inter (Support A x) P) := by
  constructor
  · rintro ⟨z,hz,hzx,hzP⟩
    have hle := eventually_inter (support_mono_fin A hzx) (support_mono_fin A hzP)
    exact infinite_eventual hz (eventually_mono hle (fun n hn hp =>
      ⟨hn.1 hp,(support_baseEmbed A P n).mp (hn.2 hp)⟩))
  · intro h
    have hp : Infinite (Inter (Support A x) P) := h
    let Q := Inter (Support A x) P
    obtain ⟨z,hz,hzx,hzQ,_⟩ := support_projection A hp
      (P := Q) (⟨0,fun n _ hn => hn.1⟩)
    have hle : BaseLe Q P := ⟨0,fun n _ hn => hn.2⟩
    exact ⟨z,hz,hzx,leFin_trans A hzQ ((baseEmbed_order A).mpr hle)⟩

-- Compatibility with every base condition in the ultrafilter is
-- equivalent to positive support in U, even before quotienting.
def InducedCondition (U : FreeUltrafilter) (x : Seq B) : Prop :=
  ∀ P, U.large P → CompatibleFin A x (baseEmbed A P)

theorem induced_condition_iff {U : FreeUltrafilter} {x : Seq B} :
    InducedCondition A U x ↔ Positive A U x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have hP := U.compl_of_not hn
    obtain ⟨n,_,hn⟩ := (compatibleFin_iff_support A).mp (h _ hP) 0
    exact hn.2 hn.1
  · intro h P hp
    exact (compatibleFin_iff_support A).mpr (U.infinite (U.inter h hp))

def ActualConditions (U : FreeUltrafilter) := {x : Seq B // InducedCondition A U x}

def induced_to_positive (U : FreeUltrafilter) (x : ActualConditions A U) : Conditions A U :=
  ⟨x.val,(induced_condition_iff A).mp x.property⟩

def positive_to_induced (U : FreeUltrafilter) (x : Conditions A U) : ActualConditions A U :=
  ⟨x.val,(induced_condition_iff A).mpr x.property⟩

def induced_poset_iso (U : FreeUltrafilter) :
    PosetIso (ActualConditions A U) (Conditions A U)
      (fun x y => LeFin A x.val y.val) (fun x y => LeFin A x.val y.val) where
  toFun := induced_to_positive A U
  invFun := positive_to_induced A U
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  order_iff := fun _ _ => Iff.rfl

#print axioms induced_condition_iff
#print axioms induced_poset_iso
#print axioms quotient_forcing_iso
#print axioms ultra_countably_closed
#print axioms ultra_atomless
#print axioms ultra_continuum_antichain
end TraceQuotient
