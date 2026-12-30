import Std

/-! Finite Laver-table core of Qi's Question 3. Identity is coded by zero. -/

namespace LTY

def size (n : Nat) := 2 ^ n

theorem size_pos (n : Nat) : 0 < size n := Nat.pow_pos (by decide)
theorem size_succ (n : Nat) : size (n+1) = 2 * size n := by
  simp [size, Nat.pow_succ, Nat.mul_comm]
theorem size_one : size 1 = 2 := rfl
theorem size_gt_one {n : Nat} (hn : 0 < n) : 1 < size n :=
  Nat.one_lt_pow (by omega) (by decide)

theorem size_mono {n m : Nat} (h : n ≤ m) : size n ≤ size m :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h

theorem size_dvd {n m : Nat} (h : n ≤ m) : size n ∣ size m := by
  refine ⟨size (m-n), ?_⟩
  unfold size
  rw [← Nat.pow_add, Nat.add_sub_of_le h]

theorem even_size {n : Nat} (h : 0 < n) : 2 ∣ size n :=
  size_dvd (by omega : 1 ≤ n)

-- The standard cyclic table equations and the ordinary reduction maps.
-- These are inputs from the finite Laver-table representation theorem,
-- not assumptions of any of the comparison-order conclusions.
structure Tables where
  op : Nat → Nat → Nat → Nat
  closed : ∀ n p q, p < size n → q < size n → op n p q < size n
  zero_left : ∀ n q, q < size n → op n 0 q = q
  zero_right : ∀ n p, p < size n → op n p 0 = 0
  first : ∀ n p, 1 < size n → p < size n → op n p 1 = (p+1) % size n
  step : ∀ n p q, p < size n → q+1 < size n →
    op n p (q+1) = op n (op n p q) (op n p 1)
  reduce : ∀ n p q, p < size (n+1) → q < size (n+1) →
    op (n+1) p q % size n = op n (p % size n) (q % size n)

namespace Tables

variable (T : Tables)

theorem growth (n p q : Nat) (hp : p < size n) (hq : q < size n) :
    T.op n p q = 0 ∨ p < T.op n p q := by
  generalize hm : size n - p = m
  induction m using Nat.strongRecOn generalizing p q with
  | ind m ih =>
    induction q with
    | zero => exact Or.inl (T.zero_right n p hp)
    | succ q iq =>
      have h1 : 1 < size n := by omega
      have hfirst := T.first n p h1 hp
      have hq' : q < size n := by omega
      have hr := T.closed n p q hp hq'
      have hr1 := T.closed n p 1 hp h1
      rw [T.step n p q hp hq]
      rcases iq hq' with he | hlt
      · rw [he, T.zero_left n _ hr1, hfirst]
        by_cases h : p+1 < size n
        · exact Or.inr (by rw [Nat.mod_eq_of_lt h]; omega)
        · left
          have heq : p+1 = size n := by omega
          simp [heq]
      · have hm' : size n - T.op n p q < m := by omega
        rcases ih _ hm' _ _ hr hr1 rfl with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)

theorem half_half (n : Nat) :
    T.op (n+1) (size n) (size n) = 0 := by
  have hsz := size_pos n
  have hd := size_succ n
  have h : size n < size (n+1) := by omega
  have hmod := T.reduce n (size n) (size n) h h
  simp [T.zero_left n 0 hsz] at hmod
  have hc := T.closed (n+1) (size n) (size n) h h
  rcases T.growth (n+1) (size n) (size n) h h with he | he
  · exact he
  · have hm := Nat.mod_eq_sub_mod (a := T.op (n+1) (size n) (size n)) (b := size n) (by omega)
    rw [Nat.mod_eq_of_lt (by omega : T.op (n+1) (size n) (size n) - size n < size n)] at hm
    omega

-- The row h-1 alternates h,0 (including its cyclic column zero).
theorem middle_row (n : Nat) (q : Nat) (hq : q < size (n+1)) :
    T.op (n+1) (size n - 1) q = if q % 2 = 1 then size n else 0 := by
  have hs := size_pos n
  have hd := size_succ n
  have hp : size n - 1 < size (n+1) := by omega
  have hlt : size n < size (n+1) := by omega
  have hf := T.first (n+1) (size n-1) (by omega) hp
  rw [show size n - 1 + 1 = size n by omega, Nat.mod_eq_of_lt hlt] at hf
  induction q with
  | zero => simp [T.zero_right _ _ hp]
  | succ q ih =>
    rw [T.step _ _ _ hp hq, ih (by omega), hf]
    by_cases he : q % 2 = 1
    · simp [he, T.half_half n, show (q+1)%2 ≠ 1 by omega]
    · simp [he, T.zero_left _ _ hlt, show (q+1)%2 = 1 by omega]

/-- An odd right argument has precisely the top as its zero-preimage.
The forward statement suffices for every injected finite comparison table. -/
theorem odd_zero_top (n : Nat) (hn : 0 < n) (p a : Nat)
    (hp : p < size n) (ha : a < size n) (hodd : a % 2 = 1)
    (hz : T.op n p a = 0) : p = size n - 1 := by
  induction n generalizing p a with
  | zero => omega
  | succ n ih =>
    by_cases hn' : n = 0
    · subst n
      have ha' : a = 1 := by simp [size] at ha; omega
      have hp' : p = 0 ∨ p = 1 := by simp [size] at hp; omega
      rcases hp' with h | h
      · subst p
        rw [T.zero_left _ _ ha] at hz
        omega
      · simpa [size] using h
    · have hs := size_pos n
      have hd := size_succ n
      have h2 : 2 ∣ size n := by
        obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
        exact ⟨size k, size_succ k⟩
      have hmod := T.reduce n p a hp ha
      rw [hz, Nat.zero_mod] at hmod
      have hodd' : a % size n % 2 = 1 := by
        rw [Nat.mod_mod_of_dvd _ h2, hodd]
      have hlow := ih (by omega) (p % size n) (a % size n)
        (Nat.mod_lt _ hs) (Nat.mod_lt _ hs) hodd' hmod.symm
      by_cases hp' : p < size n
      · rw [Nat.mod_eq_of_lt hp'] at hlow
        rw [hlow, T.middle_row n a ha] at hz
        simp [hodd] at hz
        omega
      · rw [Nat.mod_eq_sub_mod (by omega : p ≥ size n),
          Nat.mod_eq_of_lt (by omega : p - size n < size n)] at hlow
        omega

theorem reduce_to (n m p q : Nat) (h : n ≤ m) (hp : p < size m) (hq : q < size m) :
    T.op m p q % size n = T.op n (p % size n) (q % size n) := by
  induction m generalizing p q with
  | zero =>
    have he : n = 0 := by omega
    subst n
    rw [Nat.mod_eq_of_lt (T.closed _ _ _ hp hq), Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq]
  | succ m ih =>
    by_cases he : n = m+1
    · subst n
      rw [Nat.mod_eq_of_lt (T.closed _ _ _ hp hq), Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq]
    · have hn : n ≤ m := by omega
      have hs := size_pos m
      rw [← Nat.mod_mod_of_dvd (T.op (m+1) p q) (size_dvd hn), T.reduce m p q hp hq,
        ih _ _ hn (Nat.mod_lt _ hs) (Nat.mod_lt _ hs),
        Nat.mod_mod_of_dvd _ (size_dvd hn), Nat.mod_mod_of_dvd _ (size_dvd hn)]

end Tables

/-- Inclusion at a common critical cut induces an injective application homomorphism. -/
structure Hom (T : Tables) (n m : Nat) where
  map : Nat → Nat
  closed : ∀ p, p < size n → map p < size m
  zero : map 0 = 0
  inj : ∀ p q, p < size n → q < size n → map p = map q → p = q
  mul : ∀ p q, p < size n → q < size n →
    map (T.op n p q) = T.op m (map p) (map q)

namespace Hom

variable {T : Tables} {n m : Nat} (f : Hom T n m)

theorem step_lt (p : Nat) (hp : p+1 < size n) : f.map p < f.map (p+1) := by
  have h1 : 1 < size n := by omega
  have hp' : p < size n := by omega
  have h := f.mul p 1 hp' h1
  rw [T.first _ _ h1 hp', Nat.mod_eq_of_lt hp] at h
  have hz : f.map (p+1) ≠ 0 := by
    intro he
    have eq := f.inj (p+1) 0 hp (size_pos n) (he.trans f.zero.symm)
    omega
  rcases T.growth m _ _ (f.closed p hp') (f.closed 1 h1) with he | he
  · exact False.elim (hz (h.trans he))
  · simpa only [← h] using he

theorem mono_on (p q : Nat) (hpq : p ≤ q) (hq : q < size n) :
    f.map p ≤ f.map q := by
  induction q with
  | zero =>
    have : p = 0 := by omega
    simp [this]
  | succ q ih =>
    by_cases he : p = q+1
    · simp [he]
    · exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_of_lt (f.step_lt q hq))

theorem lt_iff (p q : Nat) (hp : p < size n) (hq : q < size n) :
    f.map p < f.map q ↔ p < q := by
  constructor
  · intro h
    by_cases h' : p < q
    · exact h'
    · have := f.mono_on q p (by omega) hp
      omega
  · intro h
    have hle := f.mono_on p q (by omega) hq
    by_cases hn : f.map p < f.map q
    · exact hn
    · have he := f.inj p q hp hq (by omega)
      omega

theorem top (hn : 0 < n) (hm : 0 < m) (hodd : f.map 1 % 2 = 1) :
    f.map (size n - 1) = size m - 1 := by
  have h1 := size_gt_one hn
  have hp : size n - 1 < size n := by omega
  have he := f.mul (size n - 1) 1 hp h1
  rw [T.first _ _ h1 hp, show size n - 1 + 1 = size n by omega,
    Nat.mod_self, f.zero] at he
  exact T.odd_zero_top m hm _ _ (f.closed _ hp) (f.closed _ h1) hodd he.symm

/-- At a strict increase of table sizes, the old generator is not the new generator. -/
theorem generator_gt (hn : 0 < n) (hh : n < m) : 1 < f.map 1 := by
  have hs := size_gt_one hn
  have hsm : size n < size m := Nat.pow_lt_pow_right (by decide) hh
  have hm : 1 < size m := by omega
  have hpos := (f.lt_iff 0 1 (size_pos n) hs).mpr (by decide)
  rw [f.zero] at hpos
  by_cases h : 1 < f.map 1
  · exact h
  exfalso
  have he : f.map 1 = 1 := by omega
  have all : ∀ p, p < size n → f.map p = p := by
    intro p hp
    induction p with
    | zero => exact f.zero
    | succ p ih =>
      have hp' : p < size n := by omega
      have mul := f.mul p 1 hp' hs
      rw [T.first _ _ hs hp', Nat.mod_eq_of_lt hp, ih hp', he,
        T.first _ _ hm (by omega), Nat.mod_eq_of_lt (by omega : p+1 < size m)] at mul
      exact mul
  have ht : size n - 1 < size n := by omega
  have mul := f.mul (size n - 1) 1 ht hs
  rw [T.first _ _ hs ht, show size n - 1 + 1 = size n by omega, Nat.mod_self,
    f.zero, all _ ht, he, T.first _ _ hm (by omega),
    show size n - 1 + 1 = size n by omega, Nat.mod_eq_of_lt hsm] at mul
  omega

/-- A strictly increasing injection into an equal finite interval is the identity. -/
theorem map_eq_of_size_eq (hs : size n = size m) (p : Nat) (hp : p < size n) :
    f.map p = p := by
  have hdist : ∀ q, q < size n → ∀ r, r ≤ q → f.map r + (q-r) ≤ f.map q := by
    intro q hq
    induction q with
    | zero =>
      intro r hr
      have he : r = 0 := by omega
      simp [he]
    | succ q ih =>
      intro r hr
      by_cases he : r = q+1
      · simp [he]
      · have h := ih (by omega) r (by omega)
        have h' := f.step_lt q hq
        omega
  have hlow := hdist p hp 0 (by omega)
  rw [f.zero] at hlow
  have ht : size n - 1 < size n := by omega
  have hhi := hdist (size n-1) ht p (by omega)
  have hbound := f.closed (size n-1) ht
  omega

end Hom

/-- The top block of a larger Laver table is a copy of the smaller table,
with zero retained as identity. -/
def upperMap (n m p : Nat) : Nat := if p = 0 then 0 else size m - size n + p

private theorem offset_mod (n m : Nat) (h : n ≤ m) :
    (size m - size n) % size n = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (size_dvd h) (Nat.dvd_refl _))

private theorem offset_add_mod (n m p : Nat) (h : n ≤ m) (hp : p < size n) :
    (size m - size n + p) % size n = p := by
  rw [Nat.add_mod, offset_mod n m h, Nat.mod_eq_of_lt hp, Nat.zero_add, Nat.mod_eq_of_lt hp]

theorem upper_residue (n m p : Nat) (h : n ≤ m) (hp : p < size n) :
    upperMap n m p % size n = p := by
  by_cases he : p = 0
  · simp [upperMap, he]
  · simp only [upperMap, he, ↓reduceIte]
    exact offset_add_mod n m p h hp

private theorem upper_bound (n m p : Nat) (h : n ≤ m) (hp : p < size n) :
    upperMap n m p < size m := by
  have hle := size_mono h
  by_cases he : p = 0
  · simpa [upperMap, he] using size_pos m
  · simp only [upperMap, he, ↓reduceIte]; omega

def upperHom (T : Tables) (n m : Nat) (h : n ≤ m) : Hom T n m where
  map := upperMap n m
  closed p hp := upper_bound n m p h hp
  zero := rfl
  inj p q hp hq he := by
    rw [← upper_residue n m p h hp, ← upper_residue n m q h hq, he]
  mul p q hp hq := by
    have hle := size_mono h
    have hpb := upper_bound n m p h hp
    have hqb := upper_bound n m q h hq
    by_cases hzero : p = 0
    · subst p
      rw [T.zero_left _ _ hq]
      change upperMap n m q = T.op m 0 (upperMap n m q)
      rw [T.zero_left _ _ hqb]
    · by_cases hqzero : q = 0
      · subst q
        rw [T.zero_right _ _ hp]
        change 0 = T.op m (upperMap n m p) 0
        rw [T.zero_right _ _ hpb]
      · let r := T.op m (upperMap n m p) (upperMap n m q)
        have hr : r < size m := T.closed _ _ _ hpb hqb
        have hred : r % size n = T.op n p q := by
          rw [T.reduce_to n m _ _ h hpb hqb, upper_residue n m p h hp,
            upper_residue n m q h hq]
        change upperMap n m (T.op n p q) = r
        rcases T.growth m _ _ hpb hqb with he | he
        · change r = 0 at he
          rw [he, Nat.zero_mod] at hred
          rw [← hred, he]
          rfl
        · change upperMap n m p < r at he
          simp only [upperMap, hzero, ↓reduceIte] at he
          have hb : r - (size m-size n) < size n := by omega
          have hrmod : r % size n = r - (size m-size n) := by
            calc
              r % size n = (size m-size n+(r-(size m-size n))) % size n :=
                congrArg (fun x => x % size n) (by omega)
              _ = _ := offset_add_mod n m _ h hb
          rw [← hred, hrmod]
          have hp' : r - (size m-size n) ≠ 0 := by omega
          simp only [upperMap, hp', ↓reduceIte]
          omega

/-- The finite quotients at a fixed cut. The
ordinary finite quotient identifications give the maps; coherence means
comparison is taken at a common later stage. Oddness is the equal-critical-
point property (after discarding the finite initial segment). -/
structure Yarn (T : Tables) where
  depth : Nat → Nat
  stable : Nat
  monotone : ∀ i j, i ≤ j → depth i ≤ depth j
  trans : ∀ i j, i ≤ j → Hom T (depth i) (depth j)
  ident : ∀ i p (_hp : p < size (depth i)), (trans i i (Nat.le_refl i)).map p = p
  comp : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k) p, p < size (depth i) →
    (trans j k hjk).map ((trans i j hij).map p) = (trans i k (Nat.le_trans hij hjk)).map p
  odd : ∀ i j (hij : i ≤ j), stable ≤ i → 0 < depth i → (trans i j hij).map 1 % 2 = 1

namespace Yarn

variable {T : Tables} (Y : Yarn T)

abbrev Code := Σ i : Nat, Fin (size (Y.depth i))

def read (x : Y.Code) (k : Nat) (h : x.1 ≤ k) : Nat :=
  (Y.trans x.1 k h).map x.2.val

theorem read_bound (x : Y.Code) (k : Nat) (h : x.1 ≤ k) :
    Y.read x k h < size (Y.depth k) :=
  (Y.trans x.1 k h).closed _ x.2.isLt

theorem read_self (x : Y.Code) : Y.read x x.1 (Nat.le_refl _) = x.2.val :=
  Y.ident _ _ x.2.isLt

theorem read_comp (x : Y.Code) (j k : Nat) (hx : x.1 ≤ j) (hj : j ≤ k) :
    (Y.trans j k hj).map (Y.read x j hx) = Y.read x k (Nat.le_trans hx hj) :=
  Y.comp _ _ _ hx hj _ x.2.isLt

def Less (x y : Y.Code) : Prop :=
  Y.read x (max x.1 y.1) (Nat.le_max_left ..) <
    Y.read y (max x.1 y.1) (Nat.le_max_right ..)

def Same (x y : Y.Code) : Prop :=
  Y.read x (max x.1 y.1) (Nat.le_max_left ..) =
    Y.read y (max x.1 y.1) (Nat.le_max_right ..)

theorem less_at (x y : Y.Code) (k : Nat) (hx : x.1 ≤ k) (hy : y.1 ≤ k) :
    Y.Less x y ↔ Y.read x k hx < Y.read y k hy := by
  let j := max x.1 y.1
  have hj : j ≤ k := by dsimp [j]; omega
  have hx' : x.1 ≤ j := Nat.le_max_left ..
  have hy' : y.1 ≤ j := Nat.le_max_right ..
  change Y.read x j hx' < Y.read y j hy' ↔ _
  rw [← Y.read_comp x j k hx' hj, ← Y.read_comp y j k hy' hj]
  exact ((Y.trans j k hj).lt_iff _ _ (Y.read_bound x j hx') (Y.read_bound y j hy')).symm

theorem same_at (x y : Y.Code) (k : Nat) (hx : x.1 ≤ k) (hy : y.1 ≤ k) :
    Y.Same x y ↔ Y.read x k hx = Y.read y k hy := by
  let j := max x.1 y.1
  have hj : j ≤ k := by dsimp [j]; omega
  have hx' : x.1 ≤ j := Nat.le_max_left ..
  have hy' : y.1 ≤ j := Nat.le_max_right ..
  change Y.read x j hx' = Y.read y j hy' ↔ _
  rw [← Y.read_comp x j k hx' hj, ← Y.read_comp y j k hy' hj]
  exact ⟨congrArg (Y.trans j k hj).map,
    (Y.trans j k hj).inj _ _ (Y.read_bound x j hx') (Y.read_bound y j hy')⟩

def setoid : Setoid Y.Code where
  r := Y.Same
  iseqv := by
    constructor
    · intro x
      exact (Y.same_at x x x.1 (by omega) (by omega)).mpr rfl
    · intro x y h
      exact (Y.same_at y x (max x.1 y.1) (by omega) (by omega)).mpr
        ((Y.same_at x y (max x.1 y.1) (by omega) (by omega)).mp h).symm
    · intro x y z hxy hyz
      let k := max (max x.1 y.1) z.1
      have hx : x.1 ≤ k := by dsimp [k]; omega
      have hy : y.1 ≤ k := by dsimp [k]; omega
      have hz : z.1 ≤ k := by dsimp [k]; omega
      exact (Y.same_at x z k hx hz).mpr
        (((Y.same_at x y k hx hy).mp hxy).trans ((Y.same_at y z k hy hz).mp hyz))

abbrev Comparison := Quotient Y.setoid

def cls (x : Y.Code) : Y.Comparison := Quotient.mk _ x

theorem less_respects (x x' y y' : Y.Code) (hx : Y.Same x x') (hy : Y.Same y y') :
    Y.Less x y ↔ Y.Less x' y' := by
  let k := max (max x.1 x'.1) (max y.1 y'.1)
  have hx1 : x.1 ≤ k := by dsimp [k]; omega
  have hx2 : x'.1 ≤ k := by dsimp [k]; omega
  have hy1 : y.1 ≤ k := by dsimp [k]; omega
  have hy2 : y'.1 ≤ k := by dsimp [k]; omega
  rw [Y.less_at x y k hx1 hy1, Y.less_at x' y' k hx2 hy2,
    (Y.same_at x x' k hx1 hx2).mp hx, (Y.same_at y y' k hy1 hy2).mp hy]

def lt (x y : Y.Comparison) : Prop :=
  Quotient.liftOn₂ x y Y.Less (fun _ _ _ _ hx hy => propext (Y.less_respects _ _ _ _ hx hy))

theorem lt_cls (x y : Y.Code) : Y.lt (Y.cls x) (Y.cls y) ↔ Y.Less x y := Iff.rfl

def topCode (i : Nat) : Y.Code :=
  ⟨i, ⟨size (Y.depth i)-1, Nat.sub_lt (size_pos _) (by decide)⟩⟩

theorem read_top (i k : Nat) (h : i ≤ k) (hs : Y.stable ≤ i) (hi : 0 < Y.depth i) :
    Y.read (Y.topCode i) k h = size (Y.depth k) - 1 :=
  (Y.trans i k h).top hi (Nat.lt_of_lt_of_le hi (Y.monotone i k h)) (Y.odd i k h hs hi)

/-- A zero-depth tail is a singleton. Otherwise the common top of the
positive-depth stabilized tail is greatest in the entire quotient. -/
theorem greatest : ∃ z : Y.Comparison, ∀ x : Y.Comparison, x = z ∨ Y.lt x z := by
  classical
  by_cases hpos : ∃ i, 0 < Y.depth i
  · obtain ⟨j, hj⟩ := hpos
    let i := max j Y.stable
    have hs : Y.stable ≤ i := Nat.le_max_right ..
    have hi : 0 < Y.depth i := Nat.lt_of_lt_of_le hj (Y.monotone j i (Nat.le_max_left ..))
    refine ⟨Y.cls (Y.topCode i), ?_⟩
    intro x
    refine Quotient.inductionOn x ?_
    intro c
    let k := max c.1 i
    have hc : c.1 ≤ k := Nat.le_max_left ..
    have hk : i ≤ k := Nat.le_max_right ..
    have htop := Y.read_top i k hk hs hi
    have hbound := Y.read_bound c k hc
    rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hbound) with h | h
    · right
      exact (Y.lt_cls _ _).mpr ((Y.less_at _ _ k hc hk).mpr (by rw [htop]; exact h))
    · left
      exact Quotient.sound ((Y.same_at _ _ k hc hk).mpr (by rw [htop]; exact h))
  · refine ⟨Y.cls (Y.topCode 0), ?_⟩
    intro x
    refine Quotient.inductionOn x ?_
    intro c
    have he : Y.depth c.1 = 0 := by
      by_cases hn : 0 < Y.depth c.1
      · exact False.elim (hpos ⟨c.1, hn⟩)
      · omega
    have h1 := Y.read_bound c c.1 (Nat.le_refl _)
    have h2 := Y.read_bound (Y.topCode 0) c.1 (Nat.zero_le _)
    rw [he, show size 0 = 1 by rfl] at h1 h2
    exact Or.inl (Quotient.sound ((Y.same_at _ _ c.1 (Nat.le_refl _) (Nat.zero_le _)).mpr (by omega)))

def gen (i : Nat) (hi : 0 < Y.depth i) : Y.Code := ⟨i, ⟨1, size_gt_one hi⟩⟩

theorem gen_strict (i j : Nat) (hij : i ≤ j) (hi : 0 < Y.depth i) (h : Y.depth i < Y.depth j) :
    Y.lt (Y.cls (Y.gen j (by omega))) (Y.cls (Y.gen i hi)) := by
  apply (Y.lt_cls _ _).mpr
  apply (Y.less_at _ _ j (Nat.le_refl _) hij).mpr
  change (Y.trans j j (Nat.le_refl j)).map 1 < (Y.trans i j hij).map 1
  rw [Y.ident j 1 (size_gt_one (by omega : 0 < Y.depth j))]
  exact (Y.trans i j hij).generator_gt hi h

/-- Infinite predecessor counts force non-well-foundedness of the actual
quotient comparison relation, regardless of the initial finite stages. -/
theorem not_wellFounded (hu : ∀ i, ∃ j, i ≤ j ∧ Y.depth i < Y.depth j) :
    ¬ WellFounded Y.lt := by
  intro hw
  have aux (x : Y.Comparison) : ∀ i (hi : 0 < Y.depth i), x ≠ Y.cls (Y.gen i hi) := by
    induction x using hw.induction with
    | h x ih =>
      intro i hi he
      obtain ⟨j, hij, hj⟩ := hu i
      have hlt := Y.gen_strict i j hij hi hj
      rw [← he] at hlt
      exact ih _ hlt j (by omega) rfl
  obtain ⟨i, _, hi⟩ := hu 0
  have hp : 0 < Y.depth i := by omega
  exact aux (Y.cls (Y.gen i hp)) i hp rfl

theorem lt_irrefl (x : Y.Comparison) : ¬ Y.lt x x := by
  refine Quotient.inductionOn x ?_
  intro c
  exact fun h => Nat.lt_irrefl _ ((Y.lt_cls c c).mp h)

theorem lt_trans (x y z : Y.Comparison) (hxy : Y.lt x y) (hyz : Y.lt y z) :
    Y.lt x z := by
  revert hxy hyz
  refine Quotient.inductionOn x ?_
  intro a
  refine Quotient.inductionOn y ?_
  intro b
  refine Quotient.inductionOn z ?_
  intro c h1 h2
  let k := max (max a.1 b.1) c.1
  have ha : a.1 ≤ k := by dsimp [k]; omega
  have hb : b.1 ≤ k := by dsimp [k]; omega
  have hc : c.1 ≤ k := by dsimp [k]; omega
  exact (Y.lt_cls _ _).mpr ((Y.less_at _ _ k ha hc).mpr
    (Nat.lt_trans ((Y.less_at _ _ k ha hb).mp h1) ((Y.less_at _ _ k hb hc).mp h2)))

theorem lt_trichotomy (x y : Y.Comparison) : Y.lt x y ∨ x = y ∨ Y.lt y x := by
  refine Quotient.inductionOn x ?_
  intro a
  refine Quotient.inductionOn y ?_
  intro b
  let k := max a.1 b.1
  have ha : a.1 ≤ k := Nat.le_max_left ..
  have hb : b.1 ≤ k := Nat.le_max_right ..
  rcases Nat.lt_trichotomy (Y.read a k ha) (Y.read b k hb) with h | h | h
  · exact Or.inl ((Y.lt_cls _ _).mpr ((Y.less_at _ _ k ha hb).mpr h))
  · exact Or.inr (Or.inl (Quotient.sound ((Y.same_at _ _ k ha hb).mpr h)))
  · exact Or.inr (Or.inr ((Y.lt_cls _ _).mpr ((Y.less_at _ _ k hb ha).mpr h)))

/-- If the finite predecessor count stabilizes at d, the quotient is exactly
the finite order of size 2^d (bijection plus order preservation/reflection). -/
theorem finite_order (N d : Nat) (hstable : ∀ i, N ≤ i → Y.depth i = d) :
    ∃ e : Fin (size d) → Y.Comparison,
      (∀ a b, e a = e b → a = b) ∧
      (∀ x, ∃ a, e a = x) ∧
      (∀ a b, Y.lt (e a) (e b) ↔ a < b) := by
  have hN := hstable N (Nat.le_refl _)
  let c : Fin (size d) → Y.Code := fun a => ⟨N, ⟨a.val, by rw [hN]; exact a.isLt⟩⟩
  have hread (a : Fin (size d)) (i : Nat) (hi : N ≤ i) :
      Y.read (c a) i hi = a.val := by
    exact (Y.trans N i hi).map_eq_of_size_eq (by rw [hN, hstable i hi]) _
      (by change a.val < size (Y.depth N); rw [hN]; exact a.isLt)
  refine ⟨fun a => Y.cls (c a), ?_, ?_, ?_⟩
  · intro a b he
    have h := (Y.same_at (c a) (c b) N (Nat.le_refl _) (Nat.le_refl _)).mp
      (Quotient.exact he)
    rw [hread a N (Nat.le_refl _), hread b N (Nat.le_refl _)] at h
    exact Fin.ext h
  · intro x
    refine Quotient.inductionOn x ?_
    intro z
    let i := max N z.1
    have hi : N ≤ i := Nat.le_max_left ..
    have hz : z.1 ≤ i := Nat.le_max_right ..
    let a : Fin (size d) := ⟨Y.read z i hz, by
      rw [← hstable i hi]; exact Y.read_bound z i hz⟩
    refine ⟨a, Quotient.sound ((Y.same_at (c a) z i hi hz).mpr ?_)⟩
    exact hread a i hi
  · intro a b
    rw [Y.lt_cls, Y.less_at (c a) (c b) N (Nat.le_refl _) (Nat.le_refl _),
      hread a N (Nat.le_refl _), hread b N (Nat.le_refl _)]
    rfl

theorem not_wellFounded_of_unbounded (hu : ∀ d, ∃ i, d < Y.depth i) :
    ¬ WellFounded Y.lt := by
  apply Y.not_wellFounded
  intro i
  obtain ⟨j, hj⟩ := hu (Y.depth i)
  exact ⟨max i j, Nat.le_max_left ..,
    Nat.lt_of_lt_of_le hj (Y.monotone j (max i j) (Nat.le_max_right ..))⟩

private theorem attained_bound (b : Nat) (hb : ∀ i, Y.depth i ≤ b) :
    ∃ N, ∀ i, Y.depth i ≤ Y.depth N := by
  classical
  induction b with
  | zero => exact ⟨0, fun i => by have := hb i; omega⟩
  | succ b ih =>
    by_cases h : ∃ N, Y.depth N = b+1
    · obtain ⟨N, hN⟩ := h
      exact ⟨N, fun i => by rw [hN]; exact hb i⟩
    · apply ih
      intro i
      have hi := hb i
      by_cases he : Y.depth i = b+1
      · exact False.elim (h ⟨i, he⟩)
      · omega

theorem wellFounded_of_stable (N d : Nat) (hs : ∀ i, N ≤ i → Y.depth i = d) :
    WellFounded Y.lt := by
  classical
  obtain ⟨e, _, hsurj, horder⟩ := Y.finite_order N d hs
  let rank : Y.Comparison → Nat := fun x => (Classical.choose (hsurj x)).val
  have hsub : ∀ x y, Y.lt x y → rank x < rank y := by
    intro x y h
    have hx := Classical.choose_spec (hsurj x)
    have hy := Classical.choose_spec (hsurj y)
    exact (horder _ _).mp (by rw [hx, hy]; exact h)
  exact Subrelation.wf (fun {_ _} h => hsub _ _ h) (InvImage.wf rank Nat.lt_wfRel.wf)

/-- Exact dichotomy: the comparison quotient is well-founded iff the
sequence of finite predecessor counts is bounded. -/
theorem wellFounded_iff_bounded : WellFounded Y.lt ↔ ∃ b, ∀ i, Y.depth i ≤ b := by
  classical
  constructor
  · intro hw
    by_cases h : ∃ b, ∀ i, Y.depth i ≤ b
    · exact h
    · exfalso
      apply Y.not_wellFounded_of_unbounded _ hw
      intro d
      by_cases he : ∃ i, d < Y.depth i
      · exact he
      · exact False.elim (h ⟨d, fun i => by
          by_cases hi : d < Y.depth i
          · exact False.elim (he ⟨i, hi⟩)
          · omega⟩)
  · rintro ⟨b, hb⟩
    obtain ⟨N, hN⟩ := Y.attained_bound b hb
    apply Y.wellFounded_of_stable N (Y.depth N)
    intro i hi
    exact Nat.le_antisymm (hN i) (Y.monotone N i hi)

end Yarn

/-- Explicit coherent positive-depth yarn in the finite-table category.
This is algebraic; it does not assert that the yarn comes from rank embeddings. -/
def upperYarn (T : Tables) : Yarn T where
  depth i := i+1
  stable := 0
  monotone i j h := Nat.succ_le_succ h
  trans i j h := upperHom T (i+1) (j+1) (Nat.succ_le_succ h)
  ident i p _ := by
    change upperMap (i+1) (i+1) p = p
    by_cases he : p = 0 <;> simp [upperMap, he]
  comp i j k hij hjk p _ := by
    change upperMap (j+1) (k+1) (upperMap (i+1) (j+1) p) = upperMap (i+1) (k+1) p
    have h1 : size (i+1) ≤ size (j+1) := size_mono (by omega)
    have h2 : size (j+1) ≤ size (k+1) := size_mono (by omega)
    by_cases he : p = 0
    · simp [upperMap, he]
    · simp only [upperMap, he, ↓reduceIte]
      have hp : size (j+1) - size (i+1) + p ≠ 0 := by omega
      simp only [hp, ↓reduceIte]
      omega
  odd i j h _ _ := by
    change upperMap (i+1) (j+1) 1 % 2 = 1
    have he := Nat.mod_eq_zero_of_dvd (Nat.dvd_sub
      (even_size (Nat.zero_lt_succ j)) (even_size (Nat.zero_lt_succ i)))
    simp only [upperMap, Nat.one_ne_zero, ↓reduceIte]
    rw [Nat.add_mod, he]

theorem algebraic_counterexample (T : Tables) :
    (∃ z : (upperYarn T).Comparison, ∀ x, x = z ∨ (upperYarn T).lt x z) ∧
      ¬ WellFounded (upperYarn T).lt :=
  ⟨(upperYarn T).greatest, (upperYarn T).not_wellFounded_of_unbounded
    (fun d => ⟨d, Nat.lt_succ_self d⟩)⟩

#print axioms Tables.odd_zero_top
#print axioms Yarn.greatest
#print axioms Yarn.not_wellFounded
#print axioms Yarn.finite_order
#print axioms Yarn.wellFounded_iff_bounded
#print axioms algebraic_counterexample

end LTY
