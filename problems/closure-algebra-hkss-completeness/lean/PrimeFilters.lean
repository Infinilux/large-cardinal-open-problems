import Std

namespace HKSS

/-- The bounded distributive lattice and Heyting adjunction used in the
Boolean envelope construction. A direct interface keeps the development
independent of a particular bundled algebra library. -/
structure Heyting (H : Type) where
  le : H → H → Prop
  bot : H
  top : H
  meet : H → H → H
  join : H → H → H
  imp : H → H → H
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  antisymm : ∀ {a b}, le a b → le b a → a=b
  bot_le : ∀ a, le bot a
  le_top : ∀ a, le a top
  meet_le_left : ∀ a b, le (meet a b) a
  meet_le_right : ∀ a b, le (meet a b) b
  le_meet : ∀ {a b c}, le a b → le a c → le a (meet b c)
  le_join_left : ∀ a b, le a (join a b)
  le_join_right : ∀ a b, le b (join a b)
  join_le : ∀ {a b c}, le a c → le b c → le (join a b) c
  distribute : ∀ a b c, meet a (join b c) = join (meet a b) (meet a c)
  adjoint : ∀ a b c, le (meet a b) c ↔ le a (imp b c)

namespace Heyting
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {H : Type} (A : Heyting H)

theorem meet_mono {a b c d : H} (h : A.le a c) (k : A.le b d) :
    A.le (A.meet a b) (A.meet c d) :=
  A.le_meet (A.trans (A.meet_le_left a b) h) (A.trans (A.meet_le_right a b) k)

theorem meet_eq_left {a b : H} (h : A.le a b) : A.meet a b = a :=
  A.antisymm (A.meet_le_left a b) (A.le_meet (A.refl a) h)

theorem meet_top (a : H) : A.meet a A.top = a := A.meet_eq_left (A.le_top a)

theorem top_meet (a : H) : A.meet A.top a = a :=
  A.antisymm (A.meet_le_right A.top a) (A.le_meet (A.le_top a) (A.refl a))

theorem imp_top_iff (a b : H) : A.imp a b = A.top ↔ A.le a b := by
  constructor
  · intro h
    have h' : A.le A.top (A.imp a b) := h ▸ A.refl _
    have h'' := (A.adjoint A.top a b).mpr h'
    rwa [A.top_meet] at h''
  · intro h
    apply A.antisymm (A.le_top _)
    apply (A.adjoint A.top a b).mp
    rwa [A.top_meet]

/-- Prime proper filters presented as Boolean-valued membership in Prop. -/
structure PrimeFilter where
  has : H → Prop
  top_mem : has A.top
  bot_not_mem : ¬ has A.bot
  upward : ∀ {a b}, has a → A.le a b → has b
  meet_mem : ∀ {a b}, has a → has b → has (A.meet a b)
  prime : ∀ {a b}, has (A.join a b) → has a ∨ has b

theorem PrimeFilter.meet_iff (P : A.PrimeFilter) (a b : H) :
    P.has (A.meet a b) ↔ P.has a ∧ P.has b :=
  ⟨fun h => ⟨P.upward h (A.meet_le_left a b),P.upward h (A.meet_le_right a b)⟩,
    fun h => P.meet_mem h.1 h.2⟩

theorem PrimeFilter.join_iff (P : A.PrimeFilter) (a b : H) :
    P.has (A.join a b) ↔ P.has a ∨ P.has b :=
  ⟨P.prime,fun h => h.elim (fun h => P.upward h (A.le_join_left a b))
    (fun h => P.upward h (A.le_join_right a b))⟩

/-- Countable prime-filter separation via a descending greedy chain.
At stage n add e(n) to the filter exactly when the resulting meet does
not lie below b. No maximal-filter/Zorn premise is needed. -/
noncomputable def chain (e : Nat → H) (a b : H) : Nat → H :=
  fun n => Nat.rec a (fun i p => if A.le (A.meet p (e i)) b then p else A.meet p (e i)) n

theorem chain_zero (e : Nat → H) (a b : H) : A.chain e a b 0=a := rfl

theorem chain_succ (e : Nat → H) (a b : H) (n : Nat) :
    A.chain e a b (n+1) = (if A.le (A.meet (A.chain e a b n) (e n)) b
      then A.chain e a b n else A.meet (A.chain e a b n) (e n)) := rfl

theorem chain_downstep (e : Nat → H) (a b : H) (n : Nat) :
    A.le (A.chain e a b (n+1)) (A.chain e a b n) := by
  rw [A.chain_succ]
  split
  · exact A.refl _
  · exact A.meet_le_left _ _

theorem chain_down (e : Nat → H) (a b : H) {i j : Nat} (h : i ≤ j) :
    A.le (A.chain e a b j) (A.chain e a b i) := by
  induction j with
  | zero =>
    have : i=0 := by omega
    subst i
    exact A.refl _
  | succ j ih =>
    by_cases h' : i≤j
    · exact A.trans (A.chain_downstep e a b j) (ih h')
    · have : i=j+1 := by omega
      subst i
      exact A.refl _

theorem chain_not_le (e : Nat → H) {a b : H} (h : ¬ A.le a b) (n : Nat) :
    ¬ A.le (A.chain e a b n) b := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [A.chain_succ]
    split
    · exact ih
    · assumption

def generated (e : Nat → H) (a b x : H) : Prop :=
  ∃ n, A.le (A.chain e a b n) x

theorem rejected_le (e : Nat → H) (a b : H) (n : Nat)
    (h : ¬ A.generated e a b (e n)) :
    A.le (A.meet (A.chain e a b n) (e n)) b := by
  classical
  by_cases hb : A.le (A.meet (A.chain e a b n) (e n)) b
  · exact hb
  · exfalso
    apply h
    refine ⟨n+1,?_⟩
    rw [A.chain_succ]
    simp only [ite_eq_right hb]
    exact A.meet_le_right _ _

/-- Order separation for every enumerated Heyting algebra. -/
noncomputable def separatingFilter (e : Nat → H) (he : ∀ x, ∃ n, e n=x)
    {a b : H} (hn : ¬ A.le a b) : A.PrimeFilter where
  has := A.generated e a b
  top_mem := ⟨0,A.le_top _⟩
  bot_not_mem := by
    rintro ⟨n,hn'⟩
    exact A.chain_not_le e hn n (A.trans hn' (A.bot_le b))
  upward := by
    rintro x y ⟨n,h⟩ hxy
    exact ⟨n,A.trans h hxy⟩
  meet_mem := by
    rintro x y ⟨n,hx⟩ ⟨m,hy⟩
    exact ⟨max n m,A.le_meet
      (A.trans (A.chain_down e a b (Nat.le_max_left _ _)) hx)
      (A.trans (A.chain_down e a b (Nat.le_max_right _ _)) hy)⟩
  prime := by
    classical
    rintro x y ⟨k,hk⟩
    by_cases hx : A.generated e a b x
    · exact Or.inl hx
    by_cases hy : A.generated e a b y
    · exact Or.inr hy
    exfalso
    obtain ⟨i,hi⟩ := he x
    obtain ⟨j,hj⟩ := he y
    have hxi := A.rejected_le e a b i (hi.symm ▸ hx)
    have hyj := A.rejected_le e a b j (hj.symm ▸ hy)
    rw [hi] at hxi
    rw [hj] at hyj
    let n := max k (max i j)
    have hnk : k≤n := Nat.le_max_left _ _
    have hni : i≤n := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hnj : j≤n := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    have hjoin := A.trans (A.chain_down e a b hnk) hk
    have hmx := A.trans (A.meet_mono (A.chain_down e a b hni) (A.refl x)) hxi
    have hmy := A.trans (A.meet_mono (A.chain_down e a b hnj) (A.refl y)) hyj
    have hc := A.join_le hmx hmy
    rw [← A.distribute,A.meet_eq_left hjoin] at hc
    exact A.chain_not_le e hn n hc

theorem prime_separation (e : Nat → H) (he : ∀ x, ∃ n, e n=x) {a b : H}
    (hn : ¬ A.le a b) : ∃ P : A.PrimeFilter, P.has a ∧ ¬ P.has b := by
  refine ⟨A.separatingFilter e he hn,⟨0,A.refl a⟩,?_⟩
  rintro ⟨n,h⟩
  exact A.chain_not_le e hn n h

theorem order_iff_filters (e : Nat → H) (he : ∀ x, ∃ n, e n=x) (a b : H) :
    A.le a b ↔ ∀ P : A.PrimeFilter, P.has a → P.has b := by
  constructor
  · intro h P ha; exact P.upward ha h
  · intro h
    by_cases hab : A.le a b
    · exact hab
    · obtain ⟨P,hp,hn⟩ := A.prime_separation e he hab
      exact False.elim (hn (h P hp))

#print axioms prime_separation
#print axioms order_iff_filters

end Heyting
end HKSS
