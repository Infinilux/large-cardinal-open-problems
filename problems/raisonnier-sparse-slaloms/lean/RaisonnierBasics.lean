import Mathlib.Order.OrderIsoNat
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
set_option autoImplicit false
namespace Raisonnier
open Set
abbrev Cantor := ℕ → Bool

def FirstAt {β : Type*} (x y : ℕ → β) (i : ℕ) : Prop :=
  x i ≠ y i ∧ ∀ j < i, x j = y j

theorem exists_firstAt {β : Type*} {x y : ℕ → β} (h : x ≠ y) :
    ∃ i, FirstAt x y i := by
  classical
  have h' : ∃ i, x i ≠ y i := by
    by_contra hn
    push Not at hn
    exact h (funext hn)
  exact ⟨Nat.find h', Nat.find_spec h', fun j hj => not_not.mp (Nat.find_min h' hj)⟩

def RMember (X : Set Cantor) (a : Set ℕ) : Prop :=
  ∃ c : Cantor → ℕ, ∀ x ∈ X, ∀ y ∈ X, c x = c y →
    ∀ i, FirstAt x y i → i ∈ a

theorem member_iff_cover (X : Set Cantor) (a : Set ℕ) :
    RMember X a ↔ ∃ Y : ℕ → Set Cantor, X ⊆ ⋃ j, Y j ∧
      ∀ j, ∀ x ∈ Y j, ∀ y ∈ Y j, ∀ i, FirstAt x y i → i ∈ a := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun j => {x ∈ X | c x = j}, ?_, ?_⟩
    · intro x hx
      exact mem_iUnion.2 ⟨c x, hx, rfl⟩
    · intro j x hx y hy i hi
      exact hc x hx.1 y hy.1 (hx.2.trans hy.2.symm) i hi
  · rintro ⟨Y, hcov, hY⟩
    have h (x : Cantor) (hx : x ∈ X) : ∃ j, x ∈ Y j := mem_iUnion.1 (hcov hx)
    let c (x : Cantor) := if hx : x ∈ X then (h x hx).choose else 0
    have hc (x : Cantor) (hx : x ∈ X) : x ∈ Y (c x) := by
      simpa [c, hx] using (h x hx).choose_spec
    exact ⟨c, fun x hx y hy hxy i hi =>
      hY (c x) x (hc x hx) y (hxy ▸ hc y hy) i hi⟩

theorem member_of_countableColor {X : Set Cantor} {a : Set ℕ} {ι : Type*}
    [Countable ι] (c : Cantor → ι)
    (hc : ∀ x ∈ X, ∀ y ∈ X, c x = c y → ∀ i, FirstAt x y i → i ∈ a) :
    RMember X a := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  exact ⟨f ∘ c, fun x hx y hy hxy i hi => hc x hx y hy (hf hxy) i hi⟩

def pref {β : Type*} (n : ℕ) (x : ℕ → β) : Fin n → β := fun i => x i

theorem prefix_eq_iff {β : Type*} {n : ℕ} {x y : ℕ → β} :
    pref n x = pref n y ↔ ∀ j < n, x j = y j := by
  constructor
  · intro h j hj
    exact congrFun h ⟨j,hj⟩
  · intro h
    funext j
    exact h j j.isLt

theorem finite_member_trivial {X : Set Cantor} {a : Set ℕ}
    (h : RMember X a) (hf : a.Finite) : RMember X ∅ := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨N,hN⟩ := hf.bddAbove
  refine member_of_countableColor (fun x => (c x, pref (N+1) x)) ?_
  intro x hx y hy hxy i hi
  have ha := hc x hx y hy (congrArg Prod.fst hxy) i hi
  have hle : i ≤ N := hN ha
  exact (hi.1 (prefix_eq_iff.mp (congrArg Prod.snd hxy) i (by omega))).elim

theorem trivial_iff_countable (X : Set Cantor) : RMember X ∅ ↔ X.Countable := by
  constructor
  · rintro ⟨c,hc⟩
    apply Set.countable_of_injective_of_countable_image (f := c) _ (Set.to_countable _)
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨i,hi⟩ := exists_firstAt hne
    exact hc x hx y hy hxy i hi
  · intro h
    let _ := h.to_subtype
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat X
    classical
    let c (x : Cantor) := if hx : x ∈ X then f ⟨x,hx⟩ else 0
    refine ⟨c, ?_⟩
    intro x hx y hy hxy i hi
    have hh : f ⟨x,hx⟩ = f ⟨y,hy⟩ := by simpa [c,hx,hy] using hxy
    exact (hi.1 (congrArg (fun z : X => z.val i) (hf hh))).elim

structure Partition where
  d : ℕ → ℕ
  strict : StrictMono d
  zero : d 0 = 0

def Block (d : Partition) (n : ℕ) : Set ℕ := Ico (d.d n) (d.d (n+1))

def RUnbounded (X : Set Cantor) : Prop :=
  RMember X ∅ ∨ ∀ g : ℕ → ℕ, ∃ e : ℕ → ℕ,
    StrictMono e ∧ RMember X (range e) ∧ ¬ (∃ N, ∀ n ≥ N, e n ≤ g n)

def Omission (X : Set Cantor) : Prop :=
  ∀ d : Partition, ∃ a : Set ℕ, RMember X a ∧
    {n : ℕ | Disjoint a (Block d n)}.Infinite

theorem nat_le_strict {f : ℕ → ℕ} (h : StrictMono f) (n : ℕ) : n ≤ f n := by
  induction n with
  | zero => omega
  | succ n ih => exact (Nat.succ_le_succ ih).trans (h (Nat.lt_succ_self n))

theorem infinite_nat_iff (A : Set ℕ) :
    A.Infinite ↔ ∀ N, ∃ n ≥ N, n ∈ A := by
  constructor
  · intro h N
    obtain ⟨n,hn,hN⟩ := h.exists_notMem_finite (Set.finite_lt_nat N)
    exact ⟨n, by simpa using hN, hn⟩
  · intro h hf
    obtain ⟨N,hN⟩ := hf.bddAbove
    obtain ⟨n,hn,hna⟩ := h (N+1)
    have := hN hna
    omega

theorem block_lt {d : Partition} {i j x y : ℕ} (h : i < j)
    (hx : x ∈ Block d i) (hy : y ∈ Block d j) : x < y :=
  lt_of_lt_of_le hx.2 (le_trans (d.strict.monotone (by omega)) hy.1)

theorem unbounded_iff_omission (X : Set Cantor) : RUnbounded X ↔ Omission X := by
  classical
  constructor
  · rintro (ht | hu) d
    · exact ⟨∅, ht, by simpa using (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)⟩
    · obtain ⟨e,he,hmem,hun⟩ := hu (fun n => d.d (2*n+1))
      refine ⟨range e,hmem,?_⟩
      by_contra hfin
      have hf : {n : ℕ | Disjoint (range e) (Block d n)}.Finite := by simpa using hfin
      obtain ⟨N,hN⟩ := hf.bddAbove
      have hh (n : ℕ) : ∃ j, e j ∈ Block d (N+1+n) := by
        by_contra hn
        push Not at hn
        have hm : N+1+n ∈ {n : ℕ | Disjoint (range e) (Block d n)} := by
          apply Set.disjoint_left.mpr
          rintro _ ⟨j,rfl⟩ h
          exact hn j h
        have := hN hm
        omega
      choose j hj using hh
      have hmono : StrictMono j := by
        intro a b hab
        exact he.lt_iff_lt.mp (block_lt (by omega) (hj a) (hj b))
      apply hun
      refine ⟨N+1,fun n hn => ?_⟩
      have hjn := nat_le_strict hmono n
      exact le_trans (he.monotone hjn) (le_trans (hj n).2.le (d.strict.monotone (by omega)))
  · intro h
    by_cases ht : RMember X ∅
    · exact Or.inl ht
    refine Or.inr (fun g => ?_)
    let d : ℕ → ℕ := Nat.rec 0 (fun _ k => max (k+1) (g k+1))
    have hs : StrictMono d := strictMono_nat_of_lt_succ (fun n => by
      change d n < max (d n+1) (g (d n)+1)
      omega)
    let p : Partition := ⟨d,hs,rfl⟩
    obtain ⟨a,ha,hi⟩ := h p
    have hai : a.Infinite := fun hf => ht (finite_member_trivial ha hf)
    let _ : Infinite a := hai.to_subtype
    let iso := Nat.Subtype.orderIsoOfNat a
    let e (n : ℕ) : ℕ := (iso n).val
    have he : StrictMono e := fun _ _ hlt => iso.strictMono hlt
    have hr : range e = a := by
      ext k
      constructor
      · rintro ⟨n,rfl⟩
        exact (iso n).property
      · intro hk
        obtain ⟨n,hn⟩ := iso.surjective ⟨k,hk⟩
        exact ⟨n, congrArg Subtype.val hn⟩
    refine ⟨e,he,hr.symm ▸ ha,?_⟩
    rintro ⟨N,hN⟩
    obtain ⟨n,hn,hdj⟩ := (infinite_nat_iff _).mp hi N
    have hdn : n ≤ d n := nat_le_strict hs n
    have hedn : d n ≤ e (d n) := nat_le_strict he _
    have hnot : e (d n) ∉ Block p n :=
      fun hh => Set.disjoint_left.mp hdj (hr ▸ mem_range_self (d n)) hh
    have hg := hN (d n) (hn.trans hdn)
    have hdstep : g (d n) < d (n+1) := by
      change g (d n) < max (d n+1) (g (d n)+1)
      omega
    exact hnot ⟨hedn, hg.trans_lt hdstep⟩

end Raisonnier

#print axioms Raisonnier.unbounded_iff_omission
