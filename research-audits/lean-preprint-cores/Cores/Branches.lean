import Cores.Cano
import Cores.Pair

/-! # Thinning all children at once

Use only a sparse injection of the binary tree into the parent.
A branch code itself specifies its assigned requirement. Thus a single
family realizes every partition and every finite-fiber requirement.
-/
namespace Cano
open NatCode Classical
abbrev Real := Nat → Bool

theorem threshold (f : Nat → Nat) (n) : ∃ b, ∀ i, i < n → f i < b := by
  induction n with
  | zero => exact ⟨0,by omega⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨max b (f n+1),fun i hi => by
      by_cases e : i = n
      · subst i; omega
      · have := hb i (by omega); omega⟩

theorem enumerate {A} (h : Infinite A) : ∃ f : Nat → Nat,
    Function.Injective f ∧ ∀ i, i ≤ f i ∧ A (f i) := by
  let f : Nat → Nat := Nat.rec (h 0).choose (fun _ x => (h (x+1)).choose)
  have step (n) : f n < f (n+1) ∧ A (f (n+1)) := (h (f n+1)).choose_spec
  have lt (i j) (hij : i < j) : f i < f j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have := (step j).1
      by_cases e : i = j
      · subst i; omega
      · have := ih (by omega); omega
  refine ⟨f,fun i j e => ?_,fun i => ?_⟩
  · rcases Nat.lt_trichotomy i j with h|h|h
    · have := lt i j h; omega
    · exact h
    · have := lt j i h; omega
  · induction i with
    | zero => exact (h 0).choose_spec
    | succ i ih =>
      have := (step i).1
      exact ⟨by omega,(step i).2⟩

def block (z : Real) : Nat → Nat
  | 0 => 0
  | n+1 => pair (block z n) (z n).toNat + 1

theorem agree_block {z w : Real} {i j} (e : block z i = block w j) :
    i = j ∧ ∀ k, k < i → z k = w k := by
  induction i generalizing j with
  | zero =>
    cases j <;> simp [block] at *
  | succ i ih =>
    cases j with
    | zero => simp [block] at e
    | succ j =>
      obtain ⟨a,b⟩ := pair_inj (Nat.succ.inj e)
      obtain ⟨rfl,h⟩ := ih a
      refine ⟨rfl,fun k hk => ?_⟩
      by_cases hki : k < i
      · exact h k hki
      · have : k = i := by omega
        subst k
        cases e₁ : z i <;> cases e₂ : w i <;> simp [e₁,e₂] at b ⊢

theorem block_big (z : Real) (i) : i ≤ block z i := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [block]
    unfold pair
    omega

def ray (f : Nat → Nat) (z : Real) : Setω := fun x => ∃ i, f (block z i) = x

noncomputable def read (f : Nat → Nat) (n x : Nat) : Bool :=
  decide (∃ w j, f (block w j) = x ∧ n < j ∧ w n = true)

theorem eventually_read {f : Nat → Nat} (inj : Function.Injective f) (z : Real) (n) :
    Almost (ray f z) (fun x => read f n x = z n) := by
  obtain ⟨b,hb⟩ := threshold (fun i => f (block z i)) (n+1)
  refine ⟨b,?_⟩
  rintro _ hx ⟨i,rfl⟩
  have hi : n < i := by
    apply Classical.byContradiction
    intro hn
    have : f (block z i) < b := hb i (by omega)
    omega
  change read f n (f (block z i)) = _
  unfold read
  cases e : z n with
  | true => exact decide_eq_true ⟨z,i,rfl,hi,e⟩
  | false =>
    apply decide_eq_false
    rintro ⟨w,j,eq,hj,hw⟩
    have := (agree_block (inj eq)).2 n hj
    simp [e,hw] at this

theorem split_ray {B} (h : Infinite B) (A : Setω) :
    ∃ C, Infinite C ∧ Sub C B ∧ (Sub C A ∨ Sub C (fun x => ¬ A x)) := by
  by_cases e : Infinite (cap B A)
  · exact ⟨_,e,fun _ p => p.1,Or.inl (fun _ p => p.2)⟩
  have finite : ∃ k, ∀ n, k ≤ n → B n → ¬A n := by
    apply Classical.byContradiction
    intro hn
    apply e
    intro k
    apply Classical.byContradiction
    intro hk
    exact hn ⟨k,fun n hkn hb ha => hk ⟨n,hkn,hb,ha⟩⟩
  obtain ⟨k,hk⟩ := finite
  refine ⟨diff B A,?_,fun _ p => p.1,Or.inr (fun _ p => p.2)⟩
  intro t
  obtain ⟨n,hn,mem⟩ := h (k+t)
  exact ⟨n,by omega,mem,hk n (by omega) mem⟩

theorem choose_fiber {B c} (h : Infinite B) (hc : FiniteFibers B c) :
    ∃ C, Infinite C ∧ Sub C B ∧ OnePer C c := by
  have choose (m) : ∃ x, m ≤ c x ∧ m ≤ x ∧ B x := by
    obtain ⟨k,hk⟩ := threshold (fun i => (hc i).choose) m
    obtain ⟨x,hx,mem⟩ := h (k+m)
    refine ⟨x,?_,by omega,mem⟩
    apply Classical.byContradiction
    intro hn
    have big := (hc (c x)).choose_spec x mem rfl
    have small : (hc (c x)).choose < k := hk _ (by omega)
    omega
  let f : Nat → Nat := Nat.rec (choose 0).choose
    (fun n x => (choose (c x+n+1)).choose)
  have step (n) : c (f n)+n+1 ≤ c (f (n+1)) ∧
      c (f n)+n+1 ≤ f (n+1) ∧ B (f (n+1)) := (choose _).choose_spec
  have inc (i j) (lt : i < j) : c (f i) < c (f j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have := (step j).1
      by_cases e : i = j
      · subst i; omega
      · have := ih (by omega); omega
  refine ⟨fun x => ∃ n, f n = x,fun n => ⟨f (n+1),?_,n+1,rfl⟩,?_,?_⟩
  · have := (step n).2.1; omega
  · rintro _ ⟨n,rfl⟩
    cases n with
    | zero => exact (choose 0).choose_spec.2.2
    | succ n => exact (step n).2.2
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ he
    rcases Nat.lt_trichotomy i j with lt|eq|gt
    · have := inc _ _ lt; omega
    · rw [eq]
    · have := inc _ _ gt; omega
end Cano

namespace Cano
open NatCode Classical

def askSet (z : Real) : Setω := fun n => z (n+1) = true
noncomputable def askColor (z : Real) (n : Nat) : Nat :=
  if h : ∃ k, z (pair n k+1) = true then h.choose else 0

theorem allSets (A : Setω) : ∃ z, z 0 = false ∧ askSet z = A := by
  refine ⟨fun i => if i = 0 then false else decide (A (i-1)),rfl,?_⟩
  funext i; simp [askSet]

theorem allColors (c : Nat → Nat) : ∃ z, z 0 = true ∧ askColor z = c := by
  let z : Real := fun i => decide (i = 0 ∨ ∃ n, pair n (c n) + 1 = i)
  refine ⟨z,decide_eq_true (.inl rfl),?_⟩
  funext n
  have h : ∃ k, z (pair n k+1) = true := ⟨c n,decide_eq_true (.inr ⟨n,rfl⟩)⟩
  simp only [askColor,dite_eq_left h]
  rcases of_decide_eq_true h.choose_spec with h0|⟨m,e⟩
  · omega
  · obtain ⟨rfl,hc⟩ := pair_inj (Nat.succ.inj e)
    exact hc.symm

structure Family (A : Setω) where
  child : Real → Setω
  bit : Nat → Nat → Bool
  infinite : ∀ z, Infinite (child z)
  below : ∀ z, Sub (child z) A
  branch : ∀ z n, Almost (child z) (fun x => bit n x = z n)
  two : ∀ B, ∃ z, Sub (child z) B ∨ Sub (child z) (fun x => ¬ B x)
  thin : ∀ c, FiniteFibers A c → ∃ z, OnePer (child z) c

theorem siblings_apart {A} (Y : Family A) {z w} (hne : z ≠ w) :
    Apart (Y.child z) (Y.child w) := by
  have diff : ∃ n, z n ≠ w n := by
    apply Classical.byContradiction
    intro none
    exact hne (funext fun n => Classical.byContradiction fun h => none ⟨n,h⟩)
  obtain ⟨n,hn⟩ := diff
  obtain ⟨a,ha⟩ := Y.branch z n
  obtain ⟨b,hb⟩ := Y.branch w n
  exact ⟨a+b,fun x hx hz hw => hn ((ha x (by omega) hz).symm.trans (hb x (by omega) hw))⟩

theorem children {A} (h : Infinite A) : Nonempty (Family A) := by
  obtain ⟨f,inj,full⟩ := enumerate h
  have sub (z) : Sub (ray f z) A := by
    rintro _ ⟨n,rfl⟩
    exact (full _).2
  have inf (z) : Infinite (ray f z) :=
    fun n => ⟨_,Nat.le_trans (block_big z n) (full _).1,n,rfl⟩
  have assigned (z : Real) : ∃ B, Infinite B ∧ Sub B (ray f z) ∧
      (z 0 = false → Sub B (askSet z) ∨ Sub B (fun x => ¬ askSet z x)) ∧
      (z 0 = true → FiniteFibers A (askColor z) → OnePer B (askColor z)) := by
    cases e : z 0 with
    | false =>
      obtain ⟨C,hc,below,g⟩ := split_ray (inf z) (askSet z)
      exact ⟨_,hc,below,fun _ => g,fun bad => by contradiction⟩
    | true =>
      by_cases hc : FiniteFibers A (askColor z)
      · have hf : FiniteFibers (ray f z) (askColor z) := by
          intro k
          obtain ⟨b,hb⟩ := hc k
          exact ⟨b,fun n hn => hb n (sub z n hn)⟩
        obtain ⟨C,hC,below,g⟩ := choose_fiber (inf z) hf
        exact ⟨_,hC,below,fun bad => by contradiction,fun _ _ => g⟩
      exact ⟨_,inf z,fun _ => id,fun bad => by contradiction,fun _ hf => False.elim (hc hf)⟩
  let C := fun z => (assigned z).choose
  have lower (z) : Sub (C z) (ray f z) := (assigned z).choose_spec.2.1
  refine ⟨C,read f,fun z => (assigned z).choose_spec.1,fun z x a => sub z x (lower z x a),
    fun z n => (lower z).almost.trans (eventually_read inj z n),?_,?_⟩
  · intro B
    obtain ⟨z,hz,rfl⟩ := allSets B
    exact ⟨z,(assigned z).choose_spec.2.2.1 hz⟩
  · intro c hc
    obtain ⟨z,hz,rfl⟩ := allColors c
    exact ⟨z,(assigned z).choose_spec.2.2.2 hz hc⟩

end Cano
