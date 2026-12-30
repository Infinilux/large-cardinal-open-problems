import Mitchell.TailFamilies

/-! # The continuum standard example at family level

Use the almost-disjoint family of sets of finite initial-segment codes
of binary sequences. Opposite sides use path sets and their complements.
This gives the exact uncountable standard example for the cofinal-family
comparison, not for single extenders.
-/
namespace Mitchell
namespace TailFamilies

def initialSegment (x : Branch) (n : Nat) : List Bool := List.ofFn (fun i : Fin n => x i.val)

def prefixCode (x : Branch) (n : Nat) := bits (initialSegment x n)

def path (x : Branch) : Mask := fun i => ∃ n, prefixCode x n = i

def compl (S : Mask) : Mask := fun i => ¬ S i

theorem bits_length (s : List Bool) : s.length ≤ bits s := by
  induction s with
  | nil => exact Nat.zero_le _
  | cons b s ih =>
    cases b <;> simp only [List.length_cons,bits] <;> omega

theorem path_unbounded (x : Branch) (N : Nat) : ∃ i, N ≤ i ∧ path x i := by
  refine ⟨prefixCode x N,?_ ,⟨N,rfl⟩⟩
  have h := bits_length (initialSegment x N)
  simpa only [prefixCode,initialSegment,List.length_ofFn] using h

def prefixBound (x : Branch) : Nat → Nat
  | 0 => prefixCode x 0 + 1
  | n+1 => max (prefixBound x n) (prefixCode x (n+1)+1)

theorem prefixCode_lt_bound (x : Branch) {k n : Nat} (h : n ≤ k) :
    prefixCode x n < prefixBound x k := by
  induction k with
  | zero =>
    have e : n = 0 := by omega
    subst n
    exact Nat.lt_succ_self _
  | succ k ih =>
    by_cases e : n = k+1
    · subst n
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right ..)
    · exact Nat.lt_of_lt_of_le (ih (by omega)) (Nat.le_max_left ..)

theorem path_almostDisjoint {x y : Branch} (h : x ≠ y) :
    AlmostSub (path x) (compl (path y)) := by
  obtain ⟨k,hk⟩ : ∃ k, x k ≠ y k := Classical.byContradiction fun h' =>
    h (funext fun k => Classical.byContradiction fun e => h' ⟨k,e⟩)
  refine ⟨prefixBound x k,?_⟩
  intro i hi hx hy
  obtain ⟨n,hn⟩ := hx
  obtain ⟨m,hm⟩ := hy
  have e := bits_injective (hn.trans hm.symm)
  have hl := congrArg List.length e
  simp only [initialSegment,List.length_ofFn] at hl
  subst m
  have hkn : k < n := by
    apply Classical.byContradiction
    intro hkn
    have hlt := prefixCode_lt_bound x (Nat.le_of_not_gt hkn)
    rw [hn] at hlt
    omega
  have he := congrArg (fun l : List Bool => l[k]?) e
  simp only [initialSegment,List.getElem?_ofFn,dite_eq_left hkn,Option.some.injEq] at he
  exact hk he

theorem path_compl_iff {x y : Branch} :
    AlmostSub (path x) (compl (path y)) ↔ x ≠ y := by
  constructor
  · rintro ⟨n,h⟩ e
    subst y
    obtain ⟨i,hi,hp⟩ := path_unbounded x n
    exact h i hi hp hp
  · exact path_almostDisjoint

theorem path_sub_iff {x y : Branch} : AlmostSub (path x) (path y) ↔ x = y := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro e
    have h' := path_almostDisjoint e
    obtain ⟨n,hn⟩ := h
    obtain ⟨m,hm⟩ := h'
    obtain ⟨i,hi,hp⟩ := path_unbounded x (max n m)
    exact hm i (Nat.le_trans (Nat.le_max_right ..) hi) hp
      (hn i (Nat.le_trans (Nat.le_max_left ..) hi) hp)
  · rintro rfl
    exact AlmostSub.refl _

theorem compl_sub_iff {x y : Branch} : AlmostSub (compl (path x)) (compl (path y)) ↔ x = y := by
  constructor
  · rintro ⟨n,h⟩
    have h' : AlmostSub (path y) (path x) := ⟨n,fun i hi hy =>
      Classical.byContradiction fun hx => h i hi hx hy⟩
    exact (path_sub_iff.mp h').symm
  · rintro rfl
    exact AlmostSub.refl _

theorem compl_not_sub_path (x y : Branch) : ¬ AlmostSub (compl (path x)) (path y) := by
  rintro ⟨n,hn⟩
  let z : Branch := fun k => if k = 0 then !x 0 else !y 1
  have hx : z ≠ x := by
    intro e
    have h := congrFun e 0
    cases hx : x 0 <;> simp [z,hx] at h
  have hy : z ≠ y := by
    intro e
    have h := congrFun e 1
    cases hy : y 1 <;> simp [z,hy] at h
  obtain ⟨a,ha⟩ := path_almostDisjoint hx
  obtain ⟨b,hb⟩ := path_almostDisjoint hy
  obtain ⟨i,hi,hp⟩ := path_unbounded z (max (max a b) n)
  have h1 := ha i (by omega) hp
  have h2 := hb i (by omega) hp
  exact h2 (hn i (by omega) h1)

/-- A concrete family code for both sides of the standard example. -/
def standardMask : Branch ⊕ Branch → Mask
  | .inl x => compl (path x)
  | .inr x => path x

def standardOrder (s t : Branch ⊕ Branch) : Prop :=
  s = t ∨ TwoLevel.fromEdge (fun x y : Branch => x ≠ y) s t

theorem standardMask_order (s t : Branch ⊕ Branch) :
    AlmostSub (standardMask t) (standardMask s) ↔ standardOrder s t := by
  cases s <;> cases t <;> simp [standardMask,standardOrder,TwoLevel.fromEdge,
    path_sub_iff,compl_sub_iff,path_compl_iff,compl_not_sub_path,eq_comm]

theorem standardMask_separate {s t : Branch ⊕ Branch}
    (h : Equivalent (standardMask s) (standardMask t)) : s = t := by
  have h1 := (standardMask_order t s).mp h.1
  have h2 := (standardMask_order s t).mp h.2
  rcases h1 with e|h1
  · exact e.symm
  rcases h2 with e|h2
  · exact e
  cases s <;> cases t <;> simp_all [TwoLevel.fromEdge]

end TailFamilies

open TailFamilies
namespace I2
open V
universe u
variable {j : V.{u} → V.{u}} {M} {κ lam : V.{u}} (H : I2 j M κ lam)

/-- The standard example of continuum many elements per side is
realized exactly by the *families*, with arbitrarily late positive
critical anchors and no cross comparisons at all for a forbidden pair. -/
theorem continuum_standard_families (x y : Branch ⊕ Branch) :
    standardOrder x y ↔
    ∀ t : Member (standardMask y), ∀ N, ∃ s : Member (standardMask x), N < s.a ∧
      (H.tailMember t).target (H.ladder.groupedCode (H.tailMember s).good) :=
  (standardMask_order x y).symm.trans H.tail_family_order

theorem continuum_standard_forbidden (x y : Branch ⊕ Branch) (h : ¬ standardOrder x y)
    (s : Member (standardMask x)) (t : Member (standardMask y)) :
    ¬ (H.tailMember t).target (H.ladder.groupedCode (H.tailMember s).good) :=
  H.tail_negative (fun h' => h ((standardMask_order x y).mp h')) s t

theorem continuum_standard_disjoint {x y : Branch ⊕ Branch} (h : x ≠ y)
    (s : Member (standardMask x)) (t : Member (standardMask y)) :
    H.ladder.groupedCode (H.tailMember s).good ≠ H.ladder.groupedCode (H.tailMember t).good :=
  fun e => h (standardMask_separate (H.tail_codes_separate s t e))

end I2
end Mitchell
