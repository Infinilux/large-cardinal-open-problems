import PatternObstruction

namespace Chromatic

-- The standard binary-digit presentation of the countable random graph.
def binaryRado : Graph := fun a b =>
  if a < b then b.testBit a else if b < a then a.testBit b else false

theorem binaryRado_symmetric : GraphSymmetric binaryRado := by
  intro i j
  rcases Nat.lt_trichotomy i j with h | h | h
  · simp [binaryRado,h,show ¬ j < i by omega]
  · subst j; rfl
  · simp [binaryRado,h,show ¬ i < j by omega]

theorem binaryRado_loopless (n : Nat) : binaryRado n n = false := by simp [binaryRado]

def bitMask (c : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: L => (if c x then 2^x else 0) ||| bitMask c L

theorem bitMask_spec (c : Nat → Bool) (L : List Nat) (x : Nat) :
    (bitMask c L).testBit x = true ↔ x ∈ L ∧ c x = true := by
  classical
  induction L with
  | nil => simp [bitMask]
  | cons a L ih =>
    rw [bitMask,Nat.testBit_or,Bool.or_eq_true,ih]
    by_cases ha : a = x
    · subst a
      cases c x <;> simp
    · cases c a <;> simp [ha,Ne.symm ha]

theorem list_bound (L : List Nat) : ∃ M, ∀ x ∈ L, x < M := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨M,hM⟩ := ih
    refine ⟨max (a+1) M,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := hM x hx
      omega

theorem binaryRado_extension : GraphExtension binaryRado := by
  intro L _ c
  obtain ⟨M,hM⟩ := list_bound L
  let v := 2^M ||| bitMask c L
  have hbig : M < v := Nat.lt_of_lt_of_le Nat.lt_two_pow_self Nat.left_le_or
  refine ⟨v,fun hv => by have := hM v hv; omega,fun x hx => ?_⟩
  have hxv : x < v := by have := hM x hx; omega
  have hne : M ≠ x := fun h => by have := hM x hx; omega
  have hbit : (bitMask c L).testBit x = c x := by
    have h := bitMask_spec c L x
    cases hc : c x <;> cases hb : (bitMask c L).testBit x <;> simp [hc,hb,hx] at h ⊢
  simp [binaryRado,show ¬v < x by omega,hxv,v,Nat.testBit_or,hne,hbit]

-- Full original Problem 9.4 for a concrete random graph, not merely an
-- abstract universal-graph interface.
theorem concrete_random_comparison {B : Branch → Prop} {e : Nat → Branch}
    (hd : Dense B) (he : Enumerates e B) {k : Nat} (hk : 2 ≤ k) :
    ¬ ChromaticToGraph (periodicWord k (by omega)) binaryRado B ∧
      (GraphToChromatic binaryRado (periodicWord k (by omega)) B ↔ k = 2) :=
  periodic_random_comparison binaryRado_symmetric binaryRado_extension hd he hk

theorem random_to_two_valued {k : Nat} {A : Graph} {v : Nat → Fin k}
    (ha : GraphSymmetric A) (hA : GraphExtension A) {B : Branch → Prop}
    {e : Nat → Branch} (he : Enumerates e B)
    {c d : Fin k} (hcd : c ≠ d) (h : ∀ i, v i = c ∨ v i = d) :
    GraphToChromatic A v B := by
  classical
  let w : Nat → Fin 2 := fun i => if v i = c then 0 else 1
  have hw : ∀ i j, w i = w j → v i = v j := by
    intro i j he
    rcases h i with hi | hi <;> rcases h j with hj | hj
    · exact hi.trans hj.symm
    · simp [w,hi,hj,Ne.symm hcd] at he
    · simp [w,hi,hj,Ne.symm hcd] at he
    · exact hi.trans hj.symm
  obtain ⟨F,hF⟩ := random_to_two (v := w) ha hA he
  exact ⟨F,fun S hs => small_recolor (hF S hs) hw⟩


theorem ordered_three_colors {k : Nat} {v : Nat → Fin k} {a b c : Nat}
    (hab : a < b) (hbc : b < c) (h1 : v a ≠ v b)
    (h2 : v a ≠ v c) (h3 : v b ≠ v c) :
    ∃ r : Fin 3 → Nat, (∀ i j, i < j → r i < r j) ∧
      Injective (fun i => v (r i)) := by
  let r : Fin 3 → Nat := fun i => if i.val = 0 then a else if i.val = 1 then b else c
  refine ⟨r,?_,?_⟩
  · intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have hlt := Fin.lt_def.mp hij
    by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;>
      by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;>
        simp only [r,hi0,hi1,hj0,hj1,ite_true,ite_false,Nat.one_ne_zero] <;> omega
  · intro i j h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;>
      by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;>
        simp only [r,hi0,hi1,hj0,hj1,ite_true,ite_false,Nat.one_ne_zero] at h <;> try omega <;>
          first | exact False.elim (h1 h) | exact False.elim (h1 h.symm) |
            exact False.elim (h2 h) | exact False.elim (h2 h.symm) |
            exact False.elim (h3 h) | exact False.elim (h3 h.symm)

theorem three_distinct_colors {k : Nat} {v : Nat → Fin k} {a b c : Nat}
    (h1 : v a ≠ v b) (h2 : v a ≠ v c) (h3 : v b ≠ v c) :
    ∃ r : Fin 3 → Nat, (∀ i j, i < j → r i < r j) ∧
      Injective (fun i => v (r i)) := by
  have hab : a ≠ b := fun h => h1 (congrArg v h)
  have hac : a ≠ c := fun h => h2 (congrArg v h)
  have hbc : b ≠ c := fun h => h3 (congrArg v h)
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · rcases Nat.lt_or_gt_of_ne hbc with h' | h'
    · exact ordered_three_colors h h' h1 h2 h3
    · rcases Nat.lt_or_gt_of_ne hac with h'' | h''
      · exact ordered_three_colors h'' h' h2 h1 (Ne.symm h3)
      · exact ordered_three_colors h'' h (Ne.symm h2) (Ne.symm h3) h1
  · rcases Nat.lt_or_gt_of_ne hac with h' | h'
    · exact ordered_three_colors h h' (Ne.symm h1) h3 h2
    · rcases Nat.lt_or_gt_of_ne hbc with h'' | h''
      · exact ordered_three_colors h'' h' h3 (Ne.symm h1) (Ne.symm h2)
      · exact ordered_three_colors h'' h (Ne.symm h3) (Ne.symm h2) (Ne.symm h1)

theorem arbitrary_word_random_comparison {k : Nat} {v : Nat → Fin k}
    {B : Branch → Prop} {e : Nat → Branch} (hd : Dense B) (he : Enumerates e B)
    (hn : ∃ a b, v a ≠ v b) :
    ¬ ChromaticToGraph v binaryRado B ∧
      (GraphToChromatic binaryRado v B ↔ ∃ c d : Fin k, c ≠ d ∧ ∀ n, v n = c ∨ v n = d) := by
  classical
  obtain ⟨a,b,hab⟩ := hn
  have hk : 1 ≤ k := by have := (v a).isLt; omega
  refine ⟨chromatic_not_to_random hk binaryRado_symmetric binaryRado_extension,?_⟩
  constructor
  · intro h
    refine ⟨v a,v b,hab,fun n => ?_⟩
    apply Classical.byContradiction
    intro hn
    have h1 : v a ≠ v n := fun he => hn (Or.inl he.symm)
    have h2 : v b ≠ v n := fun he => hn (Or.inr he.symm)
    obtain ⟨r,hr,hc⟩ := three_distinct_colors hab h1 h2
    exact random_not_to_three_colors binaryRado_symmetric hd hr hc h
  · rintro ⟨c,d,hcd,h⟩
    exact random_to_two_valued binaryRado_symmetric binaryRado_extension he hcd h

#print axioms binaryRado_extension
#print axioms concrete_random_comparison
#print axioms arbitrary_word_random_comparison
end Chromatic
