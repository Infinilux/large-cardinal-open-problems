import TorusCoordinates

set_option autoImplicit false
namespace ParityOrientation.TorusCoordinates

open Insertion

/-- The decimal position 10*i+j represents column i and row j. -/
def code (v : Nat) : Vertex := (v / 10, ⟨v % 10 % 3, Nat.mod_lt _ (by decide)⟩)

def vertices (q : Nat) : List Vertex :=
  (List.range q).flatMap fun i => (List.finRange 3).map (fun r => (i,r))

def residual (q : Nat) (holes : List Nat) : List Vertex :=
  (vertices q).filter fun v => !(holes.map code).contains v

def parityCheck {A : Type} (adj : A → A → Bool) (p : A → Bool) (prev : List A) :
    List A → Bool
  | [] => true
  | v :: l => (((prev.countP (adj v) % 2 == 1) == p v) &&
      parityCheck adj p (v :: prev) l)

theorem check_gives_legal {A : Type} {adj : A → A → Bool} {p : A → Bool} {prev l : List A}
    (h : parityCheck adj p prev l = true) : Legal adj p prev l := by
  induction l generalizing prev with
  | nil => trivial
  | cons v l ih =>
    simp only [parityCheck, Bool.and_eq_true] at h
    exact ⟨beq_iff_eq.mp h.1, ih h.2⟩

/-- Verifiable hypotheses for repeating the insertion at an indicated
neighboring-column pair in a split vertex order. -/
def SplitAt (a : Nat) (l : List Vertex) : Prop :=
  ∃ e t, l = e ++ t ∧ Avoid (side a) false t ∧ Avoid (side a) true e ∧
    BeforeCounts (side a) e

private theorem split_check (a : Nat) (e t : List Vertex)
    (hA : t.all (fun v => v.1 != a) = true)
    (hB : e.all (fun v => v.1 != a+1) = true)
    (he : (List.finRange 3).all (fun r => e.countP
      (fun v => side a v == some (false,r)) == 1) = true) :
    SplitAt a (e ++ t) := by
  refine ⟨e,t,rfl,?_,?_,?_⟩
  · intro v hv r
    have h := List.all_eq_true.mp hA v hv
    have ha : v.1 ≠ a := by simpa using h
    simp [side, ha]
  · intro v hv r
    have h := List.all_eq_true.mp hB v hv
    have hb : v.1 ≠ a+1 := by simpa using h
    simp [side, hb]
  · rintro ⟨b,r⟩
    cases b
    · have hr : r ∈ List.finRange 3 := by simp
      exact beq_iff_eq.mp (List.all_eq_true.mp he r hr)
    · apply List.countP_eq_zero.mpr
      intro v hv
      have h := List.all_eq_true.mp hB v hv
      have hb : v.1 ≠ a+1 := by simpa using h
      simp [side, hb]

def evenDeleted : List Vertex := ([1, 2, 11, 10, 12, 20, 31, 21, 22, 32, 30] : List Nat).map code

theorem evenDeleted_perm : evenDeleted.Perm (residual 4 [0]) := by
  exact List.isPerm_iff.mp (show evenDeleted.isPerm (residual 4 [0]) = true by decide +kernel)

theorem evenDeleted_dual : Dual (Adj 4) evenDeleted := by
  unfold evenDeleted
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 31, 21, 22, 32] : List Nat).map code) (v := code 30))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 31, 21, 22] : List Nat).map code) (v := code 32))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 31, 21] : List Nat).map code) (v := code 22))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 31] : List Nat).map code) (v := code 21))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20] : List Nat).map code) (v := code 31))
  apply (Dual.append (l := ([1, 2, 11, 10, 12] : List Nat).map code) (v := code 20))
  apply (Dual.append (l := ([1, 2, 11, 10] : List Nat).map code) (v := code 12))
  apply (Dual.append (l := ([1, 2, 11] : List Nat).map code) (v := code 10))
  apply (Dual.append (l := ([1, 2] : List Nat).map code) (v := code 11))
  apply (Dual.append (l := ([1] : List Nat).map code) (v := code 2))
  · exact Dual.singleton _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem evenDeleted_split1 : SplitAt 1 evenDeleted :=
  split_check 1 (([1, 2, 11, 10, 12] : List Nat).map code) (([20, 31, 21, 22, 32, 30] : List Nat).map code)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def odd12Different : List Vertex := ([1, 2, 12, 10, 20, 22, 21] : List Nat).map code

theorem odd12Different_perm : odd12Different.Perm (residual 3 [0, 11]) := by
  exact List.isPerm_iff.mp (show odd12Different.isPerm (residual 3 [0, 11]) = true by decide +kernel)

theorem odd12Different_dual : Dual (Adj 3) odd12Different := by
  unfold odd12Different
  apply (Dual.append (l := ([1, 2, 12, 10, 20, 22] : List Nat).map code) (v := code 21))
  apply (Dual.append (l := ([1, 2, 12, 10, 20] : List Nat).map code) (v := code 22))
  apply (Dual.append (l := ([1, 2, 12, 10] : List Nat).map code) (v := code 20))
  apply (Dual.append (l := ([1, 2, 12] : List Nat).map code) (v := code 10))
  apply (Dual.append (l := ([1, 2] : List Nat).map code) (v := code 12))
  apply (Dual.append (l := ([1] : List Nat).map code) (v := code 2))
  · exact Dual.singleton _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def odd14Different : List Vertex := ([1, 2, 12, 10, 20, 21, 22, 30, 41, 31, 32, 42, 40] : List Nat).map code

theorem odd14Different_perm : odd14Different.Perm (residual 5 [0, 11]) := by
  exact List.isPerm_iff.mp (show odd14Different.isPerm (residual 5 [0, 11]) = true by decide +kernel)

theorem odd14Different_dual : Dual (Adj 5) odd14Different := by
  unfold odd14Different
  apply (Dual.append (l := ([1, 2, 12, 10, 20, 21, 22, 30, 41, 31, 32, 42] : List Nat).map code) (v := code 40))
  apply (Dual.append (l := ([1, 2, 12, 10, 20, 21, 22, 30, 41, 31, 32] : List Nat).map code) (v := code 42))
  apply (Dual.append (l := ([1, 2, 12, 10, 20, 21, 22, 30, 41, 31] : List Nat).map code) (v := code 32))
  apply (Dual.append (l := ([1, 2, 12, 10, 20, 21, 22, 30, 41] : List Nat).map code) (v := code 31))
  apply (Dual.append (l := ([1, 2, 12, 10, 20, 21, 22, 30] : List Nat).map code) (v := code 41))
  apply (Dual.append (l := ([1, 2, 12, 10, 20, 21, 22] : List Nat).map code) (v := code 30))
  apply (Dual.append (l := ([1, 2, 12, 10, 20, 21] : List Nat).map code) (v := code 22))
  apply (Dual.append (l := ([1, 2, 12, 10, 20] : List Nat).map code) (v := code 21))
  apply (Dual.append (l := ([1, 2, 12, 10] : List Nat).map code) (v := code 20))
  apply (Dual.append (l := ([1, 2, 12] : List Nat).map code) (v := code 10))
  apply (Dual.append (l := ([1, 2] : List Nat).map code) (v := code 12))
  apply (Dual.append (l := ([1] : List Nat).map code) (v := code 2))
  · exact Dual.singleton _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem odd14Different_split2 : SplitAt 2 odd14Different :=
  split_check 2 (([1, 2, 12, 10, 20, 21, 22] : List Nat).map code) (([30, 41, 31, 32, 42, 40] : List Nat).map code)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def odd32Same : List Vertex := ([1, 2, 11, 10, 12, 20, 41, 31, 21, 22, 40, 42, 32] : List Nat).map code

theorem odd32Same_perm : odd32Same.Perm (residual 5 [0, 30]) := by
  exact List.isPerm_iff.mp (show odd32Same.isPerm (residual 5 [0, 30]) = true by decide +kernel)

theorem odd32Same_dual : Dual (Adj 5) odd32Same := by
  unfold odd32Same
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 41, 31, 21, 22, 40, 42] : List Nat).map code) (v := code 32))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 41, 31, 21, 22, 40] : List Nat).map code) (v := code 42))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 41, 31, 21, 22] : List Nat).map code) (v := code 40))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 41, 31, 21] : List Nat).map code) (v := code 22))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 41, 31] : List Nat).map code) (v := code 21))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 41] : List Nat).map code) (v := code 31))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20] : List Nat).map code) (v := code 41))
  apply (Dual.append (l := ([1, 2, 11, 10, 12] : List Nat).map code) (v := code 20))
  apply (Dual.append (l := ([1, 2, 11, 10] : List Nat).map code) (v := code 12))
  apply (Dual.append (l := ([1, 2, 11] : List Nat).map code) (v := code 10))
  apply (Dual.append (l := ([1, 2] : List Nat).map code) (v := code 11))
  apply (Dual.append (l := ([1] : List Nat).map code) (v := code 2))
  · exact Dual.singleton _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem odd32Same_split1 : SplitAt 1 odd32Same :=
  split_check 1 (([1, 2, 11, 10, 12] : List Nat).map code) (([20, 41, 31, 21, 22, 40, 42, 32] : List Nat).map code)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def odd32Different : List Vertex := ([1, 2, 11, 10, 12, 20, 30, 32, 22, 21, 40, 42, 41] : List Nat).map code

theorem odd32Different_perm : odd32Different.Perm (residual 5 [0, 31]) := by
  exact List.isPerm_iff.mp (show odd32Different.isPerm (residual 5 [0, 31]) = true by decide +kernel)

theorem odd32Different_dual : Dual (Adj 5) odd32Different := by
  unfold odd32Different
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 30, 32, 22, 21, 40, 42] : List Nat).map code) (v := code 41))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 30, 32, 22, 21, 40] : List Nat).map code) (v := code 42))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 30, 32, 22, 21] : List Nat).map code) (v := code 40))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 30, 32, 22] : List Nat).map code) (v := code 21))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 30, 32] : List Nat).map code) (v := code 22))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 30] : List Nat).map code) (v := code 32))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20] : List Nat).map code) (v := code 30))
  apply (Dual.append (l := ([1, 2, 11, 10, 12] : List Nat).map code) (v := code 20))
  apply (Dual.append (l := ([1, 2, 11, 10] : List Nat).map code) (v := code 12))
  apply (Dual.append (l := ([1, 2, 11] : List Nat).map code) (v := code 10))
  apply (Dual.append (l := ([1, 2] : List Nat).map code) (v := code 11))
  apply (Dual.append (l := ([1] : List Nat).map code) (v := code 2))
  · exact Dual.singleton _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem odd32Different_split1 : SplitAt 1 odd32Different :=
  split_check 1 (([1, 2, 11, 10, 12] : List Nat).map code) (([20, 30, 32, 22, 21, 40, 42, 41] : List Nat).map code)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def odd34Same : List Vertex := ([1, 2, 11, 10, 12, 21, 31, 32, 22, 20, 41, 40, 42, 50, 61, 51, 52, 62, 60] : List Nat).map code

theorem odd34Same_perm : odd34Same.Perm (residual 7 [0, 30]) := by
  exact List.isPerm_iff.mp (show odd34Same.isPerm (residual 7 [0, 30]) = true by decide +kernel)

theorem odd34Same_dual : Dual (Adj 7) odd34Same := by
  unfold odd34Same
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 21, 31, 32, 22, 20, 41, 40, 42, 50, 61, 51, 52, 62] : List Nat).map code) (v := code 60))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 21, 31, 32, 22, 20, 41, 40, 42, 50, 61, 51, 52] : List Nat).map code) (v := code 62))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 21, 31, 32, 22, 20, 41, 40, 42, 50, 61, 51] : List Nat).map code) (v := code 52))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 21, 31, 32, 22, 20, 41, 40, 42, 50, 61] : List Nat).map code) (v := code 51))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 21, 31, 32, 22, 20, 41, 40, 42, 50] : List Nat).map code) (v := code 61))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 21, 31, 32, 22, 20, 41, 40, 42] : List Nat).map code) (v := code 50))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 21, 31, 32, 22, 20, 41, 40] : List Nat).map code) (v := code 42))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 21, 31, 32, 22, 20, 41] : List Nat).map code) (v := code 40))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 21, 31, 32, 22, 20] : List Nat).map code) (v := code 41))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 21, 31, 32, 22] : List Nat).map code) (v := code 20))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 21, 31, 32] : List Nat).map code) (v := code 22))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 21, 31] : List Nat).map code) (v := code 32))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 21] : List Nat).map code) (v := code 31))
  apply (Dual.append (l := ([1, 2, 11, 10, 12] : List Nat).map code) (v := code 21))
  apply (Dual.append (l := ([1, 2, 11, 10] : List Nat).map code) (v := code 12))
  apply (Dual.append (l := ([1, 2, 11] : List Nat).map code) (v := code 10))
  apply (Dual.append (l := ([1, 2] : List Nat).map code) (v := code 11))
  apply (Dual.append (l := ([1] : List Nat).map code) (v := code 2))
  · exact Dual.singleton _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem odd34Same_split1 : SplitAt 1 odd34Same :=
  split_check 1 (([1, 2, 11, 10, 12] : List Nat).map code) (([21, 31, 32, 22, 20, 41, 40, 42, 50, 61, 51, 52, 62, 60] : List Nat).map code)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem odd34Same_split4 : SplitAt 4 odd34Same :=
  split_check 4 (([1, 2, 11, 10, 12, 21, 31, 32, 22, 20, 41, 40, 42] : List Nat).map code) (([50, 61, 51, 52, 62, 60] : List Nat).map code)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def odd34Different : List Vertex := ([1, 2, 11, 10, 12, 20, 30, 32, 22, 21, 40, 41, 42, 50, 61, 51, 52, 62, 60] : List Nat).map code

theorem odd34Different_perm : odd34Different.Perm (residual 7 [0, 31]) := by
  exact List.isPerm_iff.mp (show odd34Different.isPerm (residual 7 [0, 31]) = true by decide +kernel)

theorem odd34Different_dual : Dual (Adj 7) odd34Different := by
  unfold odd34Different
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 30, 32, 22, 21, 40, 41, 42, 50, 61, 51, 52, 62] : List Nat).map code) (v := code 60))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 30, 32, 22, 21, 40, 41, 42, 50, 61, 51, 52] : List Nat).map code) (v := code 62))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 30, 32, 22, 21, 40, 41, 42, 50, 61, 51] : List Nat).map code) (v := code 52))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 30, 32, 22, 21, 40, 41, 42, 50, 61] : List Nat).map code) (v := code 51))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 30, 32, 22, 21, 40, 41, 42, 50] : List Nat).map code) (v := code 61))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 30, 32, 22, 21, 40, 41, 42] : List Nat).map code) (v := code 50))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 30, 32, 22, 21, 40, 41] : List Nat).map code) (v := code 42))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 30, 32, 22, 21, 40] : List Nat).map code) (v := code 41))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 30, 32, 22, 21] : List Nat).map code) (v := code 40))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 30, 32, 22] : List Nat).map code) (v := code 21))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 30, 32] : List Nat).map code) (v := code 22))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20, 30] : List Nat).map code) (v := code 32))
  apply (Dual.append (l := ([1, 2, 11, 10, 12, 20] : List Nat).map code) (v := code 30))
  apply (Dual.append (l := ([1, 2, 11, 10, 12] : List Nat).map code) (v := code 20))
  apply (Dual.append (l := ([1, 2, 11, 10] : List Nat).map code) (v := code 12))
  apply (Dual.append (l := ([1, 2, 11] : List Nat).map code) (v := code 10))
  apply (Dual.append (l := ([1, 2] : List Nat).map code) (v := code 11))
  apply (Dual.append (l := ([1] : List Nat).map code) (v := code 2))
  · exact Dual.singleton _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem odd34Different_split1 : SplitAt 1 odd34Different :=
  split_check 1 (([1, 2, 11, 10, 12] : List Nat).map code) (([20, 30, 32, 22, 21, 40, 41, 42, 50, 61, 51, 52, 62, 60] : List Nat).map code)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem odd34Different_split4 : SplitAt 4 odd34Different :=
  split_check 4 (([1, 2, 11, 10, 12, 20, 30, 32, 22, 21, 40, 41, 42] : List Nat).map code) (([50, 61, 51, 52, 62, 60] : List Nat).map code)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def oddClique : List Vertex := ([0, 10, 11, 1, 20, 22, 12, 21, 30, 41, 31, 32, 40, 42, 2] : List Nat).map code

theorem oddClique_perm : oddClique.Perm (residual 5 []) := by
  exact List.isPerm_iff.mp (show oddClique.isPerm (residual 5 []) = true by decide +kernel)

theorem oddClique_parity : Legal (Adj 5) (fun v => v.1 != 0) [] oddClique :=
  check_gives_legal (by decide +kernel)

theorem oddClique_split2 : SplitAt 2 oddClique :=
  split_check 2 (([0, 10, 11, 1, 20, 22, 12, 21] : List Nat).map code) (([30, 41, 31, 32, 40, 42, 2] : List Nat).map code)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms odd34Different_dual
#print axioms oddClique_parity
end ParityOrientation.TorusCoordinates
