import MarkerCompactness

namespace Chromatic

def TupleIncreasing {d : Nat} (x : Fin d → Nat) : Prop :=
  ∀ i j, i < j → x i < x j

def RamseyWitness {k d : Nat} (C : (Fin d → Nat) → Fin k) : Prop :=
  ∃ H : Nat → Nat, Increasing H ∧ ∃ c : Fin k,
    ∀ x : Fin d → Nat, TupleIncreasing x → C (fun j => H (x j)) = c

-- Infinite Ramsey's theorem for each finite arity and finite color set.
theorem finite_ramsey {k : Nat} (d : Nat) (C : (Fin d → Nat) → Fin k) :
    RamseyWitness C := by
  classical
  induction d with
  | zero =>
    refine ⟨id,fun i j h => h,C Fin.elim0,fun x _ => ?_⟩
    exact congrArg C (funext fun j => Fin.elim0 j)
  | succ d ih =>
    let stepColor := fun (s : Nat → Nat) (x : Fin d → Nat) =>
      C (Fin.cases (s 0) (fun j => s (x j+1)))
    have hw := fun s => ih (stepColor s)
    let thin := fun s => Classical.choose (hw s)
    have hthin := fun s => Classical.choose_spec (hw s)
    let col := fun s => Classical.choose ((hthin s).2)
    have hcol : ∀ s x, TupleIncreasing x →
        C (Fin.cases (s 0) (fun j => s (thin s (x j)+1))) = col s :=
      fun s => Classical.choose_spec ((hthin s).2)
    let stage : Nat → Nat → Nat := Nat.rec id (fun _ s i => s (thin s i+1))
    have hstage : ∀ n, Increasing (stage n) := by
      intro n
      induction n with
      | zero => exact fun i j h => h
      | succ n h =>
        intro i j hij
        have hh : thin (stage n) i < thin (stage n) j := (hthin (stage n)).1 i j hij
        change stage n (thin (stage n) i+1) < stage n (thin (stage n) j+1)
        exact h _ _ (Nat.add_lt_add_right hh 1)
    have hnested : ∀ b a, a ≤ b → ∀ i, ∃ j, stage b i = stage a j := by
      intro b
      induction b with
      | zero =>
        intro a ha i
        have he : a = 0 := by omega
        subst a
        exact ⟨i,rfl⟩
      | succ b ih =>
        intro a ha i
        by_cases he : a = b+1
        · subst a; exact ⟨i,rfl⟩
        · exact ih a (by omega) (thin (stage b) i+1)
    let heads := fun n => stage n 0
    have hheads : Increasing heads := increasing_of_steps (fun n => hstage n _ _ (by omega))
    have hheadColor : ∀ x : Fin (d+1) → Nat, TupleIncreasing x →
        C (fun j => heads (x j)) = col (stage (x 0)) := by
      intro x hx
      have hpos : ∀ j : Fin d, ∃ i, heads (x j.succ) = stage (x 0+1) i := by
        intro j
        have hlt := hx 0 j.succ (by rw [Fin.lt_def,Fin.val_zero,Fin.val_succ]; omega)
        exact hnested (x j.succ) (x 0+1) (by omega) 0
      let y := fun j => Classical.choose (hpos j)
      have hy : ∀ j, heads (x j.succ) = stage (x 0+1) (y j) :=
        fun j => Classical.choose_spec (hpos j)
      have hyinc : TupleIncreasing y := by
        intro i j hij
        have hh := hheads _ _ (hx i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
        rw [hy,hy] at hh
        apply Classical.byContradiction
        intro hn
        rcases Nat.lt_or_eq_of_le (Nat.le_of_not_gt hn) with h | h
        · have := hstage (x 0+1) _ _ h
          omega
        · rw [h] at hh
          exact Nat.lt_irrefl _ hh
      have he : (fun j => heads (x j)) =
          Fin.cases (stage (x 0) 0) (fun j => stage (x 0) (thin (stage (x 0)) (y j)+1)) := by
        funext j
        exact Fin.cases rfl (fun i => hy i) j
      rw [he]
      exact hcol (stage (x 0)) y hyinc
    obtain ⟨color,hcolor⟩ := unbounded_finite_color (fun n => col (stage n))
    obtain ⟨f,hf,hfm⟩ := unbounded_enumeration hcolor
    refine ⟨fun i => heads (f i),fun i j hij => hheads _ _ (hf i j hij),color,fun x hx => ?_⟩
    exact (hheadColor (fun i => f (x i)) (fun i j hij => hf _ _ (hx i j hij))).trans (hfm (x 0))

#print axioms finite_ramsey
end Chromatic
