import FreezeEvent
import Foundation.FirstOrder.Arithmetic.ISigma1.Prenex

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Arithmetic.HamkinsStonestrom
open FFL.Entailment Bootstrapping Bootstrapping.Arithmetic

/-- Every genuine computably enumerable binary relation has a single
bounded arithmetic witness matrix, using FFL's standard-model semantics.
No arithmetic-provable enumeration properties of the relation are assumed. -/
theorem edge_matrix_of_re (P : ℕ → ℕ → Prop)
    (hp : REPred (fun z : ℕ × ℕ => P z.1 z.2)) :
    ∃ E : EdgeMatrix, ∀ i j, P i j ↔ ∃ w, ℕ ⊧/![w,i,j] E.val := by
  have hpre : REPred (fun n : ℕ => P (Nat.unpair n).1 (Nat.unpair n).2) :=
    hp.comp Computable.unpair
  obtain ⟨A,hA⟩ := (ce_code_iff _).mp hpre
  let R : 𝚺ᴬ₁.Semisentence 2 := .mkSigma “x y. ∃ p, !pairDef p x y ∧ !A p”
  obtain ⟨B,hB⟩ := ISigma1.exists_matrix_provable R.sigma_prop
  have hEval (i j : ℕ) : ℕ ⊧/![i,j] R.val ↔ P i j := by
    simp only [R, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    change (ℕ ⊧/![i,j] (R.val)) ↔ P i j
    have eq : (ℕ ⊧/![i,j] R.val) ↔ ∃ p : ℕ, p = Nat.pair i j ∧ A.Holds p := by
      have pair_sem (p : ℕ) : (ℕ ⊧/![p,i,j] pairDef.val) ↔ p = Nat.pair i j := by
        have hle : @LE.le ℕ instLE_foundation j i ↔ @LE.le ℕ instLENat j i := by
          change (j = i ∨ j < i) ↔ Nat.le j i
          exact ⟨fun h => h.elim Nat.le_of_eq Nat.le_of_lt,
            fun h => (Nat.lt_or_eq_of_le h).symm⟩
        have hp := (pair_graph (a := i) (b := j) (c := p)).symm
        rw [hle,nat_pair_eq] at hp
        simpa [pairDef] using hp
      have eq₀ : (ℕ ⊧/![i,j] R.val) ↔
          ∃ p : ℕ, (ℕ ⊧/![p,i,j] pairDef.val) ∧ A.Holds p := by
        simp [R, CECode.Holds, Semiformula.Evalb]
      exact eq₀.trans (exists_congr fun p => and_congr_left' (pair_sem p))
    rw [eq]
    simp only [exists_eq_left]
    simpa [Nat.unpair_pair] using hA (Nat.pair i j)
  refine ⟨.mkSigma B.val,fun i j => ?_⟩
  have he := models_iff_of_provable_iff hB ℕ ![i,j]
  exact (hEval i j).symm.trans (by simpa using he)
#print axioms edge_matrix_of_re
end FFL.FirstOrder.Arithmetic.HamkinsStonestrom
