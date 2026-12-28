import OriginalInfinitarySyntax

/-!
# Aubone--Dueñez--Iovino Question 31

Every bounded Borel function on the actual Polish space of one-sort
countable real-valued structures which is Lipschitz for the source's
back-and-forth distance is represented by a sentence of the original
bounded infinitary language. No new continuous connective is used.
-/
namespace QuantitativeRepresentation

open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section

instance atomCountable (V : Vocabulary) : Countable (Atom V ℕ) := by
  have hf : Countable (FuncSym V) := V.countFunctions
  have hp : Countable (PredSym V) := V.countPredicates
  have hpred : ∀ n, Countable (V.L.Relations n) :=
    fun n => (show Injective (fun p : V.L.Relations n => (⟨n,p⟩ : PredSym V)) from
      fun x y h => by simpa using h).countable
  have ht : Countable (V.L.Term ℕ) := inferInstance
  change Countable (Unit ⊕ (Σ n, V.L.Relations n × (Fin n→V.L.Term ℕ)))
  infer_instance

instance posAtomCountable (V : Vocabulary) : Countable (PosAtom V) :=
  Subtype.val_injective.countable

lemma coordinate_reindex_diag {V} (M : Model V) (g : Baire) (a : PosAtom V) :
    coordinate (reindex g (diag V M)) a = atomEval M g a.val := by
  change atomEval M id (a.val.rename g) = _
  rw [atomEval_rename]
  rfl

/-- The two Vaught formulas, with all free variables among the first n
and one common, genuine syntactic a priori bound. -/
structure Transforms {V : Vocabulary} {B : ℝ} (e : Expr (atomR V) B) where
  plus : ∀ n, Formula V (Finset.range n) B
  minus : ∀ n, Formula V (Finset.range n) B
  plus_ok : ∀ M n u, (plus n).eval M u =
    EssSup (cat n u) (fun g => e.eval (reindex g (diag V M)))
  minus_ok : ∀ M n u, (minus n).eval M u =
    EssInf (cat n u) (fun g => e.eval (reindex g (diag V M)))

lemma expr_Borel_reindex {V : Vocabulary} {B : ℝ} (e : Expr (atomR V) B)
    (M : Model V) : Measurable (fun g : Baire => e.eval (reindex g (diag V M))) :=
  e.measurable.comp (reindex_continuous (diag V M)).measurable

private def basicTransforms {V : Vocabulary} {B : ℝ} {S : Finset ℕ}
    (e : Expr (atomR V) B) (f : Formula V S B)
    (hf : ∀ M u, e.eval (reindex u (diag V M))=f.eval M u) : Transforms e := by
  classical
  have hex : ∃ m : ℕ, S⊆Finset.range m := by
    obtain ⟨k,hk⟩ := Finset.bddAbove S
    exact ⟨k+1,fun i hi => Finset.mem_range.2 ((hk hi).trans_lt (Nat.lt_succ_self _))⟩
  let m := Classical.choose hex
  have hm := Classical.choose_spec hex
  have hsub : ∀ n : ℕ, S⊆Finset.range (n+(m-n)) := by
    intro n i hi
    have hi' := Finset.mem_range.1 (hm hi)
    apply Finset.mem_range.2
    omega
  let F := fun n => Formula.weaken f (hsub n) le_rfl
  refine ⟨fun n => closeSup n (m-n) (F n),fun n => closeInf n (m-n) (F n),?_,?_⟩
  · intro M n u
    rw [closeSup_eval]
    have hloc : ∀ v g : Baire, g∈Cyl m v →
        e.eval (reindex g (diag V M))=e.eval (reindex v (diag V M)) := by
      intro v g hg
      rw [hf,hf]
      exact f.eval_congr M _ _ (fun i hi => hg i (Finset.mem_range.1 (hm hi)))
    rw [local_EssSup _ (fun g => e.bounded _) n u m hloc]
    simp only [F,Formula.eval,hf]
  · intro M n u
    rw [closeInf_eval]
    have hloc : ∀ v g : Baire, g∈Cyl m v →
        e.eval (reindex g (diag V M))=e.eval (reindex v (diag V M)) := by
      intro v g hg
      rw [hf,hf]
      exact f.eval_congr M _ _ (fun i hi => hg i (Finset.mem_range.1 (hm hi)))
    rw [local_EssInf _ (fun g => e.bounded _) n u m hloc]
    simp only [F,Formula.eval,hf]

/-- The countable lattice construction is translated back into the
original syntax, not into a logic with arbitrary continuous connectives.
This induction mirrors both category transforms at every expression node. -/
def expr_transforms {V : Vocabulary} {B : ℝ} (e : Expr (atomR V) B) : Transforms e := by
  induction e with
  | const q h =>
    exact basicTransforms (.const q h) (constForm V ∅ B q h) (fun M u => by
      simp [Expr.eval])
  | ramp a s p q c a₀ hp hq =>
    exact basicTransforms (.ramp a s p q c a₀ hp hq) (rampForm a s p q c a₀ hp hq)
      (fun M u => by rw [rampForm_eval]; simp only [Expr.eval,coordinate_reindex_diag])
  | sup f ih =>
    let pl := fun n => Formula.countSup (fun k => (ih k).plus n)
    have hpl : ∀ M n u, (pl n).eval M u =
        EssSup (cat n u) (fun g => (Expr.sup f).eval (reindex g (diag V M))) := by
      intro M n u
      simp only [pl,Formula.eval,Expr.eval]
      rw [EssSup_iSup _ (B := B) (fun k g => (f k).bounded _)]
      exact congrArg sSup (congrArg Set.range (funext fun k => (ih k).plus_ok M n u))
    let mi := fun n => Formula.countInf (fun k => closeInf n k (pl (n+k)))
    refine ⟨pl,mi,hpl,?_⟩
    intro M n u
    rw [cat_EssInf_exchange _ (expr_Borel_reindex (.sup f) M) (fun g => (Expr.sup f).bounded _) n u]
    simp only [mi,Formula.eval]
    congr 1
    funext k
    rw [closeInf_eval]
    congr 1
    funext v
    exact hpl M (n+k) v.val
  | inf f ih =>
    let mi := fun n => Formula.countInf (fun k => (ih k).minus n)
    have hmi : ∀ M n u, (mi n).eval M u =
        EssInf (cat n u) (fun g => (Expr.inf f).eval (reindex g (diag V M))) := by
      intro M n u
      simp only [mi,Formula.eval,Expr.eval]
      rw [EssInf_iInf _ (B := B) (fun k g => (f k).bounded _)]
      exact congrArg sInf (congrArg Set.range (funext fun k => (ih k).minus_ok M n u))
    let pl := fun n => Formula.countSup (fun k => closeSup n k (mi (n+k)))
    refine ⟨pl,mi,?_,hmi⟩
    intro M n u
    rw [cat_EssSup_exchange _ (expr_Borel_reindex (.inf f) M) (fun g => (Expr.inf f).bounded _) n u]
    simp only [pl,Formula.eval]
    congr 1
    funext k
    rw [closeSup_eval]
    congr 1
    funext v
    exact hmi M (n+k) v.val

/-- The precise affirmative answer: every bounded Borel δ-Lipschitz
function on the source's actual space of structures has a sentence of
the original language with a uniform finite a priori bound. -/
theorem question31 (V : Vocabulary) (f : Model V→ℝ) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ M, |f M|≤C)
    (hlip : ∃ L : ℝ, 0≤L ∧ ∀ M N, |f M-f N|≤L*delta M N) :
    ∃ (B : ℝ), 0≤B ∧ ∃ φ : Formula V ∅ B, ∀ M (u : Baire), φ.eval M u=f M := by
  obtain ⟨C₀,hC₀⟩ := hb
  obtain ⟨L₀,hL₀,hLip₀⟩ := hlip
  obtain ⟨C,hC⟩ := exists_rat_gt (max C₀ 1)
  have hC' : 0≤C := by exact_mod_cast (show (0:ℝ)≤C from by linarith [le_max_right C₀ 1])
  let L := L₀+1
  have hL : 0<L := by dsimp [L]; linarith
  have hC'' : ∀ M, |f M|≤C := fun M => (hC₀ M).trans ((le_max_left _ _).trans hC.le)
  have hLip : ∀ M N, |f M-f N|≤L*rho (diag V M) (diag V N) := by
    intro M N
    calc
      _ ≤ L₀*delta M N := hLip₀ M N
      _ ≤ L*delta M N := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (delta_nonneg _ _)
      _ ≤ L*rho (diag V M) (diag V N) := mul_le_mul_of_nonneg_left (delta_le_rho _ _) hL.le
  obtain ⟨e,he⟩ := represent_on_diagrams (r := atomR V)
    (fun a => a.property) (diag V) (diag_continuous V) f hf C hC' L hL hC'' hLip
  let T := expr_transforms e
  let φ : Formula V ∅ ((C:ℝ)+8*L) := .weaken (T.plus 0) (by simp) le_rfl
  refine ⟨_,by positivity,φ,?_⟩
  intro M u
  change (T.plus 0).eval M u=f M
  rw [T.plus_ok M 0 u]
  have hs : ∀ᶠ g : Baire in cat 0 u, Surjective g := surjections_residual.filter_mono inf_le_left
  have hconst : (fun g : Baire => e.eval (reindex g (diag V M))) =ᶠ[cat 0 u] (fun _ => f M) := by
    filter_upwards [hs] with g hg
    rw [← diag_pullback g hg M,he]
    have hd := hLip₀ (pullback g hg M) M
    rw [delta_pullback g hg M,mul_zero] at hd
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hd (abs_nonneg _)))
  rw [EssSup_congr hconst,EssSup_const]

#print axioms expr_transforms
#print axioms question31

end
end QuantitativeRepresentation
