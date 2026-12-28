import CategoryTransforms
import RealValuedStructures

/-!
Original bounded infinitary syntax with finite free-variable sets and
explicit a priori bounds. The formulas are inductive, so countable
joins are well-founded countably branching syntax trees, not arbitrary
semantic functions. Weakening merely changes the annotation, not the
logical expression. Infima and minima are the usual derived connectives.
-/
namespace QuantitativeRepresentation

open Set Function Filter
open scoped Topology
noncomputable section

inductive Formula (V : Vocabulary) : Finset ℕ → ℝ → Type
  | atom (a : Atom V ℕ) : Formula V a.vars a.bound
  | scale (q : ℚ) {S B} (f : Formula V S B) : Formula V S (|(q:ℝ)| *B)
  | add {S B C} (f : Formula V S B) (g : Formula V S C) : Formula V S (B+C)
  | max {S B C} (f : Formula V S B) (g : Formula V S C) : Formula V S (Max.max B C)
  | min {S B C} (f : Formula V S B) (g : Formula V S C) : Formula V S (Max.max B C)
  | supVar (i : ℕ) {S B} (f : Formula V (insert i S) B) : Formula V S B
  | infVar (i : ℕ) {S B} (f : Formula V (insert i S) B) : Formula V S B
  | countSup {S B} (f : ℕ→Formula V S B) : Formula V S B
  | countInf {S B} (f : ℕ→Formula V S B) : Formula V S B
  | weaken {S T B C} (f : Formula V S B) (hS : S⊆T) (hB : B≤C) : Formula V T C

def Formula.eval {V} (M : Model V) (u : Baire) {S B} : Formula V S B→ℝ
  | .atom a => atomEval M u a
  | .scale q f => (q:ℝ)*f.eval M u
  | .add f g => f.eval M u+g.eval M u
  | .max f g => Max.max (f.eval M u) (g.eval M u)
  | .min f g => Min.min (f.eval M u) (g.eval M u)
  | .supVar i f => ⨆ k, f.eval M (Function.update u i k)
  | .infVar i f => ⨅ k, f.eval M (Function.update u i k)
  | .countSup f => ⨆ n, (f n).eval M u
  | .countInf f => ⨅ n, (f n).eval M u
  | .weaken f _ _ => f.eval M u

lemma Formula.eval_bounded {V S B} (f : Formula V S B) (M : Model V) :
    ∀ u, |f.eval M u|≤B := by
  induction f with
  | atom a => exact fun u => atomEval_bounded M u a
  | scale q f ih => intro u; rw [Formula.eval,abs_mul]; exact mul_le_mul_of_nonneg_left (ih u) (abs_nonneg _)
  | add f g ihf ihg => intro u; exact (abs_add_le _ _).trans (add_le_add (ihf u) (ihg u))
  | max f g ihf ihg => intro u; exact abs_max_le ((ihf u).trans (le_max_left _ _)) ((ihg u).trans (le_max_right _ _))
  | min f g ihf ihg => intro u; exact abs_min_le ((ihf u).trans (le_max_left _ _)) ((ihg u).trans (le_max_right _ _))
  | supVar i f ih => intro u; exact abs_le.2 (bounded_iSup _ fun k => abs_le.1 (ih (Function.update u i k)))
  | infVar i f ih => intro u; exact abs_le.2 (bounded_iInf _ fun k => abs_le.1 (ih (Function.update u i k)))
  | countSup f ih => intro u; exact abs_le.2 (bounded_iSup _ fun n => abs_le.1 (ih n u))
  | countInf f ih => intro u; exact abs_le.2 (bounded_iInf _ fun n => abs_le.1 (ih n u))
  | weaken f hS hB ih => intro u; exact (ih u).trans hB

lemma Formula.eval_congr {V S B} (f : Formula V S B) (M : Model V) :
    ∀ u v : Baire, (∀ i∈S,u i=v i)→f.eval M u=f.eval M v := by
  induction f with
  | atom a => intro u v h; exact atomEval_congr M u v a h
  | scale q f ih => intro u v h; simp only [Formula.eval,ih u v h]
  | add f g ihf ihg
  | max f g ihf ihg
  | min f g ihf ihg =>
    intro u v h
    simp only [Formula.eval,ihf u v h,ihg u v h]
  | supVar i f ih
  | infVar i f ih =>
    intro u v h
    simp only [Formula.eval]
    congr 1
    funext k
    apply ih
    intro j hj
    by_cases he : j=i
    · subst j; simp
    · rw [Function.update_of_ne he,Function.update_of_ne he]
      exact h j ((Finset.mem_insert.1 hj).resolve_left he)
  | countSup f ih
  | countInf f ih =>
    intro u v h
    simp only [Formula.eval]
    congr 1
    funext n
    exact ih n u v h
  | weaken f hs hb ih =>
    intro u v h
    exact ih u v (fun i hi => h i (hs hi))

def constForm (V : Vocabulary) (S : Finset ℕ) (B : ℝ) (q : ℚ) (hq : |(q:ℝ)|≤B) :
    Formula V S B :=
  .weaken (.scale q (.atom (.inl ()))) (by simp [Atom.vars])
    (by change |(q:ℝ)| *1≤B; simpa using hq)

@[simp] lemma constForm_eval (V : Vocabulary) (S : Finset ℕ) (B : ℝ) (q : ℚ) (hq : |(q:ℝ)|≤B)
    (M : Model V) (u : Baire) : (constForm V S B q hq).eval M u=q := by
  simp [constForm,Formula.eval,atomEval]

def signedAtom {V} (a : PosAtom V) (s : Bool) : Formula V a.val.vars (atomR V a) :=
  if h : s = true then .atom a.val
  else .weaken (.scale (-1) (.atom a.val)) subset_rfl (by simp [atomR])

@[simp] lemma signedAtom_eval {V} (a : PosAtom V) (s : Bool) (M : Model V) (u : Baire) :
    (signedAtom a s).eval M u=sgn s*atomEval M u a.val := by
  cases s <;> simp [signedAtom,Formula.eval,sgn]

def rampForm {V} {B : ℝ} (a : PosAtom V) (s : Bool) (p q c a₀ : ℚ)
    (hp : |(p:ℝ)| + |(c:ℝ)| *(atomR V a+|(a₀:ℝ)|)≤B)
    (hq : |(q:ℝ)|≤B) : Formula V a.val.vars B := by
  let S := a.val.vars
  have hp' : |(p:ℝ)|≤B := by
    have h := mul_nonneg (abs_nonneg (c:ℝ)) (add_nonneg (show 0≤atomR V a from a.property.le) (abs_nonneg (a₀:ℝ)))
    linarith
  let t := Formula.add (signedAtom a s) (constForm V S |(a₀:ℝ)| (-a₀) (by simp))
  let l := Formula.add (constForm V S |(p:ℝ)| p le_rfl) (.scale c t)
  let l' : Formula V S B := .weaken l subset_rfl hp
  let m := Formula.max (constForm V S B p hp') l'
  let m' : Formula V S B := .weaken m subset_rfl (by rw [max_self])
  exact .weaken (.min (constForm V S B q hq) m') subset_rfl (by rw [max_self])

lemma rampForm_eval {V} {B : ℝ} (a : PosAtom V) (s : Bool) (p q c a₀ : ℚ)
    (hp : |(p:ℝ)| + |(c:ℝ)| *(atomR V a+|(a₀:ℝ)|)≤B)
    (hq : |(q:ℝ)|≤B) (M : Model V) (u : Baire) :
    (rampForm a s p q c a₀ hp hq).eval M u=
      min (q:ℝ) (max (p:ℝ) ((p:ℝ)+(c:ℝ)*(sgn s*atomEval M u a.val-(a₀:ℝ)))) := by
  simp only [rampForm,Formula.eval,constForm_eval,signedAtom_eval,Rat.cast_neg,sub_eq_add_neg]

/-- Successively bind variables numbered n through n+k-1. -/
def closeSup {V B} (n : ℕ) : (k : ℕ)→Formula V (Finset.range (n+k)) B→Formula V (Finset.range n) B
  | 0, f => f
  | k+1, f => closeSup n k (.supVar (n+k) (.weaken f (by intro i hi; simp at hi ⊢; omega) le_rfl))

def closeInf {V B} (n : ℕ) : (k : ℕ)→Formula V (Finset.range (n+k)) B→Formula V (Finset.range n) B
  | 0, f => f
  | k+1, f => closeInf n k (.infVar (n+k) (.weaken f (by intro i hi; simp at hi ⊢; omega) le_rfl))

private lemma update_cyl {n i : ℕ} {u v : Baire} (hi : n ≤ i) (hv : v∈Cyl n u) (k : ℕ) :
    Function.update v i k∈Cyl n u := by
  intro j hj
  rw [Function.update_of_ne (lt_of_lt_of_le hj hi).ne]
  exact hv j hj

private lemma update_iSup (h : Baire→ℝ) {B : ℝ} (hb : ∀ u, |h u|≤B)
    (n i : ℕ) (hi : n ≤ i) (u : Baire) :
    (⨆ v : Cyl n u, ⨆ k : ℕ,h (Function.update v.val i k)) = ⨆ v : Cyl n u,h v.val := by
  have : Nonempty (Cyl n u) := ⟨⟨u,cyl_self _ _⟩⟩
  have hbb : BddAbove (range fun v : Cyl n u => h v.val) :=
    ⟨B,by rintro _ ⟨v,rfl⟩; exact (abs_le.1 (hb v.val)).2⟩
  have hbb' : ∀ v : Cyl n u, BddAbove (range fun k => h (Function.update v.val i k)) :=
    fun v => ⟨B,by rintro _ ⟨k,rfl⟩; exact (abs_le.1 (hb _)).2⟩
  have hbb'' : BddAbove (range fun v : Cyl n u => ⨆ k,h (Function.update v.val i k)) :=
    ⟨B,by rintro _ ⟨v,rfl⟩; exact ciSup_le fun k => (abs_le.1 (hb _)).2⟩
  apply le_antisymm
  · exact ciSup_le fun v => ciSup_le fun k =>
      le_ciSup hbb (⟨Function.update v.val i k,update_cyl hi v.property k⟩ : Cyl n u)
  · apply ciSup_le
    intro v
    have hh := le_ciSup (hbb' v) (v.val i)
    have he : Function.update v.val i (v.val i)=v.val := Function.update_eq_self _ _
    rw [he] at hh
    exact hh.trans (le_ciSup hbb'' v)

private lemma update_iInf (h : Baire→ℝ) {B : ℝ} (hb : ∀ u, |h u|≤B)
    (n i : ℕ) (hi : n ≤ i) (u : Baire) :
    (⨅ v : Cyl n u, ⨅ k : ℕ,h (Function.update v.val i k)) = ⨅ v : Cyl n u,h v.val := by
  have : Nonempty (Cyl n u) := ⟨⟨u,cyl_self _ _⟩⟩
  have hbb : BddBelow (range fun v : Cyl n u => h v.val) :=
    ⟨-B,by rintro _ ⟨v,rfl⟩; exact (abs_le.1 (hb v.val)).1⟩
  have hbb' : ∀ v : Cyl n u, BddBelow (range fun k => h (Function.update v.val i k)) :=
    fun v => ⟨-B,by rintro _ ⟨k,rfl⟩; exact (abs_le.1 (hb _)).1⟩
  have hbb'' : BddBelow (range fun v : Cyl n u => ⨅ k,h (Function.update v.val i k)) :=
    ⟨-B,by rintro _ ⟨v,rfl⟩; exact le_ciInf fun k => (abs_le.1 (hb _)).1⟩
  apply le_antisymm
  · apply le_ciInf
    intro v
    have hh := ciInf_le (hbb' v) (v.val i)
    have he : Function.update v.val i (v.val i)=v.val := Function.update_eq_self _ _
    rw [he] at hh
    exact (ciInf_le hbb'' v).trans hh
  · exact le_ciInf fun v => le_ciInf fun k =>
      ciInf_le hbb (⟨Function.update v.val i k,update_cyl hi v.property k⟩ : Cyl n u)

lemma closeSup_eval {V B} (n k : ℕ) (f : Formula V (Finset.range (n+k)) B)
    (M : Model V) (u : Baire) :
    (closeSup n k f).eval M u=⨆ v : Cyl n u,f.eval M v.val := by
  have : Nonempty (Cyl n u) := ⟨⟨u,cyl_self _ _⟩⟩
  induction k with
  | zero =>
    have hh : ∀ v : Cyl n u, f.eval M v.val=f.eval M u :=
      fun v => f.eval_congr M _ _ (fun i hi => v.property i (Finset.mem_range.1 hi))
    simp [closeSup,hh]
  | succ k ih =>
    rw [closeSup,ih]
    simp only [Formula.eval]
    exact update_iSup (fun v => f.eval M v) (f.eval_bounded M) n (n+k) (Nat.le_add_right _ _) u

lemma closeInf_eval {V B} (n k : ℕ) (f : Formula V (Finset.range (n+k)) B)
    (M : Model V) (u : Baire) :
    (closeInf n k f).eval M u=⨅ v : Cyl n u,f.eval M v.val := by
  have : Nonempty (Cyl n u) := ⟨⟨u,cyl_self _ _⟩⟩
  induction k with
  | zero =>
    have hh : ∀ v : Cyl n u, f.eval M v.val=f.eval M u :=
      fun v => f.eval_congr M _ _ (fun i hi => v.property i (Finset.mem_range.1 hi))
    simp [closeInf,hh]
  | succ k ih =>
    rw [closeInf,ih]
    simp only [Formula.eval]
    exact update_iInf (fun v => f.eval M v) (f.eval_bounded M) n (n+k) (Nat.le_add_right _ _) u

#print axioms Formula.eval_bounded
#print axioms closeSup_eval
#print axioms closeInf_eval

end
end QuantitativeRepresentation
