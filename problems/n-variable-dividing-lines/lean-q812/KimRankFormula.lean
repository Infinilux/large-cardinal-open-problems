import KimTreeRank
open FirstOrder
namespace KimTreeInstability

variable {L : Language} {X Y A M : Type} [L.Structure M]

/-- Partial type θ with a further signed instance of φ. -/
def branchFormula (φ : L.Formula (X ⊕ Y)) (θ : L.Formula (A ⊕ X)) (sgn : Bool) :
    L.Formula ((A ⊕ Y) ⊕ X) :=
  θ.relabel (Sum.map Sum.inl id) ⊓
  (if sgn then φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))
   else (φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))).not)

@[simp] theorem branch_realize (φ : L.Formula (X ⊕ Y))
    (θ : L.Formula (A ⊕ X)) (sgn : Bool) (a : A → M) (x : X → M) (y : Y → M) :
    (branchFormula φ θ sgn).Realize (Sum.elim (Sum.elim a y) x) ↔
      θ.Realize (Sum.elim a x) ∧ (if sgn then φ.Realize (Sum.elim x y)
        else ¬φ.Realize (Sum.elim x y)) := by
  have e₁ : Sum.elim (Sum.elim a y) x ∘ Sum.map Sum.inl id = Sum.elim a x := by
    funext i; cases i <;> rfl
  have e₂ : Sum.elim (Sum.elim a y) x ∘ Sum.elim Sum.inr (Sum.inl ∘ Sum.inr) = Sum.elim x y := by
    funext i; cases i <;> rfl
  cases sgn <;> simp [branchFormula,e₁,e₂]

/-- Finite splitting rank has a first-order definition, uniformly with
parameters from θ. This does not use model-theoretic definability of types. -/
noncomputable def rankFormula [Finite X] [Finite Y] (φ : L.Formula (X ⊕ Y)) :
    (n : ℕ) → {A : Type} → L.Formula (A ⊕ X) → L.Formula A
  | 0, _, θ => θ.iExs X
  | n+1, _, θ => (rankFormula φ n (branchFormula φ θ true) ⊓
       rankFormula φ n (branchFormula φ θ false)).iExs Y

theorem rank_realize [Finite X] [Finite Y] (φ : L.Formula (X ⊕ Y)) (n : ℕ)
    {A : Type} (θ : L.Formula (A ⊕ X)) (a : A → M) :
    (rankFormula φ n θ).Realize a ↔
      TreeRank (fun (x : X → M) (y : Y → M) => φ.Realize (Sum.elim x y))
        n {x | θ.Realize (Sum.elim a x)} := by
  induction n generalizing A with
  | zero => simp [rankFormula, TreeRank, Set.Nonempty]
  | succ n ih =>
    simp only [rankFormula, Language.Formula.realize_iExs, Language.Formula.realize_inf,
      ih, TreeRank]
    apply exists_congr
    intro y
    simp only [branch_realize, ↓reduceIte, Bool.false_eq_true, Set.mem_ofPred_eq]

theorem treeRank_mono (φ : X → Y → Prop) (n : ℕ) {S T : Set X}
    (h : S ⊆ T) : TreeRank φ n S → TreeRank φ n T := by
  induction n generalizing S T with
  | zero => exact fun hS => hS.mono h
  | succ n ih =>
    rintro ⟨y,hp,hn⟩
    refine ⟨y,?_,?_⟩
    · exact ih (S := {x ∈ S | φ x y}) (T := {x ∈ T | φ x y})
        (fun _ hx => ⟨h hx.1,hx.2⟩) hp
    · exact ih (S := {x ∈ S | ¬φ x y}) (T := {x ∈ T | ¬φ x y})
        (fun _ hx => ⟨h hx.1,hx.2⟩) hn

#print axioms rank_realize
#print axioms treeRank_mono
end KimTreeInstability
