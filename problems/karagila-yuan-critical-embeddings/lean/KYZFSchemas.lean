import KYPowerSets

/-! Pure first-order encodings of the complete Separation and Replacement
schemas, and a standard presentation of ZF. Parameter contexts are finite
and then universally closed. There is no choice axiom in this list. -/

namespace KYGroundModel.ZFSyntax

open KaragilaYuan.InternalLos
open KYGroundModel.Axioms
open scoped Classical

universe w

private def liftRename {n m : ℕ} (f : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.cases 0 (fun i ↦ (f i).succ)

private def rename {n m : ℕ} (f : Fin n → Fin m) : Formula n → Formula m
  | .eq a b => .eq (f a) (f b)
  | .mem a b => .mem (f a) (f b)
  | .not φ => .not (rename f φ)
  | .and φ ψ => .and (rename f φ) (rename f ψ)
  | .ex φ => .ex (rename (liftRename f) φ)

private theorem extend_comp_lift {A : Type w} {n m : ℕ} (f : Fin n → Fin m)
    (a : A) (ρ : Fin m → A) :
    extend a ρ ∘ liftRename f = extend a (ρ ∘ f) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rfl
  · rfl

private theorem realize_rename {A : Type w} (R : A → A → Prop)
    {n m : ℕ} (f : Fin n → Fin m) (φ : Formula n) (ρ : Fin m → A) :
    realize R (rename f φ) ρ ↔ realize R φ (ρ ∘ f) := by
  induction φ generalizing m with
  | eq i j => rfl
  | mem i j => rfl
  | not φ ih => exact not_congr (ih f ρ)
  | and φ ψ ihφ ihψ => exact (ihφ f ρ).and (ihψ f ρ)
  | ex φ ih =>
    change (∃ a, realize R (rename (liftRename f) φ) (extend a ρ)) ↔
      ∃ a, realize R φ (extend a (ρ ∘ f))
    apply exists_congr
    intro a
    rw [ih, extend_comp_lift]

/-- Close every free-variable slot universally. -/
def allClose : (n : ℕ) → Formula n → Formula 0
  | 0, φ => φ
  | n+1, φ => allClose n (all φ)

theorem realize_allClose {A : Type w} (R : A → A → Prop) {n : ℕ} (φ : Formula n) :
    realize R (allClose n φ) emptyEnv ↔ ∀ ρ : Fin n → A, realize R φ ρ := by
  induction n with
  | zero =>
    change realize R φ emptyEnv ↔ ∀ ρ, realize R φ ρ
    constructor
    · intro h ρ
      have he : ρ = emptyEnv := funext fun i ↦ Fin.elim0 i
      exact he.symm ▸ h
    · exact fun h ↦ h emptyEnv
  | succ n ih =>
    rw [allClose, ih]
    constructor
    · intro h ρ
      let tail : Fin n → A := fun i ↦ ρ i.succ
      have he : extend (ρ 0) tail = ρ := by
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · rfl
        · rfl
      exact he ▸ (realize_all R φ tail).mp (h tail) (ρ 0)
    · intro h ρ
      exact (realize_all R φ ρ).mpr (fun a ↦ h (extend a ρ))

private def sepPlace (n : ℕ) : Fin (n+1) → Fin (n+3) :=
  Fin.cases 0 (fun i ↦ i.succ.succ.succ)

/-- Separation, with n free parameter slots. -/
def axSeparation {n : ℕ} (φ : Formula (n+1)) : Formula n :=
  all (.ex (all (equiv (.mem 0 1) (.and (.mem 0 2) (rename (sepPlace n) φ)))))

private theorem sep_env_eq {A : Type w} {n : ℕ} (a z v : A) (ρ : Fin n → A) :
    extend v (extend z (extend a ρ)) ∘ sepPlace n = extend v ρ := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rfl
  · rfl

theorem realize_axSeparation {A : Type w} (R : A → A → Prop) {n : ℕ}
    (φ : Formula (n+1)) (ρ : Fin n → A) :
    realize R (axSeparation φ) ρ ↔
      ∀ a, ∃ z, ∀ v, R v z ↔ R v a ∧ realize R φ (extend v ρ) := by
  simp only [axSeparation, realize_all, realize_equiv, realize, realize_rename, sep_env_eq]
  rfl

private def replaceTotalPlace (n : ℕ) : Fin (n+2) → Fin (n+3) :=
  Fin.cases 0 (Fin.cases (Fin.succ 0) (fun i ↦ i.succ.succ.succ))

private def replaceUniquePlace (n : ℕ) : Fin (n+2) → Fin (n+4) :=
  Fin.cases 0 (Fin.cases ((0 : Fin (n+2)).succ.succ) (fun i ↦ i.succ.succ.succ.succ))

private def replaceRangePlace (n : ℕ) : Fin (n+2) → Fin (n+4) :=
  Fin.cases (Fin.succ 0) (Fin.cases 0 (fun i ↦ i.succ.succ.succ.succ))

/-- Replacement: the formula variables are output, input, then parameters.
If every input in a has a unique output, the set of outputs exists. -/
def axReplacement {n : ℕ} (φ : Formula (n+2)) : Formula n :=
  all (imp
    (all (imp (.mem 0 1) (.ex (.and (rename (replaceTotalPlace n) φ)
      (all (imp (rename (replaceUniquePlace n) φ) (.eq 0 1)))))))
    (.ex (all (equiv (.mem 0 1)
      (.ex (.and (.mem 0 3) (rename (replaceRangePlace n) φ)))))))

private theorem replaceTotal_env_eq {A : Type w} {n : ℕ} (a x y : A) (ρ : Fin n → A) :
    extend y (extend x (extend a ρ)) ∘ replaceTotalPlace n = extend y (extend x ρ) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rfl
  · refine Fin.cases ?_ (fun k ↦ ?_) j
    · rfl
    · rfl

private theorem replaceUnique_env_eq {A : Type w} {n : ℕ} (a x y z : A) (ρ : Fin n → A) :
    extend z (extend y (extend x (extend a ρ))) ∘ replaceUniquePlace n = extend z (extend x ρ) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rfl
  · refine Fin.cases ?_ (fun k ↦ ?_) j
    · rfl
    · rfl

private theorem replaceRange_env_eq {A : Type w} {n : ℕ} (a b y x : A) (ρ : Fin n → A) :
    extend x (extend y (extend b (extend a ρ))) ∘ replaceRangePlace n = extend y (extend x ρ) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rfl
  · refine Fin.cases ?_ (fun k ↦ ?_) j
    · rfl
    · rfl

theorem realize_axReplacement {A : Type w} (R : A → A → Prop) {n : ℕ}
    (φ : Formula (n+2)) (ρ : Fin n → A) :
    realize R (axReplacement φ) ρ ↔
      ∀ a,
        (∀ x, R x a → ∃ y, realize R φ (extend y (extend x ρ)) ∧
          ∀ z, realize R φ (extend z (extend x ρ)) → z = y) →
        ∃ b, ∀ y, R y b ↔ ∃ x, R x a ∧ realize R φ (extend y (extend x ρ)) := by
  simp only [axReplacement, realize_all, realize_imp, realize_equiv, realize, realize_rename,
    replaceTotal_env_eq, replaceUnique_env_eq, replaceRange_env_eq]
  rfl

/-- A standard first-order axiom presentation of ZF. This includes every
universally closed Separation and Replacement instance, with any finite
number of parameters, plus the seven named fixed sentences. -/
inductive IsZFAxiom : Formula 0 → Prop where
  | extensionality : IsZFAxiom axExtensionality
  | foundation : IsZFAxiom axFoundation
  | empty : IsZFAxiom axEmpty
  | pairing : IsZFAxiom axPairing
  | union : IsZFAxiom axUnion
  | power : IsZFAxiom PowerNames.Pure.axPower
  | infinity : IsZFAxiom PowerNames.Pure.axInfinity
  | separation {n} (φ : Formula (n+1)) : IsZFAxiom (allClose n (axSeparation φ))
  | replacement {n} (φ : Formula (n+2)) : IsZFAxiom (allClose n (axReplacement φ))

/-- Satisfaction of every axiom of the specified ZF presentation. -/
def WModelOfZF {A : Type w} (R : A → A → Prop) : Prop :=
  ∀ φ : Formula 0, IsZFAxiom φ → realize R φ emptyEnv

#print axioms realize_allClose
#print axioms realize_axSeparation
#print axioms realize_axReplacement

end KYGroundModel.ZFSyntax
