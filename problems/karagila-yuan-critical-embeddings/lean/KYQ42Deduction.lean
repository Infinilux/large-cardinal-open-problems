import KYZFSchemas

/-! Finitary classical natural deduction for the standard pure
membership syntax used by the Q4.2 theories. This file proves
soundness and defines syntactic contradiction-freeness. It does not
identify that definition with model existence by assumption. -/

namespace KYGroundModel.Q42Deduction

open KaragilaYuan.InternalLos
open scoped Classical

set_option maxHeartbeats 1000000
set_option Elab.async false

universe u
variable {A : Type u}

def binderRename {n m} (f : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.cases 0 (fun i => (f i).succ)

def rename : ∀ {n m}, (Fin n → Fin m) → Formula n → Formula m
  | _, _, f, .eq i j => .eq (f i) (f j)
  | _, _, f, .mem i j => .mem (f i) (f j)
  | _, _, f, .not p => .not (rename f p)
  | _, _, f, .and p q => .and (rename f p) (rename f q)
  | _, _, f, .ex p => .ex (rename (binderRename f) p)

theorem realize_rename (r : A → A → Prop) {n m} (φ : Formula n)
    (f : Fin n → Fin m) (ρ : Fin m → A) :
    realize r (rename f φ) ρ ↔ realize r φ (ρ ∘ f) := by
  induction φ generalizing m with
  | eq => rfl
  | mem => rfl
  | not φ ih => exact not_congr (ih f ρ)
  | and φ ψ ihφ ihψ => exact (ihφ f ρ).and (ihψ f ρ)
  | ex φ ih =>
    change (∃ a, realize r (rename (binderRename f) φ) (extend a ρ)) ↔
      ∃ a, realize r φ (extend a (ρ ∘ f))
    refine exists_congr fun a => (ih (binderRename f) (extend a ρ)).trans ?_
    have he : extend a ρ ∘ binderRename f = extend a (ρ ∘ f) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [he]

def falseAt (n : ℕ) : Formula n := .ex (.not (.eq 0 0))

theorem not_realize_false (r : A → A → Prop) {n} (env : Fin n → A) :
    ¬ realize r (falseAt n) env := by
  rintro ⟨a,hn⟩
  exact hn rfl

def weaken {n} (φ : Formula n) : Formula (n+1) := rename Fin.succ φ

def plug {n} (x : Fin n) (φ : Formula (n+1)) : Formula n :=
  rename (Fin.cases x id) φ

theorem realize_weaken (r : A → A → Prop) {n} (φ : Formula n) (env : Fin n → A) (a : A) :
    realize r (weaken φ) (extend a env) ↔ realize r φ env :=
  realize_rename r φ Fin.succ (extend a env)

theorem realize_plug (r : A → A → Prop) {n} (φ : Formula (n+1)) (env : Fin n → A) (i : Fin n) :
    realize r (plug i φ) env ↔ realize r φ (extend (env i) env) := by
  refine (realize_rename r φ _ _).trans ?_
  have h : env ∘ Fin.cases i id = extend (env i) env := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  rw [h]

/-- Classical first-order natural deduction, with equality substitution,
explicit existential eigenvariables, and a finite assumption context. -/
inductive Derives (T : Set (Formula 0)) : ∀ {n}, List (Formula n) → Formula n → Prop
  | theory {n Γ} (φ : Formula 0) (hφ : φ ∈ T) : Derives T (n:=n) Γ (rename Fin.elim0 φ)
  | assume {n Γ} (φ : Formula n) (hφ : φ ∈ Γ) : Derives T Γ φ
  | eqIntro {n Γ} (i : Fin n) : Derives T Γ (.eq i i)
  | existsRefl {n Γ} : Derives T (n:=n) Γ (.ex (.eq 0 0))
  | eqElim {n Γ} {i j : Fin n} (φ : Formula (n+1)) :
      Derives T Γ (.eq i j) → Derives T Γ (plug i φ) → Derives T Γ (plug j φ)
  | notIntro {n Γ} {φ : Formula n} :
      Derives T (φ :: Γ) (falseAt n) → Derives T Γ (.not φ)
  | notElim {n Γ} {φ : Formula n} :
      Derives T Γ (.not φ) → Derives T Γ φ → Derives T Γ (falseAt n)
  | classical {n Γ} {φ : Formula n} :
      Derives T (.not φ :: Γ) (falseAt n) → Derives T Γ φ
  | andIntro {n Γ} {φ ψ : Formula n} :
      Derives T Γ φ → Derives T Γ ψ → Derives T Γ (.and φ ψ)
  | andLeft {n Γ} {φ ψ : Formula n} :
      Derives T Γ (.and φ ψ) → Derives T Γ φ
  | andRight {n Γ} {φ ψ : Formula n} :
      Derives T Γ (.and φ ψ) → Derives T Γ ψ
  | exIntro {n Γ} {φ : Formula (n+1)} (i : Fin n) :
      Derives T Γ (plug i φ) → Derives T Γ (.ex φ)
  | exElim {n Γ} {φ : Formula (n+1)} {ψ : Formula n} :
      Derives T Γ (.ex φ) → Derives T (φ :: Γ.map weaken) (weaken ψ) → Derives T Γ ψ

def SyntacticallyConsistent (T : Set (Formula 0)) : Prop :=
  ¬ Derives T ([] : List (Formula 0)) (falseAt 0)

theorem Derives.sound [Nonempty A] {T : Set (Formula 0)} {n Γ} {φ : Formula n}
    (d : Derives T Γ φ) (r : A → A → Prop)
    (hT : ∀ θ ∈ T, realize r θ Axioms.emptyEnv) (env : Fin n → A)
    (hΓ : ∀ θ ∈ Γ, realize r θ env) : realize r φ env := by
  induction d with
  | theory φ hφ =>
    have e : env ∘ (Fin.elim0 : Fin 0 → _) = Axioms.emptyEnv := funext (fun i => Fin.elim0 i)
    exact (realize_rename r φ _ env).mpr (e.symm ▸ hT φ hφ)
  | assume φ hφ => exact hΓ φ hφ
  | eqIntro i => exact rfl
  | existsRefl => exact ⟨Classical.choice (show Nonempty A from inferInstance),rfl⟩
  | eqElim φ _ _ ih₁ ih₂ =>
    have h := ih₁ env hΓ
    have h₀ := (realize_plug r φ env _).mp (ih₂ env hΓ)
    exact (realize_plug r φ env _).mpr (h ▸ h₀)
  | notIntro d ih =>
    intro hφ
    exact not_realize_false r env (ih env (by
      intro θ hθ
      exact (List.mem_cons.mp hθ).elim (fun eq => eq.symm ▸ hφ) (hΓ θ)))
  | notElim _ _ ih₁ ih₂ => exact ((ih₁ env hΓ) (ih₂ env hΓ)).elim
  | classical d ih =>
    by_contra hφ
    exact not_realize_false r env (ih env (by
      intro θ hθ
      exact (List.mem_cons.mp hθ).elim (fun eq => eq.symm ▸ hφ) (hΓ θ)))
  | andIntro _ _ ih₁ ih₂ => exact ⟨ih₁ env hΓ,ih₂ env hΓ⟩
  | andLeft d ih => exact (ih env hΓ).1
  | andRight d ih => exact (ih env hΓ).2
  | exIntro i d ih => exact ⟨env i,(realize_plug r _ env i).mp (ih env hΓ)⟩
  | exElim _ _ ih₁ ih₂ =>
    obtain ⟨a,ha⟩ := ih₁ env hΓ
    apply (realize_weaken r _ env a).mp
    exact ih₂ (extend a env) (by
      intro θ hθ
      rcases List.mem_cons.mp hθ with h|h
      · exact h.symm ▸ ha
      · obtain ⟨φ,hφ,rfl⟩ := List.mem_map.mp h
        exact (realize_weaken r φ env a).mpr (hΓ φ hφ))

theorem syntacticallyConsistent_of_model [Nonempty A] {T : Set (Formula 0)} (r : A → A → Prop)
    (hT : ∀ θ ∈ T, realize r θ Axioms.emptyEnv) : SyntacticallyConsistent T := by
  intro d
  exact not_realize_false r Axioms.emptyEnv
    (d.sound r hT Axioms.emptyEnv (by intro _ h; exact (List.not_mem_nil h).elim))

#print axioms Derives.sound
#print axioms syntacticallyConsistent_of_model

end KYGroundModel.Q42Deduction
