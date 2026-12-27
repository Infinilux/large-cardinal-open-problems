import KYQ42Deduction

/-! Structural derivation lemmas used in the fresh-variable/Henkin
construction. They concern actual finite syntax, not a postulated
semantic consequence operation. -/
namespace KYGroundModel.Q42Henkin

open KaragilaYuan.InternalLos
open Q42Deduction
open scoped Classical

set_option maxHeartbeats 1200000
set_option Elab.async false

theorem binderRename_comp {n m k} (g : Fin m → Fin k) (f : Fin n → Fin m) :
    binderRename g ∘ binderRename f = binderRename (g ∘ f) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem rename_comp {n m k} (g : Fin m → Fin k) (f : Fin n → Fin m) (φ : Formula n) :
    rename g (rename f φ) = rename (g ∘ f) φ := by
  induction φ generalizing m k with
  | eq i j => rfl
  | mem i j => rfl
  | not φ ih => simp only [rename,ih]
  | and φ ψ ihφ ihψ => simp only [rename,ihφ,ihψ]
  | ex φ ih => simp only [rename,ih,binderRename_comp]

theorem rename_id {n} (φ : Formula n) :
    rename id φ = φ := by
  induction φ with
  | eq i j => rfl
  | mem i j => rfl
  | not φ ih => simp only [rename,ih]
  | and φ ψ ihφ ihψ => simp only [rename,ihφ,ihψ]
  | @ex n φ ih =>
    have h : binderRename (id : Fin n → Fin n) = id := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    simp only [rename,h,ih]

theorem rename_false {n m} (f : Fin n → Fin m) :
    rename f (falseAt n) = falseAt m := rfl

theorem rename_theory {n m} (f : Fin n → Fin m) (φ : Formula 0) :
    rename f (rename Fin.elim0 φ) = rename Fin.elim0 φ := by
  rw [rename_comp]
  congr 1
  funext i
  exact Fin.elim0 i

theorem rename_weaken {n m} (f : Fin n → Fin m) (φ : Formula n) :
    rename (binderRename f) (weaken φ) = weaken (rename f φ) := by
  simp only [weaken,rename_comp]
  rfl

theorem rename_plug {n m} (f : Fin n → Fin m) (i : Fin n) (φ : Formula (n+1)) :
    rename f (plug i φ) = plug (f i) (rename (binderRename f) φ) := by
  simp only [plug,rename_comp]
  congr 1
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

theorem rename_weaken_context {n m} (f : Fin n → Fin m) (Γ : List (Formula n)) :
    (Γ.map weaken).map (rename (binderRename f)) = (Γ.map (rename f)).map weaken := by
  simp only [List.map_map]
  congr 1
  funext φ
  exact rename_weaken f φ

/-- Actual variable renaming preserves the derivability relation.
The ex-elimination case relabels the fresh first variable explicitly. -/
theorem derives_rename {T : Set (Formula 0)} {n Γ} {φ : Formula n} (d : Derives T Γ φ)
    {m} (f : Fin n → Fin m) : Derives T (Γ.map (rename f)) (rename f φ) := by
  induction d generalizing m with
  | theory φ hφ =>
    rw [rename_theory]
    exact .theory φ hφ
  | assume φ hφ =>
    exact .assume _ (List.mem_map.mpr ⟨φ,hφ,rfl⟩)
  | eqIntro i => exact .eqIntro (f i)
  | existsRefl => exact .existsRefl
  | eqElim φ _ _ ih₁ ih₂ =>
    rw [rename_plug]
    exact .eqElim (rename (binderRename f) φ) (ih₁ f) (rename_plug f _ φ ▸ ih₂ f)
  | notIntro _ ih =>
    apply Derives.notIntro
    exact rename_false f ▸ ih f
  | notElim _ _ ih₁ ih₂ =>
    rw [rename_false]
    exact .notElim (ih₁ f) (ih₂ f)
  | classical _ ih =>
    apply Derives.classical
    exact rename_false f ▸ ih f
  | andIntro _ _ ih₁ ih₂ => exact .andIntro (ih₁ f) (ih₂ f)
  | andLeft _ ih => exact .andLeft (ih f)
  | andRight _ ih => exact .andRight (ih f)
  | exIntro i _ ih =>
    exact .exIntro (f i) (rename_plug f i _ ▸ ih f)
  | exElim _ _ ih₁ ih₂ =>
    apply Derives.exElim (ih₁ f)
    have h := ih₂ (binderRename f)
    rw [List.map_cons,rename_weaken_context,rename_weaken] at h
    exact h

theorem derives_context_mono {T : Set (Formula 0)} {n Γ Δ} {φ : Formula n} (d : Derives T Γ φ)
    (h : ∀ χ ∈ Γ, χ ∈ Δ) : Derives T Δ φ := by
  induction d with
  | theory φ hφ => exact .theory φ hφ
  | assume φ hφ => exact .assume φ (h φ hφ)
  | eqIntro i => exact .eqIntro i
  | existsRefl => exact .existsRefl
  | eqElim φ _ _ ih₁ ih₂ => exact .eqElim φ (ih₁ h) (ih₂ h)
  | notIntro _ ih =>
    apply Derives.notIntro
    apply ih
    intro χ hχ
    exact (List.mem_cons.mp hχ).elim (fun e => e.symm ▸ List.mem_cons_self) (fun hχ => List.mem_cons_of_mem _ (h χ hχ))
  | notElim _ _ ih₁ ih₂ => exact .notElim (ih₁ h) (ih₂ h)
  | classical _ ih =>
    apply Derives.classical
    apply ih
    intro χ hχ
    exact (List.mem_cons.mp hχ).elim (fun e => e.symm ▸ List.mem_cons_self) (fun hχ => List.mem_cons_of_mem _ (h χ hχ))
  | andIntro _ _ ih₁ ih₂ => exact .andIntro (ih₁ h) (ih₂ h)
  | andLeft _ ih => exact .andLeft (ih h)
  | andRight _ ih => exact .andRight (ih h)
  | exIntro i _ ih => exact .exIntro i (ih h)
  | exElim _ _ ih₁ ih₂ =>
    apply Derives.exElim (ih₁ h)
    apply ih₂
    intro χ hχ
    rcases List.mem_cons.mp hχ with e|hχ
    · exact e.symm ▸ List.mem_cons_self
    · obtain ⟨θ,hθ,rfl⟩ := List.mem_map.mp hχ
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨θ,h θ hθ,rfl⟩)

def ContextConsistent (T : Set (Formula 0)) {n} (Γ : List (Formula n)) : Prop :=
  ¬ Derives T Γ (falseAt n)

theorem fresh_variable_consistent {T : Set (Formula 0)} {n} {Γ : List (Formula n)}
    (hΓ : ContextConsistent T Γ) : ContextConsistent T (Γ.map weaken) := by
  intro h
  apply hΓ
  apply Derives.exElim (φ:=Formula.eq 0 0) Derives.existsRefl
  change Derives T (Formula.eq 0 0 :: Γ.map weaken) (falseAt (n+1))
  exact derives_context_mono h (fun _ => List.mem_cons_of_mem _)

theorem decide_consistent {T : Set (Formula 0)} {n} {Γ : List (Formula n)}
    (hΓ : ContextConsistent T Γ) (φ : Formula n) :
    ContextConsistent T (φ :: Γ) ∨ ContextConsistent T (.not φ :: Γ) := by
  by_contra h
  have h₁ : Derives T (φ :: Γ) (falseAt n) := Classical.byContradiction (not_or.mp h).1
  have h₂ : Derives T (.not φ :: Γ) (falseAt n) := Classical.byContradiction (not_or.mp h).2
  exact hΓ (.notElim (.notIntro h₁) (.classical h₂))

theorem fresh_witness_consistent {T : Set (Formula 0)} {n} {Γ : List (Formula n)}
    (hΓ : ContextConsistent T Γ) {φ : Formula (n+1)} (hex : Derives T Γ (.ex φ)) :
    ContextConsistent T (φ :: Γ.map weaken) := by
  intro h
  exact hΓ (.exElim hex h)

#print axioms derives_rename
#print axioms fresh_variable_consistent
#print axioms decide_consistent
#print axioms fresh_witness_consistent

end KYGroundModel.Q42Henkin
