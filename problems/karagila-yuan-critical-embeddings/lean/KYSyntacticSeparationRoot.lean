import KYSyntacticAtomicExtensionality

/-! The literal root of the Separation name over any source membership
structure satisfying ZF. Formation uses source Separation and a genuine
internal child-closed bound. This module does not assert that the result
has a support in an arbitrary chosen action or guard. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax InternalFoundation
open InternalZF
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 220000
set_option linter.style.haveILetI false

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {k : ℕ} (hs : Formula (k+5)) (Q : A) (Z : Tags (A:=A)) (η : Fin k → A)
variable (cov : ChildCover R M Q)
local notation "S" => (codeLanguage hs)
local notation "V" => (codeValues Q Z η)
local notation "Laws" => (code_laws R M hs Q Z η cov)
local notation "P" => (Cond R S V)
local notation "H" => (HSCode R S V)
local notation "B" => (codeFrame R S V Laws)

def SeparationCell {n : ℕ} (φ : Formula (n+1)) (ρ : Fin n → H) (a : H) (u : A) : Prop :=
  letI := codePreorder R S V Laws
  ∃ q r : P, ∃ x : H,
    u = pair R M q.val x.val ∧ R (pair R M r.val x.val) a.val ∧ q ≤ r ∧
    Force B φ q (extend x ρ)

private def cutShift {n : ℕ} (i : Fin ((k+4)+n)) : Fin (((k+4)+n)+5) :=
  i.succ.succ.succ.succ.succ
private def cutVars (n : ℕ) (i : Fin (k+4)) : Fin (((k+4)+n)+5) :=
  cutShift (k:=k) (Fin.castAdd n i)
private def cutNames (n : ℕ) : Fin (n+1) → Fin (((k+4)+n)+5) :=
  extend 1 (fun i => cutShift (k:=k) (Fin.natAdd (k+4) i))

/-- Entry under test, old name, then ground forcing data and parameters.
The three quantified variables are new label, child, old label. -/
def separationCellAt {n : ℕ} (φ : Formula (n+1)) : Formula (((k+4)+n)+2) :=
  .ex (.ex (.ex ((condAt S 2 (cutVars (k:=k) n)).and
    ((condAt S 0 (cutVars (k:=k) n)).and ((hsAt S 1 (cutVars (k:=k) n)).and
    ((pairAt 3 2 1).and ((pairMemAt 4 0 1).and
    ((orderAt S 2 0 (cutVars (k:=k) n)).and (compile S φ 2 (cutNames (k:=k) n) (cutVars (k:=k) n))))))))))

private def cutEnv {n : ℕ} (ρ : Fin n → H) (a u q y r : A) :
    Fin (((k+4)+n)+5) → A :=
  extend r (extend y (extend q (extend u (extend a (Fin.addCases V (Subtype.val ∘ ρ))))))

theorem realize_separationCellAt {n : ℕ} (φ : Formula (n+1)) (ρ : Fin n → H) (a : H) (u : A) :
    realize R (separationCellAt hs φ) (extend u (extend a.val (Fin.addCases V (Subtype.val ∘ ρ)))) ↔
      SeparationCell R M hs Q Z η cov φ ρ a u := by
  letI := codePreorder R S V Laws
  have ev (q y r : A) : cutEnv R hs Q Z η ρ a.val u q y r ∘ cutVars n = V := by
    funext i
    change Fin.addCases V (Subtype.val ∘ ρ) (Fin.castAdd n i) = V i
    exact Fin.addCases_left i
  have force (q : P) (y : H) (r : A) :=
    compile_correct R S V Laws φ 2 (cutNames (k:=k) n) (cutVars (k:=k) n)
      (cutEnv R hs Q Z η ρ a.val u q.val y.val r) (ev _ _ _) q rfl
      (extend y ρ) (fun i => by
        refine Fin.cases rfl (fun j => ?_) i
        change Fin.addCases V (Subtype.val ∘ ρ) (Fin.natAdd (k+4) j) = (ρ j).val
        exact Fin.addCases_right j)
  simp only [separationCellAt,realize,realize_condAt,realize_hsAt,realize_pairAt_any R M,
    realize_pairMemAt_any R M,realize_orderAt]
  change (∃ q y r,
    realize R (CodeLanguage.condition S) (extend q (cutEnv R hs Q Z η ρ a.val u q y r ∘ cutVars n)) ∧
    realize R (CodeLanguage.condition S) (extend r (cutEnv R hs Q Z η ρ a.val u q y r ∘ cutVars n)) ∧
    realize R hs (extend y (cutEnv R hs Q Z η ρ a.val u q y r ∘ cutVars n)) ∧
    u=pair R M q y ∧ R (pair R M r y) a.val ∧
    realize R (CodeLanguage.below S) (extend q (extend r (cutEnv R hs Q Z η ρ a.val u q y r ∘ cutVars n))) ∧
    realize R (compile S φ 2 (cutNames (k:=k) n) (cutVars (k:=k) n)) (cutEnv R hs Q Z η ρ a.val u q y r)) ↔ _
  simp only [ev]
  constructor
  · rintro ⟨q,y,r,hq,hr,hy,e,hm,hle,hf⟩
    exact ⟨⟨q,hq⟩,⟨r,hr⟩,⟨y,hy⟩,e,hm,hle,(force ⟨q,hq⟩ ⟨y,hy⟩ r).1 hf⟩
  · rintro ⟨q,r,y,e,hm,hle,hf⟩
    exact ⟨q.val,y.val,r.val,q.property,r.property,y.property,e,hm,hle,(force q y r.val).2 hf⟩

private theorem separation_cell_bound {n : ℕ} (φ : Formula (n+1)) (ρ : Fin n → H) (a : H)
    (D : A) (hD : ChildClosed R M Q D) (ha : R a.val D) (u : A)
    (h : SeparationCell R M hs Q Z η cov φ ρ a u) :
    R u (product R M Q D) := by
  unfold SeparationCell at h
  obtain ⟨q,r,y,he,entry,_,_⟩ := h
  have hm : R (pair R M q.val y.val) (product R M Q D) :=
    (pair_mem_product R M Q D q.val y.val).2
      ⟨q.property,hD a.val ha y.val ⟨r.val,r.property,entry⟩⟩
  exact he.symm ▸ hm

/-- A real owned root exists, rather than an externally collected family
of allowed entries. Its code has no junk. -/
theorem exists_separation_root {n : ℕ} (φ : Formula (n+1)) (ρ : Fin n → H) (a : H) :
    ∃ t, ∀ u, R u t ↔ SeparationCell R M hs Q Z η cov φ ρ a u := by
  obtain ⟨D,hD,ha,_⟩ := cov a.val a.val
  let f : Formula ((((k+4)+n)+1)+1) := separationCellAt (k:=k) (n:=n) hs φ
  let w : Fin (((k+4)+n)+1) → A :=
    extend a.val (Fin.addCases V (Subtype.val ∘ ρ))
  have hex : ∀ u, realize R f (extend u w) ↔ SeparationCell R M hs Q Z η cov φ ρ a u :=
    realize_separationCellAt R M hs Q Z η cov φ ρ a
  have hsat := (realize_allClose R (ZFSyntax.axSeparation f)).1 (M _ (.separation f)) w
  obtain ⟨t,ht⟩ := (ZFSyntax.realize_axSeparation R f w).1 hsat (product R M Q D)
  refine ⟨t,fun u => (ht u).trans ?_⟩
  exact ⟨fun h => (hex u).1 h.2,fun h =>
    ⟨separation_cell_bound R M hs Q Z η cov φ ρ a D hD ha u h,(hex u).2 h⟩⟩

theorem separation_root_entries {n : ℕ} (φ : Formula (n+1)) (ρ : Fin n → H) (a : H)
    {t : A} (ht : ∀ u, R u t ↔ SeparationCell R M hs Q Z η cov φ ρ a u) (q : P) (y : H) :
    letI := codePreorder R S V Laws
    R (pair R M q.val y.val) t ↔ ∃ r : P, R (pair R M r.val y.val) a.val ∧
      q ≤ r ∧ Force B φ q (extend y ρ) := by
  letI := codePreorder R S V Laws
  rw [ht]
  constructor
  · rintro ⟨q',r,y',he,hm,hle,hf⟩
    obtain ⟨h₁,h₂⟩ := pair_inj R M he
    have hq : q=q' := Subtype.ext h₁
    have hy : y=y' := Subtype.ext h₂
    subst q'
    subst y'
    exact ⟨r,hm,hle,hf⟩
  · rintro ⟨r,hm,hle,hf⟩
    exact ⟨q,r,y,rfl,hm,hle,hf⟩

#print axioms exists_separation_root
end KaragilaYuan.SyntacticForcingModel.InternalAtomic
