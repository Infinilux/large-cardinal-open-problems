import KYSeparation

/-! The first-order forcing language and the membership language already
used by InternalLos are definitionally compatible under translation. -/

namespace KYGroundModel

open KYForcingNames
open KYForcingNames.Atomic (GenericOver)
open KYForcingNames.FirstOrder

open KaragilaYuan

universe u v

variable {P : Type u} {G : Type v} [Group G] [MulAction G P]

/-- Translate the existing internal Łoś membership syntax into forcing syntax. -/
def translateFormula : {n : ℕ} → InternalLos.Formula n → Formula n
  | _, .eq a b => .equal a b
  | _, .mem a b => .member a b
  | _, .not φ => .neg (translateFormula φ)
  | _, .and φ ψ => .conj (translateFormula φ) (translateFormula ψ)
  | _, .ex φ => .exists_ (translateFormula φ)

private theorem project_extend {V : GroundArena P} {S : Set (Subgroup G)} {F : Set P}
    {n} (x : WType V S F) (σ : Fin n → WType V S F) :
    (fun i ↦ ((InternalLos.extend x σ : Fin (n+1) → WType V S F) i).1) =
      Fin.cons x.1 (fun i ↦ (σ i).1) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rfl
  · rfl

/-- Both syntaxes express the same satisfaction relation in the actual W. -/
theorem satW_translate (V : GroundArena P) (S : Set (Subgroup G)) (F : Set P)
    {n} (φ : InternalLos.Formula n) (σ : Fin n → WType V S F) :
    SatW V S F (translateFormula φ) σ ↔ InternalLos.realize WMem φ σ := by
  induction φ with
  | eq i j =>
    exact ⟨Subtype.ext, congrArg Subtype.val⟩
  | mem i j => rfl
  | not φ ih =>
    exact not_congr (ih σ)
  | and φ ψ ihφ ihψ =>
    exact (ihφ σ).and (ihψ σ)
  | ex φ ih =>
    change (∃ a ∈ {a | InW V S F a},
      Sat {a | InW V S F a} (translateFormula φ) (Fin.cons a (fun i ↦ (σ i).1))) ↔ _
    constructor
    · rintro ⟨a, ha, h⟩
      let x : WType V S F := ⟨a, ha⟩
      refine ⟨x, (ih (InternalLos.extend x σ)).mp ?_⟩
      simpa only [SatW, project_extend] using h
    · rintro ⟨x, h⟩
      refine ⟨x.1, x.2, ?_⟩
      simpa only [SatW, project_extend] using (ih (InternalLos.extend x σ)).mpr h

variable [Preorder P]

/-- The existing Łoś satisfaction can directly use the proved forcing truth theorem. -/
theorem los_truth_actualW (V : GroundArena P) (S : Set (Subgroup G)) (F : Set P)
    (generic : GenericOver (FirstOrder.obligations (admittedHS V S) (admittedHS V S)) F)
    {n} (φ : InternalLos.Formula n) (ρ : Fin n → Name P) (hρ : EnvIn (admittedHS V S) ρ) :
    (∃ p ∈ F, Forces (admittedHS V S) (translateFormula φ) p ρ) ↔
      InternalLos.realize WMem φ (realizeEnv V S F ρ hρ) :=
  (truth_actualW V S F generic _ ρ hρ).trans (satW_translate V S F _ _)

/-- Actual Separation, expressed in the established InternalLos language. -/
theorem separation_los_internal (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P)
    (hH : Antitone H) (normal : ∀ n, (H n).Normal)
    (groundAction : ∀ (g : G) x, V.admits x → V.admits (g • x))
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (groundSep : GroundSeparation V (Generated H))
    (generic : GenericOver
      (FirstOrder.obligations (admittedHS V (Generated H)) (admittedHS V (Generated H))) F)
    {n} (φ : InternalLos.Formula (n+1)) (σ : Fin n → WType V (Generated H) F)
    (b : WType V (Generated H) F) :
    ∃ z : WType V (Generated H) F, ∀ a : WType V (Generated H) F,
      WMem a z ↔ WMem a b ∧ InternalLos.realize WMem φ (InternalLos.extend a σ) := by
  obtain ⟨z, hz⟩ := separation_internal V H F hH normal groundAction ord groundSep generic
    (translateFormula φ) σ b
  exact ⟨z, fun a ↦ (hz a).trans (Iff.rfl.and (satW_translate V (Generated H) F φ _))⟩

#print axioms satW_translate
#print axioms los_truth_actualW
#print axioms separation_los_internal

end KYGroundModel
