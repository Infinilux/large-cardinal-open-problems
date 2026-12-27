import KYFirstOrderForcing
import KYGroundModel

/-! Specialize the full forcing truth theorem to the actual ground-admitted
hereditarily symmetric W of the ground-arena module. -/

namespace KYGroundModel

open KYForcingNames
open KYForcingNames.Atomic (GenericOver globalize)
open KYForcingNames.FirstOrder

universe u v

variable {P : Type u} {G : Type v} [Group G] [MulAction G P]

theorem admittedHS_values (V : GroundArena P) (S : Set (Subgroup G)) (F : Set P) :
    values (admittedHS V S) F = {a | InW V S F a} := by
  ext a
  exact (inW_iff_image V S F a).symm

/-- The actual interpretation of an admitted name environment as W elements. -/
def realizeEnv (V : GroundArena P) (S : Set (Subgroup G)) (F : Set P)
    {n} (ρ : Fin n → Name P) (hρ : EnvIn (admittedHS V S) ρ) :
    Fin n → WType V S F :=
  fun i ↦ ⟨Name.val F (ρ i), (inW_iff_image V S F _).mpr ⟨ρ i, hρ i, rfl⟩⟩

/-- Every environment of W-valued variables is realized by admitted HS names. -/
theorem exists_realizeEnv (V : GroundArena P) (S : Set (Subgroup G)) (F : Set P)
    {n} (σ : Fin n → WType V S F) :
    ∃ (ρ : Fin n → Name P) (hρ : EnvIn (admittedHS V S) ρ), realizeEnv V S F ρ hρ = σ := by
  choose ρ hρ hEq using
    (fun i ↦ (inW_iff_image V S F _).mp (σ i).2 :
      ∀ i, ∃ x ∈ admittedHS V S, Name.val F x = (σ i).1)
  refine ⟨ρ, hρ, funext fun i ↦ Subtype.ext ?_⟩
  exact hEq i

/-- First-order satisfaction in the actual W membership structure. -/
def SatW (V : GroundArena P) (S : Set (Subgroup G)) (F : Set P)
    {n} (φ : Formula n) (σ : Fin n → WType V S F) : Prop :=
  Sat {a | InW V S F a} φ (fun i ↦ (σ i).1)

variable [Preorder P]

/-- Abstract forcing truth specialized to the actual ground-admitted HS pool. -/
theorem truth_actualW (V : GroundArena P) (S : Set (Subgroup G)) (F : Set P)
    (generic : GenericOver (FirstOrder.obligations (admittedHS V S) (admittedHS V S)) F)
    {n} (φ : Formula n) (ρ : Fin n → Name P) (hρ : EnvIn (admittedHS V S) ρ) :
    (∃ p ∈ F, Forces (admittedHS V S) φ p ρ) ↔ SatW V S F φ (realizeEnv V S F ρ hρ) := by
  have h := truth_childClosed (admittedHS V S) F generic
    (fun _ _ hx hy ↦ admittedHS_child hx hy) φ ρ hρ
  rw [admittedHS_values] at h
  exact h

/-- Actual W truth from global dense-set genericity, with an explicit
hypothesis placing all designated globalized obligations in the chosen
ground collection of dense sets. -/
theorem truth_actualW_of_globalMeeting (V : GroundArena P) (S : Set (Subgroup G))
    (F : Set P) (C : Set (Set P))
    (hn : F.Nonempty)
    (up : ∀ {p q}, p ∈ F → p ≤ q → q ∈ F)
    (dir : ∀ {p q}, p ∈ F → q ∈ F → ∃ r ∈ F, r ≤ p ∧ r ≤ q)
    (ground_dense : ∀ E ∈ FirstOrder.obligations (admittedHS V S) (admittedHS V S),
      ∀ p : P, globalize E p ∈ C)
    (meet : ∀ E ∈ C, (∀ q : P, ∃ r ≤ q, r ∈ E) → ∃ q ∈ F, q ∈ E)
    {n} (φ : Formula n) (ρ : Fin n → Name P) (hρ : EnvIn (admittedHS V S) ρ) :
    (∃ p ∈ F, Forces (admittedHS V S) φ p ρ) ↔ SatW V S F φ (realizeEnv V S F ρ hρ) :=
  truth_actualW V S F (GenericOver.of_globalMeeting hn up dir ground_dense meet) φ ρ hρ

/-- Symmetry for the actual pool, from ground-arena action closure and
conjugation closure of the allowed subgroup stabilizers. -/
theorem symmetry_actualW (V : GroundArena P) (S : Set (Subgroup G))
    (ground_action : ∀ (g : G) (x : Name P), V.admits x → V.admits (g • x))
    (normal : ∀ K ∈ S, ∀ g : G, K.map (MulAut.conj g).toMonoidHom ∈ S)
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    {n} (φ : Formula n) (g : G) (p : P) (ρ : Fin n → Name P) :
    Forces (admittedHS V S) φ (g • p) (actEnv g ρ) ↔ Forces (admittedHS V S) φ p ρ := by
  apply symmetry (admittedHS V S) _ ord φ g p ρ
  intro h x hx
  exact ⟨ground_action h x hx.1, Name.hs_smul_of_normal S normal h x hx.2⟩

#print axioms exists_realizeEnv
#print axioms truth_actualW
#print axioms truth_actualW_of_globalMeeting
#print axioms symmetry_actualW

end KYGroundModel
