
import KYCanonicalGraphs

namespace KYFinalRank
open KYForcingNames UniformSupportChoice UniformSupportChoice.ActualNameBridge
open KYGroundModel Cardinal KYEastonCohen KYCohenNames
open scoped Classical
universe u

variable {A : Type u} {I D : A → Type u} {ν : A → Cardinal.{u}}
variable {stage : A → Ordinal.{u}} {cutoffs : Set Ordinal.{u}}
local notation "ℙ" => EastonCondition I D ν stage cutoffs

/-- Ground admission is assumed only for the explicit label, family,
selection, and translated selection names. The actual object/rank and
hereditary symmetry properties are conclusions. -/
theorem canonical_graphs_rankPart
    (V : GroundArena ℙ) (L : Subgroup (Rows I)) {p₀ : ℙ} {Γ : Set ℙ}
    (ht : p₀∈Γ) (hTop : ∀ g : Rows I, g • p₀=p₀)
    {κ : Ordinal.{u}} (hκ : KYRankGraph.SuccClosed κ) (hs : ∀ a, stage a<κ)
    (code : ∀ a, D a → ZFSet.{u}) (γ : A → Ordinal.{u})
    (hγ : ∀ a, γ a<κ) (hω : ∀ a, Ordinal.omega0≤γ a)
    (hc : ∀ a d, (code a d).rank<γ a) (sel : ∀ a, I a)
    (admA : V.admits (Name.check p₀ (coordinateSet stage)))
    (admC : V.admits (globalFamily p₀ code))
    (admF : ∀ n, V.admits (canonicalPick p₀ code sel n))
    (admMoved : ∀ n (g : L), V.admits (g.val • canonicalPick p₀ code sel n)) :
    let W := EvalW V (blockFix I L) Γ
    coordinateSet stage ∈ rankPart W κ ∧
    Name.val Γ (globalFamily p₀ code) ∈ rankPart W κ ∧
    (∀ n, Name.val Γ (canonicalPick p₀ code sel n) ∈ rankPart W κ) ∧
    (∀ n (g : L), Name.val Γ (g.val • canonicalPick p₀ code sel n) ∈ rankPart W κ) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · exact ⟨⟨Name.check p₀ (coordinateSet stage),admA,check_hs p₀ (fun g => hTop g.val) _,
      Name.val_check ht _⟩,stageCoord_rank_le hs⟩
  · exact ⟨⟨globalFamily p₀ code,admC,globalFamily_hs L p₀ hTop code,rfl⟩,
      globalFamily_rank_le ht hκ hs code γ hγ hω hc⟩
  · intro n
    exact ⟨⟨canonicalPick p₀ code sel n,admF n,canonicalPick_hs L p₀ hTop code sel n,rfl⟩,
      canonicalPick_rank_le ht hκ hs code γ hγ hc sel n⟩
  · intro n g
    have hSmul := smul_canonicalPick g.val p₀ (hTop g.val) code sel n
    exact ⟨⟨g.val • canonicalPick p₀ code sel n,admMoved n g,
      hSmul.symm ▸ canonicalPick_hs L p₀ hTop code (fun a => g.val a n (sel a)) n,rfl⟩,
      hSmul.symm ▸ canonicalPick_rank_le ht hκ hs code γ hγ hc (fun a => g.val a n (sel a)) n⟩

/-- The old-row fact used by the final model argument, once the local
§4 obstruction has been proved for each actual interpreted family. -/
theorem canonical_old_rows
    (V : GroundArena ℙ) (L : Subgroup (Rows I)) {p₀ : ℙ} {Γ : Set ℙ}
    (ht : p₀∈Γ) (code : ∀ a, D a → ZFSet.{u})
    (localNo : ∀ a, ¬ ∃ g ∈ EvalW V (blockFix I L) Γ,
      KYRankGraph.ChoiceFor (Name.val Γ (familyName p₀ a (code a))) g) :
    ∀ i ∈ coordinateSet stage, ∃ d, ZFSet.pair i d ∈ Name.val Γ (globalFamily p₀ code) ∧
      RowsOn ωSet d ∧ ¬ ∃ g ∈ EvalW V (blockFix I L) Γ, KYRankGraph.ChoiceFor d g := by
  intro i hi
  obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp hi
  exact ⟨Name.val Γ (familyName p₀ a (code a)),(indexName_val ht _ _ _).mpr ⟨a,rfl⟩,
    localFamily_rowsOn ht a (code a),localNo a⟩

theorem canonical_exact_functionality {p₀ : ℙ} {Γ : Set ℙ} (ht : p₀∈Γ)
    (hi : Function.Injective stage) (hTop : ∀ g : Rows I, g • p₀=p₀)
    (code : ∀ a, D a → ZFSet.{u}) (sel : ∀ a, I a) :
    Functional (Name.val Γ (globalFamily p₀ code)) ∧
      (∀ n, Functional (Name.val Γ (canonicalPick p₀ code sel n))) ∧
      (∀ n (g : Rows I), Functional (Name.val Γ (g • canonicalPick p₀ code sel n))) := by
  have hinj : Function.Injective (stageCode stage) := Ordinal.toZFSet_injective.comp hi
  refine ⟨indexName_functional ht hinj _,fun _ => indexName_functional ht hinj _,?_⟩
  intro n g
  rw [smul_canonicalPick g p₀ (hTop g)]
  exact indexName_functional ht hinj _

#print axioms KYFinalRank.canonical_graphs_rankPart
#print axioms KYFinalRank.canonical_old_rows
#print axioms KYFinalRank.canonical_exact_functionality
end KYFinalRank

