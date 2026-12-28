import KimRealization
import KimTreeInstability

open FirstOrder KimTreeInstability
open scoped Cardinal
namespace KimStableLeastElement

universe v
variable {L : Language} {I : Type} [L.Structure I]
variable {L0 : Language.{0,0}}

/-- Failure of the source dividing line with the positive family X and
negative families Ybar, permitting tuples of indices of length k. Actual
first-order theories, formulas, models, indiscernibles and finite
consistency are used. k=1 identifies the original Definition 3.4. -/
def Excludes (T : L0.Theory) {k : ℕ}
    (X : Set (Fin k → I)) (Ybar : Set (Set (Fin k → I))) : Prop :=
  ∃ (M : T.ModelType.{0,0,0}) (p d : ℕ) (φ : L0.Formula (Fin p ⊕ ParamTuple k d))
    (a : I → Fin d → M), Indiscernible (L := L) (L0 := L0) a ∧
      FinConsistent φ a X ∧ (∀ Y ∈ Ybar, ¬FinConsistent φ a Y)

/-- In the cardinal definition, stability means the standard complete-type
bound at some infinite cardinal. The output quantifies over every infinite
cardinal, so no equivalent condition about definability of types is taken
as a premise. -/
def StableTheory (T : L0.Theory) : Prop :=
  ∃ κ : Cardinal.{v}, Cardinal.aleph0 ≤ κ ∧ StableAt T κ

theorem excluded_is_unstable (T : L0.Theory) {k : ℕ}
    (X : Set (Fin k → I)) (Ybar : Set (Set (Fin k → I)))
    (hc : CofinalCore (L := L) X)
    (hcover : ∃ Y ∈ Ybar, CoveredTypes (L := L) X Y) :
    Excludes (L := L) T X Ybar → ∀ κ : Cardinal.{v}, Cardinal.aleph0 ≤ κ → ¬StableAt T κ := by
  rintro ⟨M,p,d,φ,a,ha,hX,hY⟩ κ hκ
  obtain ⟨Y,hYmem,hcov⟩ := hcover
  obtain ⟨N,h⟩ := rank_in_model_of_T T φ a ha X Y hc hcov hX (hY Y hYmem)
  exact tree_unstable (M := N) T φ h κ hκ

/-- Kim's Question 8.12, with the higher-arity extension as well:
the source cofinality (Definitions 3.1(iv), 10.1(iv)) and its finite
similarity clause (vii) suffice; the other source hypotheses may be
dropped. The theorem concerns standard cardinal stability, not a
stronger finite rank or type definability assumption. -/
theorem question812 (T : L0.Theory) {k : ℕ}
    (X : Set (Fin k → I)) (Ybar : Set (Set (Fin k → I)))
    (hC : SourceCofinal (L := L) X)
    (hVII : SourceVII (L := L) X Ybar)
    (hStable : StableTheory.{v} T) : ¬Excludes (L := L) T X Ybar := by
  rintro h
  obtain ⟨κ,hκ,hstab⟩ := hStable
  exact excluded_is_unstable T X Ybar (source_cofinal_core hC)
    (source_vii_covered_some hVII) h κ hκ hstab

#print axioms excluded_is_unstable
#print axioms question812
end KimStableLeastElement
