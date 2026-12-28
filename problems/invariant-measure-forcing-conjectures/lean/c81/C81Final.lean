import C81Completion
import C81Strong
import C81RO

open FirstOrder FirstOrder.Language CategoryTheory Set
open scoped Classical Cardinal
namespace FraisseForcingSeparation
noncomputable section
universe u v
variable {X : Type}

/-- K₀: only the designated unary predicate may vary. -/
def pat0 (i0 : X) (b : Bool) (i : X) : Prop := i=i0 ∧ b=true

/-- K₁: every point belongs to exactly one unary predicate. -/
def pat1 (s i : X) : Prop := i=s

/-- These native ages are exactly the two classes described in the
counterexample: with all nondesignated predicates empty, or with each
point in exactly one predicate. -/
theorem K0_as_stated (i0 : X) (A : Bundled.{0} (L X).Structure) :
    A∈K (pat0 i0) ↔ Finite A ∧ ∀ (i : X) (x : A), i≠i0 → ¬atom i x := by
  rw [mem_iff_coloring]
  constructor
  · rintro ⟨hf,c,hc⟩
    exact ⟨hf,fun i x hi h => hi ((hc i x).mp h).1⟩
  · rintro ⟨hf,h⟩
    refine ⟨hf,fun x => decide (atom i0 x),?_⟩
    intro i x
    by_cases hi : i=i0
    · subst i; simp [pat0]
    · simp [pat0,hi,h i x hi]

theorem K1_as_stated (A : Bundled.{0} (L X).Structure) :
    A∈K (pat1 (X:=X)) ↔ Finite A ∧ ∀ x : A, ∃! i : X, atom i x := by
  rw [mem_iff_coloring]
  constructor
  · rintro ⟨hf,c,hc⟩
    refine ⟨hf,fun x => ⟨c x,(hc _ _).mpr rfl,fun i hi => (hc i x).mp hi⟩⟩
  · rintro ⟨hf,h⟩
    choose c hc using h
    refine ⟨hf,c,?_⟩
    intro i x
    exact ⟨fun hi => (hc x).2 i hi,fun hi => hi.symm ▸ (hc x).1⟩

theorem pat0_injective (i0 : X) : Function.Injective (pat0 i0) := by
  intro a b h
  apply Bool.eq_iff_iff.mpr
  simpa [pat0] using Iff.of_eq (congrFun h i0)

theorem pat1_injective : Function.Injective (pat1 (X:=X)) := by
  intro a b h
  have he := Iff.of_eq (congrFun h a)
  exact he.mp rfl

theorem K0_bound [Infinite X] (i0 : X) : #(↥(Quotient.mk' '' K (pat0 i0))) ≤ Cardinal.lift.{1} #X := by
  refine (iso_bound (pat0 i0)).trans ?_
  rw [Cardinal.mk_list_eq_aleph0 Bool]
  exact Cardinal.lift_le.mpr (Cardinal.aleph0_le_mk X)

theorem K1_bound [Infinite X] : #(↥(Quotient.mk' '' K (pat1 (X:=X)))) ≤ Cardinal.lift.{1} #X := by
  simpa [Cardinal.mk_list_eq_mk X] using (iso_bound (pat1 (X:=X)))

/-- Full C8.1 counterexample for every uncountable underlying label set.
Both source classes have isomorphism-type cardinality at most |X| and are
nontrivial, in the very same unary language. Their source Cohen forcings
have inequivalent Boolean completions, since one is ccc and the other has
an uncountable one-point antichain. -/
theorem conjecture81_counterexample (X : Type) [Uncountable X] (i0 i1 : X) (hne : i0≠i1) :
    SourceFraisse (K (pat0 i0)) ∧ SourceFraisse (K (pat1 (X:=X))) ∧
    StrongAP (K (pat0 i0)) ∧ StrongAP (K (pat1 (X:=X))) ∧
    Nontrivial (K (pat0 i0)) ∧ Nontrivial (K (pat1 (X:=X))) ∧
    #(↥(Quotient.mk' '' K (pat0 i0))) ≤ Cardinal.lift.{1} #X ∧
    #(↥(Quotient.mk' '' K (pat1 (X:=X)))) ≤ Cardinal.lift.{1} #X ∧
    CCC (pat0 i0) X ∧ ¬CCC (pat1 (X:=X)) X ∧
    ¬Nonempty (RO (pat0 i0) X ≃o RO (pat1 (X:=X)) X) ∧
    ∀ (B₀ : Type u) (B₁ : Type v) [BooleanAlgebra B₀] [BooleanAlgebra B₁],
      DensePresentation (pat0 i0) X B₀ → DensePresentation (pat1 (X:=X)) X B₁ →
      ¬Nonempty (B₀ ≃o B₁) := by
  have h0 : CCC (pat0 i0) X := ccc_of_countable (pat0_injective i0)
  have h1 : ¬CCC (pat1 (X:=X)) X := not_ccc_of_uncountable pat1_injective
  have hs0 : ∀ b : Bool, ∃ c : Bool, c≠b := by
    intro b; exact ⟨!b,by cases b <;> decide⟩
  have hs1 : ∀ s : X, ∃ t : X, t≠s := by
    intro s
    by_cases h : s=i0
    · exact ⟨i1,by rw [h]; exact hne.symm⟩
    · exact ⟨i0,fun he => h he.symm⟩
  refine ⟨source_fraisse _ (pat0_injective i0),source_fraisse _ pat1_injective,
    strong_amalgamation (pat0_injective i0),strong_amalgamation pat1_injective,
    nontrivial_of_pattern (pat0 i0) (s:=true) (t:=false) (i:=i0) (by simp [pat0]) (by simp [pat0]),
    nontrivial_of_pattern (pat1 (X:=X)) (s:=i0) (t:=i1) (i:=i0) rfl hne,
    K0_bound i0,K1_bound,h0,h1,
    actual_ro_not_isomorphic (pat0_injective i0) hs0 pat1_injective hs1 h0 h1,?_⟩
  intro B₀ B₁ _ _ d₀ d₁
  exact no_isomorphic_completions h0 h1 d₀ d₁

/-- Cantor's diagonal argument for the concrete label set. -/
instance cantor_uncountable : Uncountable (Set ℕ) := by
  constructor
  intro hc
  let _ : Countable (Set ℕ) := hc
  obtain ⟨f,hf⟩ := exists_surjective_nat (Set ℕ)
  let D : Set ℕ := {n | n∉f n}
  obtain ⟨n,hn⟩ := hf D
  have hiff : n∈f n ↔ n∉f n := by
    conv_lhs => rw [hn]
    rfl
  tauto

/-- A concrete uncountable label set for the original conjecture, with
all the hypotheses and non-equivalent completions. -/
theorem cantor_counterexample :
    SourceFraisse (K (pat0 (∅ : Set ℕ))) ∧ SourceFraisse (K (pat1 (X:=Set ℕ))) ∧
    StrongAP (K (pat0 (∅ : Set ℕ))) ∧ StrongAP (K (pat1 (X:=Set ℕ))) ∧
    Nontrivial (K (pat0 (∅ : Set ℕ))) ∧ Nontrivial (K (pat1 (X:=Set ℕ))) ∧
    #(↥(Quotient.mk' '' K (pat0 (∅ : Set ℕ)))) ≤ Cardinal.lift.{1} #(Set ℕ) ∧
    #(↥(Quotient.mk' '' K (pat1 (X:=Set ℕ)))) ≤ Cardinal.lift.{1} #(Set ℕ) ∧
    CCC (pat0 (∅ : Set ℕ)) (Set ℕ) ∧ ¬CCC (pat1 (X:=Set ℕ)) (Set ℕ) ∧
    ¬Nonempty (RO (pat0 (∅ : Set ℕ)) (Set ℕ) ≃o RO (pat1 (X:=Set ℕ)) (Set ℕ)) ∧
    ∀ (B₀ : Type u) (B₁ : Type v) [BooleanAlgebra B₀] [BooleanAlgebra B₁],
      DensePresentation (pat0 (∅ : Set ℕ)) (Set ℕ) B₀ → DensePresentation (pat1 (X:=Set ℕ)) (Set ℕ) B₁ →
      ¬Nonempty (B₀ ≃o B₁) :=
  conjecture81_counterexample (Set ℕ) ∅ Set.univ (by
    intro h
    have hh : 0∈(Set.univ : Set ℕ) := Set.mem_univ _
    rw [←h] at hh
    exact hh)

#print axioms K0_as_stated
#print axioms K1_as_stated
#print axioms conjecture81_counterexample
#print axioms cantor_counterexample
end
end FraisseForcingSeparation
