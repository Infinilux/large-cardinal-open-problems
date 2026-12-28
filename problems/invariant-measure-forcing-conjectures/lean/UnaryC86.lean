import UnaryStrong
import UnaryMeasure

namespace UnaryRandomCounterexample
open FirstOrder FirstOrder.Language CategoryTheory Set MeasureTheory
open scoped ENNReal
noncomputable section
open scoped Classical

def Rigid (M : Type) [L.Structure M] : Prop :=
  ∀ (f : M ≃[L] M) (x : M), f x = x

theorem no_rigid_readout (x : ℕ → Bool) : ¬ @Rigid ℕ (unaryStructure x) := by
  let _ : L.Structure ℕ := unaryStructure x
  intro h
  obtain ⟨e,n,he⟩ := no_infinite_unary_rigid ℕ
  exact he (h e n)

theorem rigid_readout_empty : {x : ℕ → Bool | @Rigid ℕ (unaryStructure x)} = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr no_rigid_readout

theorem rigidity_measure_zero : randomUnary {x : ℕ → Bool | @Rigid ℕ (unaryStructure x)} = 0 := by
  rw [rigid_readout_empty,measure_empty]

/-- Ordinary positive-measurable-set presentation of the random poset.
The unary structure space is the product of countably many Booleans. -/
def PositiveCondition := {s : Set (ℕ → Bool) // MeasurableSet s ∧ 0 < randomUnary s}

def cylinder (i : ℕ) (b : Bool) : Set (ℕ → Bool) := {x | x i = b}

theorem measurable_cylinder (i : ℕ) (b : Bool) : MeasurableSet (cylinder i b) := by
  change MeasurableSet ((fun x : ℕ → Bool => x i) ⁻¹' {b})
  exact (measurable_pi_apply i) (measurableSet_singleton b)

def decides (i : ℕ) (p : PositiveCondition) : Prop := ∃ b, p.val ⊆ cylinder i b

theorem decisions_dense (i : ℕ) (p : PositiveCondition) :
    ∃ q : PositiveCondition, q.val ⊆ p.val ∧ decides i q := by
  have h : ∃ b : Bool, 0 < randomUnary (p.val ∩ cylinder i b) := by
    by_contra hn
    have hz (b : Bool) : randomUnary (p.val ∩ cylinder i b) = 0 :=
      le_antisymm (not_lt.mp (fun hp => hn ⟨b,hp⟩)) bot_le
    have he : p.val = (p.val ∩ cylinder i false) ∪ (p.val ∩ cylinder i true) := by
      ext x
      change x ∈ p.val ↔ (x ∈ p.val ∧ x i = false) ∨ (x ∈ p.val ∧ x i = true)
      cases x i <;> simp
    have hle := measure_union_le (μ := randomUnary) (p.val ∩ cylinder i false) (p.val ∩ cylinder i true)
    rw [← he,hz false,hz true,zero_add] at hle
    exact (not_lt_of_ge hle) p.property.2
  obtain ⟨b,hb⟩ := h
  exact ⟨⟨p.val ∩ cylinder i b,p.property.1.inter (measurable_cylinder i b),hb⟩,
    Set.inter_subset_left, b,Set.inter_subset_right⟩

/-- The readout of any directed family meeting the dense coordinate decisions.
An actual random generic family, whenever considered over a ground model,
meets these decisions. No forcing-existence assumption is needed below. -/
def CoordinateDeciding (G : Set PositiveCondition) :=
  ∀ i, ∃ p ∈ G, decides i p

def DirectedFamily (G : Set PositiveCondition) :=
  ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, r.val ⊆ p.val ∧ r.val ⊆ q.val

def readout (G : Set PositiveCondition) (h : CoordinateDeciding G) (i : ℕ) : Bool :=
  ((h i).choose_spec.2).choose

theorem readout_correct (G : Set PositiveCondition) (h : CoordinateDeciding G)
    (hd : DirectedFamily G) (i : ℕ) (p : PositiveCondition) (hp : p ∈ G)
    (b : Bool) (hb : p.val ⊆ cylinder i b) : readout G h i = b := by
  let q := (h i).choose
  have hqG : q ∈ G := (h i).choose_spec.1
  have hq : q.val ⊆ cylinder i (readout G h i) := ((h i).choose_spec.2).choose_spec
  obtain ⟨r,_,hrp,hrq⟩ := hd p hp q hqG
  have hne : r.val.Nonempty := by
    by_contra hn
    have hpos := r.property.2
    rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty] at hpos
    exact (lt_irrefl 0) hpos
  obtain ⟨z,hz⟩ := hne
  exact (hq (hrq hz)).symm.trans (hb (hrp hz))

theorem readout_of_random_filter_nonrigid (G : Set PositiveCondition) (h : CoordinateDeciding G) :
    ¬ @Rigid ℕ (unaryStructure (readout G h)) := no_rigid_readout _

/-- Counterexample to Ackerman–Freer–Golshani–Mirabi–Patel Conjecture 8.6.
All hypotheses are given by actual native structures and probability measures;
the predicted rigidity fails for every unary interpretation, not only generics. -/
theorem conjecture86_counterexample :
    IsFraisse K ∧ StrongAP ∧
    (∀ (Ω : Type) (n : ℕ) (D : Fin n → Finset Ω) (S : ∀ i, L.Structure ↥(D i)),
      (∀ i j (x : Ω) (hi : x ∈ D i) (hj : x ∈ D j),
            @color _ (S i) ⟨x,hi⟩ = @color _ (S j) ⟨x,hj⟩) →
      ∃ (s : L.Structure ↥(Finset.univ.biUnion D)),
        (@Bundled.of L.Structure ↥(Finset.univ.biUnion D) s ∈ K) ∧
        ∀ i, ∃ e : @L.Embedding ↥(D i) ↥(Finset.univ.biUnion D) (S i) s,
          ∀ x, (e x).val = x.val) ∧
    (Quotient.mk' '' K).Countable ∧
    Countable (ℕ × Bool) ∧ Infinite (ℕ × Bool) ∧ IsFraisseLimit K (ℕ × Bool) ∧
    (¬Nonempty (@L.Equiv Unit Unit (unaryStructure (fun _ => false)) (unaryStructure (fun _ => true)))) ∧
    IsProbabilityMeasure randomUnary ∧
    (∀ e : Equiv.Perm ℕ, randomUnary.map (permAction e) = randomUnary) ∧
    (∀ᵐ x ∂randomUnary, Nonempty (@L.Equiv ℕ (ℕ × Bool) (unaryStructure x) std)) ∧
    (∀ x : ℕ → Bool, ¬ @Rigid ℕ (unaryStructure x)) ∧
    randomUnary {x : ℕ → Bool | @Rigid ℕ (unaryStructure x)} = 0 := by
  exact ⟨K_Fraisse,K_strongAP,fun _ => native_nDAP,K_Fraisse.is_essentially_countable,
    inferInstance,inferInstance,standard_limit,incompatible_one_points,inferInstance,
    invariant_randomUnary,concentrated_on_standard_limit,no_rigid_readout,rigidity_measure_zero⟩

#print axioms decisions_dense
#print axioms readout_correct
#print axioms readout_of_random_filter_nonrigid
#print axioms conjecture86_counterexample
end
end UnaryRandomCounterexample
