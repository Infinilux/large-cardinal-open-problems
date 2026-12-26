import Goldberg.Reduction

/- Internal quotient construction and the pointwise-image-to-coverage step.
   All classes and quotients used here are sets of the same ZF model. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Definitional.Project
universe u

variable {M : Structure.{u}}

/-- The internal equivalence class of an event, relative to an event set P. -/
set_predicate ClassOf / classOf_m (P F A q) in M satisfies classOf_sat :=
  ⟪∀ B, B ∈ q ↔ B ∈ P ∧ Equivalent(F, A, B)⟫

/-- The set of all equivalence classes, without a choice of representatives. -/
set_predicate FilterQuotient / filterQuotient_m (P F Q) in M satisfies filterQuotient_sat :=
  ⟪∀ q, q ∈ Q ↔ ∃ A ∈ P, ClassOf(P, F, A, q)⟫

set_predicate BoundedClass / boundedClass_m (P F A q) in M satisfies boundedClass_sat :=
  ⟪q ⊆ P ∧ ∀ B ∈ P, B ∈ q ↔ Equivalent(F, A, B)⟫

set_predicate BoundedQuotient / boundedQuotient_m (P U F Q) in M
    satisfies boundedQuotient_sat :=
  ⟪Q ⊆ U ∧ ∀ q ∈ U, q ∈ Q ↔ ∃ A ∈ P, BoundedClass(P, F, A, q)⟫

theorem boundedClass_bdd {n} (P F A q : Term n) :
    Formula.IsDelta0 (boundedClass_m P F A q) :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (equiv_bdd ..)))

theorem boundedQuotient_bdd {n} (P U F Q : Term n) :
    Formula.IsDelta0 (boundedQuotient_m P U F Q) :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (.existsMem _ (boundedClass_bdd ..))))

theorem boundedClass_iff {P F A q : M.Domain} :
    BoundedClass (M := M) P F A q ↔ ClassOf (M := M) P F A q := by
  constructor
  · intro h B
    exact ⟨fun hb => ⟨h.1 B hb, (h.2 B (h.1 B hb)).mp hb⟩,
      fun hB => (h.2 B hB.1).mpr hB.2⟩
  · intro h
    exact ⟨fun B hb => ((h B).mp hb).1,
      fun B hB => ⟨fun hb => ((h B).mp hb).2, fun e => (h B).mpr ⟨hB,e⟩⟩⟩

theorem boundedQuotient_iff {P U F Q : M.Domain} (pow : M.IsPowerSetOf U P) :
    BoundedQuotient (M := M) P U F Q ↔ FilterQuotient (M := M) P F Q := by
  constructor
  · intro h q
    constructor
    · intro hq
      obtain ⟨A,ha,hc⟩ := (h.2 q (h.1 q hq)).mp hq
      exact ⟨A,ha,boundedClass_iff.mp hc⟩
    · rintro ⟨A,ha,hc⟩
      have hc' := boundedClass_iff.mpr hc
      exact (h.2 q ((pow q).mpr hc'.1)).mpr ⟨A,ha,hc'⟩
  · intro h
    have subset : M.MemberSubset Q U := by
      intro q hq
      obtain ⟨_,_,hc⟩ := (h q).mp hq
      exact (pow q).mpr (boundedClass_iff.mpr hc).1
    exact ⟨subset, fun q _ => ⟨fun hq => by
      obtain ⟨A,ha,hc⟩ := (h q).mp hq
      exact ⟨A,ha,boundedClass_iff.mpr hc⟩, fun hq => by
      obtain ⟨A,ha,hc⟩ := hq
      exact (h q).mpr ⟨A,ha,boundedClass_iff.mp hc⟩⟩⟩

def quadruple (M : Structure.{u}) (a b c d : M.Domain) : Env M 4 :=
  (triple M b c d).push a

/-- Quotient parameters transfer by bounded elementarity, not by assuming
    that the map is pointwise surjective on either powerset. -/
theorem quotient_transfer {P U F Q : M.Domain} (j : M.Domain → M.Domain)
    (pow : M.IsPowerSetOf U P) (pow' : M.IsPowerSetOf (j U) (j P))
    (bounded : ∀ φ : Formula 1 4, Formula.IsDelta0 φ →
      (Formula.satisfies (quadruple M P U F Q) φ ↔
        Formula.satisfies (quadruple M (j P) (j U) (j F) (j Q)) φ)) :
    FilterQuotient (M := M) P F Q ↔ FilterQuotient (M := M) (j P) (j F) (j Q) := by
  have h := bounded _ (boundedQuotient_bdd (.bound 0) (.bound 1) (.bound 2) (.bound 3))
  rw [boundedQuotient_sat,boundedQuotient_sat] at h
  exact (boundedQuotient_iff pow).symm.trans (h.trans (boundedQuotient_iff pow'))

theorem filterQuotient_exists (z : M.Models ZF) (P F : M.Domain) :
    ∃ Q, FilterQuotient (M := M) P F Q := by
  obtainₛ Q, hQ := ⟪q ∈ 𝒫(P) | ∃ A ∈ P, ClassOf(P, F, A, q)⟫
  exact ⟨Q, fun q => ⟨fun h => ((hQ q).mp h).2, fun h => by
    obtain ⟨A, hA, hq⟩ := h
    exact (hQ q).mpr ⟨fun B hb => ((hq B).mp hb).1,A,hA,hq⟩⟩⟩

theorem filterQuotient_unique (z : M.Models ZF) {P F Q Q' : M.Domain}
    (h : FilterQuotient (M := M) P F Q)
    (h' : FilterQuotient (M := M) P F Q') : Q = Q' :=
  z.1.eq_of_same_members Q Q' (fun q => (h q).trans (h' q).symm)

theorem class_exists_and_mem (z : M.Models ZF) {P F Q A : M.Domain}
    (hQ : FilterQuotient (M := M) P F Q) (hA : M.mem A P)
    (reflexive : Same M F A A) :
    ∃ q, M.mem q Q ∧ M.mem A q := by
  obtainₛ q, hq := ⟪B ∈ P | Equivalent(F, A, B)⟫
  exact ⟨q, (hQ q).mpr ⟨A,hA,hq⟩, (hq A).mpr ⟨hA,reflexive⟩⟩

/-- Pointwise surjectivity on the quotient gives coverage of upper events
    modulo the filter. It need not give pointwise surjectivity on events. -/
theorem cover_of_quotient_image (z : M.Models ZF)
    {Y E X F P Q₀ Q₁ : M.Domain} (j : M.Domain → M.Domain)
    (hp₀ : M.IsPowerSetOf P Y) (hp₁ : M.IsPowerSetOf (j P) X)
    (hf₀ : IsFilter_d (ℳ := M) Y E) (hf₁ : IsFilter_d (ℳ := M) X F)
    (hq₀ : FilterQuotient (M := M) P E Q₀)
    (hq₁ : FilterQuotient (M := M) (j P) F Q₁)
    (onto : ∀ q₁, M.mem q₁ Q₁ → ∃ q₀, M.mem q₀ Q₀ ∧ j q₀ = q₁)
    (preserve : ∀ A q, M.mem A P → M.mem q Q₀ →
      M.mem A q → M.mem (j A) (j q)) :
    ∀ B, M.MemberSubset B X → ∃ A, M.MemberSubset A Y ∧ Same M F B (j A) := by
  intro B b
  obtain ⟨q₁, hq₁m, Bq⟩ := class_exists_and_mem z hq₁ ((hp₁ B).mpr b)
    ⟨X,hf₁.2.1,fun _ _ => Iff.rfl⟩
  obtain ⟨q₀, hq₀m, rfl⟩ := onto q₁ hq₁m
  obtain ⟨A,hA,hclass₀⟩ := (hq₀ q₀).mp hq₀m
  have Aq := (hclass₀ A).mpr ⟨hA,⟨Y,hf₀.2.1,fun _ _ => Iff.rfl⟩⟩
  have Aq' := preserve A q₀ hA hq₀m Aq
  obtain ⟨T,_,hclass₁⟩ := (hq₁ (j q₀)).mp hq₁m
  exact ⟨A,(hp₀ A).mp hA, compose hf₁ (turn ((hclass₁ B).mp Bq).2)
    ((hclass₁ (j A)).mp Aq').2⟩

/-- If the map commutes with the two enumerations by parameters and
the parameter set lies in its pointwise image, so does the quotient. -/
theorem quotient_onto_of_parameter_onto
    {Y₀ Y₁ Q₀ Q₁ : M.Domain} (j f₀ f₁ : M.Domain → M.Domain)
    (surj₁ : ∀ q, M.mem q Q₁ → ∃ y, M.mem y Y₁ ∧ f₁ y = q)
    (surjY : ∀ y, M.mem y Y₁ → ∃ y₀, M.mem y₀ Y₀ ∧ j y₀ = y)
    (bound₀ : ∀ y, M.mem y Y₀ → M.mem (f₀ y) Q₀)
    (commutes : ∀ y, M.mem y Y₀ → j (f₀ y) = f₁ (j y)) :
    ∀ q₁, M.mem q₁ Q₁ → ∃ q₀, M.mem q₀ Q₀ ∧ j q₀ = q₁ := by
  intro q hq
  obtain ⟨y,hy,eq⟩ := surj₁ q hq
  obtain ⟨y₀,hy₀,rfl⟩ := surjY y hy
  exact ⟨f₀ y₀,bound₀ y₀ hy₀,(commutes y₀ hy₀).trans eq⟩

/-- Feed pointwise quotient coverage directly into the existing internal
    reduction. The two rank segments and their bounded elementarity stay
    explicit. No general surjectivity on the powerset is assumed. -/
def frame_of_quotient_image (z : M.Models ZF)
    {Y E X F K Q₀ Q₁ : M.Domain}
    (j : M.Domain → M.Domain) (P U : M.Domain)
    (power : M.IsPowerSetOf P Y) (twice : M.IsPowerSetOf U P)
    (power' : M.IsPowerSetOf (j P) X) (twice' : M.IsPowerSetOf (j U) (j P))
    (onFilter : j E = F) (graph : M.Domain)
    (graph_spec : ∀ A, M.MemberSubset A Y → ∀ B,
      (∃ t, M.mem t graph ∧ KPair_d M t A B) ↔ j A = B)
    (bounded : ∀ a b c, Local M E P U a → Local M E P U b → Local M E P U c →
      ∀ φ : Formula 1 3, Formula.IsDelta0 φ →
      (Formula.satisfies (triple M a b c) φ ↔
        Formula.satisfies (triple M (j a) (j b) (j c)) φ))
    (common : ∀ C, M.mem C E → M.MemberSubset K (j C))
    (hf₀ : IsFilter_d (ℳ := M) Y E) (hf₁ : IsFilter_d (ℳ := M) X F)
    (hq₀ : FilterQuotient (M := M) P E Q₀)
    (hq₁ : FilterQuotient (M := M) (j P) F Q₁)
    (onto : ∀ q₁, M.mem q₁ Q₁ → ∃ q₀, M.mem q₀ Q₀ ∧ j q₀ = q₁) :
    Frame M Y E X F K where
  j := j
  P := P
  U := U
  power := power
  twice := twice
  power' := power'
  twice' := twice'
  onFilter := onFilter
  graph := graph
  graph_spec := graph_spec
  bounded := bounded
  common := common
  cover := by
    apply cover_of_quotient_image z j power power' hf₀ hf₁ hq₀ hq₁ onto
    intro A q ha hq m
    obtain ⟨_,_,hc⟩ := (hq₀ q).mp hq
    have qu : M.mem q U := (twice q).mpr (fun B hb => ((hc B).mp hb).1)
    have h := bounded A q E (.inr (.inr (.inr (.inr (.inl ha)))))
      (.inr (.inr (.inr (.inr (.inr qu))))) (.inl rfl) _
      (.mem (.bound 0) (.bound 1))
    rw [Formula.satisfies_mem_iff,Formula.satisfies_mem_iff] at h
    exact h.mp m

end Goldberg.Internal
