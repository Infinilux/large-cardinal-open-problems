import UniformSupportTail
import Mathlib.SetTheory.ZFC.Basic

/-! External countable genericity for the head forcing. No forcing-closure assumption
is used here, in contrast to the internal tail construction. -/

namespace KaragilaYuan.HeadGeneric
open KaragilaYuan.Tail Set

universe u v
variable {P : Type u} [Preorder P]

/-- Finite predecessor segments need no closure assumption. At a nonzero stage,
the last condition already lies below all earlier ones. -/
theorem nat_initialSegmentClosed (p₀ : P) : InitialSegmentClosed (I := ℕ) p₀ := by
  intro n s hs hp
  cases n with
  | zero =>
    exact ⟨p₀, le_rfl, fun j => (Nat.not_lt_zero _ (mem_Iio.mp j.2)).elim⟩
  | succ n =>
    let k : Iio (n+1) := ⟨n, Nat.lt_succ_self _⟩
    refine ⟨s k, hp k, fun j => hs ?_⟩
    exact Nat.le_of_lt_succ (mem_Iio.mp j.2)

/-- Rasiowa–Sikorski for an enumerated family, on any preorder. -/
theorem rasiowa_sikorski_sequence (p₀ : P) (D : ℕ → Set P) (hd : ∀ n, DenseBelow p₀ (D n)) :
    ∃ G : Set P, IsForcingFilter G ∧ p₀ ∈ G ∧ (∀ n, (G ∩ D n).Nonempty) :=
  exists_filter_meeting p₀ D hd (nat_initialSegmentClosed p₀)

/-- Rasiowa–Sikorski for an externally countable family, with no cardinality restriction
on the forcing preorder itself. The empty family is handled by adding the full set. -/
theorem rasiowa_sikorski (p₀ : P) (𝒟 : Set (Set P)) (hc : 𝒟.Countable)
    (hd : ∀ D ∈ 𝒟, DenseBelow p₀ D) :
    ∃ G : Set P, IsForcingFilter G ∧ p₀ ∈ G ∧ (∀ D ∈ 𝒟, (G ∩ D).Nonempty) := by
  classical
  obtain ⟨D, hD⟩ := (hc.insert univ).exists_eq_range ⟨univ, mem_insert _ _⟩
  have hd' (n : ℕ) : DenseBelow p₀ (D n) := by
    have hn : D n ∈ insert univ 𝒟 := hD ▸ mem_range_self n
    rcases mem_insert_iff.mp hn with h | h
    · rw [h]
      exact fun p _ => ⟨p, mem_univ _, le_rfl⟩
    · exact hd _ h
  obtain ⟨G, hG, hp, hmeet⟩ := rasiowa_sikorski_sequence p₀ D hd'
  refine ⟨G, hG, hp, fun U hU => ?_⟩
  have hrange : U ∈ range D := hD ▸ mem_insert_of_mem _ hU
  obtain ⟨n, rfl⟩ := hrange
  exact hmeet n

omit [Preorder P] in
/-- External countability follows from a covering set of countable ground codes.
No injectivity or one-to-one identification of different codes is required. -/
theorem countable_of_covered_by_codes {C : Type v} (codes : Set C) (hc : codes.Countable)
    (decode : C → Set P) (𝒟 : Set (Set P)) (hcov : 𝒟 ⊆ decode '' codes) :
    𝒟.Countable :=
  (hc.image decode).mono hcov

/-- A variant for arbitrary externally countable code carriers, without assuming
transitive membership for the carrier. The correctness of each dense-set code
is an explicit input. -/
theorem head_generic_for_countable_codes {C : Type v} [Countable C] (p₀ : P)
    (eligible : Set C) (decode : C → Set P)
    (hd : ∀ c ∈ eligible, DenseBelow p₀ (decode c)) :
    ∃ G : Set P, IsForcingFilter G ∧ p₀ ∈ G ∧
      ∀ c ∈ eligible, (G ∩ decode c).Nonempty := by
  have hc : (decode '' eligible).Countable := (Set.to_countable eligible).image decode
  have hD : ∀ U ∈ decode '' eligible, DenseBelow p₀ U := by
    rintro _ ⟨c, hc', rfl⟩
    exact hd c hc'
  obtain ⟨G, hG, hp, hmeet⟩ := rasiowa_sikorski p₀ _ hc hD
  exact ⟨G, hG, hp, fun c hc' => hmeet _ ⟨c, hc', rfl⟩⟩

/-! ## Actual set-coded ground carriers

Only bounded membership transitivity and external countability are used in this module.
No completeness, existence of a transitive model of ZFC, or preservation theorem is implied.
-/

/-- The ambient elements of the given set-sized carrier. -/
def groundCarrier (M : ZFSet.{u}) : Set ZFSet.{u} := {x | x ∈ M}

/-- Every ambient member of every element of M already belongs to M. -/
def TransitiveCarrier (M : ZFSet.{u}) : Prop :=
  ∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ x → y ∈ M

/-- The actual ambient elements of the forcing set P, with order supplied separately. -/
@[ext] structure ForcingCarrier (Q : ZFSet.{u}) where
  val : ZFSet.{u}
  property : val ∈ Q

theorem forcingCarrier_countable {M Q : ZFSet.{u}} (hM : (groundCarrier M).Countable)
    (htrans : TransitiveCarrier M) (hQ : Q ∈ M) : Countable (ForcingCarrier Q) := by
  have : Countable (groundCarrier M) := hM
  let inc (p : ForcingCarrier Q) : groundCarrier M := ⟨p.1, htrans hQ p.2⟩
  exact (show Function.Injective inc from fun _ _ h =>
    ForcingCarrier.ext (congrArg Subtype.val h)).countable

/-- Decode a ground set of conditions as a subset of the actual forcing carrier. -/
def decodeDense {Q : ZFSet.{u}} (d : ZFSet.{u}) : Set (ForcingCarrier Q) :=
  {p | p.1 ∈ d}

/-- Density below p₀ with bounded quantifiers restricted to the ground carrier,
using the given forcing order on the actual set of conditions. -/
def InternalDenseBelow (M : ZFSet.{u}) {Q : ZFSet.{u}} [Preorder (ForcingCarrier Q)]
    (p₀ : ForcingCarrier Q) (d : ZFSet.{u}) : Prop :=
  ∀ p : ForcingCarrier Q, p.1 ∈ M → p ≤ p₀ →
    ∃ q : ForcingCarrier Q, q.1 ∈ M ∧ q.1 ∈ d ∧ q ≤ p

/-- The bounded density assertion agrees with ambient density, since all conditions
of an internal forcing set belong to a transitive ground carrier. -/
theorem internalDenseBelow_iff {M Q : ZFSet.{u}} [Preorder (ForcingCarrier Q)]
    (htrans : TransitiveCarrier M) (hQ : Q ∈ M) {p₀ : ForcingCarrier Q} {d : ZFSet.{u}} :
    InternalDenseBelow M p₀ d ↔ DenseBelow p₀ (decodeDense d) := by
  constructor
  · intro h p hp
    obtain ⟨q, -, hqd, hqp⟩ := h p (htrans hQ p.2) hp
    exact ⟨q, hqd, hqp⟩
  · intro h p _ hp
    obtain ⟨q, hqd, hqp⟩ := h p hp
    exact ⟨q, htrans hQ q.2, hqd, hqp⟩

/-- The external family of all dense sets below p₀ coded by eligible elements of M. -/
def codedDenseFamily (M : ZFSet.{u}) {Q : ZFSet.{u}} [Preorder (ForcingCarrier Q)]
    (p₀ : ForcingCarrier Q) : Set (Set (ForcingCarrier Q)) :=
  {D | ∃ d : ZFSet.{u}, d ∈ M ∧ InternalDenseBelow M p₀ d ∧ D = decodeDense d}

theorem codedDenseFamily_countable {M Q : ZFSet.{u}} [Preorder (ForcingCarrier Q)]
    (hM : (groundCarrier M).Countable) (p₀ : ForcingCarrier Q) :
    (codedDenseFamily M p₀).Countable :=
  countable_of_covered_by_codes (groundCarrier M) hM decodeDense _ (by
    intro D hD
    obtain ⟨d, hd, _, rfl⟩ := hD
    exact ⟨d, hd, rfl⟩)

/-- Head genericity over an externally countable transitive ground carrier, for the
supplied forcing order and all bounded internally dense ground codes. -/
theorem head_generic_over_countable_transitive_carrier {M Q : ZFSet.{u}}
    [Preorder (ForcingCarrier Q)] (hM : (groundCarrier M).Countable)
    (htrans : TransitiveCarrier M) (hQ : Q ∈ M) (p₀ : ForcingCarrier Q) :
    ∃ G : Set (ForcingCarrier Q), IsForcingFilter G ∧ p₀ ∈ G ∧
      ∀ d ∈ M, InternalDenseBelow M p₀ d → (G ∩ decodeDense d).Nonempty := by
  have hD : ∀ D ∈ codedDenseFamily M p₀, DenseBelow p₀ D := by
    intro D h
    obtain ⟨d, _, hd, rfl⟩ := h
    exact (internalDenseBelow_iff htrans hQ).mp hd
  obtain ⟨G, hG, hp, hmeet⟩ := rasiowa_sikorski p₀ _ (codedDenseFamily_countable hM p₀) hD
  exact ⟨G, hG, hp, fun d hd hdense => hmeet _ ⟨d, hd, hdense, rfl⟩⟩

#print axioms KaragilaYuan.HeadGeneric.rasiowa_sikorski
#print axioms KaragilaYuan.HeadGeneric.head_generic_for_countable_codes
#print axioms KaragilaYuan.HeadGeneric.codedDenseFamily_countable
#print axioms KaragilaYuan.HeadGeneric.head_generic_over_countable_transitive_carrier

end KaragilaYuan.HeadGeneric
