
import KYGroundAtomicBounds
import KYGroundAtomicRowFormula

/-! Connect the actual rank-code recursive atomic trace table, not an
arbitrary abstract truth predicate, to the orbit admission. -/
namespace KYGroundModel.GroundOrbit

open KYForcingNames KYForcingNames.Name GroundDischarge GroundHS GroundTables GroundAtomic
open KYForcingNames.Atomic
open KYFinalRank (natSet)
open UniformSupportChoice.ActualNameBridge (actualSeqName)
universe u
variable {P : Type u} [Preorder P]

omit [Preorder P] in
theorem atomicMemberTag_code : (GroundAtomic.Tag.code (.member : GroundAtomic.Tag) : ZFSet.{u})=natSet 1 := by
  unfold natSet
  rw [Nat.cast_one,← zero_add (1 : Ordinal.{u}),Ordinal.toZFSet_add_one,Ordinal.toZFSet_zero]
  rfl

omit [Preorder P] in
private theorem childCode_mem_transitive {enc : P → ZFSet.{u}} {B a b : ZFSet.{u}}
    (hB : B.IsTransitive) (ha : a∈B) (h : GroundAtomic.Edge enc a b) : b∈B := by
  obtain ⟨q,hq⟩ := h
  have h₁ : b∈({enc q,b} : ZFSet.{u}) := ZFSet.mem_pair.mpr (Or.inr rfl)
  have h₂ : ({enc q,b} : ZFSet.{u})∈ZFSet.pair (enc q) b := ZFSet.mem_pair.mpr (Or.inr rfl)
  exact hB.mem_trans h₁ (hB.mem_trans h₂ (hB.mem_trans hq ha))

def squareAtomicBounds (enc : P → ZFSet.{u}) (B conditions : ZFSet.{u})
    (hB : B.IsTransitive) (hcond : ∀ q : P, enc q∈conditions)
    (hExact : ∀ c∈conditions, ∃ q : P, enc q=c) : GroundAtomic.Bounds enc where
  left := B
  right := B
  conditions := conditions
  left_closed := fun _ ha _ h => childCode_mem_transitive hB ha h
  right_closed := fun _ ha _ h => childCode_mem_transitive hB ha h
  cond_mem := hcond
  cond_exact := hExact

theorem exactBoundedMemTables_of_groundRules
    (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a∈b → b∈V → a∈V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (conditions : ZFSet.{u}) (hcond : ∀ q : P, enc q∈conditions)
    (hExact : ∀ c∈conditions, ∃ q : P, enc q=c) :
    let C := CanonicalDecoder.codedGround enc inj V hV
    (∀ B : GroundType C, ∀ hB : B.val.IsTransitive,
      GroundRules C (GroundAtomic.rule enc inj
        (squareAtomicBounds enc B.val conditions hB hcond hExact))) →
    ∀ B : GroundType C, B.val.IsTransitive →
      ∃ T : GroundType C, ∀ a∈B.val, ∀ b∈B.val, ∀ q (x y : Name P),
        C.decode a=some x → C.decode b=some y →
        (ZFSet.pair (ZFSet.pair a b) (ZFSet.pair (C.condCode q) (natSet 1))∈T.val ↔ MemForce q x y) := by
  intro C rules B hB
  let QB := squareAtomicBounds enc B.val conditions hB hcond hExact
  obtain ⟨T,hT,htab⟩ := total_atomic_ground_table enc inj QB V hV M (rules B hB)
  refine ⟨⟨T,hT⟩,?_⟩
  intro a ha b hb q x y hx hy
  change (ZFSet.pair (ZFSet.pair a b) (ZFSet.pair (enc q) (natSet 1))∈T ↔ MemForce q x y)
  have he := (htab a ha b hb x y hx hy q).2.1
  simpa only [bitAt,cell,atomicMemberTag_code] using he

variable {G : Type u} [Group G] [MulAction G P]

/-- Given the internal recursion-rule definitions, the exact atom table
is produced on the actual chosen ground bound; the orbit proof does
not take its existence as an input. -/
theorem orbitSeq_ground_of_atomicGroundRules
    (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a∈b → b∈V → a∈V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (conditions : ZFSet.{u}) (hc : conditions∈V) (hcond : ∀ q : P, enc q∈conditions)
    (hExact : ∀ c∈conditions, ∃ q : P, enc q=c) :
    let C := CanonicalDecoder.codedGround enc inj V hV
    let D := CanonicalDecoder.rootCoding enc inj V hV conditions hc hcond
    ∀ {K : Subgroup G} {root τ : GroundType C} {E η : Name P} (p top : P)
      (_S : GuardActionTables C D K root) {f : ℕ → Name P} (_F : FamilyCodeTable C f)
      (_hω : KYFinalRank.ωSet∈C.ground)
      (_hroot : C.decode root.val=some E) (_hτ : C.decode τ.val=some η)
      (_fixE : ∀ g : K, g.val • E=E),
      (∀ B : GroundType C, ∀ hB : B.val.IsTransitive,
        GroundRules C (GroundAtomic.rule enc inj
          (squareAtomicBounds enc B.val conditions hB hcond hExact))) →
      C.arena.admits (actualSeqName top natSet
        (fun n => Name.glue K (atomicNestedValueName top E (f n) η) p)) := by
  intro C D K root τ E η p top S f F hω hroot hτ fixE rules
  exact orbitSeq_ground_of_boundedMemTables C M D (CanonicalDecoder.codedGround_noJunk enc inj V hV)
    p top S F hω hroot hτ fixE (exactBoundedMemTables_of_groundRules enc inj V hV M conditions hcond hExact rules)

#print axioms KYGroundModel.GroundOrbit.exactBoundedMemTables_of_groundRules
#print axioms KYGroundModel.GroundOrbit.orbitSeq_ground_of_atomicGroundRules

/-- Definability is discharged by the actual coded poset order and
condition graph. The exact table underlying each bounded instance is
constructed in ordinary ground ZF. -/
theorem exactBoundedMemTables_of_codes
    (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a∈b → b∈V → a∈V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (pos : PosetCodes (CanonicalDecoder.codedGround enc inj V hV) enc) :
    let C := CanonicalDecoder.codedGround enc inj V hV
    ∀ B : GroundType C, B.val.IsTransitive →
      ∃ T : GroundType C, ∀ a∈B.val, ∀ b∈B.val, ∀ q (x y : Name P),
        C.decode a=some x → C.decode b=some y →
        (ZFSet.pair (ZFSet.pair a b) (ZFSet.pair (C.condCode q) (natSet 1))∈T.val ↔ MemForce q x y) := by
  intro C B hB
  let QB := squareAtomicBounds enc B.val pos.conditions.val hB pos.complete pos.exactCode
  obtain ⟨T,hT,htab⟩ := coded_atomic_table_in_ground enc inj QB V hV M pos rfl B.property B.property
  refine ⟨⟨T,hT⟩,?_⟩
  intro a ha b hb q x y hx hy
  change ZFSet.pair (ZFSet.pair a b) (ZFSet.pair (enc q) (natSet 1))∈T ↔ MemForce q x y
  have he := (htab a ha b hb x y hx hy q).2.1
  simpa only [bitAt,cell,atomicMemberTag_code] using he

/-- Orbit names need no supplied forcing definitions or truth tables.
Only the ordinary ground action/order coding and canonical input
name codes are needed for the actual recursive table construction. -/
theorem orbitSeq_ground_of_atomicCodes
    (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a∈b → b∈V → a∈V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (conditions : ZFSet.{u}) (hc : conditions∈V) (hcond : ∀ q : P, enc q∈conditions) :
    let C := CanonicalDecoder.codedGround enc inj V hV
    let D := CanonicalDecoder.rootCoding enc inj V hV conditions hc hcond
    ∀ {K : Subgroup G} {root τ : GroundType C} {E η : Name P} (p top : P)
      (_S : GuardActionTables C D K root) {f : ℕ → Name P} (_F : FamilyCodeTable C f)
      (_hω : KYFinalRank.ωSet∈C.ground)
      (_hroot : C.decode root.val=some E) (_hτ : C.decode τ.val=some η)
      (_fixE : ∀ g : K, g.val • E=E),
      C.arena.admits (actualSeqName top natSet
        (fun n => Name.glue K (atomicNestedValueName top E (f n) η) p)) := by
  intro C D K root τ E η p top S f F hω hroot hτ fixE
  let pos : PosetCodes C enc :=
    ⟨⟨conditions,hc⟩,S.orderGraph,hcond,S.conditions_exact,S.ord⟩
  exact orbitSeq_ground_of_boundedMemTables C M D (CanonicalDecoder.codedGround_noJunk enc inj V hV)
    p top S F hω hroot hτ fixE (exactBoundedMemTables_of_codes enc inj V hV M pos)

#print axioms KYGroundModel.GroundOrbit.exactBoundedMemTables_of_codes
#print axioms KYGroundModel.GroundOrbit.orbitSeq_ground_of_atomicCodes


end KYGroundModel.GroundOrbit

