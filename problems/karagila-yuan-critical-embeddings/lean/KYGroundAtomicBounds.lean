
import KYGroundAtomicOrbit
import KYGroundRank

/-! A genuinely ground, transitive bound for all three atomic queries.
It contains the name codes themselves, not a presumed graph of their
forcing values. -/
namespace KYGroundModel.GroundOrbit

open KYForcingNames KYForcingNames.Atomic GroundDischarge GroundHS
open KaragilaYuan.InternalLos
open KYFinalRank (natSet)
universe u
variable {P : Type u}

private def Enlarges (B Q : ZFSet.{u}) : Prop :=
  B⊆Q ∧ ∀ a∈B, ∀ b∈B, ({a,b} : ZFSet.{u})∈Q

private theorem exists_layer (C : CodedGround P) (M : GroundModelZF C)
    (B : GroundType C) (hB : B.val.IsTransitive) :
    ∃ Q : GroundType C, Q.val.IsTransitive ∧ Enlarges B.val Q.val := by
  obtain ⟨R,hR,hm⟩ := internal_power_ground C M B.property
  have hsub : B.val ⊆ R := by
    intro y hy
    exact (hm y).mpr ⟨C.transitive hy B.property,fun x hx => hB.mem_trans hx hy⟩
  refine ⟨⟨R,hR⟩,?_,hsub,?_⟩
  · intro b hb a ha
    exact hsub (((hm b).mp hb).2 ha)
  · intro a ha b hb
    refine (hm _).mpr ⟨pair_ground C M (C.transitive ha B.property) (C.transitive hb B.property),?_⟩
    intro c hc
    rcases ZFSet.mem_pair.mp hc with rfl|rfl
    · exact ha
    · exact hb

private theorem layer_orderedPair {B Q R a b : ZFSet.{u}}
    (h₁ : Enlarges B Q) (h₂ : Enlarges Q R) (ha : a∈B) (hb : b∈B) :
    ZFSet.pair a b∈R := by
  have hs : ({a} : ZFSet.{u})∈Q := by simpa only [ZFSet.pair_eq_singleton] using h₁.2 a ha a ha
  exact h₂.2 _ hs _ (h₁.2 a ha b hb)

private theorem layer_pairRoot {B Q R S q a b : ZFSet.{u}}
    (h₁ : Enlarges B Q) (h₂ : Enlarges Q R) (h₃ : Enlarges R S)
    (hq : q∈B) (ha : a∈B) (hb : b∈B) :
    pairRootCode q a b∈S :=
  h₃.2 _ (layer_orderedPair h₁ h₂ hq ha) _ (layer_orderedPair h₁ h₂ hq hb)

theorem ground_bound_of_atomicCut (C : CodedGround P) (M : GroundModelZF C)
    [Preorder P] (D : RootCoding C) (root τ : GroundType C) (top : P)
    {f : ℕ → Name P} (F : FamilyCodeTable C f) :
    ∃ B : GroundType C, B.val.IsTransitive ∧ root.val∈B.val ∧
      ∀ n c b X y, ZFSet.pair (natSet n) c∈F.table.val →
        CodeReach C root.val b → CodeReach C root.val X → CodeReach C root.val y →
        kpairRootCode (C.condCode top) c X∈B.val ∧
        kpairRootCode (C.condCode top) τ.val y∈B.val ∧
        b∈B.val ∧ X∈B.val ∧ y∈B.val := by
  let qt := C.condCode top
  have hqt : qt∈C.ground := C.transitive (D.conditionMem top) D.conditionGround
  let L : ZFSet.{u} := {root.val,τ.val}
  let R : ZFSet.{u} := {F.table.val,qt}
  let seed : GroundType C := ⟨{L,R},pair_ground C M
    (pair_ground C M root.property τ.property) (pair_ground C M F.table.property hqt)⟩
  obtain ⟨B,hseed,hB,_⟩ := GroundRank.exists_least_ground_transitive C M seed
  have hL : L∈B.val := hB.mem_trans (ZFSet.mem_pair.mpr (Or.inl rfl)) hseed
  have hR : R∈B.val := hB.mem_trans (ZFSet.mem_pair.mpr (Or.inr rfl)) hseed
  have hroot : root.val∈B.val := hB.mem_trans (ZFSet.mem_pair.mpr (Or.inl rfl)) hL
  have hτ : τ.val∈B.val := hB.mem_trans (ZFSet.mem_pair.mpr (Or.inr rfl)) hL
  have hf : F.table.val∈B.val := hB.mem_trans (ZFSet.mem_pair.mpr (Or.inl rfl)) hR
  have hq : qt∈B.val := hB.mem_trans (ZFSet.mem_pair.mpr (Or.inr rfl)) hR
  obtain ⟨B₁,hB₁,h₁⟩ := exists_layer C M B hB
  obtain ⟨B₂,hB₂,h₂⟩ := exists_layer C M B₁ hB₁
  obtain ⟨B₃,hB₃,h₃⟩ := exists_layer C M B₂ hB₂
  obtain ⟨B₄,hB₄,h₄⟩ := exists_layer C M B₃ hB₃
  obtain ⟨B₅,hB₅,h₅⟩ := exists_layer C M B₄ hB₄
  obtain ⟨B₆,hB₆,h₆⟩ := exists_layer C M B₅ hB₅
  have h03 : B.val⊆B₃.val := fun _ h => h₃.1 (h₂.1 (h₁.1 h))
  have h06 : B.val⊆B₆.val := fun _ h => h₆.1 (h₅.1 (h₄.1 (h03 h)))
  have hpair {a b} (ha : a∈B.val) (hb : b∈B.val) : kpairRootCode qt a b∈B₆.val :=
    layer_pairRoot h₄ h₅ h₆ (h03 hq) (layer_pairRoot h₁ h₂ h₃ hq ha ha)
      (layer_pairRoot h₁ h₂ h₃ hq ha hb)
  refine ⟨B₆,hB₆,h06 hroot,?_⟩
  intro n c b X y hc hb hX hy
  have h1 : c∈({natSet n,c} : ZFSet.{u}) := ZFSet.mem_pair.mpr (Or.inr rfl)
  have h2 : ({natSet n,c} : ZFSet.{u})∈ZFSet.pair (natSet n) c := ZFSet.mem_pair.mpr (Or.inr rfl)
  have hcB : c∈B.val := hB.mem_trans h1 (hB.mem_trans h2 (hB.mem_trans hc hf))
  have hX' := reach_mem_transitive_bound C hB hroot hX
  have hy' := reach_mem_transitive_bound C hB hroot hy
  exact ⟨hpair hcB hX',hpair hτ hy',h06 (reach_mem_transitive_bound C hB hroot hb),h06 hX',h06 hy'⟩

def atomicLookup : Formula 5 :=
  .ex (.ex (.and (pairAt 1 3 4) (.and (pairAt 0 2 6) (pairMemAt 5 1 0))))

theorem realize_atomicLookup (C : CodedGround P) (M : GroundModelZF C)
    (q a b T tag : GroundType C) :
    realize GroundMem atomicLookup (extend q (extend a (extend b (extend T (extend tag Fin.elim0))))) ↔
      ZFSet.pair (ZFSet.pair a.val b.val) (ZFSet.pair q.val tag.val)∈T.val := by
  simp only [atomicLookup,realize,ground_realize_pairAt C M,realize_pairMemAt C M]
  change (∃ x y : GroundType C, x.val=ZFSet.pair a.val b.val ∧
    y.val=ZFSet.pair q.val tag.val ∧ ZFSet.pair x.val y.val∈T.val) ↔ _
  constructor
  · rintro ⟨x,y,hx,hy,ht⟩
    rwa [hx,hy] at ht
  · intro h
    exact ⟨⟨_,rawPair_ground C M a.property b.property⟩,
      ⟨_,rawPair_ground C M q.property tag.property⟩,rfl,rfl,h⟩

/-- Turn an exact bounded lookup table into the bounded atom formula
consumed by `orbitSeq_ground_of_boundedAtomicMemFormula`. -/
def atomicFormulaOfTable (C : CodedGround P) [Preorder P] (M : GroundModelZF C)
    (L R T memberTag : GroundType C)
    (correct : ∀ a∈L.val, ∀ b∈R.val, ∀ p (x y : Name P),
      C.decode a=some x → C.decode b=some y →
      (ZFSet.pair (ZFSet.pair a b) (ZFSet.pair (C.condCode p) memberTag.val)∈T.val ↔ MemForce p x y)) :
    BoundedAtomicMemFormula C where
  arity := 2
  params := extend T (extend memberTag Fin.elim0)
  test := atomicLookup
  domain := fun a b => a∈L.val ∧ b∈R.val
  correct := by
    intro q a b p x y hq ha hb hd
    rw [realize_atomicLookup C M,hq]
    exact correct a.val hd.1 b.val hd.2 p x y ha hb

variable [Preorder P] {G : Type u} [Group G] [MulAction G P]

/-- Common-bound table existence is the only atomic forcing input.
The ground candidate bound itself and the marker 1 are constructed here. -/
theorem orbitSeq_ground_of_boundedMemTables (C : CodedGround P) (M : GroundModelZF C)
    (D : RootCoding C) (nojunk : PowerNames.NoJunk C)
    {K : Subgroup G} {root τ : GroundType C} {E η : Name P} (p top : P)
    (S : GuardActionTables C D K root) {f : ℕ → Name P} (F : FamilyCodeTable C f)
    (hω : KYFinalRank.ωSet∈C.ground)
    (hroot : C.decode root.val=some E) (hτ : C.decode τ.val=some η)
    (fixE : ∀ g : K, g.val • E=E)
    (allTables : ∀ B : GroundType C, B.val.IsTransitive →
      ∃ T : GroundType C, ∀ a∈B.val, ∀ b∈B.val, ∀ q (x y : Name P),
        C.decode a=some x → C.decode b=some y →
        (ZFSet.pair (ZFSet.pair a b) (ZFSet.pair (C.condCode q) (natSet 1))∈T.val ↔ MemForce q x y)) :
    C.arena.admits (UniformSupportChoice.ActualNameBridge.actualSeqName top natSet
      (fun n => Name.glue K (Name.atomicNestedValueName top E (f n) η) p)) := by
  obtain ⟨B,hB,hrootB,hcover⟩ := ground_bound_of_atomicCut C M D root τ top F
  obtain ⟨T,hT⟩ := allTables B hB
  let mark : GroundType C := ⟨natSet 1,C.transitive ((KYFinalRank.mem_ωSet _).mpr ⟨1,rfl⟩) hω⟩
  let A := atomicFormulaOfTable C M B B T mark hT
  apply orbitSeq_ground_of_boundedAtomicMemFormula C M D nojunk p top S A F hω B hB hrootB hroot hτ fixE
  intro n c b X y hc hb hX hy
  obtain ⟨hp,ht,hb',hX',hy'⟩ := hcover n c b X y hc hb hX hy
  exact ⟨⟨hp,hrootB⟩,⟨ht,hX'⟩,⟨hb',hy'⟩⟩

#print axioms KYGroundModel.GroundOrbit.ground_bound_of_atomicCut
#print axioms KYGroundModel.GroundOrbit.orbitSeq_ground_of_boundedMemTables
end KYGroundModel.GroundOrbit

