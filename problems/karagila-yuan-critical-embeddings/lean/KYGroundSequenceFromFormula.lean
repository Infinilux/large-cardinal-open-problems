import KYGroundNatCheckTable

/-! One actual name for a sequence of uniformly ground-definable rows.
Individual admission is not substituted for admission of the sequence. -/
namespace KYGroundModel.GroundOrbit

open KYForcingNames GroundDischarge GroundHS
open UniformSupportChoice.ActualNameBridge
open KaragilaYuan.InternalLos
open KYFinalRank (ωSet natSet mem_ωSet)

universe u
variable {P : Type u}

set_option maxHeartbeats 400000 in
theorem actualSeqName_ground_of_uniformRows
    (C : CodedGround P) (M : GroundModelZF C) (D : RootCoding C)
    (NJ : PowerNames.NoJunk C) (top : P) (T : NatCheckTable C top)
    (hω : ωSet ∈ C.ground)
    {n : ℕ} (ρ : Fin n → GroundType C) (q tab : Fin n)
    (hq : (ρ q).val = C.condCode top) (htab : (ρ tab).val = T.table.val)
    (rowF : Formula (n+2)) (a : ℕ → Name P) (row : ℕ → GroundType C)
    (rowDec : ∀ j, C.decode (row j).val = some (a j))
    (rowExact : ∀ (j : ℕ) (i x : GroundType C), i.val = natSet j →
      (realize GroundMem rowF (extend x (extend i ρ)) ↔ x = row j)) :
    C.arena.admits (actualSeqName top natSet a) := by
  let Ω : GroundType C := ⟨ωSet,hω⟩
  let i (j : ℕ) : GroundType C := ⟨natSet j,C.transitive ((mem_ωSet _).2 ⟨j,rfl⟩) hω⟩
  let φ := liftedEntryOutput q tab rowF
  have exactφ (j : ℕ) (z : GroundType C) :
      realize GroundMem φ (extend z (extend (i j) ρ)) ↔
      ∃ b, ZFSet.pair (natSet j) b ∈ T.table.val ∧
        z.val = sequenceEntry (C.condCode top) b (row j).val := by
    rw [show φ = liftedEntryOutput q tab rowF from rfl,realize_liftedEntryOutput C M]
    constructor
    · rintro ⟨r,b,hr,hb,hz⟩
      have he := (rowExact j (i j) r rfl).1 hr
      exact ⟨b.val,htab ▸ hb,by rw [hz,hq,he]⟩
    · rintro ⟨b,hb,hz⟩
      let bc : GroundType C := ⟨b,(pair_components_ground C T.table.property hb).2⟩
      exact ⟨row j,bc,(rowExact j (i j) _ rfl).2 rfl,htab.symm ▸ hb,hq.symm ▸ hz⟩
  have unique (j : ℕ) {b c} (hb : ZFSet.pair (natSet j) b ∈ T.table.val)
      (hc : ZFSet.pair (natSet j) c ∈ T.table.val) : b = c :=
    PowerNames.decode_unique C NJ b c _ (T.correct j b hb) (T.correct j c hc)
  have hqG := C.transitive (D.conditionMem top) D.conditionGround
  let mkEntry (j : ℕ) (b : ZFSet.{u}) (hb : ZFSet.pair (natSet j) b ∈ T.table.val) :
      GroundType C := ⟨sequenceEntry (C.condCode top) b (row j).val,
    rawPair_ground C M hqG
      (kpairRoot_ground C M hqG (pair_components_ground C T.table.property hb).2 (row j).property)⟩
  have fromOmega (x : GroundType C) (hx : x.val ∈ Ω.val) : ∃ n, x = i n :=
    ((mem_ωSet _).1 hx).imp fun _ h => Subtype.ext h
  obtain ⟨Z,hZ,hSet⟩ := replace_ground_range C M Ω φ ρ (by
    intro x hx
    obtain ⟨j,rfl⟩ := fromOmega x hx
    obtain ⟨b,hb⟩ := T.defined j
    refine ⟨mkEntry j b hb,(exactφ j _).2 ⟨b,hb,rfl⟩,?_⟩
    intro z hz
    obtain ⟨c,hc,he⟩ := (exactφ j z).1 hz
    exact Subtype.ext ((unique j hc hb) ▸ he))
  have entries (z : ZFSet.{u}) : z ∈ Z ↔ ∃ (j : ℕ) (b : ZFSet.{u}) (hb : ZFSet.pair (natSet j) b ∈ T.table.val), z = (mkEntry j b hb).val := by
    constructor
    · intro hz
      obtain ⟨x,hx,h⟩ := (hSet ⟨z,C.transitive hz hZ⟩).1 hz
      obtain ⟨j,rfl⟩ := fromOmega x hx
      obtain ⟨b,hb,he⟩ := (exactφ j _).1 h
      exact ⟨j,b,hb,he⟩
    · rintro ⟨j,b,hb,rfl⟩
      exact (hSet (mkEntry j b hb)).2 ⟨i j,(mem_ωSet _).2 ⟨j,rfl⟩,(exactφ j _).2 ⟨b,hb,rfl⟩⟩
  have childDec (j : ℕ) (b : ZFSet.{u}) (hb : ZFSet.pair (natSet j) b ∈ T.table.val) :
      C.decode (kpairRootCode (C.condCode top) b (row j).val) =
        some (kpairName top (Name.check top (natSet j)) (a j)) :=
    decode_kpairRoot C M D top (pair_components_ground C T.table.property hb).2 (row j).property
      (T.correct j b hb) (rowDec j)
  refine ⟨Z,hZ,decode_literal_root C D hZ ?_ (actualSeqName top natSet a) ?_⟩
  · intro z hz
    obtain ⟨j,b,hb,he⟩ := (entries z).1 hz
    exact ⟨top,_,_,he,childDec j b hb⟩
  · intro p x
    rw [literalSeq_entries]
    constructor
    · rintro ⟨rfl,j,rfl⟩
      obtain ⟨b,hb⟩ := T.defined j
      exact ⟨_,(entries _).2 ⟨j,b,hb,rfl⟩,childDec j b hb⟩
    · rintro ⟨c,hc,hx⟩
      obtain ⟨j,b,hb,he⟩ := (entries _).1 hc
      obtain ⟨hp,hc'⟩ := ZFSet.pair_inj.1 he
      rw [hc'] at hx
      exact ⟨D.conditionInjective hp,j,Option.some.inj (hx.symm.trans (childDec j b hb))⟩

#print axioms actualSeqName_ground_of_uniformRows
end KYGroundModel.GroundOrbit
