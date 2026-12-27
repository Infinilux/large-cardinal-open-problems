import KYPriorOrdinalSeedClasses

set_option maxHeartbeats 1000000
set_option Elab.async false

namespace KYGroundModel.ActualPriorGroundCollapse
open GroundDischarge
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYGroundModel.PriorGroundUltrapower
open KYFinalRank (ωSet)
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C}
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = ωSet)
  (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

local notation "c" => collapse (M:=M) AC hΩ hΩK hU

theorem mem_priorCollapse_iff (x : Ult K M U hU) (z : ZFSet.{u}) :
    z ∈ (c) x ↔ ∃ y, reducedMem (M:=M) (measure M hU) y x ∧ (c) y = z := by
  constructor
  · intro hz
    have hr := collapse_transitive (M:=M) AC hΩ hΩK hU hz
      (show (c) x ∈ Set.range c from ⟨x,rfl⟩)
    obtain ⟨y,rfl⟩ := hr
    exact ⟨y,(collapse_mem (M:=M) AC hΩ hΩK hU y x).1 hz,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact (collapse_mem (M:=M) AC hΩ hΩK hU y x).2 hy

include hΩ hΩK in
private theorem zero_mem_index (hK : K.val.IsTransitive) : (∅ : ZFSet.{u}) ∈ K.val := by
  apply hK.mem_trans _ hΩK
  rw [hΩ]
  exact (KYFinalRank.mem_ωSet _).2 ⟨0,by
    change (∅ : ZFSet.{u}) = (0 : Ordinal.{u}).toZFSet
    exact Ordinal.toZFSet_zero.symm⟩

/-- Every proper ordinal below the internally measured κ is fixed
literally by the actual prior collapse. This proof is well-founded
induction on literal membership, not on ambient κ-completeness. -/
theorem collapse_diagonal_below (hK : K.val.IsOrdinal) (a : GroundType C)
    (ha : a.val ∈ K.val) : (c) (diagonal (measure M hU) a) = a.val := by
  let d : GroundType C := ⟨∅,empty_ground C M⟩
  have hd : d.val ∈ K.val := zero_mem_index hΩ hΩK hK.isTransitive
  have hAll (x : ZFSet.{u}) : ∀ hx : x ∈ K.val,
      (c) (diagonal (measure M hU) (idx C K ⟨x,hx⟩)) = x := by
    induction x using ZFSet.mem_wf.induction with
    | h x ih =>
      intro hx
      let b : GroundType C := idx C K ⟨x,hx⟩
      apply ZFSet.ext
      intro z
      change z ∈ (c) (diagonal (measure M hU) b) ↔ z ∈ b.val
      rw [mem_priorCollapse_iff]
      constructor
      · rintro ⟨y,hy,e⟩
        obtain ⟨a',ha',rfl⟩ := (predecessor_diag_under_index hU hK d hd b hx y).1 hy
        have haK : a'.val ∈ K.val := hK.isTransitive.mem_trans ha' hx
        have eq : a' = idx C K ⟨a'.val,haK⟩ := Subtype.ext rfl
        have e' : (c) (diagonal (measure M hU) a') = a'.val :=
          eq.symm ▸ ih a'.val ha' haK
        exact (e'.symm.trans e) ▸ ha'
      · intro hz
        have hzK := hK.isTransitive.mem_trans hz hx
        let z' : GroundType C := idx C K ⟨z,hzK⟩
        exact ⟨diagonal (measure M hU) z',
          (cls_diag_mem_iff hU z' b).2 hz,ih z hz hzK⟩
  exact hAll a.val ha

theorem relativeJ_fixes_below (hK : K.val.IsOrdinal) (a : GroundType C) (ha : a.val ∈ K.val) :
    (relativeJ (M:=M) AC hΩ hΩK hU a).val = a.val :=
  collapse_diagonal_below AC hΩ hΩK hU hK a ha

/-- The represented identity [ξ ↦ ξ] collapses to the literal ordinal κ
of the prior model, including when that ordinal is externally countable. -/
theorem collapse_ordinalIdentitySeed (hK : K.val.IsOrdinal) :
    (c) (ordinalIdentitySeed hU) = K.val := by
  let d : GroundType C := ⟨∅,empty_ground C M⟩
  have hd : d.val ∈ K.val := zero_mem_index hΩ hΩK hK.isTransitive
  apply ZFSet.ext
  intro z
  rw [mem_priorCollapse_iff]
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨a,ha,rfl⟩ := (predecessor_ordinalIdentitySeed hU hK d hd x).1 hx
    exact ((collapse_diagonal_below AC hΩ hΩK hU hK a ha).symm.trans he) ▸ ha
  · intro hz
    let a : GroundType C := idx C K ⟨z,hz⟩
    exact ⟨diagonal (measure M hU) a,
      (predecessor_ordinalIdentitySeed hU hK d hd _).2 ⟨a,hz,rfl⟩,
      collapse_diagonal_below AC hΩ hΩK hU hK a hz⟩

theorem literal_index_in_j_image (hK : K.val.IsOrdinal) :
    K.val ∈ (relativeJ (M:=M) AC hΩ hΩK hU K).val := by
  change K.val ∈ (c) (diagonal (measure M hU) K)
  exact collapse_ordinalIdentitySeed AC hΩ hΩK hU hK ▸
    (collapse_mem (M:=M) AC hΩ hΩK hU _ _).2 (ordinalIdentitySeed_mem_diag (M:=M) hU)

theorem relativeJ_moves_index (hK : K.val.IsOrdinal) :
    (relativeJ (M:=M) AC hΩ hΩK hU K).val ≠ K.val := by
  intro he
  exact ZFSet.mem_irrefl _ (he ▸ literal_index_in_j_image AC hΩ hΩK hU hK)

theorem literal_index_in_target (hK : K.val.IsOrdinal) :
    K.val ∈ Set.range c :=
  ⟨ordinalIdentitySeed hU,collapse_ordinalIdentitySeed AC hΩ hΩK hU hK⟩

#print axioms relativeJ_fixes_below
#print axioms collapse_ordinalIdentitySeed
#print axioms literal_index_in_j_image
#print axioms relativeJ_moves_index

end KYGroundModel.ActualPriorGroundCollapse
