import KYPriorSelectorTable
import KYSmallSupportBridge
import KYGroundAtomicRuleOrbit
import KYGroundConcreteGuardAction

set_option maxHeartbeats 1100000
set_option Elab.async false

/-! Actual ground admission for the whole support-orbit sequence of
atomic nested selector values, from one prior-owned selector code
table. The small group is just a reindexing of the native group. -/
namespace KYGroundModel.PriorSelectorOrbit

open KYForcingNames KYForcingNames.Name GroundDischarge GroundHS GroundOrbit
open GroundForcing PriorEastonForcingCodes PriorEastonFamilyAdmission
open PriorEastonSupport (natTag)
open PriorGlobalNames PriorSelectorTable SmallSupportBridge
open CriticalSentenceParts (GraphFunction)
open KYFinalRank (ωSet mem_ωSet natSet orbitSeqName)
open scoped Classical KYGroundModel.SmallSupportBridge
noncomputable section
universe u v
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C
variable {Q : GroundType C}
local notation "ℙ" => Typed Q.val
variable {A Ω K L : GroundType C}

def selectorTerms (hΩ : Ω.val=ωSet) (hL : GraphFunction L.val A.val K.val)
    (top : ℙ) (n : ℕ) : Name ℙ :=
  selectorName C M hL top Ω (natTag C hΩ n)

theorem exists_selectorFamilyCodeTable
    (hΩ : Ω.val=ωSet) (hL : GraphFunction L.val A.val K.val) (top : ℙ) :
    Nonempty (FamilyCodeTable (codeGround C Q) (selectorTerms C M hΩ hL top)) := by
  obtain ⟨E,hE,exactE⟩ := selector_table_exact C M hL top Ω
  refine ⟨⟨E,?_ ,?_⟩⟩
  · intro n
    have hn : (natTag C hΩ n).val∈Ω.val := hΩ.symm ▸ (mem_ωSet _).mpr ⟨n,rfl⟩
    obtain ⟨f,hf⟩ := hE (natTag C hΩ n) hn
    exact ⟨f.val,hf⟩
  · intro i c hc
    obtain ⟨hiG,hcG⟩ := pair_components_ground C E.property hc
    let i' : T := ⟨i,hiG⟩
    let c' : T := ⟨c,hcG⟩
    obtain ⟨hi,hd⟩ := exactE i' c' hc
    obtain ⟨n,hn⟩ := (mem_ωSet i).mp (hΩ ▸ hi)
    have hTag : i'=natTag C hΩ n := Subtype.ext hn
    refine ⟨n,hn,?_⟩
    change (codeGround C Q).decode c=some (selectorName C M hL top Ω (natTag C hΩ n))
    rwa [←hTag]

variable {G : Type v} [Group G] [MulAction G (Typed Q.val)] [Small.{u} G]

def guardedSequence
    (hΩ : Ω.val=ωSet) (hL : GraphFunction L.val A.val K.val) (top p : ℙ)
    (H : ℕ → Subgroup G) (m : ℕ) (E : Name ℙ) (η : T) : Name ℙ :=
  orbitSeqName (smallH H) m p top
    (fun n => atomicNestedValueName top E (selectorTerms C M hΩ hL top n) (Name.check top η.val))

/-- Unlike a pointwise admission statement, this proves the single name
for the complete glued countable sequence is coded in the proper prior
ground. No outside closure of that model is assumed. -/
theorem guardedSequence_admitted
    (hΩ : Ω.val=ωSet) (hL : GraphFunction L.val A.val K.val)
    (H : ℕ → Subgroup G)
    (Ctx : Context (codeGround C Q) (code (Q:=Q.val)) H)
    (groupInj : Function.Injective Ctx.supports.groupCode)
    (m : ℕ) (p top : ℙ) (root η : T) (E : Name ℙ)
    (hroot : (codeGround C Q).decode root.val=some E)
    (fixE : ∀ g∈H m, g • E=E) :
    (codeGround C Q).arena.admits (guardedSequence C M hΩ hL top p H m E η) := by
  let C' := codeGround C Q
  have M' : GroundModelZF C' := M
  let ctx := smallContext H Ctx
  let root' : GroundType C' := root
  obtain ⟨action⟩ := guardActionTables_from_groundZF (code (Q:=Q.val)) code_injective
    C.ground C.transitive M' (smallH H) ctx (smallContext_group_inj H Ctx groupInj) m root'
  let τ : GroundType C' := ⟨GroundCheck.checkCode (code top) η.val,
    GroundCheck.checkCode_ground C M (topObj C top) η⟩
  let D := CanonicalDecoder.rootCoding (code (Q:=Q.val)) code_injective C.ground C.transitive
    ctx.poset.conditions.val ctx.poset.conditions.property ctx.poset.complete
  have hτ : C'.decode τ.val=some (Name.check top η.val) :=
    GroundCheck.checkCode_decodes C' M' D top (show GroundType C' from η)
  obtain ⟨fam⟩ := exists_selectorFamilyCodeTable C M hΩ hL top
  exact orbitSeq_ground_of_atomicCodes (code (Q:=Q.val)) code_injective C.ground C.transitive M'
    ctx.poset.conditions.val ctx.poset.conditions.property ctx.poset.complete
    (root:=root') (τ:=τ) p top action fam (hΩ ▸ Ω.property) hroot hτ
    (fun g => fixE (Shrink.mulEquiv g.val) ((smallH_mem H m g.val).mp g.property))

#print axioms exists_selectorFamilyCodeTable
#print axioms guardedSequence_admitted

end
end KYGroundModel.PriorSelectorOrbit
