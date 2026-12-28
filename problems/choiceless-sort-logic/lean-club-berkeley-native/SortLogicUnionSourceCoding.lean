import SortLogicUnionForward
import SortLogicExactChainCompactness

/-! The relation type is that of the entire many-sorted universe,
not one selected sort; this is the literal relation-type convention
of §4, interpreting A as the union of its domains. -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

/-- Cover formulation for the whole-carrier relation type. -/
def SLUnionSourceCompact (B : SLSourceCodes M) (k : Nat) (ω lam : M.Domain) : Prop :=
  ∀ C Nbase Bbase d, CbClub lam C →
    ∃ μ, M.mem μ C ∧ M.IsInfiniteCardinal I ω μ ∧
      CbChainCompact slUnionTypeSchema (slSourceSatSchema k) slSourceLegalSchema
        (slSourceEnv ω B.zero B.one B.zero d Nbase Bbase B.zero B.one B.two B.tn B.tc B.tx B.tw B.ts) μ

/-- Exact original increasing-sequence formulation, for the entire
many-sorted carrier. Every theory uses one arbitrary vocabulary, and
all stages and the final model share the prescribed relation type. -/
def SLUnionExactSourceCompact (B : SLSourceCodes M) (k : Nat) (ω lam : M.Domain) : Prop :=
  ∀ C Nbase Bbase d, CbClub lam C →
    ∃ μ, M.mem μ C ∧ M.IsInfiniteCardinal I ω μ ∧
      CbActualChainCompact Z slUnionTypeSchema (slSourceSatSchema k) slSourceLegalSchema
        (slSourceEnv ω B.zero B.one B.zero d Nbase Bbase B.zero B.one B.two B.tn B.tc B.tx B.tw B.ts) μ

def SLUnionExactFixedLevelCompact (k : Nat) (ω lam : M.Domain) : Prop :=
  ∃ B : SLSourceCodes M, SLUnionExactSourceCompact Z B k ω lam

theoremₛ sl_union_source_compact_of_berkeley_l (B : SLSourceCodes M) (k : Nat) {ω lam}
    (hω : M.IsOmega ω) (hCB : CbBerkeley Z ω lam) : SLUnionSourceCompact Z B k ω lam := by
  intro C Nbase Bbase d hC
  have hm := sl_source_codes_mem_l Z B hω
  have hdiff : B.tx≠B.tw := fun e => (by decide : (5:Nat)≠6)
    (num_injective_l (ZF.modelsKP Z) B.n5 (e.symm ▸ B.n6))
  obtain_dep ⟨μ,hμC,uc,compact⟩ := sl_club_berkeley_union_forward_l Z k
    (zero:=B.zero) (one:=B.one) (sort:=B.zero) (d:=d) (Nbase:=Nbase) (Bbase:=Bbase)
    hω hCB hC hm hdiff
  exact ⟨μ,hμC,⟨uc.1,ZF.exists_inclusionInjection Z I (uc.1.1.transitive ω uc.2)⟩,compact⟩

theoremₛ sl_union_exact_source_compact_iff_l (B : SLSourceCodes M) (k : Nat) {ω lam}
    (hω : M.IsOmega ω) : SLUnionSourceCompact Z B k ω lam ↔ SLUnionExactSourceCompact Z B k ω lam := by
  constructor
  · intro h C N R d hC
    obtain_dep ⟨μ,hμ,inf,compact⟩ := h C N R d hC
    have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hω (ZF.omega_cardinal_l I Z hω) inf
    exact ⟨μ,hμ,inf,(cb_chain_cover_iff_actual_l Z _ _ _ _ lim).mp compact⟩
  · intro h C N R d hC
    obtain_dep ⟨μ,hμ,inf,compact⟩ := h C N R d hC
    have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hω (ZF.omega_cardinal_l I Z hω) inf
    exact ⟨μ,hμ,inf,(cb_chain_cover_iff_actual_l Z _ _ _ _ lim).mpr compact⟩

#print axioms sl_union_source_compact_of_berkeley_l
#print axioms sl_union_exact_source_compact_iff_l
end YesMetaZFC.SetTheory.Internal
