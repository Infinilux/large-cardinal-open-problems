import SortLogicClubBerkeleyEquivalence

/-! Source Definition 4.3 uses an actual increasing sequence with union
T, not merely a covering relation. For infinite μ, the apparently
stronger frozen-record chain convention is precisely equivalent: take
the increasing sequence of intersections of T with the unions of all
strictly earlier stages. Every such prefix has a model from the later
index, and the limit property makes the union exactly T. -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

/-- Actual function-coded chain, with equality of the union and T. -/
def CbActualChainCompact {n : Nat} (typ sat legal : BinarySchema n) (ρ : Env M n) (μ : M.Domain) : Prop :=
  ∀ τ f T key, KPair_d M key μ τ → M.IsSetFunction I f → M.IsDomainOf I μ f → CB_global_increasing_d μ f →
    (∀ φ, M.mem φ T ↔ ∃ i, M.mem i μ ∧ ∃ B, Rd_entry_d i B f ∧ M.mem φ B) →
    (∀ i, M.mem i μ → ∃ B, Rd_entry_d i B f ∧
      ∃ A, typ.denote ρ τ A ∧ ∀ φ, M.mem φ B → sat.denote ρ A φ) →
    (∀ φ, M.mem φ T → legal.denote ρ key φ) →
    ∃ A, typ.denote ρ τ A ∧ ∀ φ, M.mem φ T → sat.denote ρ A φ

set_predicate CB_prefix_stage_d / cb_prefix_stage_m (T f i B) in M using Z.1 :=
  ⟪∀ φ, φ∈B ↔ φ∈T ∧ ∃ j∈i, ∃ D, rd_entry0_sat_l(j,D,f) ∧ φ∈D⟫

/-- No axiom of choice is needed to replace the covering relation by a
true sequence of prefix stages; their values are unique by extensionality. -/
theoremₛ cb_chain_cover_iff_actual_l {n : Nat} (typ sat legal : BinarySchema n) (ρ : Env M n) {μ}
    (lim : M.IsLimitOrdinal μ) : CbChainCompact typ sat legal ρ μ ↔ CbActualChainCompact Z typ sat legal ρ μ := by
  constructor
  · intro compact τ f T key hk _ _ inc union stages leg
    exact compact τ f T key hk inc (fun φ hφ => (union φ).mp hφ) stages leg
  · intro compact τ f T key hk inc cover stages leg
    obtainₛ Tpow,hTpow := ⟪𝒫(T)⟫
    obtainₛ (point) f',hf',read := ⟪i∈μ ↦ B∈Tpow | CB_prefix_stage_d(T,f,i,B)⟫ using I
    case value =>
      intro i hi
      obtainₛ B,hB := ⟪φ∈T | ∃ j∈i, ∃ D, rd_entry0_sat_l(j,D,f) ∧ φ∈D⟫
      exact ⟨B,(hTpow B).mpr (fun φ hφ => ((hB φ).mp hφ).1),hB,fun B' hB' =>
        Z.1.eq_of_same_members B B' (fun φ => (hB φ).trans (hB' φ).symm)⟩
    refine compact τ f' T key hk hf'.1 hf'.2.1 ?_ ?_ ?_ leg
    · intro i hi j hj hij A B hA hB φ hφ
      obtain ⟨hφT,l,hl,D,hD,hφD⟩ := ((read i A).mp hA).2 φ |>.mp hφ
      exact (((read j B).mp hB).2 φ).mpr ⟨hφT,l,(lim.1.mem hj).transitive i hij l hl,D,hD,hφD⟩
    · intro φ
      constructor
      · intro hφ
        obtain ⟨i,hi,D,hD,hφD⟩ := cover φ hφ
        obtain_dep ⟨j,hj,hij⟩ := lim.2.2 i hi
        obtain_dep ⟨B,_,hB⟩ := hf'.2.2 j hj
        exact ⟨j,hj,B,hB,(((read j B).mp hB).2 φ).mpr ⟨hφ,i,hij,D,hD,hφD⟩⟩
      · rintro ⟨i,hi,B,hB,hφB⟩
        exact ((((read i B).mp hB).2 φ).mp hφB).1
    · intro i hi
      obtain_dep ⟨B,_,hB⟩ := hf'.2.2 i hi
      obtain_dep ⟨D,hD,A,hA,hsat⟩ := stages i hi
      refine ⟨B,hB,A,hA,fun φ hφ => ?_⟩
      obtain ⟨_,j,hj,E,hE,hφE⟩ := (((read i B).mp hB).2 φ).mp hφ
      exact hsat φ (inc j (lim.1.transitive i hi j hj) i hi hj E D hE hD φ hφE)

/-- The actual source condition uses function-coded increasing
sequences, and every stage and the union use the same vocabulary and
specified relation type. -/
def SLExactSourceCompact (B : SLSourceCodes M) (k : Nat) (ω lam : M.Domain) : Prop :=
  ∀ C Nbase Bbase sort d, CbClub lam C →
    ∃ μ, M.mem μ C ∧ M.IsInfiniteCardinal I ω μ ∧
      CbActualChainCompact Z slSourceTypeSchema (slSourceSatSchema k) slSourceLegalSchema
        (slSourceEnv ω B.zero B.one sort d Nbase Bbase B.zero B.one B.two B.tn B.tc B.tx B.tw B.ts) μ

def SLExactFixedLevelCompact (k : Nat) (ω lam : M.Domain) : Prop :=
  ∃ B : SLSourceCodes M, SLExactSourceCompact Z B k ω lam

theoremₛ sl_exact_source_compact_iff_l (B : SLSourceCodes M) (k : Nat) {ω lam}
    (hω : M.IsOmega ω) : SLSourceCompact Z B k ω lam ↔ SLExactSourceCompact Z B k ω lam := by
  constructor
  · intro h C N R sort d hC
    obtain_dep ⟨μ,hμ,inf,compact⟩ := h C N R sort d hC
    have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hω (ZF.omega_cardinal_l I Z hω) inf
    exact ⟨μ,hμ,inf,(cb_chain_cover_iff_actual_l Z _ _ _ _ lim).mp compact⟩
  · intro h C N R sort d hC
    obtain_dep ⟨μ,hμ,inf,compact⟩ := h C N R sort d hC
    have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hω (ZF.omega_cardinal_l I Z hω) inf
    exact ⟨μ,hμ,inf,(cb_chain_cover_iff_actual_l Z _ _ _ _ lim).mpr compact⟩

/-- Osinski Q7.3, with literal increasing sequences and exact union,
as in Definition 4.3(1). This is equivalent to the stronger-cover
form used in the actual frozen-record proof. -/
theoremₛ question7_3_exact_chains (k : Nat) {ω lam}
    (hω : M.IsOmega ω) (reg : M.IsRegularCardinal I lam) :
    CbBerkeley Z ω lam ↔ SLExactFixedLevelCompact Z k ω lam := by
  exact (question7_3 Z k hω reg).trans (exists_congr fun B => sl_exact_source_compact_iff_l Z B k hω)

#print axioms cb_chain_cover_iff_actual_l
#print axioms question7_3_exact_chains
end YesMetaZFC.SetTheory.Internal
