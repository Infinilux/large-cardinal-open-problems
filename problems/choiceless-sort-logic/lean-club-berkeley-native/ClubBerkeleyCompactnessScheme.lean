import ClubBerkeleyBadFamilies

/-!
Complete native-ZF general frozen-record compactness theorem for a
definable logic with a small-syntax model pullback law. This theorem
does not itself assert that an arbitrary collection of sort state
codes satisfies that law; the actual source-logic instance requires
the separately developed syntax/assignment/expansion renaming bridge.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

def CbChainCompact {n : Nat} (typ sat legal : BinarySchema n) (ρ : Env M n) (μ : M.Domain) : Prop :=
  ∀ τ f T k, KPair_d M k μ τ → CB_global_increasing_d μ f →
    (∀ φ, M.mem φ T → ∃ i, M.mem i μ ∧ ∃ B, Rd_entry_d i B f ∧ M.mem φ B) →
    (∀ i, M.mem i μ → ∃ B, Rd_entry_d i B f ∧
      ∃ A, typ.denote ρ τ A ∧ ∀ φ, M.mem φ B → sat.denote ρ A φ) →
    (∀ φ, M.mem φ T → legal.denote ρ k φ) →
    ∃ A, typ.denote ρ τ A ∧ ∀ φ, M.mem φ T → sat.denote ρ A φ

/-- Pulling a model back along the injective symbol renaming preserves
legal formulas. The hypothesis is a local logic law, independent of
the chain compactness statement. In particular it mentions no chains
or compactness, only an actual self-embedding and a model. -/
def CbSmallSyntaxPullback {n : Nat} (typ sat legal : BinarySchema n) (ρ : Env M n)
    (ω lam : M.Domain) : Prop :=
  ∀ U N c R j μ μ' τ τ' k A,
    M.TransitiveSet U → M.TransitiveSet N → M.MemberSubset U N →
    Smem_d I c N R → Smap_d I ω c c N N j →
    M.IsUncountableCardinal I ω μ → M.mem μ lam →
    Rd_entry_d μ μ' j → M.mem μ μ' → (∀ i, M.mem i μ → Rd_entry_d i i j) →
    (∀ X ν g, M.MemberSubset X U → M.mem ν lam →
      M.IsSetInjectionFromTo I g X ν → M.mem g N) →
    M.mem τ U → KPair_d M k μ τ → (∃ A0, typ.denote ρ τ A0) → Rd_entry_d τ τ' j →
    typ.denote ρ τ' A →
    ∃ B, typ.denote ρ τ B ∧
      ∀ φ φ', M.mem φ U → legal.denote ρ k φ → Rd_entry_d φ φ' j →
        sat.denote ρ A φ' → sat.denote ρ B φ

include Z in
/-- The forward compactness argument, including all unbounded
counterexample collection, Separation of genuine external semantic
tables, fixing them by club Berkeleyness, and extracting the image
stage at the critical point, is now one native theorem. -/
theoremₛ cb_definable_logic_compact_l {n : Nat}
    (typ sat legal : BinarySchema n) (ρ : Env M n)
    {ω lam C : M.Domain} (hω : M.IsOmega ω)
    (hCB : CbBerkeley Z ω lam) (hC : CbClub lam C)
    (pullback : CbSmallSyntaxPullback Z typ sat legal ρ ω lam) :
    ∃ μ, M.mem μ C ∧ M.IsUncountableCardinal I ω μ ∧ CbChainCompact typ sat legal ρ μ := by
  classical
  apply Classical.byContradiction
  intro no
  have allbad : ∀ μ, M.mem μ C → M.IsUncountableCardinal I ω μ →
      ∃ U, CbBadData typ sat legal ρ μ U := by
    intro μ hμ hc
    have fail : ¬CbChainCompact typ sat legal ρ μ := fun h => no ⟨μ,hμ,hc,h⟩
    have witness : ∃ τ f T k, KPair_d M k μ τ ∧ CB_global_increasing_d μ f ∧
        (∀ φ, M.mem φ T → ∃ i, M.mem i μ ∧ ∃ B, Rd_entry_d i B f ∧ M.mem φ B) ∧
        (∀ i, M.mem i μ → ∃ B, Rd_entry_d i B f ∧
          ∃ A, typ.denote ρ τ A ∧ ∀ φ, M.mem φ B → sat.denote ρ A φ) ∧
        (∀ φ, M.mem φ T → legal.denote ρ k φ) ∧
        (∀ A, typ.denote ρ τ A → ∃ φ, M.mem φ T ∧ ¬sat.denote ρ A φ) := by
      apply Classical.byContradiction
      intro noWitness
      apply fail
      intro τ f T k hK hi hc hs hl
      apply Classical.byContradiction
      intro hbad
      have hb : ∀ A, typ.denote ρ τ A → ∃ φ, M.mem φ T ∧ ¬sat.denote ρ A φ := by
        intro A ha
        apply Classical.byContradiction
        intro h
        exact hbad ⟨A,ha,fun φ hφ => Classical.byContradiction (fun hn => h ⟨φ,hφ,hn⟩)⟩
      exact noWitness ⟨τ,f,T,k,hK,hi,hc,hs,hl,hb⟩
    obtain_dep ⟨τ,f,T,k,hk,inc,cover,stages,leg,bad⟩ := witness
    obtain_dep ⟨U,_,hu⟩ := cb_bound_one_bad_l Z typ sat legal ρ hk inc cover stages leg bad
    exact ⟨U,hu⟩
  obtain_dep ⟨U,hU,all⟩ := cb_collect_bad_family_l Z typ sat legal ρ allbad
  obtain_dep ⟨F,_,readF⟩ := cb_table_of_schema_l Z typ ρ U
  obtain_dep ⟨S,_,readS⟩ := cb_table_of_schema_l Z sat ρ U
  obtain_dep ⟨N,c,R,j,μ,μ',hN,hUN,hm,map,hμC,card,hμ,move,fix,hUU,hFF,hSS,indexBound⟩ :=
    cb_berkeley_frozen_tables_l Z hω hCB hC
  obtain_dep ⟨τ,f,T,k,hτ,hf,hT,hk,inc,cover,stages,leg,bad⟩ := all μ hμC card
  have hs : CbStages μ U τ f F S := by
    intro i hi
    obtain_dep ⟨B,hB,edge,A,hA,ht,hs⟩ := stages i hi
    exact ⟨B,hB,edge,A,hA,(readF τ A).mpr ⟨hτ,hA,ht⟩,fun φ hφ =>
      (readS A φ).mpr ⟨hA,hU B hB φ hφ,hs φ hφ⟩⟩
  obtain_dep ⟨τ',_,hττ'⟩ := map.1.1.2.2 τ (hUN τ hτ)
  obtain_dep ⟨f',_,hff'⟩ := map.1.1.2.2 f (hUN f hf)
  obtain_dep ⟨A,hA,hType,hTruth⟩ :=
    cb_image_stage_l Z hω hN hm map hμ hUU hττ' hff' hFF hSS move fix hs inc cover
  have sourceModel : ∃ A0, typ.denote ρ τ A0 := by
    obtain_dep ⟨B,_,_,A0,_,ht,_⟩ := stages ω card.2
    exact ⟨A0,ht⟩
  obtain_dep ⟨B,hB,hr⟩ := pullback U N c R j μ μ' τ τ' k A hU hN hUN hm map card
    (hC.1 μ hμC) hμ move fix indexBound hτ hk sourceModel hττ' ((readF τ' A).mp hType).2.2
  obtain_dep ⟨φ,hφ,hn⟩ := bad B hB
  obtain_dep ⟨φ',hφφ',htrue⟩ := hTruth φ hφ
  exact hn (hr φ φ' (hU T hT φ hφ) (leg φ hφ) hφφ' ((readS A φ').mp htrue).2.2)

#print axioms cb_definable_logic_compact_l
end YesMetaZFC.SetTheory.Internal
