import ClubBerkeleyTableConstruction
import YesMetaZFC.Model.SetTheory.Embedding.OrdinalIndexImage

/-! Exact pointwise images of bounded-size sets, including the
constituent sets of unbounded-rank infinitary formulas. This is the
set-theoretic small-syntax ingredient; it does not substitute an
assumption about recursive sort semantics for its formalization. -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

theoremₛ cb_small_index_exact_l {ω c N R j lam μ U X X' ν f}
    (hω : M.IsOmega ω) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (oLam : M.IsOrdinal lam) (hμLam : M.mem μ lam)
    (fix : ∀ i, M.mem i μ → Rd_entry_d i i j)
    (indexBound : ∀ A α g, M.MemberSubset A U → M.mem α lam →
      M.IsSetInjectionFromTo I g A α → M.mem g N)
    (hXU : M.MemberSubset X U)
    (hX : Rd_entry_d X X' j) (hν : M.mem ν μ)
    (inj : M.IsSetInjectionFromTo I f X ν) :
    ∀ x', M.mem x' X' ↔ ∃ x, M.mem x X ∧ Rd_entry_d x x' j := by
  have oμ := oLam.mem hμLam
  obtain_dep ⟨_,_,_,_,exactImage⟩ :=
    map.index_image_l Z hω hN hN hm hm hX (fix ν hν)
      (fun i hi => fix i (oμ.transitive ν hν i hi))
      (indexBound X ν f hXU (oLam.transitive μ hμLam ν hν) inj)
      (oμ.mem hν) inj
  exact exactImage

/-- The actual predicate tables are now constructed rather than given.
The result consumes an arbitrary fixed first-order definable syntax
semantics. For the final Q7.3 one must additionally instantiate this
with the native fixed-level sort semantics and prove pullback along
the induced vocabulary renaming. -/
theoremₛ cb_bounded_semantic_family_l {ω lam C U} {p q : Nat}
    (hω : M.IsOmega ω) (hCB : CbBerkeley Z ω lam) (hC : CbClub lam C)
    (hU : M.TransitiveSet U)
    (type : BinarySchema p) (ρ : Env M p)
    (sat : BinarySchema q) (η : Env M q)
    (family : ∀ μ, M.mem μ C → M.IsUncountableCardinal I ω μ →
      ∃ τ f T, M.mem τ U ∧ M.mem f U ∧ M.mem T U ∧
        (∀ i, M.mem i μ → ∃ B, M.mem B U ∧ Rd_entry_d i B f ∧
          ∃ A, M.mem A U ∧ type.denote ρ τ A ∧
            ∀ ψ, M.mem ψ B → sat.denote η A ψ) ∧ CbIncreasing μ U f ∧
        (∀ φ, M.mem φ T → ∃ i, M.mem i μ ∧ ∃ B, M.mem B U ∧
          Rd_entry_d i B f ∧ M.mem φ B)) :
    ∃ N c R j μ μ' τ τ' f T A, M.TransitiveSet N ∧ M.MemberSubset U N ∧
      Smem_d I c N R ∧ Smap_d I ω c c N N j ∧ M.mem μ C ∧
      M.IsUncountableCardinal I ω μ ∧ Rd_entry_d μ μ' j ∧ M.mem μ μ' ∧
      (∀ i, M.mem i μ → Rd_entry_d i i j) ∧ Rd_entry_d U U j ∧
      (∀ X ν g, M.MemberSubset X U → M.mem ν lam → M.IsSetInjectionFromTo I g X ν → M.mem g N) ∧
      M.mem τ U ∧ M.mem f U ∧ M.mem T U ∧ CbIncreasing μ U f ∧
      (∀ φ, M.mem φ T → ∃ i, M.mem i μ ∧ ∃ B, M.mem B U ∧
          Rd_entry_d i B f ∧ M.mem φ B) ∧
      Rd_entry_d τ τ' j ∧ M.mem A U ∧ type.denote ρ τ' A ∧
      ∀ φ, M.mem φ T → ∃ φ', Rd_entry_d φ φ' j ∧ sat.denote η A φ' := by
  obtain_dep ⟨F,_,readF⟩ := cb_table_of_schema_l Z type ρ U
  obtain_dep ⟨S,_,readS⟩ := cb_table_of_schema_l Z sat η U
  have fam : ∀ μ, M.mem μ C → M.IsUncountableCardinal I ω μ →
      ∃ τ f T, M.mem τ U ∧ M.mem f U ∧ M.mem T U ∧
        CbStages μ U τ f F S ∧ CbIncreasing μ U f ∧
        (∀ φ, M.mem φ T → ∃ i, M.mem i μ ∧ ∃ B, M.mem B U ∧
          Rd_entry_d i B f ∧ M.mem φ B) := by
    intro μ hμ hcard
    obtain_dep ⟨τ,f,T,hτ,hf,hT,stages,inc,cover⟩ := family μ hμ hcard
    refine ⟨τ,f,T,hτ,hf,hT,?_,inc,cover⟩
    intro i hi
    obtain_dep ⟨B,hB,edge,A,hA,typ,truth⟩ := stages i hi
    exact ⟨B,hB,edge,A,hA,(readF τ A).mpr ⟨hτ,hA,typ⟩,
      fun ψ hψ => (readS A ψ).mpr ⟨hA,hU B hB ψ hψ,truth ψ hψ⟩⟩
  obtain_dep ⟨N,c,R,j,μ,μ',τ,τ',f,T,A,hN,hUN,hm,map,hμC,card,hμ,move,fix,hUU,_,_,bound,
    hτ,hf,hT,_,inc,cover,hττ',hA,typ,truth⟩ :=
    cb_bounded_image_family_l Z hω hCB hC fam
  refine ⟨N,c,R,j,μ,μ',τ,τ',f,T,A,hN,hUN,hm,map,hμC,card,hμ,move,fix,hUU,bound,hτ,hf,hT,inc,cover,
    hττ',hA,((readF τ' A).mp typ).2.2,fun φ hφ => ?_⟩
  obtain_dep ⟨φ',hφφ',htrue⟩ := truth φ hφ
  exact ⟨φ',hφφ',((readS A φ').mp htrue).2.2⟩

#print axioms cb_small_index_exact_l
#print axioms cb_bounded_semantic_family_l
end YesMetaZFC.SetTheory.Internal
