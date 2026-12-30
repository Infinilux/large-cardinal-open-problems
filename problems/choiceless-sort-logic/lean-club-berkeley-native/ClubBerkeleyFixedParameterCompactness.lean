import ClubBerkeleyCompactnessScheme

/-! Freeze an arbitrary designated-relation label at the same time as
all truth and type tables. No requirement that the name be a natural
number is necessary. -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

theoremₛ cb_berkeley_frozen_tables_fixed_l {ω lam C U F S param}
    (hω : M.IsOmega ω) (hCB : CbBerkeley Z ω lam) (hC : CbClub lam C) :
    ∃ N c R j μ μ', M.TransitiveSet N ∧ M.MemberSubset U N ∧
      Smem_d I c N R ∧ Smap_d I ω c c N N j ∧ M.mem μ C ∧
      M.IsUncountableCardinal I ω μ ∧ Rd_entry_d μ μ' j ∧ M.mem μ μ' ∧
      (∀ i, M.mem i μ → Rd_entry_d i i j) ∧
      Rd_entry_d U U j ∧ Rd_entry_d F F j ∧ Rd_entry_d S S j ∧ Rd_entry_d param param j ∧
      (∀ X ν g, M.MemberSubset X U → M.mem ν lam → M.IsSetInjectionFromTo I g X ν → M.mem g N) := by
  have K := ZF.modelsKP Z
  obtain_dep ⟨p,hp⟩ := (I).total F S
  obtain_dep ⟨a0,ha0⟩ := (I).total U p
  obtain_dep ⟨a,ha⟩ := (I).total param a0
  obtainₛ W,hW := ⟪U ∪ lam⟫
  obtainₛ P,hP := ⟪W × W⟫ using I
  obtainₛ Pow,hPow := ⟪𝒫(P)⟫
  obtainₛ A,hA := ⟪{a,lam}⟫
  obtainₛ B,hB := ⟪{ω,Pow}⟫
  obtainₛ D,hD := ⟪A ∪ B⟫
  obtain_dep ⟨T,hT⟩ := ZF.tc_exists_l I Z D
  have hsub : M.MemberSubset D T := fun x hx => hT.1 D hT.2.1 x hx
  have haT := hsub a ((hD a).mpr (Or.inl ((hA a).mpr (Or.inl rfl))))
  have hlamT := hsub lam ((hD lam).mpr (Or.inl ((hA lam).mpr (Or.inr rfl))))
  have hωT := hsub ω ((hD ω).mpr (Or.inr ((hB ω).mpr (Or.inl rfl))))
  have hPowT := hsub Pow ((hD Pow).mpr (Or.inr ((hB Pow).mpr (Or.inr rfl))))
  obtain_dep ⟨N,c,R,j,μ,μ',hN,hTN,hm,map,hμC,hμ,move,fix,haf,_⟩ :=
    cb_berkeley_fixed_parameter_l Z hω hCB hC hT.1 hlamT haT
  obtain ⟨hparam,ha0f⟩ := cb_pair_components_fixed_l Z hω hN hm map haf ha
  obtain ⟨hU,hp'⟩ := cb_pair_components_fixed_l Z hω hN hm map ha0f ha0
  obtain ⟨hF,hS⟩ := cb_pair_components_fixed_l Z hω hN hm map hp' hp
  have oLam := hCB.1.isCardinal.1
  have hμLam := hC.1 μ hμC
  have oμ := oLam.mem hμLam
  have bound (ν f : M.Domain) (hν : M.mem ν μ) (hf : M.IsSetBijectionFromTo I f ν μ) :
      M.mem f N := by
    have hsubf : M.MemberSubset f P := by
      intro q hq
      obtain_dep ⟨x,y,hxy⟩ := hf.1.1.1.1 q hq
      have edge : M.PairMember I x y f := ⟨q,hxy,hq⟩
      have hx := hf.1.1.input_mem_of_pairMember edge
      have hy := hf.1.1.output_mem_of_pairMember edge
      have hxμ := oμ.transitive ν hν x hx
      exact (hP q).mpr ⟨x,(hW x).mpr (Or.inr (oLam.transitive μ hμLam x hxμ)),y,(hW y).mpr (Or.inr (oLam.transitive μ hμLam y hy)),hxy⟩
    exact hTN f (hT.1 Pow hPowT f ((hPow f).mpr hsubf))
  have card := cb_critical_cardinal_l Z hω hN hm map oμ move hμ fix bound
  have hi := cb_critical_infinite_l Z hω (hTN ω hωT) hN hm map move hμ
  have hom : M.mem ω μ := by
    rcases KP.ordinal_trichotomy_l K (hω.isOrdinal K) oμ with eq|lt|gt
    · exact False.elim (hi.2 eq.symm)
    · exact lt
    · exact False.elim (hi.1 gt)
  have indexBound (X ν g : M.Domain) (hX : M.MemberSubset X U) (hν : M.mem ν lam)
      (hg : M.IsSetInjectionFromTo I g X ν) : M.mem g N := by
    have hsubg : M.MemberSubset g P := by
      intro q hq
      obtain_dep ⟨x,y,hxy⟩ := hg.1.1.1 q hq
      have edge : M.PairMember I x y g := ⟨q,hxy,hq⟩
      have hx := hg.1.input_mem_of_pairMember edge
      have hy := hg.1.output_mem_of_pairMember edge
      exact (hP q).mpr ⟨x,(hW x).mpr (Or.inl (hX x hx)),y,
        (hW y).mpr (Or.inr (oLam.transitive ν hν y hy)),hxy⟩
    exact hTN g (hT.1 Pow hPowT g ((hPow g).mpr hsubg))
  exact ⟨N,c,R,j,μ,μ',hN,fun x hx => hN U (map.1.1.input_mem_of_pairMember hU) x hx,
    hm,map,hμC,⟨card,hom⟩,hμ,move,fix,hU,hF,hS,hparam,indexBound⟩

def CbSmallSyntaxPullbackFixed {n : Nat} (typ sat legal : BinarySchema n) (ρ : Env M n)
    (ω lam param : M.Domain) : Prop :=
  ∀ U N c R j μ μ' τ τ' k A,
    M.TransitiveSet U → M.TransitiveSet N → M.MemberSubset U N →
    Smem_d I c N R → Smap_d I ω c c N N j →
    M.IsUncountableCardinal I ω μ → M.mem μ lam →
    Rd_entry_d μ μ' j → M.mem μ μ' → (∀ i, M.mem i μ → Rd_entry_d i i j) →
    (∀ X ν g, M.MemberSubset X U → M.mem ν lam →
      M.IsSetInjectionFromTo I g X ν → M.mem g N) →
    Rd_entry_d param param j → M.mem τ U → KPair_d M k μ τ → (∃ A0, typ.denote ρ τ A0) → Rd_entry_d τ τ' j →
    typ.denote ρ τ' A →
    ∃ B, typ.denote ρ τ B ∧
      ∀ φ φ', M.mem φ U → legal.denote ρ k φ → Rd_entry_d φ φ' j →
        sat.denote ρ A φ' → sat.denote ρ B φ

include Z in
/-- The forward compactness argument, including all unbounded
counterexample collection, Separation of genuine external semantic
tables, fixing them by club Berkeleyness, and extracting the image
stage at the critical point, is now one native theorem. -/
theoremₛ cb_definable_logic_compact_fixed_l {n : Nat}
    (typ sat legal : BinarySchema n) (ρ : Env M n)
    {ω lam C param : M.Domain} (hω : M.IsOmega ω)
    (hCB : CbBerkeley Z ω lam) (hC : CbClub lam C)
    (pullback : CbSmallSyntaxPullbackFixed Z typ sat legal ρ ω lam param) :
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
  obtain_dep ⟨N,c,R,j,μ,μ',hN,hUN,hm,map,hμC,card,hμ,move,fix,hUU,hFF,hSS,hparam,indexBound⟩ :=
    cb_berkeley_frozen_tables_fixed_l Z (param:=param) hω hCB hC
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
    (hC.1 μ hμC) hμ move fix indexBound hparam hτ hk sourceModel hττ' ((readF τ' A).mp hType).2.2
  obtain_dep ⟨φ,hφ,hn⟩ := bad B hB
  obtain_dep ⟨φ',hφφ',htrue⟩ := hTruth φ hφ
  exact hn (hr φ φ' (hU T hT φ hφ) (leg φ hφ) hφφ' ((readS A φ').mp htrue).2.2)

#print axioms cb_berkeley_frozen_tables_fixed_l
#print axioms cb_definable_logic_compact_fixed_l
end YesMetaZFC.SetTheory.Internal
