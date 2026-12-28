import ClubBerkeleyParameters
import ClubBerkeleyFrozenRecords

/-! More native-ZF components for Q7.3: collection and the construction
of a true relation table for every given definable binary predicate.
The parameter-fixing theorem is applied to a tuple of all records;
critical points are genuine infinite cardinals under the explicit
rank-safe graph bound, not just arbitrary moved indices. -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

/-- Internal ZF Collection, followed by transitive closure, bounds
all witnesses without choosing a function of the indices. -/
theoremₛ cb_collect_transitive_l {n : Nat}
    (φ : BinarySchema n) (ρ : Env M n) (C : M.Domain)
    (total : ∀ i, M.mem i C → ∃ d, φ.denote ρ i d) :
    ∃ U, M.TransitiveSet U ∧
      ∀ i, M.mem i C → ∃ d, M.mem d U ∧ φ.denote ρ i d := by
  obtain_dep ⟨B,hB⟩ := ZF.collection_exists_d Z φ ρ C total
  obtain_dep ⟨U,hU⟩ := ZF.tc_exists_l I Z B
  refine ⟨U,hU.1,fun i hi => ?_⟩
  obtain_dep ⟨d,hd,he⟩ := hB i hi
  exact ⟨d,hU.1 B hU.2.1 d hd,he⟩

/-- A bounded true record table is a real set in the ambient ZF
model, obtained by separation, for any definable binary predicate. -/
theoremₛ cb_table_of_schema_l {n : Nat}
    (φ : BinarySchema n) (ρ : Env M n) (U : M.Domain) :
    ∃ S, M.IsSetRelationOn I S U ∧ ∀ a b,
      Rd_entry_d a b S ↔ M.mem a U ∧ M.mem b U ∧ φ.denote ρ a b :=
  ZF.exists_setRelationOn_of_denote Z I φ ρ U

theoremₛ cb_pair_components_fixed_l {ω c N R j p a b}
    (hω : M.IsOmega ω) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (hp : Rd_entry_d p p j) (pair : KPair_d M p a b) :
    Rd_entry_d a a j ∧ Rd_entry_d b b j := by
  have hab := pair.mem_l M hN (map.1.1.input_mem_of_pairMember hp)
  obtain_dep ⟨a',_,haa'⟩ := map.1.1.2.2 a hab.1
  obtain_dep ⟨b',_,hbb'⟩ := map.1.1.2.2 b hab.2
  have im := (map.kpair_l Z hω hN hN hm hm hp haa' hbb').mp pair
  obtain ⟨h₁,h₂⟩ := kpair_injective_l M pair im
  change Rd_entry_d a a' j at haa'
  change Rd_entry_d b b' j at hbb'
  rw [← h₁] at haa'
  rw [← h₂] at hbb'
  exact ⟨haa',hbb'⟩

/-- The critical point is an actual cardinal whenever all potential
smaller-ordinal bijection graphs are included in the transitive
domain. This explicit graph bound holds in a sufficiently large
limit rank (or in a transitive hull containing the power set of
the square of the given ambient cardinal). -/
theoremₛ cb_critical_cardinal_l {ω c N R j μ μ'}
    (hω : M.IsOmega ω) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (oμ : M.IsOrdinal μ) (move : M.mem μ μ')
    (hμ : Rd_entry_d μ μ' j) (fix : ∀ i, M.mem i μ → Rd_entry_d i i j)
    (bound : ∀ ν f, M.mem ν μ → M.IsSetBijectionFromTo I f ν μ → M.mem f N) :
    M.IsCardinal I μ := by
  refine ⟨oμ,fun ν hν hbad => ?_⟩
  obtain_dep ⟨f,hf⟩ := hbad
  obtain_dep ⟨g,_,hfg⟩ := map.1.1.2.2 f (bound ν f hν hf)
  let ψ : Formula 1 3 :=
    Formula.forallMem (.bound 1) (Formula.existsMem (.bound 3)
      (rd_entry0_m .newest (.bound 1) (.bound 2)))
  let ρ (a b : M.Domain) : Env M 3 := ⟨Fin.cases b (Fin.cases a (fun _ => ν)),fun _ => b⟩
  have read a b : Formula.satisfies (ρ a b) ψ ↔ M.IsSetSurjectiveOnto I b ν a := by
    simp only [ψ,Structure.IsSetSurjectiveOnto,Formula.satisfies_forallMem_iff,
      Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  have tr := smap_delta_l I Z hω hN hN hm hm map ψ
    (by simp -implicitDefEqProofs [ψ])
    (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) (ρ μ f) (ρ μ' g)
    (Fin.cases hfg (Fin.cases hμ (fun _ => fix ν hν)))
  have onto := (read μ' g).mp (tr.mp ((read μ f).mpr hf.2))
  obtain_dep ⟨i,hi,hiμ⟩ := onto μ move
  obtain_dep ⟨y,hy,hiy⟩ := hf.1.1.2.2 i hi
  have hi' := oμ.transitive ν hν i hi
  have hiy' := (map.entry_l Z hω hN hN hm hm (fix i hi') (fix y hy) hfg).mp hiy
  have fn := fn0_function_l (ZF.modelsKP Z)
    ((map.function_l Z hω hN hN hm hm (fix ν hν) hμ hfg).mp
      (fn0_of_function_l (ZF.modelsKP Z) hf.1.1))
  have he := fn.1.2 i y μ hiy' hiμ
  exact KP.mem_irrefl_d (ZF.modelsKP Z) μ (he ▸ hy)

/-- The critical point is not finite; here omega belongs to the
embedding domain. Thus a critical cardinal is infinite. -/
theoremₛ cb_critical_infinite_l {ω c N R j μ μ'}
    (hω : M.IsOmega ω) (hωN : M.mem ω N) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (move : M.mem μ μ') (hμ : Rd_entry_d μ μ' j) :
    ¬M.mem μ ω ∧ μ≠ω := by
  constructor
  · intro hh
    have fixed := map.natural_l Z hω hN hN hm hm hωN μ hh
    have he := map.1.1.1.2 μ μ' μ hμ fixed
    exact KP.mem_irrefl_d (ZF.modelsKP Z) μ (he ▸ move)
  · intro hh
    have fixed := map.omega_l I Z hω hN hN hm hm hωN
    have fixed' : Rd_entry_d μ μ j := hh.symm ▸ fixed
    have he := map.1.1.1.2 μ μ' μ hμ fixed'
    exact KP.mem_irrefl_d (ZF.modelsKP Z) μ (he ▸ move)


/-- Freeze all three record parameters at once, and ensure the domain
contains every possible bijection graph between smaller ordinals.
This removes the graph-boundedness premise of the previous lemma. -/
theoremₛ cb_berkeley_frozen_tables_l {ω lam C U F S}
    (hω : M.IsOmega ω) (hCB : CbBerkeley Z ω lam) (hC : CbClub lam C) :
    ∃ N c R j μ μ', M.TransitiveSet N ∧ M.MemberSubset U N ∧
      Smem_d I c N R ∧ Smap_d I ω c c N N j ∧ M.mem μ C ∧
      M.IsUncountableCardinal I ω μ ∧ Rd_entry_d μ μ' j ∧ M.mem μ μ' ∧
      (∀ i, M.mem i μ → Rd_entry_d i i j) ∧
      Rd_entry_d U U j ∧ Rd_entry_d F F j ∧ Rd_entry_d S S j ∧
      (∀ X ν g, M.MemberSubset X U → M.mem ν lam → M.IsSetInjectionFromTo I g X ν → M.mem g N) := by
  have K := ZF.modelsKP Z
  obtain_dep ⟨p,hp⟩ := (I).total F S
  obtain_dep ⟨a,ha⟩ := (I).total U p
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
  obtain ⟨hU,hp'⟩ := cb_pair_components_fixed_l Z hω hN hm map haf ha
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
    hm,map,hμC,⟨card,hom⟩,hμ,move,fix,hU,hF,hS,indexBound⟩

/-- Complete image-stage consequence for any bounded family of actual
theories and their frozen semantic records. The counterexample family
need only be supplied for infinite cardinals in the given club. -/
theoremₛ cb_bounded_image_family_l {ω lam C U F S}
    (hω : M.IsOmega ω) (hCB : CbBerkeley Z ω lam) (hC : CbClub lam C)
    (family : ∀ μ, M.mem μ C → M.IsUncountableCardinal I ω μ →
      ∃ τ f T, M.mem τ U ∧ M.mem f U ∧ M.mem T U ∧
        CbStages μ U τ f F S ∧ CbIncreasing μ U f ∧
        (∀ φ, M.mem φ T → ∃ i, M.mem i μ ∧ ∃ B, M.mem B U ∧
          Rd_entry_d i B f ∧ M.mem φ B)) :
    ∃ N c R j μ μ' τ τ' f T A, M.TransitiveSet N ∧ M.MemberSubset U N ∧
      Smem_d I c N R ∧ Smap_d I ω c c N N j ∧ M.mem μ C ∧
      M.IsUncountableCardinal I ω μ ∧ Rd_entry_d μ μ' j ∧ M.mem μ μ' ∧
      (∀ i, M.mem i μ → Rd_entry_d i i j) ∧
      Rd_entry_d U U j ∧ Rd_entry_d F F j ∧ Rd_entry_d S S j ∧
      (∀ X ν g, M.MemberSubset X U → M.mem ν lam → M.IsSetInjectionFromTo I g X ν → M.mem g N) ∧
      M.mem τ U ∧ M.mem f U ∧ M.mem T U ∧
      CbStages μ U τ f F S ∧ CbIncreasing μ U f ∧
      (∀ φ, M.mem φ T → ∃ i, M.mem i μ ∧ ∃ B, M.mem B U ∧
          Rd_entry_d i B f ∧ M.mem φ B) ∧
      Rd_entry_d τ τ' j ∧ M.mem A U ∧ Rd_entry_d τ' A F ∧
      ∀ φ, M.mem φ T → ∃ φ', Rd_entry_d φ φ' j ∧ Rd_entry_d A φ' S := by
  obtain_dep ⟨N,c,R,j,μ,μ',hN,hUN,hm,map,hμC,card,hμ,move,fix,hU,hF,hS,indexBound⟩ :=
    cb_berkeley_frozen_tables_l Z hω hCB hC
  obtain_dep ⟨τ,f,T,hτ,hf,hT,stages,inc,cover⟩ := family μ hμC card
  obtain_dep ⟨τ',_,hττ'⟩ := map.1.1.2.2 τ (hUN τ hτ)
  obtain_dep ⟨f',_,hff'⟩ := map.1.1.2.2 f (hUN f hf)
  obtain_dep ⟨A,hA,type,truth⟩ :=
    cb_image_stage_l Z hω hN hm map hμ hU hττ' hff' hF hS move fix stages inc cover
  exact ⟨N,c,R,j,μ,μ',τ,τ',f,T,A,hN,hUN,hm,map,hμC,card,hμ,move,fix,hU,hF,hS,indexBound,
    hτ,hf,hT,stages,inc,cover,hττ',hA,type,truth⟩

#print axioms cb_collect_transitive_l
#print axioms cb_table_of_schema_l
#print axioms cb_pair_components_fixed_l
#print axioms cb_critical_cardinal_l
#print axioms cb_critical_infinite_l
#print axioms cb_berkeley_frozen_tables_l
#print axioms cb_bounded_image_family_l
end YesMetaZFC.SetTheory.Internal
