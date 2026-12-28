import ClubBerkeleyWitnessCollection

/-!
The complete no-choice collection step for the frozen-record argument.
Bad theories, all chain stages, and a set of actual local model
witnesses are collected in one transitive set from a definable
counterexample predicate. No choice of witnesses indexed by the club
or by the stages is made.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate CB_global_increasing_d / cb_global_increasing_m (μ f) in M using Z.1 :=
  ⟪∀ i∈μ, ∀ j∈μ, i∈j → ∀ A B,
    rd_entry0_sat_l(i,A,f) → rd_entry0_sat_l(j,B,f) → A⊆B⟫

set_predicate CB_cover_d / cb_cover_m (μ U f T) in M using Z.1 :=
  ⟪∀ φ∈T, ∃ i∈μ, ∃ B∈U, rd_entry0_sat_l(i,B,f) ∧ φ∈B⟫

/-- Badness for the particular logic is represented by three actual
first-order schemas: model type, satisfaction, and legal syntax
with the pair (μ,vocabulary) as parameter. -/
def CbBadData {n : Nat} (typ sat legal : BinarySchema n) (ρ : Env M n)
    (μ U : M.Domain) : Prop :=
  ∃ τ f T k, M.mem τ U ∧ M.mem f U ∧ M.mem T U ∧ KPair_d M k μ τ ∧
    CB_global_increasing_d μ f ∧ CB_cover_d μ U f T ∧
    (∀ i, M.mem i μ → ∃ B, M.mem B U ∧ Rd_entry_d i B f ∧
      ∃ A, M.mem A U ∧ typ.denote ρ τ A ∧ ∀ ψ, M.mem ψ B → sat.denote ρ A ψ) ∧
    (∀ φ, M.mem φ T → legal.denote ρ k φ) ∧
    (∀ A, typ.denote ρ τ A → ∃ φ, M.mem φ T ∧ ¬sat.denote ρ A φ)

noncomputable def cbBadSchema {n : Nat} (typ sat legal : BinarySchema n) : BinarySchema n where
  code := closedₛ .existsE <| .existsE <| .existsE <| .existsE <|
    .conj (.mem (.bound 3) (.bound 4)) <| .conj (.mem (.bound 2) (.bound 4)) <|
    .conj (.mem (.bound 1) (.bound 4)) <|
    .conj (kpair0_m .newest (.bound 5) (.bound 3)) <|
    .conj (cb_global_increasing_m (.bound 5) (.bound 2)) <|
    .conj (cb_cover_m (.bound 5) (.bound 4) (.bound 2) (.bound 1)) <|
    .conj (Formula.forallMem (.bound 5) <| Formula.existsMem (.bound 5) <|
      .conj (rd_entry0_m (.bound 1) .newest (.bound 4)) <|
      Formula.existsMem (.bound 6) <|
      .conj (Formula.related typ (TermVector.boundParameters n 9) (.bound 6) .newest)
        (Formula.forallMem (.bound 1)
          (Formula.related sat (TermVector.boundParameters n 10) (.bound 1) .newest))) <|
    .conj (Formula.forallMem (.bound 1)
      (Formula.related legal (TermVector.boundParameters n 7) (.bound 1) .newest)) <|
    .forallE (.imp (Formula.related typ (TermVector.boundParameters n 7) (.bound 4) .newest)
      (Formula.existsMem (.bound 2) (.neg
        (Formula.related sat (TermVector.boundParameters n 8) (.bound 1) .newest))))

omit Z in theorem cb_eval_params_seven {n : Nat} (ρ : Env M n) (a b c d e f g : M.Domain) :
    (TermVector.boundParameters n 7).evalEnv (((((((ρ.push a).push b).push c).push d).push e).push f).push g) = ρ := by
  rw [Env.mk.injEq]
  exact ⟨by funext entry; simp [TermVector.evalEnv,TermVector.eval,TermVector.boundParameters,Env.push,Term.eval],rfl⟩

omit Z in theorem cb_eval_params_eight {n : Nat} (ρ : Env M n) (a b c d e f g h : M.Domain) :
    (TermVector.boundParameters n 8).evalEnv ((((((((ρ.push a).push b).push c).push d).push e).push f).push g).push h) = ρ := by
  rw [Env.mk.injEq]
  exact ⟨by funext entry; simp [TermVector.evalEnv,TermVector.eval,TermVector.boundParameters,Env.push,Term.eval],rfl⟩

omit Z in theorem cb_eval_params_nine {n : Nat} (ρ : Env M n) (a b c d e f g h i : M.Domain) :
    (TermVector.boundParameters n 9).evalEnv (((((((((ρ.push a).push b).push c).push d).push e).push f).push g).push h).push i) = ρ := by
  rw [Env.mk.injEq]
  exact ⟨by funext entry; simp [TermVector.evalEnv,TermVector.eval,TermVector.boundParameters,Env.push,Term.eval],rfl⟩

omit Z in theorem cb_eval_params_ten {n : Nat} (ρ : Env M n) (a b c d e f g h i j : M.Domain) :
    (TermVector.boundParameters n 10).evalEnv ((((((((((ρ.push a).push b).push c).push d).push e).push f).push g).push h).push i).push j) = ρ := by
  rw [Env.mk.injEq]
  exact ⟨by funext entry; simp [TermVector.evalEnv,TermVector.eval,TermVector.boundParameters,Env.push,Term.eval],rfl⟩

theoremₛ cbBadSchema_read_l {n : Nat} (typ sat legal : BinarySchema n) (ρ : Env M n) (μ U : M.Domain) :
    (cbBadSchema typ sat legal).denote ρ μ U ↔ CbBadData typ sat legal ρ μ U := by
  simp only [cbBadSchema,schema_read,CbBadData,Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,kpair0_sat_l Z.1,
    cb_global_increasing_sat_l Z,cb_cover_sat_l Z,Formula.satisfies_forallMem_iff,
    Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1,Formula.satisfies_related_iff,
    cb_eval_params_seven,cb_eval_params_eight,cb_eval_params_nine,cb_eval_params_ten,
    Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_neg_iff,
    Term.eval_newest]
  rfl

/-- Given a single genuine ill-compactness example, put all witnesses
and the theory graph in a transitive set by actual Collection and
transitive closure. -/
theoremₛ cb_bound_one_bad_l {n : Nat} (typ sat legal : BinarySchema n) (ρ : Env M n)
    {μ τ f T k}
    (hk : KPair_d M k μ τ)
    (inc : CB_global_increasing_d μ f)
    (cover : ∀ φ, M.mem φ T → ∃ i, M.mem i μ ∧ ∃ B, Rd_entry_d i B f ∧ M.mem φ B)
    (localModels : ∀ i, M.mem i μ → ∃ B, Rd_entry_d i B f ∧
      ∃ A, typ.denote ρ τ A ∧ ∀ ψ, M.mem ψ B → sat.denote ρ A ψ)
    (leg : ∀ φ, M.mem φ T → legal.denote ρ k φ)
    (bad : ∀ A, typ.denote ρ τ A → ∃ φ, M.mem φ T ∧ ¬sat.denote ρ A φ) :
    ∃ U, M.TransitiveSet U ∧ CbBadData typ sat legal ρ μ U := by
  obtain_dep ⟨W,hW⟩ := cb_collect_stage_models_l Z typ sat ρ localModels
  obtainₛ A,hA := ⟪{τ,f}⟫
  obtainₛ B,hB := ⟪{T,W}⟫
  obtainₛ D,hD := ⟪A∪B⟫
  obtain_dep ⟨U,hU⟩ := ZF.tc_exists_l I Z D
  have sub : M.MemberSubset D U := fun x hx => hU.1 D hU.2.1 x hx
  have hτ := sub τ ((hD τ).mpr (Or.inl ((hA τ).mpr (Or.inl rfl))))
  have hf := sub f ((hD f).mpr (Or.inl ((hA f).mpr (Or.inr rfl))))
  have hT := sub T ((hD T).mpr (Or.inr ((hB T).mpr (Or.inl rfl))))
  have hWU := sub W ((hD W).mpr (Or.inr ((hB W).mpr (Or.inr rfl))))
  have stageMem (i B : M.Domain) (edge : Rd_entry_d i B f) : M.mem B U := by
    obtain_dep ⟨q,hq,hqf⟩ := edge
    exact (hq.mem_l M hU.1 (hU.1 f hf q hqf)).2
  refine ⟨U,hU.1,τ,f,T,k,hτ,hf,hT,hk,inc,?_,?_,leg,bad⟩
  · intro φ hφ
    obtain_dep ⟨i,hi,B,edge,hφB⟩ := cover φ hφ
    exact ⟨i,hi,B,stageMem i B edge,edge,hφB⟩
  · intro i hi
    obtain_dep ⟨B,edge,A,hA,ht,hs⟩ := hW i hi
    exact ⟨B,stageMem i B edge,edge,A,hU.1 W hWU A hA,ht,hs⟩

/-- Collect over the set of all eligible indices, using Separation to
restrict to actual uncountable cardinals, and obtain one transitive
ambient set of every required witness. -/
theoremₛ cb_collect_bad_family_l {n : Nat} (typ sat legal : BinarySchema n) (ρ : Env M n)
    {ω C : M.Domain}
    (allBad : ∀ μ, M.mem μ C → M.IsUncountableCardinal I ω μ →
      ∃ U, CbBadData typ sat legal ρ μ U) :
    ∃ U, M.TransitiveSet U ∧ ∀ μ, M.mem μ C → M.IsUncountableCardinal I ω μ →
      ∃ τ f T k, M.mem τ U ∧ M.mem f U ∧ M.mem T U ∧ KPair_d M k μ τ ∧
        CbIncreasing μ U f ∧
        (∀ φ, M.mem φ T → ∃ i, M.mem i μ ∧ ∃ B, M.mem B U ∧
          Rd_entry_d i B f ∧ M.mem φ B) ∧
        (∀ i, M.mem i μ → ∃ B, M.mem B U ∧ Rd_entry_d i B f ∧
          ∃ A, M.mem A U ∧ typ.denote ρ τ A ∧ ∀ ψ, M.mem ψ B → sat.denote ρ A ψ) ∧
        (∀ φ, M.mem φ T → legal.denote ρ k φ) ∧
        (∀ A, typ.denote ρ τ A → ∃ φ, M.mem φ T ∧ ¬sat.denote ρ A φ) := by
  obtainₛ C0,hC0 := ⟪μ∈C | Formula.satisfies_isCardinal_iff(μ) ∧ ω∈μ⟫ using I
  have total : ∀ μ, M.mem μ C0 → ∃ U, (cbBadSchema typ sat legal).denote ρ μ U := by
    intro μ hμ
    obtain_dep ⟨hC,hcard,homega⟩ := (hC0 μ).mp hμ
    obtain_dep ⟨U,hU⟩ := allBad μ hC ⟨hcard,homega⟩
    exact ⟨U,(cbBadSchema_read_l Z typ sat legal ρ μ U).mpr hU⟩
  obtain_dep ⟨U,hU,hcol⟩ := cb_collect_transitive_l Z (cbBadSchema typ sat legal) ρ C0 total
  refine ⟨U,hU,fun μ hμ hc => ?_⟩
  obtain_dep ⟨W,hW,hbad⟩ := hcol μ ((hC0 μ).mpr ⟨hμ,hc.1,hc.2⟩)
  obtain_dep ⟨τ,f,T,k,hτ,hf,hT,hk,inc,cover,stages,leg,bad⟩ :=
    (cbBadSchema_read_l Z typ sat legal ρ μ W).mp hbad
  have sub := fun x hx => hU W hW x hx
  exact ⟨τ,f,T,k,sub τ hτ,sub f hf,sub T hT,hk,
    fun i hi j hj hij A _ B _ eA eB => inc i hi j hj hij A B eA eB,
    fun φ hφ => by
      obtain_dep ⟨i,hi,B,hB,e,hφB⟩ := cover φ hφ
      exact ⟨i,hi,B,sub B hB,e,hφB⟩,
    fun i hi => by
      obtain_dep ⟨B,hB,e,A,hA,ht,hs⟩ := stages i hi
      exact ⟨B,sub B hB,e,A,sub A hA,ht,hs⟩,
    leg,bad⟩

#print axioms cb_bound_one_bad_l
#print axioms cb_collect_bad_family_l
end YesMetaZFC.SetTheory.Internal
