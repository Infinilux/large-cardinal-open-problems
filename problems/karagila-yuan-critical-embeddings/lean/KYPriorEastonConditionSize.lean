import KYPriorEastonSmallStratum
import KYGroundAtomicDefinability

set_option maxHeartbeats 900000
set_option Elab.async false

/-! The exact native condition pool has an actual prior-owned injection
into K, by a genuine bounded stratum table, internal Choice inside the
actual power of Q×K, and the two checked uses of native square coding. -/
namespace KYGroundModel.PriorEastonSize
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.PriorEastonStages
open KYGroundModel.PriorEastonConditions
open KYGroundModel.PriorEastonAssembly (StageData bits)
open KYGroundModel.PriorInternalInjection
open KYGroundModel.PriorHighFamily (UnionRows choose_actual_injections union_injection_product injection_shrink_domain)
open KYGroundModel.GroundRelationRecursion (subsetsAt realize_subsetsAt)
open KYGroundModel.GroundAtomic (prodAt realize_prodAt)
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.WBaseClosure (modelSep)
open KYFinalRank (ωSet)
universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
local notation "T" => GroundType C

def scopeAt {n : ℕ} (U γ : Fin n) : Formula n :=
  .ex (.ex (.ex ((prodAt 2 (up3 γ) (up3 γ)).and
    ((prodAt 1 (up3 γ) 2).and ((prodAt 0 (up3 γ) 1).and (prodAt (up3 U) (up3 γ) 0))))))

include M in
theorem realize_scopeAt {n : ℕ} (U γ : Fin n) (env : Fin n → T) :
    realize GroundMem (scopeAt U γ) env ↔ (env U).val=tupleScope (env γ).val := by
  simp only [scopeAt,realize,realize_prodAt C M,up3]
  change (∃ P₂ P₃ P₄ : T, P₂.val=ZFSet.prod (env γ).val (env γ).val ∧
    P₃.val=ZFSet.prod (env γ).val P₂.val ∧ P₄.val=ZFSet.prod (env γ).val P₃.val ∧
    (env U).val=ZFSet.prod (env γ).val P₄.val) ↔ _
  constructor
  · rintro ⟨P₂,P₃,P₄,h₂,h₃,h₄,h⟩
    simpa only [h₂,h₃,h₄,tupleScope] using h
  · intro h
    let a := productGround M (env γ) (env γ)
    let b := productGround M (env γ) a
    let c := productGround M (env γ) b
    exact ⟨a,b,c,rfl,rfl,rfl,h⟩

def qsAt {n : ℕ} (E Q γ : Fin n) : Formula n :=
  .ex ((scopeAt 0 γ.succ).and (Axioms.all (Axioms.equiv (.mem 0 E.succ.succ)
    ((Formula.mem 0 Q.succ.succ).and (subsetsAt 0 1)))))

def ExactStratum (Q γ E : T) : Prop :=
  ∀ p : T, p.val∈E.val ↔ p.val∈Q.val ∧ p.val⊆tupleScope γ.val

include M in
theorem realize_qsAt {n : ℕ} (E Q γ : Fin n) (env : Fin n → T) :
    realize GroundMem (qsAt E Q γ) env ↔ ExactStratum (env Q) (env γ) (env E) := by
  simp only [qsAt,realize,realize_scopeAt (M:=M),Axioms.realize_all,Axioms.realize_equiv,realize_subsetsAt C]
  change (∃ U : T, U.val=tupleScope (env γ).val ∧
    ∀ p : T, p.val∈(env E).val ↔ p.val∈(env Q).val ∧ p.val⊆U.val) ↔ _
  constructor
  · rintro ⟨U,hU,hE⟩
    simpa only [ExactStratum,hU] using hE
  · exact fun h => ⟨scopeGround M (env γ),rfl,h⟩

def stratumRowF : Formula 2 := .ex (.ex ((pairAt 2 1 0).and (qsAt 0 3 1)))

include M in
theorem realize_stratumRowF (z Q γ E : T) (hz : z.val=ZFSet.pair γ.val E.val) :
    realize GroundMem stratumRowF (extend z (fun _ => Q)) ↔ ExactStratum Q γ E := by
  simp only [stratumRowF,realize,ground_realize_pairAt C M,realize_qsAt (M:=M)]
  change (∃ g D : T, z.val=ZFSet.pair g.val D.val ∧ ExactStratum Q g D) ↔ _
  constructor
  · rintro ⟨g,D,he,hD⟩
    obtain ⟨h₁,h₂⟩ := ZFSet.pair_inj.1 (he.symm.trans hz)
    rwa [show g=γ from Subtype.ext h₁,show D=E from Subtype.ext h₂] at hD
  · exact fun h => ⟨γ,E,hz,h⟩

include M in
theorem actual_strata_table (K Q : T) :
    ∃ B F : T, GraphFunction F.val K.val B.val ∧
      ∀ γ E : T, ZFSet.pair γ.val E.val∈F.val ↔ γ.val∈K.val ∧ ExactStratum Q γ E := by
  obtain ⟨Braw,hBraw,hB⟩ := internal_power_ground C M Q.property
  let B : T := ⟨Braw,hBraw⟩
  let A := productGround M K B
  obtain ⟨F,hF⟩ := modelSep (n:=1) C M stratumRowF (fun _ => Q) A
  have sub {z : ZFSet.{u}} (hz : z∈F.val) : z∈A.val := ((hF ⟨z,C.transitive hz F.property⟩).1 hz).1
  have intoB (γ E : T) (hE : ExactStratum Q γ E) : E.val∈B.val :=
    (hB E.val).2 ⟨E.property,fun z hz => ((hE ⟨z,C.transitive hz E.property⟩).1 hz).1⟩
  have read (γ E : T) :
      ZFSet.pair γ.val E.val∈F.val ↔ γ.val∈K.val ∧ ExactStratum Q γ E := by
    constructor
    · intro he
      let z : T := ⟨_,C.transitive he F.property⟩
      exact ⟨(ZFSet.pair_mem_prod.1 (sub he)).1,
        (realize_stratumRowF M z Q γ E rfl).1 ((hF z).1 he).2⟩
    · rintro ⟨hγ,hE⟩
      have hz : ZFSet.pair γ.val E.val∈A.val := ZFSet.pair_mem_prod.2 ⟨hγ,intoB γ E hE⟩
      let z : T := ⟨_,C.transitive hz A.property⟩
      exact (hF z).2 ⟨hz,(realize_stratumRowF M z Q γ E rfl).2 hE⟩
  refine ⟨B,F,⟨?_,fun z hz => ZFSet.mem_prod.1 (sub hz),?_⟩,read⟩
  · intro x hx
    let γ : T := ⟨x,C.transitive hx K.property⟩
    obtain ⟨E,hE⟩ := exists_scope_stratum M Q γ
    exact ⟨E.val,intoB γ E hE,(read γ E).2 ⟨hx,hE⟩⟩
  · intro x y z h₁ h₂
    obtain ⟨hx,hy⟩ := ZFSet.pair_mem_prod.1 (sub h₁)
    have hz := (ZFSet.pair_mem_prod.1 (sub h₂)).2
    let γ : T := ⟨x,C.transitive hx K.property⟩
    let E : T := ⟨y,C.transitive hy B.property⟩
    let E' : T := ⟨z,C.transitive hz B.property⟩
    have hE := ((read γ E).1 h₁).2
    have hE' := ((read γ E').1 h₂).2
    exact congrArg Subtype.val
      (PriorEastonTransport.exact_set_unique C (fun q => (hE q).trans (hE' q).symm))

include M in
theorem larger_infinite_cardinal {Ω K γ : T} (hK : Inaccessible C Ω K) (hγ : γ.val∈K.val) :
    ∃ δ : T, δ.val∈K.val ∧ Ω.val∈δ.val ∧ γ.val∈δ.val ∧ Cardinal C δ := by
  have hKo := hK.2.1.1.1
  have hΩo := hKo.mem hK.1
  have hγo := hKo.mem hγ
  obtain ⟨b,hb,hΩb,hγb⟩ : ∃ b : T, b.val∈K.val ∧
      (Ω.val∈b.val ∨ Ω=b) ∧ (γ.val∈b.val ∨ γ=b) := by
    rcases ZFSet.IsOrdinal.mem_trichotomous hΩo hγo with h|h|h
    · exact ⟨γ,hγ,Or.inl h,Or.inr rfl⟩
    · exact ⟨γ,hγ,Or.inr (Subtype.ext h),Or.inr rfl⟩
    · exact ⟨Ω,hK.1,Or.inr rfl,Or.inl h⟩
  obtain ⟨δ,hδ,_⟩ := successor_below C M K b hKo hK.2.2 hb (hKo.mem hb)
  have carry (x : T) (hx : x.val∈b.val ∨ x=b) : x.val∈δ.val :=
    hx.elim (fun h => hδ.2.1.1.isTransitive.mem_trans h hδ.2.2.1) (fun e => e.symm ▸ hδ.2.2.1)
  exact ⟨δ,hδ.1,carry Ω hΩb,carry γ hγb,hδ.2.1⟩

include M in
/-- The literal prior-owned condition-size injection required by the
native GCH dense enumeration. All uses of powers, choice and product
coding occur inside the same transitive ground. -/
theorem actual_prior_easton_conditions_inject (AC : GroundWellOrdering C)
    {Ω K A L R Q : T} (hΩ : Ω.val=ωSet) (hK : Inaccessible C Ω K)
    (hS : StageData C Ω K A L R)
    (hQ : ∀ p : T, p.val∈Q.val ↔ Condition C p A Ω L (bits C M) R) :
    ∃ I : T, Injection C I Q K := by
  obtain ⟨B,F,hF,hRead⟩ := actual_strata_table M K Q
  have localSize (γ E : T) (hγ : γ.val∈K.val) (he : ExactStratum Q γ E) :
      ∃ I : T, Injection C I E K := by
    obtain ⟨δ,hδ,hΩδ,hγδ,hδc⟩ := larger_infinite_cardinal M hK hγ
    obtain ⟨D,hD⟩ := exists_scope_stratum M Q δ
    have hED : E.val⊆D.val := by
      intro p hp
      let p' : T := ⟨p,C.transitive hp E.property⟩
      obtain ⟨hpQ,hpScope⟩ := (he p').1 hp
      exact (hD p').2 ⟨hpQ,fun z hz => scope_mono (fun _ h => hδc.1.isTransitive.mem_trans h hγδ) (hpScope hz)⟩
    obtain ⟨β,J,hβ,hJ⟩ := small_stratum M hΩ hK hδ hΩδ hδc (fun p hp => ((hD p).1 hp).2)
    obtain ⟨I,hI⟩ := injection_shrink_domain C M hED hJ
    exact ⟨I,injection_enlarge_codomain C hI (fun _ h => hK.2.1.1.1.isTransitive.mem_trans h hβ)⟩
  obtain ⟨S,hSel⟩ := choose_actual_injections C M AC hF (by
    intro γ E hγ _ h
    exact localSize γ E hγ ((hRead γ E).1 h).2)
  have unionExact (z : ZFSet.{u}) : z∈Q.val ↔ UnionRows C K F B z := by
    constructor
    · intro hz
      let p : T := ⟨z,C.transitive hz Q.property⟩
      obtain ⟨γ,hγ,_,_,hScope⟩ := native_condition_bounded_scope M hΩ hK hS ((hQ p).1 hz)
      obtain ⟨E',hE',he⟩ := hF.total γ.val hγ
      let E : T := ⟨E',C.transitive hE' B.property⟩
      exact ⟨γ,E,hγ,hE',he,(((hRead γ E).1 he).2 p).2 ⟨hz,hScope⟩⟩
    · rintro ⟨γ,E,_,_,he,hz⟩
      let z' : T := ⟨z,C.transitive hz E.property⟩
      exact ((((hRead γ E).1 he).2 z').1 hz).1
  obtain ⟨G,hG⟩ := union_injection_product C M hK.2.1.1.1 hF hSel unionExact
  obtain ⟨sq,hsq⟩ := PriorOrdinalSquare.infinite_initial_square M Ω hΩ K hK.2.1.1
    (fun _ hz => hK.2.1.1.1.isTransitive.mem_trans hz hK.1)
  exact injection_compose C M hG hsq

#print axioms actual_strata_table
#print axioms actual_prior_easton_conditions_inject

end KYGroundModel.PriorEastonSize
