import KYPriorFunctionSpaceCover
import KYPriorSequenceCover
import KYPriorEastonStages
import KYActualPriorFactor

/-! The literal prior-owned function space K → P(Q) covers every
actual normalized dense subset of the lifted high tail. This is the
model-correct counting domain before internal cardinal arithmetic. -/
namespace KYGroundModel.PriorDenseCandidates

open Set
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open ActualPriorGroundCollapse
open PriorGroundUltrapower (GroundWellOrdering)
open PriorEastonTransport
open PriorEastonStages (InternalPower internalPowerAt realize_internalPowerAt)
open UltrapowerSentence (NormalOn boundedAll boundedEx realize_boundedAll realize_boundedEx)
open GroundRelationRecursion (subsetsAt realize_subsetsAt)
open CriticalSentenceParts (GraphFunction)
open WBaseClosure (modelSep)
open scoped Classical

universe u
variable {P : Type u} {C : CodedGround P}

/-- Exact dense subset for the native stronger-than reverse inclusion. -/
def DenseSubset (R E : GroundType C) : Prop :=
  E.val ⊆ R.val ∧ ∀ q : GroundType C, q.val ∈ R.val →
    ∃ p : GroundType C, p.val ∈ R.val ∧ p.val ∈ E.val ∧ q.val ⊆ p.val

def denseSubsetAt {n : ℕ} (R E : Fin n) : Formula n :=
  (subsetsAt E R).and (boundedAll R
    (boundedEx R.succ ((Formula.mem 0 E.succ.succ).and (subsetsAt 1 0))))

theorem realize_denseSubsetAt {n : ℕ} (R E : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (denseSubsetAt R E) ρ ↔ DenseSubset (ρ R) (ρ E) := by
  simp only [denseSubsetAt,DenseSubset,realize,realize_boundedAll C,realize_boundedEx C,
    realize_subsetsAt C]
  rfl

/-- The dense family is a literal set of the actual target, obtained
by one Separation on its own internal power set of the tail. -/
theorem denseSubsetPool (M : GroundModelZF C) (R : GroundType C) :
    ∃ D : GroundType C, ∀ E : GroundType C, E.val ∈ D.val ↔ DenseSubset R E := by
  obtain ⟨pow,hpow,hp⟩ := internal_power_ground C M R.property
  let S : GroundType C := ⟨pow,hpow⟩
  obtain ⟨D,hD⟩ := modelSep (n:=1) C M (denseSubsetAt 1 0) (fun _ => R) S
  refine ⟨D,fun E => ?_⟩
  have hPre : E.val ∈ S.val ↔ E.val ⊆ R.val := (hp E.val).trans (and_iff_right E.property)
  exact (hD E).trans ((hPre.and (realize_denseSubsetAt 1 0
    (extend E (fun _ => R)))).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩)

/-- A ground-owned dense trace can be normalized to an exact subset
of the tail, without assuming arbitrary subsets of the tail. -/
theorem normalize_dense_trace (M : GroundModelZF C) (R E : GroundType C)
    (dense : ∀ q : GroundType C, q.val ∈ R.val →
      ∃ p : GroundType C, p.val ∈ R.val ∧ p.val ∈ E.val ∧ q.val ⊆ p.val) :
    ∃ E' : GroundType C, DenseSubset R E' ∧
      ∀ q : GroundType C, q.val ∈ R.val → (q.val ∈ E'.val ↔ q.val ∈ E.val) := by
  obtain ⟨E',hE'⟩ := modelSep (n:=1) C M (.mem 0 1) (fun _ => E) R
  have exact (q : GroundType C) : q.val ∈ E'.val ↔ q.val ∈ R.val ∧ q.val ∈ E.val := hE' q
  refine ⟨E',⟨?_,?_⟩,fun q hq => (exact q).trans (and_iff_right hq)⟩
  · intro x hx
    exact ((exact ⟨x,C.transitive hx E'.property⟩).mp hx).1
  · intro q hq
    obtain ⟨p,hp,he,hqp⟩ := dense q hq
    exact ⟨p,hp,(exact p).mpr ⟨hp,he⟩,hqp⟩

/-- Ground-coded composition preserves exact graphs and surjectivity. -/
theorem compose_surjective_graphs (M : GroundModelZF C) (A B D F G : GroundType C)
    (hF : GraphFunction F.val A.val B.val) (hG : GraphFunction G.val B.val D.val)
    (surjF : ∀ y ∈ B.val, ∃ x ∈ A.val, ZFSet.pair x y ∈ F.val)
    (surjG : ∀ y ∈ D.val, ∃ x ∈ B.val, ZFSet.pair x y ∈ G.val) :
    ∃ H : GroundType C, GraphFunction H.val A.val D.val ∧
      ∀ y ∈ D.val, ∃ x ∈ A.val, ZFSet.pair x y ∈ H.val := by
  obtain ⟨H,hH⟩ := ground_graphJoin C M A D F G false
  have hExact (z : ZFSet.{u}) : z ∈ H.val ↔
      ∃ x ∈ A.val, ∃ y ∈ D.val, z = ZFSet.pair x y ∧
        ∃ b : ZFSet.{u}, ZFSet.pair x b ∈ F.val ∧ ZFSet.pair b y ∈ G.val := by
    simpa only [Bool.false_eq_true,ite_false] using hH z
  refine ⟨H,⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨b,hb,hxb⟩ := hF.total x hx
    obtain ⟨y,hy,hby⟩ := hG.total b hb
    exact ⟨y,hy,(hExact _).mpr ⟨x,hx,y,hy,rfl,b,hxb,hby⟩⟩
  · intro p hp
    obtain ⟨x,hx,y,hy,he,_,_,_⟩ := (hExact p).mp hp
    exact ⟨x,hx,y,hy,he⟩
  · intro x y z hy hz
    obtain ⟨x₁,_,y₁,_,h₁,b,hb,hyb⟩ := (hExact _).mp hy
    obtain ⟨x₂,_,z₁,_,h₂,c,hc,hzc⟩ := (hExact _).mp hz
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 h₁
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 h₂
    have he := hF.single x b c hb hc
    exact hG.single b y z hyb (he.symm ▸ hzc)
  · intro y hy
    obtain ⟨b,hb,hby⟩ := surjG y hy
    obtain ⟨x,hx,hxb⟩ := surjF b hb
    exact ⟨x,hx,(hExact _).mpr ⟨x,hx,y,hy,rfl,b,hxb,hby⟩⟩

/-- The retraction to a nonempty prior-owned subset is itself a
prior-owned graph, by first-order Separation. -/
def retractPairF : Formula 3 :=
  .ex <| .ex <| (pairAt 2 1 0).and <|
    Axioms.disj ((Formula.mem 1 3).and (.eq 0 1)) ((Formula.not (.mem 1 3)).and (.eq 0 4))

theorem realize_retractPairF (M : GroundModelZF C) (p D default x y : GroundType C)
    (hp : p.val = ZFSet.pair x.val y.val) :
    realize GroundMem retractPairF (vec3 p D default) ↔
      (x.val ∈ D.val ∧ y = x) ∨ (x.val ∉ D.val ∧ y = default) := by
  simp only [retractPairF,realize,ground_realize_pairAt C M,Axioms.realize_disj]
  change (∃ a b : GroundType C, p.val = ZFSet.pair a.val b.val ∧
    ((a.val ∈ D.val ∧ b = a) ∨ (a.val ∉ D.val ∧ b = default))) ↔ _
  constructor
  · rintro ⟨a,b,he,h⟩
    obtain ⟨ea,eb⟩ := ZFSet.pair_inj.1 (hp.symm.trans he)
    exact (show a=x from Subtype.ext ea.symm) ▸ (show b=y from Subtype.ext eb.symm) ▸ h
  · intro h
    exact ⟨x,y,hp,h⟩

theorem owned_retraction (M : GroundModelZF C) (A D default : GroundType C)
    (sub : D.val ⊆ A.val) (hDefault : default.val ∈ D.val) :
    ∃ F : GroundType C, GraphFunction F.val A.val D.val ∧
      ∀ y ∈ D.val, ∃ x ∈ A.val, ZFSet.pair x y ∈ F.val := by
  let bound : GroundType C := ⟨ZFSet.prod A.val D.val,prod_ground C M A.property D.property⟩
  obtain ⟨F,hF⟩ := modelSep (n:=2) C M retractPairF (vec2 D default) bound
  have spec (x y : GroundType C) :
      ZFSet.pair x.val y.val ∈ F.val ↔ (x.val ∈ A.val ∧ y.val ∈ D.val) ∧
        ((x.val ∈ D.val ∧ y=x) ∨ (x.val ∉ D.val ∧ y=default)) := by
    let p : GroundType C := ⟨_,rawPair_ground C M x.property y.property⟩
    exact (hF p).trans (ZFSet.pair_mem_prod.and (realize_retractPairF M p D default x y rfl))
  refine ⟨F,⟨?_,?_ ,?_⟩,?_⟩
  · intro x hx
    let x' : GroundType C := ⟨x,C.transitive hx A.property⟩
    by_cases h : x ∈ D.val
    · exact ⟨x,h,(spec x' x').mpr ⟨⟨hx,h⟩,.inl ⟨h,rfl⟩⟩⟩
    · exact ⟨default.val,hDefault,(spec x' default).mpr ⟨⟨hx,hDefault⟩,.inr ⟨h,rfl⟩⟩⟩
  · intro p hp
    exact ZFSet.mem_prod.mp ((hF ⟨p,C.transitive hp F.property⟩).mp hp).1
  · intro x y z hy hz
    have hxy := pair_components_ground C F.property hy
    have hxz := pair_components_ground C F.property hz
    let x' : GroundType C := ⟨x,hxy.1⟩
    let y' : GroundType C := ⟨y,hxy.2⟩
    let z' : GroundType C := ⟨z,hxz.2⟩
    rcases ((spec x' y').mp hy).2 with ⟨h,e⟩|⟨h,e⟩ <;>
      rcases ((spec x' z').mp hz).2 with ⟨h',e'⟩|⟨h',e'⟩
    · exact congrArg Subtype.val (e.trans e'.symm)
    · exact (h' h).elim
    · exact (h h').elim
    · exact congrArg Subtype.val (e.trans e'.symm)
  · intro y hy
    let y' : GroundType C := ⟨y,C.transitive hy D.property⟩
    exact ⟨y,sub hy,(spec y' y').mpr ⟨⟨sub hy,hy⟩,.inl ⟨hy,rfl⟩⟩⟩

section Actual
variable (M : GroundModelZF C) {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
    (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "Z₁" => liftedZF M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU

set_option maxHeartbeats 1200000 in
/-- There is an exact prior-owned surjection from the internal function
space K → P(Q) onto all exact lifted dense subsets of the actual tail R.
The tail itself is the default value for non-dense image subsets, so
the domain is the whole actual function space. -/
theorem prior_function_space_surjects_tail_dense
    (Q : GroundType C) (R : GroundType V₁) (hR : R.val ⊆ ((J) Q).val) :
    ∃ B E F : GroundType C, ∃ D : GroundType V₁,
      InternalPower C Q B ∧
      (∀ f : GroundType C, f.val ∈ E.val ↔ GraphFunction f.val K.val B.val) ∧
      (∀ d : GroundType V₁, d.val ∈ D.val ↔ DenseSubset R d) ∧
      GraphFunction F.val E.val D.val ∧
      ∀ y ∈ D.val, ∃ x ∈ E.val, ZFSet.pair x y ∈ F.val := by
  obtain ⟨pow,hp,hPow⟩ := internal_power_ground C M Q.property
  let B : GroundType C := ⟨pow,hp⟩
  have exactB : InternalPower C Q B :=
    fun a => (hPow a.val).trans (and_iff_right a.property)
  have exactJB : InternalPower V₁ ((J) Q) ((J) B) :=
    (realize_internalPowerAt V₁ 0 1 (fun i => (J) (vec2 Q B i))).mp
      ((j_elementary M AC hΩ hΩK hU (internalPowerAt 0 1) (vec2 Q B)).mpr
        ((realize_internalPowerAt C 0 1 (vec2 Q B)).mpr exactB))
  let d : GroundType C := ⟨∅,empty_ground C M⟩
  have hd : d.val ∈ B.val := (exactB d).mpr (fun _ hx => (ZFSet.notMem_empty _ hx).elim)
  obtain ⟨E,F,hE,hF,sF,_⟩ := prior_function_space_surjects_image (M:=M) AC hΩ hΩK hU B d hd
  obtain ⟨D,hD⟩ := denseSubsetPool (C:=V₁) Z₁ R
  have sub := lifted_ground_subset_prior (M:=M) AC hΩ hΩK hU
  let D' : GroundType C := ⟨D.val,sub D.property⟩
  let B' : GroundType C := ⟨((J) B).val,sub ((J) B).property⟩
  let R' : GroundType C := ⟨R.val,sub R.property⟩
  have DD : D'.val ⊆ B'.val := by
    intro x hx
    let x' : GroundType V₁ := ⟨x,(V₁).transitive hx D.property⟩
    exact (exactJB x').mpr (((hD x').mp hx).1.trans hR)
  have default : R'.val ∈ D'.val := (hD R).mpr
    ⟨fun _ h => h,fun q hq => ⟨q,hq,hq,fun _ h => h⟩⟩
  obtain ⟨G,hG,sG⟩ := owned_retraction M B' D' R' DD default
  obtain ⟨H,hH,sH⟩ := compose_surjective_graphs M E B' D' F G hF hG sF sG
  exact ⟨B,E,H,D,exactB,hE,hD,hH,sH⟩

/-- The exact prior-owned cover of the native high tail's entire
lifted dense-subset family. No abstract tail set is substituted. -/
theorem actual_prior_high_dense_cover (Q : GroundType C) (hK : K.val.IsOrdinal) :
    let R := actualHighPool M AC hΩ hΩK hU hK Q
    ∃ B E F : GroundType C, ∃ D : GroundType V₁,
      InternalPower C Q B ∧
      (∀ f : GroundType C, f.val ∈ E.val ↔ GraphFunction f.val K.val B.val) ∧
      (∀ d : GroundType V₁, d.val ∈ D.val ↔ DenseSubset R d) ∧
      GraphFunction F.val E.val D.val ∧
      ∀ y ∈ D.val, ∃ x ∈ E.val, ZFSet.pair x y ∈ F.val := by
  let R := actualHighPool M AC hΩ hΩK hU hK Q
  have hR : R.val ⊆ ((J) Q).val := fun x hx =>
    ((actualHighPool_spec M AC hΩ hΩK hU hK Q x).mp hx).1
  exact prior_function_space_surjects_tail_dense M AC hΩ hΩK hU Q R hR

end Actual

#print axioms denseSubsetPool
#print axioms normalize_dense_trace
#print axioms compose_surjective_graphs
#print axioms prior_function_space_surjects_tail_dense
#print axioms actual_prior_high_dense_cover
end KYGroundModel.PriorDenseCandidates
