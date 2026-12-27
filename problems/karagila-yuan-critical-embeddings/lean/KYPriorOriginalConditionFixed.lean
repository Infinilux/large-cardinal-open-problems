import KYPriorHeadCondition

set_option maxHeartbeats 1200000
set_option Elab.async false

namespace KYGroundModel.PriorEastonTransport
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence
open KYGroundModel.PriorGroundUltrapower
open KYGroundModel.ActualPriorGroundCollapse
open KYGroundModel.PriorEastonStages
open KYGroundModel.PriorEastonAssembly (StageData bits)
open KYGroundModel.PriorEastonConditions (tuple Condition conditionAt realize_conditionAt)
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
variable (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "Z₁" => liftedZF M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU

private def capAt (A p β : Fin 3) : Formula 3 :=
  boundedAll A (Axioms.imp (PriorEastonConditions.activeAt p.succ 0)
    (Axioms.disj (.mem 0 β.succ) (.eq 0 β.succ)))

private theorem realize_capAt {E : Type u} (D : CodedGround E) (Z : GroundModelZF D)
    (A p β : GroundType D) :
    realize GroundMem (capAt 0 1 2) (vec3 A p β) ↔
      ∀ a : GroundType D, a.val ∈ A.val →
        (∃ t : GroundType D, ZFSet.pair a.val t.val ∈ p.val) →
        a.val ∈ β.val ∨ a = β := by
  simp only [capAt,PriorEastonConditions.activeAt,realize_boundedAll D,Axioms.realize_imp,
    Axioms.realize_disj,realize,realize_pairMemAt D Z]
  rfl

theorem condition_image (p A L R : GroundType C)
    (hp : Condition C p A Ω L (bits C M) R) :
    Condition V₁ (J p) (J A) (J Ω) (J L) (J (bits C M)) (J R) := by
  let env : Fin 6 → GroundType C := ![p,A,Ω,L,bits C M,R]
  let φ := conditionAt (0 : Fin 6) 1 2 3 4 5
  exact (realize_conditionAt V₁ (M:=Z₁) 0 1 2 3 4 5 (fun i => J (env i))).1
    ((j_elementary M AC hΩ hΩK hU φ env).2
      ((realize_conditionAt C (M:=M) 0 1 2 3 4 5 env).2 hp))

/-- The image of a genuine prior condition is literally low: choose
its Easton support bound at κ in the prior ground and transfer that
same capped-support sentence. The bound is fixed below κ. -/
theorem original_condition_image_low (hK : Regular C K)
    {A L R : GroundType C} (hS : StageData C Ω K A L R)
    (p : GroundType C) (hp : Condition C p A Ω L (bits C M) R) :
    headRestriction K.val (J p).val = (J p).val := by
  have hκR : K.val ∈ R.val := (hS.cutoff K).2 ⟨.inr rfl,.inr hΩK,hK⟩
  obtain ⟨β,hβ,hcap⟩ := hp.support K hκR
  have hc (a : GroundType C) (ha : a.val ∈ A.val)
      (hact : ∃ t : GroundType C, ZFSet.pair a.val t.val ∈ p.val) :
      a.val ∈ β.val ∨ a = β :=
    hcap a ha ((hS.active a).1 ha).1 hact
  have ht := (j_elementary M AC hΩ hΩK hU (capAt 0 1 2) (vec3 A p β)).2
    ((realize_capAt C M A p β).2 hc)
  have htCap := (realize_capAt V₁ Z₁ (J A) (J p) (J β)).1
    (by simpa only [map_vec3] using ht)
  have hfp : (J β).val = β.val := relativeJ_fixes_below AC hΩ hΩK hU hK.1.1 β hβ
  have hp' := condition_image M AC hΩ hΩK hU p A L R hp
  ext z
  rw [mem_headRestriction]
  refine ⟨And.left,fun hz => ?_⟩
  let zt : GroundType V₁ := ⟨z,(V₁).transitive hz (J p).property⟩
  obtain ⟨a,n,i,d,b,hz',ha,_,_⟩ := hp'.valid zt hz
  let tail := ZFSet.pair n.val (ZFSet.pair i.val (ZFSet.pair d.val b.val))
  change z = ZFSet.pair a.val tail at hz'
  have hpair : ZFSet.pair a.val tail ∈ (J p).val := hz' ▸ hz
  have htail := (pair_components_ground V₁ (J p).property hpair).2
  have hact : ∃ t : GroundType V₁, ZFSet.pair a.val t.val ∈ (J p).val :=
    ⟨⟨tail,htail⟩,hpair⟩
  have haK : a.val ∈ K.val := by
    rcases htCap a ha hact with h | h
    · have haβ : a.val ∈ β.val := hfp ▸ h
      exact hK.1.1.isTransitive.mem_trans haβ hβ
    · have e : a.val = (J β).val := congrArg Subtype.val h
      exact (e.trans hfp).symm ▸ hβ
  exact ⟨hz,a.val,tail,haK,hz'⟩

/-- The actual source condition is fixed literally by the prior measure
embedding, by the transferred δ=κ cap and pointwise-fixed typed tuples,
not by assuming every ambient lower-rank set lies in the ground. -/
theorem original_condition_code_fixed (hK : Regular C K)
    {A L R : GroundType C} (hS : StageData C Ω K A L R)
    (p : GroundType C) (hp : Condition C p A Ω L (bits C M) R) : (J p).val = p.val := by
  have hOrd := hK.1.1
  have hp' := condition_image M AC hΩ hΩK hU p A L R hp
  have hLow := original_condition_image_low M AC hΩ hΩK hU hK hS p hp
  have hBound := headRestriction_subset_bound M AC hΩ hΩK hU hOrd hS (J p) hp'
  rw [hLow] at hBound
  have hSrc : p.val ⊆ (headTupleBound (K:=K) (Ω:=Ω) M A).val := by
    intro z hz
    obtain ⟨a,n,i,d,b,he,ha,hn,hb,α,hα,hi,hd⟩ := hp.valid ⟨z,C.transitive hz p.property⟩ hz
    have hαK := ((hS.successor a α).1 hα).2.1
    change z = tuple a.val n.val i.val d.val b.val at he
    rw [he]
    exact ZFSet.pair_mem_prod.2 ⟨ha,ZFSet.pair_mem_prod.2 ⟨hn,ZFSet.pair_mem_prod.2
      ⟨hOrd.isTransitive.mem_trans hi hαK,ZFSet.pair_mem_prod.2
        ⟨hOrd.isTransitive.mem_trans hd hαK,hb⟩⟩⟩⟩
  ext z
  constructor
  · intro hz
    have hzB := hBound hz
    let a : GroundType C := ⟨z,C.transitive hzB (headTupleBound (K:=K) (Ω:=Ω) M A).property⟩
    have hj : (J a).val = z := headTupleBound_pointwise M AC hΩ hΩK hU hOrd hS a hzB
    exact (j_mem_j M AC hΩ hΩK hU a p).1 (hj.symm ▸ hz)
  · intro hz
    let a : GroundType C := ⟨z,C.transitive hz p.property⟩
    have hj : (J a).val = z := headTupleBound_pointwise M AC hΩ hΩK hU hOrd hS a (hSrc hz)
    exact hj ▸ (j_mem_j M AC hΩ hΩK hU a p).2 hz

#print axioms original_condition_image_low
#print axioms original_condition_code_fixed

end KYGroundModel.PriorEastonTransport
