import KYPriorOriginalConditionFixed
import KYPriorConditionAlgebra
import KYPriorEastonForcingCodes

set_option maxHeartbeats 1600000
set_option Elab.async false

namespace KYGroundModel.PriorEastonTransport
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYGroundModel.PriorGroundUltrapower
open KYGroundModel.ActualPriorGroundCollapse
open KYGroundModel.PriorEastonStages
open KYGroundModel.PriorEastonAssembly (StageData bits)
open KYGroundModel.PriorEastonConditions (tuple Condition activeCode conditionUnion condition_of_subset separated_union_condition)
open KYGroundModel.PriorEastonForcingCodes (Typed code code_mem code_surjective code_injective le_iff_code)
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
variable (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "Z₁" => liftedZF M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU

def HighOnly (κ p : ZFSet.{u}) : Prop :=
  ∀ z ∈ p, ∃ a t, κ ∈ a ∧ z = ZFSet.pair a t

def LowOnly (κ p : ZFSet.{u}) : Prop :=
  ∀ z ∈ p, ∃ a t, a ∈ κ ∧ z = ZFSet.pair a t

noncomputable def highRestriction (κ p : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ a t, κ ∈ a ∧ z = ZFSet.pair a t) p

theorem mem_highRestriction {κ p z : ZFSet.{u}} :
    z ∈ highRestriction κ p ↔ z ∈ p ∧ ∃ a t, κ ∈ a ∧ z = ZFSet.pair a t :=
  ZFSet.mem_sep

private def highEntryF : Formula 2 := .ex (.ex ((Formula.mem 3 1).and (pairAt 2 1 0)))

theorem realize_highEntryF {E : Type u} (D : CodedGround E) (Z : GroundModelZF D)
    (κ p z : GroundType D) (hz : z.val ∈ p.val) :
    (∃ a t, κ.val ∈ a ∧ z.val = ZFSet.pair a t) ↔
      realize GroundMem highEntryF (extend z (extend κ emptyEnv)) := by
  simp only [highEntryF,realize,ground_realize_pairAt D Z]
  change (∃ a t, κ.val ∈ a ∧ z.val = ZFSet.pair a t) ↔
    ∃ a t : GroundType D, κ.val ∈ a.val ∧ z.val = ZFSet.pair a.val t.val
  constructor
  · rintro ⟨a,t,ha,he⟩
    have hg := pair_components_ground D p.property (he ▸ hz)
    exact ⟨⟨a,hg.1⟩,⟨t,hg.2⟩,ha,he⟩
  · rintro ⟨a,t,ha,he⟩
    exact ⟨a.val,t.val,ha,he⟩

theorem highRestriction_ground {E : Type u} (D : CodedGround E) (Z : GroundModelZF D)
    (κ p : GroundType D) : highRestriction κ.val p.val ∈ D.ground :=
  sep_ground_of_definable D Z p.property
    ⟨1,highEntryF,extend κ emptyEnv,fun z hz => realize_highEntryF D Z κ p z hz⟩

def highOnlyF : Formula 2 :=
  UltrapowerSentence.boundedAll 0 (highEntryF.rename (vec2 0 2))

private theorem realize_highOnlyF {E : Type u} (D : CodedGround E) (Z : GroundModelZF D)
    (κ p : GroundType D) : realize GroundMem highOnlyF (vec2 p κ) ↔ HighOnly κ.val p.val := by
  rw [highOnlyF,UltrapowerSentence.realize_boundedAll D]
  have e (t : GroundType D) :
      (fun i => extend t (vec2 p κ) (vec2 0 2 i)) = extend t (extend κ emptyEnv) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases rfl (fun k => Fin.elim0 k) j
  constructor
  · intro h z hz
    let t : GroundType D := ⟨z,D.transitive hz p.property⟩
    have hr := h t hz
    rw [realize_rename,e t] at hr
    exact (realize_highEntryF D Z κ p t hz).2 hr
  · intro h z hz
    rw [realize_rename,e z]
    exact (realize_highEntryF D Z κ p z hz).1 (h z.val hz)

theorem highPool_ground {E : Type u} (D : CodedGround E) (Z : GroundModelZF D)
    (κ Q : GroundType D) : ZFSet.sep (HighOnly κ.val) Q.val ∈ D.ground :=
  sep_ground_of_definable D Z Q.property
    ⟨1,highOnlyF,extend κ emptyEnv,fun z _ => (realize_highOnlyF D Z κ z).symm⟩

noncomputable def actualHighPool (hK : K.val.IsOrdinal) (Q : GroundType C) : GroundType V₁ :=
  ⟨ZFSet.sep (HighOnly K.val) (J Q).val,
    highPool_ground V₁ Z₁ (literalIndexInTarget M AC hΩ hΩK hU hK) (J Q)⟩

theorem actualHighPool_spec (hK : K.val.IsOrdinal) (Q : GroundType C) (z : ZFSet.{u}) :
    z ∈ (actualHighPool M AC hΩ hΩK hU hK Q).val ↔ z ∈ (J Q).val ∧ HighOnly K.val z := by
  change z ∈ ZFSet.sep (HighOnly K.val) (J Q).val ↔ _
  exact ZFSet.mem_sep

private theorem low_high_disjoint {κ p q : ZFSet.{u}}
    (hp : LowOnly κ p) (hq : HighOnly κ q) {z : ZFSet.{u}} :
    z ∈ p → z ∉ q := by
  intro hz hz'
  obtain ⟨a,t,ha,he⟩ := hp z hz
  obtain ⟨b,s,hb,he'⟩ := hq z hz'
  have e := (ZFSet.pair_inj.1 (he.symm.trans he')).1
  exact ZFSet.mem_asymm ha (e.symm ▸ hb)

theorem headRestriction_union_of_low_high {κ p q : ZFSet.{u}}
    (hp : LowOnly κ p) (hq : HighOnly κ q) :
    headRestriction κ (p ∪ q) = p := by
  ext z
  rw [mem_headRestriction,ZFSet.mem_union]
  constructor
  · rintro ⟨(hz|hz),hcut⟩
    · exact hz
    · exact (low_high_disjoint (p:=({z} : ZFSet.{u}))
        (fun u hu => (ZFSet.mem_singleton.1 hu).symm ▸ hcut) hq (ZFSet.mem_singleton.2 rfl) hz).elim
  · exact fun hz => ⟨.inl hz,hp _ hz⟩

theorem highRestriction_union_of_low_high {κ p q : ZFSet.{u}}
    (hp : LowOnly κ p) (hq : HighOnly κ q) :
    highRestriction κ (p ∪ q) = q := by
  ext z
  rw [mem_highRestriction,ZFSet.mem_union]
  constructor
  · rintro ⟨(hz|hz),hcut⟩
    · exact (low_high_disjoint (q:=({z} : ZFSet.{u})) hp
        (fun u hu => (ZFSet.mem_singleton.1 hu).symm ▸ hcut) hz (ZFSet.mem_singleton.2 rfl)).elim
    · exact hz
  · exact fun hz => ⟨.inr hz,hq _ hz⟩

theorem exact_condition_cut_union (hK : K.val.IsOrdinal)
    {A L R : GroundType C} (hS : StageData C Ω K A L R)
    (p : GroundType V₁) (hp : Condition V₁ p (J A) (J Ω) (J L) (J (bits C M)) (J R)) :
    p.val = headRestriction K.val p.val ∪ highRestriction K.val p.val := by
  have HT := PriorEastonAssembly.stage_data_transfer C M AC hΩ hΩK hU A L R hS
  have hNo := literal_critical_stage_absent M AC hΩ hΩK hU hK A L R hS
  ext z
  rw [ZFSet.mem_union,mem_headRestriction,mem_highRestriction]
  refine ⟨fun hz => ?_,fun h => h.elim And.left And.left⟩
  obtain ⟨a,n,i,d,b,he,ha,_,_⟩ := hp.valid ⟨z,(V₁).transitive hz p.property⟩ hz
  let t := ZFSet.pair n.val (ZFSet.pair i.val (ZFSet.pair d.val b.val))
  have hOrd := (j_index_ordinal M AC hΩ hΩK hU hK).mem ((HT.active a).1 ha).1
  rcases ZFSet.IsOrdinal.mem_trichotomous hOrd hK with hl|e|hh
  · exact .inl ⟨hz,a.val,t,hl,he⟩
  · exact (hNo (e ▸ ha)).elim
  · exact .inr ⟨hz,a.val,t,hh,he⟩

theorem actual_high_head_in_target_pool (hK : K.val.IsOrdinal)
    {A L R Q : GroundType C}
    (hQ : ∀ p : GroundType C, p.val ∈ Q.val ↔ Condition C p A Ω L (bits C M) R)
    (p : GroundType V₁) (hp : p.val ∈ (J Q).val) :
    highRestriction K.val p.val ∈ (actualHighPool M AC hΩ hΩK hU hK Q).val := by
  let κt := literalIndexInTarget M AC hΩ hΩK hU hK
  let q : GroundType V₁ := ⟨highRestriction K.val p.val,highRestriction_ground V₁ Z₁ κt p⟩
  have hQt := exact_conditions_transfer M AC hΩ hΩK hU Q A Ω L (bits C M) R hQ
  have hq := condition_of_subset Z₁ (q:=q) (p:=p)
    (fun _ hz => (mem_highRestriction.1 hz).1) ((hQt p).1 hp)
  exact (actualHighPool_spec M AC hΩ hΩK hU hK Q _).2
    ⟨(hQt q).2 hq,fun _ hz => (mem_highRestriction.1 hz).2⟩

/-- Actual ordered factorization into the literal prior head and the
literal high target pool. Every coordinate is the raw tuple restriction;
multiplication is actual union in the target. -/
theorem actual_prior_factor (hK : Regular C K) {A L R Q : GroundType C}
    (hS : StageData C Ω K A L R)
    (hQ : ∀ p : GroundType C, p.val ∈ Q.val ↔ Condition C p A Ω L (bits C M) R) :
    ∃ e : Typed Q.val × Typed (actualHighPool M AC hΩ hΩK hU hK.1.1 Q).val ≃o Typed (J Q).val,
      (∀ p t, code (e (p,t)) = code p ∪ code t) ∧
      (∀ x, code (e.symm x).1 = headRestriction K.val (code x) ∧
        code (e.symm x).2 = highRestriction K.val (code x)) := by
  let H := actualHighPool M AC hΩ hΩK hU hK.1.1 Q
  let hd (p : Typed Q.val) : GroundType C := ⟨code p,C.transitive (code_mem p) Q.property⟩
  let full (p : Typed (J Q).val) : GroundType V₁ := ⟨code p,(V₁).transitive (code_mem p) (J Q).property⟩
  let tl (t : Typed H.val) : GroundType V₁ := ⟨code t,(V₁).transitive (code_mem t) H.property⟩
  have hQt := exact_conditions_transfer M AC hΩ hΩK hU Q A Ω L (bits C M) R hQ
  have hH (t : Typed H.val) := (actualHighPool_spec M AC hΩ hΩK hU hK.1.1 Q _).1 (code_mem t)
  have hJ (p : Typed Q.val) : (J (hd p)).val = code p :=
    original_condition_code_fixed M AC hΩ hΩK hU hK hS (hd p) ((hQ (hd p)).1 (code_mem p))
  have hlo (p : Typed Q.val) : LowOnly K.val (code p) := by
    have he := original_condition_image_low M AC hΩ hΩK hU hK hS (hd p)
      ((hQ (hd p)).1 (code_mem p))
    rw [hJ p] at he
    intro z hz
    exact (mem_headRestriction.1 (he.symm ▸ hz)).2
  have hUnion (p : Typed Q.val) (t : Typed H.val) : code p ∪ code t ∈ (J Q).val := by
    have hP : (J (hd p)).val ∈ (J Q).val := (j_mem_j M AC hΩ hΩK hU (hd p) Q).2 (code_mem p)
    have hT : (tl t).val ∈ (J Q).val := (hH t).1
    have hD (a : GroundType V₁) (ha : activeCode V₁ (J (hd p)) a) :
        ¬ activeCode V₁ (tl t) a := by
      rintro ⟨v,hv⟩
      obtain ⟨u,hu⟩ := ha
      rw [hJ p] at hu
      obtain ⟨a',u',ha',h₁⟩ := hlo p _ hu
      obtain ⟨b',v',hb',h₂⟩ := (hH t).2 _ hv
      have e : a' = b' := ((ZFSet.pair_inj.1 h₁).1).symm.trans ((ZFSet.pair_inj.1 h₂).1)
      exact ZFSet.mem_asymm ha' (e.symm ▸ hb')
    have HT := PriorEastonAssembly.stage_data_transfer C M AC hΩ hΩK hU A L R hS
    have hr := separated_union_condition Z₁ ((hQt (J (hd p))).1 hP) ((hQt (tl t)).1 hT)
      (fun δ hδ => ((HT.cutoff δ).1 hδ).2.2.1.1) hD
    have hM := (hQt (conditionUnion Z₁ (J (hd p)) (tl t))).2 hr
    change (J (hd p)).val ∪ code t ∈ (J Q).val at hM
    rwa [hJ p] at hM
  let assemble (v : Typed Q.val × Typed H.val) : Typed (J Q).val :=
    (code_surjective (hUnion v.1 v.2)).choose
  have hAs (v : Typed Q.val × Typed H.val) : code (assemble v) = code v.1 ∪ code v.2 :=
    (code_surjective (hUnion v.1 v.2)).choose_spec
  have hHead (v : Typed Q.val × Typed H.val) :
      headRestriction K.val (code (assemble v)) = code v.1 :=
    (congrArg (headRestriction K.val) (hAs v)).trans (headRestriction_union_of_low_high (hlo v.1) (hH v.2).2)
  have hTail (v : Typed Q.val × Typed H.val) :
      highRestriction K.val (code (assemble v)) = code v.2 :=
    (congrArg (highRestriction K.val) (hAs v)).trans (highRestriction_union_of_low_high (hlo v.1) (hH v.2).2)
  have bij : Function.Bijective assemble := by
    constructor
    · intro a b he
      apply Prod.ext
      · exact code_injective ((hHead a).symm.trans ((congrArg (fun x => headRestriction K.val (code x)) he).trans (hHead b)))
      · exact code_injective ((hTail a).symm.trans ((congrArg (fun x => highRestriction K.val (code x)) he).trans (hTail b)))
    · intro p
      obtain ⟨v,hv⟩ := code_surjective (actual_low_head_in_source_pool M AC hΩ hΩK hU hK hS hQ (full p) (code_mem p))
      obtain ⟨t,ht⟩ := code_surjective (actual_high_head_in_target_pool M AC hΩ hΩK hU hK.1.1 hQ (full p) (code_mem p))
      refine ⟨(v,t),code_injective ((hAs _).trans ?_)⟩
      rw [hv,ht]
      exact (exact_condition_cut_union M AC hΩ hΩK hU hK.1.1 hS (full p) ((hQt (full p)).1 (code_mem p))).symm
  let e : Typed Q.val × Typed H.val ≃o Typed (J Q).val := {
    toEquiv := Equiv.ofBijective assemble bij
    map_rel_iff' := by
      intro a b
      change code (assemble b) ⊆ code (assemble a) ↔
        code b.1 ⊆ code a.1 ∧ code b.2 ⊆ code a.2
      constructor
      · intro h
        constructor
        · rw [← hHead b,← hHead a]
          intro z hz
          exact mem_headRestriction.2 ⟨h (mem_headRestriction.1 hz).1,(mem_headRestriction.1 hz).2⟩
        · rw [← hTail b,← hTail a]
          intro z hz
          exact mem_highRestriction.2 ⟨h (mem_highRestriction.1 hz).1,(mem_highRestriction.1 hz).2⟩
      · rintro ⟨h₁,h₂⟩
        rw [hAs a,hAs b]
        intro z hz
        exact ZFSet.mem_union.2 ((ZFSet.mem_union.1 hz).imp (fun h => h₁ h) (fun h => h₂ h)) }
  refine ⟨e,fun p t => hAs (p,t),fun x => ?_⟩
  have h : assemble (e.symm x) = x := e.apply_symm_apply x
  exact ⟨(hHead (e.symm x)).symm.trans (congrArg (fun a => headRestriction K.val (code a)) h),
    (hTail (e.symm x)).symm.trans (congrArg (fun a => highRestriction K.val (code a)) h)⟩

theorem actual_high_pool_top (hK : Regular C K)
    {A L R Q : GroundType C} (hS : StageData C Ω K A L R)
    (hQ : ∀ p : GroundType C, p.val ∈ Q.val ↔ Condition C p A Ω L (bits C M) R) :
    (∅ : ZFSet.{u}) ∈ (actualHighPool M AC hΩ hΩK hU hK.1.1 Q).val := by
  let p := PriorEastonAssembly.zero C M
  have hp := PriorEastonAssembly.empty_condition C M hΩ hS
  have hm : (J p).val ∈ (J Q).val := (j_mem_j M AC hΩ hΩK hU p Q).2 ((hQ p).2 hp)
  have h := original_condition_code_fixed M AC hΩ hΩK hU hK hS p hp
  change (J p).val = ∅ at h
  exact (actualHighPool_spec M AC hΩ hΩK hU hK.1.1 Q _).2
    ⟨h ▸ hm,fun z hz => (ZFSet.notMem_empty z hz).elim⟩

#print axioms actual_prior_factor
#print axioms actual_high_pool_top
end KYGroundModel.PriorEastonTransport
