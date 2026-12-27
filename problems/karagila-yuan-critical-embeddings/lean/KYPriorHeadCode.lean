import KYPriorLiteralRegular
import KYPriorEastonSupport

set_option maxHeartbeats 1200000
set_option Elab.async false

namespace KYGroundModel.PriorEastonTransport
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYGroundModel.PriorGroundUltrapower
open KYGroundModel.ActualPriorGroundCollapse
open KYGroundModel.PriorEastonStages
open KYGroundModel.PriorEastonAssembly (StageData bits)
open KYGroundModel.PriorEastonConditions (tuple Condition)
open KYGroundModel.PriorEastonSupport (j_bit_tags)
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
variable (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "Z₁" => liftedZF M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU

noncomputable def headRestriction (κ p : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ a t, a ∈ κ ∧ z = ZFSet.pair a t) p

theorem mem_headRestriction {κ p z : ZFSet.{u}} :
    z ∈ headRestriction κ p ↔ z ∈ p ∧ ∃ a t, a ∈ κ ∧ z = ZFSet.pair a t :=
  ZFSet.mem_sep

private def lowEntryF : Formula 2 := .ex (.ex ((Formula.mem 1 3).and (pairAt 2 1 0)))

/-- Literal restriction is Separation in whichever ground owns the set
and the cutpoint. It does not use a ground closure premise. -/
theorem headRestriction_ground {E : Type u} (D : CodedGround E) (Z : GroundModelZF D)
    (κ p : GroundType D) : headRestriction κ.val p.val ∈ D.ground := by
  apply sep_ground_of_definable D Z p.property
  refine ⟨1,lowEntryF,(fun _ => κ),fun z hz => ?_⟩
  simp only [lowEntryF,realize,ground_realize_pairAt D Z]
  change (∃ a t : ZFSet.{u}, a ∈ κ.val ∧ z.val = ZFSet.pair a t) ↔
    ∃ a t : GroundType D, a.val ∈ κ.val ∧ z.val = ZFSet.pair a.val t.val
  constructor
  · rintro ⟨a,t,ha,he⟩
    have hg := pair_components_ground D p.property (he ▸ hz)
    exact ⟨⟨a,hg.1⟩,⟨t,hg.2⟩,ha,he⟩
  · rintro ⟨a,t,ha,he⟩
    exact ⟨a.val,t.val,ha,he⟩

/-- Low ordinal stages keep their literal successor bound in the actual
transported stage table, by membership elementarity and uniqueness. -/
theorem source_stage_bound_of_low (hK : K.val.IsOrdinal)
    {A L R : GroundType C} (hS : StageData C Ω K A L R)
    (a b : GroundType V₁) (ha : a.val ∈ (J A).val) (haK : a.val ∈ K.val)
    (hab : ZFSet.pair a.val b.val ∈ (J L).val) :
    ∃ a₀ b₀ : GroundType C, a₀.val = a.val ∧ b₀.val = b.val ∧ a₀.val ∈ A.val ∧
      b₀.val ∈ K.val ∧ ZFSet.pair a₀.val b₀.val ∈ L.val := by
  let a₀ : GroundType C := ⟨a.val,C.transitive haK K.property⟩
  have hJa : J a₀ = a := Subtype.ext (relativeJ_fixes_below AC hΩ hΩK hU hK a₀ haK)
  have haA := (j_mem_j M AC hΩ hΩK hU a₀ A).1 (hJa.symm ▸ ha)
  obtain ⟨z,hz,hzL⟩ := hS.graph.total a₀.val haA
  let b₀ : GroundType C := ⟨z,C.transitive hz K.property⟩
  have hzJ : ZFSet.pair a.val (J b₀).val ∈ (J L).val :=
    hJa ▸ (j_pair_mem_j M AC hΩ hΩK hU L a₀ b₀).2 hzL
  have H := PriorEastonAssembly.stage_data_transfer C M AC hΩ hΩK hU A L R hS
  have he := H.graph.single _ _ _ hzJ hab
  exact ⟨a₀,b₀,rfl,(relativeJ_fixes_below AC hΩ hΩK hU hK b₀ hz).symm.trans he,haA,hz,hzL⟩

/-- Every actual low target entry is the exact source tuple at a genuine
source active stage and its original successor bound. -/
theorem low_entry_old_coordinates (hK : K.val.IsOrdinal)
    {A L R : GroundType C} (hS : StageData C Ω K A L R)
    (p : GroundType V₁) (hp : Condition V₁ p (J A) (J Ω) (J L) (J (bits C M)) (J R))
    (z : ZFSet.{u}) (hz : z ∈ headRestriction K.val p.val) :
    ∃ a n i d b α : GroundType C, z = tuple a.val n.val i.val d.val b.val ∧
      a.val ∈ A.val ∧ n.val ∈ Ω.val ∧ b.val ∈ (bits C M).val ∧
        ZFSet.pair a.val α.val ∈ L.val ∧ i.val ∈ α.val ∧ d.val ∈ α.val := by
  obtain ⟨hzp,x,t,hx,he⟩ := mem_headRestriction.1 hz
  let zt : GroundType V₁ := ⟨z,(V₁).transitive hzp p.property⟩
  obtain ⟨a,n,i,d,b,hTuple,ha,hn,hb,α,hα,hi,hd⟩ := hp.valid zt hzp
  have hx' : a.val = x := (ZFSet.pair_inj.1 (hTuple.symm.trans he)).1
  have haK : a.val ∈ K.val := hx'.symm ▸ hx
  obtain ⟨a₀,α₀,hae,hαe,haA,hαK,hpair⟩ :=
    source_stage_bound_of_low M AC hΩ hΩK hU hK hS a α ha haK hα
  have hn' : n.val ∈ Ω.val := relativeJ_fixes_below AC hΩ hΩK hU hK Ω hΩK ▸ hn
  have hb' : b.val ∈ (bits C M).val := j_bit_tags C M AC hΩ hΩK hU ▸ hb
  have hi' : i.val ∈ α₀.val := hαe.symm ▸ hi
  have hd' : d.val ∈ α₀.val := hαe.symm ▸ hd
  let n₀ : GroundType C := ⟨n.val,C.transitive hn' Ω.property⟩
  let i₀ : GroundType C := ⟨i.val,C.transitive hi' α₀.property⟩
  let d₀ : GroundType C := ⟨d.val,C.transitive hd' α₀.property⟩
  let b₀ : GroundType C := ⟨b.val,C.transitive hb' (bits C M).property⟩
  exact ⟨a₀,n₀,i₀,d₀,b₀,α₀,by change z = tuple a₀.val n.val i.val d.val b.val; rwa [hae],
    haA,hn',hb',hpair,hi',hd'⟩

include hΩ in
theorem bits_subset_omega : (bits C M).val ⊆ Ω.val := by
  intro b hb
  change b ∈ ({(∅ : ZFSet.{u}),{(∅ : ZFSet.{u})}} : ZFSet.{u}) at hb
  rw [hΩ]
  rcases ZFSet.mem_pair.1 hb with rfl|rfl
  · exact (KYFinalRank.mem_ωSet _).2 ⟨0,natSet_zero.symm⟩
  · refine (KYFinalRank.mem_ωSet _).2 ⟨1,?_⟩
    rw [show (1 : ℕ) = 0+1 by rfl,natSet_succ,natSet_zero]
    ext z
    simp

def headTupleBound (A : GroundType C) : GroundType C :=
  groundProduct M A (groundProduct M Ω (groundProduct M K (groundProduct M K (bits C M))))

theorem headTupleBound_pointwise (hK : K.val.IsOrdinal) {A L R : GroundType C}
    (hS : StageData C Ω K A L R) :
    ∀ x : GroundType C, x.val ∈ (headTupleBound (K:=K) (Ω:=Ω) M A).val → (J x).val = x.val := by
  have fix (a : GroundType C) (ha : a.val ∈ K.val) : (J a).val = a.val :=
    relativeJ_fixes_below AC hΩ hΩK hU hK a ha
  have fA (a : GroundType C) (ha : a.val ∈ A.val) : (J a).val = a.val :=
    fix a ((hS.active a).1 ha).1
  have fΩ (a : GroundType C) (ha : a.val ∈ Ω.val) : (J a).val = a.val :=
    fix a (hK.isTransitive.mem_trans ha hΩK)
  have fB (a : GroundType C) (ha : a.val ∈ (bits C M).val) : (J a).val = a.val :=
    fΩ a (bits_subset_omega M hΩ ha)
  exact j_pointwise_product M AC hΩ hΩK hU _ _ fA
    (j_pointwise_product M AC hΩ hΩK hU _ _ fΩ
      (j_pointwise_product M AC hΩ hΩK hU _ _ fix
        (j_pointwise_product M AC hΩ hΩK hU _ _ fix fB)))

theorem headRestriction_subset_bound (hK : K.val.IsOrdinal)
    {A L R : GroundType C} (hS : StageData C Ω K A L R)
    (p : GroundType V₁) (hp : Condition V₁ p (J A) (J Ω) (J L) (J (bits C M)) (J R)) :
    headRestriction K.val p.val ⊆ (headTupleBound (K:=K) (Ω:=Ω) M A).val := by
  intro z hz
  obtain ⟨a,n,i,d,b,α,he,ha,hn,hb,hp',hi,hd⟩ :=
    low_entry_old_coordinates M AC hΩ hΩK hU hK hS p hp z hz
  have hα := ((hS.successor a α).1 hp').2.1
  rw [he]
  exact ZFSet.pair_mem_prod.2 ⟨ha,ZFSet.pair_mem_prod.2 ⟨hn,ZFSet.pair_mem_prod.2
    ⟨hK.isTransitive.mem_trans hi hα,ZFSet.pair_mem_prod.2 ⟨hK.isTransitive.mem_trans hd hα,hb⟩⟩⟩⟩

theorem headRestriction_in_prior (hK : K.val.IsOrdinal)
    {A L R : GroundType C} (hS : StageData C Ω K A L R)
    (p : GroundType V₁) (hp : Condition V₁ p (J A) (J Ω) (J L) (J (bits C M)) (J R)) :
    headRestriction K.val p.val ∈ C.ground := by
  let κt := literalIndexInTarget M AC hΩ hΩK hU hK
  let q : GroundType V₁ := ⟨headRestriction K.val p.val,headRestriction_ground V₁ Z₁ κt p⟩
  exact target_subset_ground_of_pointwise_fixed M AC hΩ hΩK hU
    (headTupleBound (K:=K) (Ω:=Ω) M A) q
    (headRestriction_subset_bound M AC hΩ hΩK hU hK hS p hp)
    (headTupleBound_pointwise M AC hΩ hΩK hU hK hS)

#print axioms headRestriction_in_prior
#print axioms low_entry_old_coordinates

end KYGroundModel.PriorEastonTransport
