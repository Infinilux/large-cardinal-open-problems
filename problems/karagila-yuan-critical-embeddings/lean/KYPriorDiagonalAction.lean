import KYActualPriorFactor
import KYPriorEastonActionOrder

set_option maxHeartbeats 1200000
set_option Elab.async false

/-! A genuine original prior row code acts only on the low head in the
same literal ordered product. All equations below concern concrete
tuple codes and the admitted exact Image relation. -/
namespace KYGroundModel.PriorEastonTransport
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.PriorEastonStages (Regular)
open KYGroundModel.PriorEastonAssembly (StageData bits zero)
open KYGroundModel.PriorEastonConditions (Condition Valid tuple conditionUnion)
open KYGroundModel.PriorEastonRows (Rows RowValue)
open KYGroundModel.PriorEastonAction (Image Move imageAt realize_imageAt)
open KYGroundModel.PriorEastonForcingCodes (Typed code code_mem code_surjective ActionEntry actionTag)
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P}

private theorem no_high_tuple_in_low {κ g a n i d z : ZFSet.{u}}
    (hg : LowOnly κ g) (ha : κ ∈ a) :
    tuple a n i d z ∉ g := by
  intro h
  obtain ⟨b,t,hb,he⟩ := hg _ h
  have e : a = b := (ZFSet.pair_inj.1 he).1
  exact ZFSet.mem_asymm hb (e ▸ ha)

theorem rowValue_on_high_iff {κ : ZFSet.{u}}
    {g Zero a n i r : GroundType C}
    (hg : LowOnly κ g.val) (ha : κ ∈ a.val) :
    RowValue C g Zero a n i r ↔ i = r := by
  constructor
  · rintro (h|h)
    · exact (no_high_tuple_in_low hg ha h).elim
    · exact h.1
  · intro h
    exact .inr ⟨h,fun ⟨d,hd⟩ => no_high_tuple_in_low hg ha hd⟩

private theorem high_entry_stage {κ : ZFSet.{u}} {p x a n i d b : GroundType C}
    (hp : HighOnly κ p.val) (hx : x.val ∈ p.val)
    (he : x.val = tuple a.val n.val i.val d.val b.val) : κ ∈ a.val := by
  obtain ⟨α,r,hα,he'⟩ := hp x.val hx
  have e : a.val = α := (ZFSet.pair_inj.1 (he.symm.trans he')).1
  exact e.symm ▸ hα

/-- Any exact prior/lifted row graph with only low moved rows acts
literally as identity on a high-only set of valid tuples. -/
theorem high_image_identity {κ : ZFSet.{u}}
    {g Zero p A W L Bit : GroundType C}
    (hg : LowOnly κ g.val) (hp : HighOnly κ p.val) (hv : Valid C p A W L Bit) :
    Image C g Zero p p := by
  intro y
  constructor
  · intro hy
    obtain ⟨a,n,i,d,b,he,_,_,_⟩ := hv y hy
    exact ⟨y,hy,a,n,i,i,d,b,he,he,
      (rowValue_on_high_iff hg (high_entry_stage hp hy he)).2 rfl⟩
  · rintro ⟨x,hx,a,n,i,j,d,b,hxe,hye,hr⟩
    have he : i = j := (rowValue_on_high_iff hg (high_entry_stage hp hx hxe)).1 hr
    have e : x.val = y.val := hxe.trans (he.symm ▸ hye.symm)
    exact e ▸ hx

theorem image_union {g zero p q s t : GroundType C} (M : GroundModelZF C)
    (hp : Image C g zero p q) (ht : Image C g zero s t) :
    Image C g zero (conditionUnion M p s) (conditionUnion M q t) := by
  intro y
  constructor
  · intro hy
    rcases ZFSet.mem_union.1 hy with hy | hy
    · obtain ⟨x,hx,hm⟩ := (hp y).1 hy
      exact ⟨x,ZFSet.mem_union.2 (.inl hx),hm⟩
    · obtain ⟨x,hx,hm⟩ := (ht y).1 hy
      exact ⟨x,ZFSet.mem_union.2 (.inr hx),hm⟩
  · rintro ⟨x,hx,hm⟩
    rcases ZFSet.mem_union.1 hx with hx | hx
    · exact ZFSet.mem_union.2 (.inl ((hp y).2 ⟨x,hx,hm⟩))
    · exact ZFSet.mem_union.2 (.inr ((ht y).2 ⟨x,hx,hm⟩))

variable (M : GroundModelZF C)
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
variable (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "Z₁" => liftedZF M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU

/-- Genuine sparse row automorphisms already belong to the actual
condition pool. Its verified bounded-support preservation gives the
literal row j-code, not merely isomorphism with a row permutation. -/
theorem original_prior_row_fixed (hK : Regular C K) {A L R G : GroundType C}
    (hS : StageData C Ω K A L R)
    (hG : ∀ g : GroundType C, g.val ∈ G.val ↔
      Condition C g A Ω L (bits C M) R ∧ Rows C g A Ω L (zero C M))
    (g : GroundType C) (hg : g.val ∈ G.val) :
    (J g).val = g.val ∧ LowOnly K.val (J g).val := by
  have hgC := ((hG g).1 hg).1
  have hlo := original_condition_image_low M AC hΩ hΩK hU hK hS g hgC
  exact ⟨original_condition_code_fixed M AC hΩ hΩK hU hK hS g hgC,
    fun _ hz => (mem_headRestriction.1 (hlo.symm ▸ hz)).2⟩

theorem prior_image_transfer (g Zero p q : GroundType C) :
    Image V₁ (J g) (J Zero) (J p) (J q) ↔ Image C g Zero p q := by
  let env := vec4 g Zero p q
  let φ := imageAt (0 : Fin 4) 1 2 3
  exact ((realize_imageAt V₁ (M:=Z₁) 0 1 2 3 (fun i => J (env i))).symm.trans
    (j_elementary M AC hΩ hΩK hU φ env)).trans
      (realize_imageAt C (M:=M) 0 1 2 3 env)

noncomputable def typedGroundCode (Q : GroundType C) (p : Typed Q.val) : GroundType C :=
  ⟨code p,C.transitive (code_mem p) Q.property⟩

/-- For the actual native factor, the transferred action of an original
row code sends (p,t) to (g•p,t). This result is at the exact condition
code relation; no abstract action on the high coordinate is presumed. -/
theorem actual_factor_diagonal_image (hK : Regular C K) {A L R Q G : GroundType C}
    (hS : StageData C Ω K A L R)
    (hQ : ∀ p : GroundType C, p.val ∈ Q.val ↔ Condition C p A Ω L (bits C M) R)
    (hG : ∀ g : GroundType C, g.val ∈ G.val ↔
      Condition C g A Ω L (bits C M) R ∧ Rows C g A Ω L (zero C M))
    (e : Typed Q.val × Typed (actualHighPool M AC hΩ hΩK hU hK.1.1 Q).val ≃o Typed (J Q).val)
    (hu : ∀ p t, code (e (p,t)) = code p ∪ code t)
    (g : GroundType C) (hg : g.val ∈ G.val) (p q : Typed Q.val)
    (t : Typed (actualHighPool M AC hΩ hΩK hU hK.1.1 Q).val)
    (hi : Image C g (zero C M) (typedGroundCode Q p) (typedGroundCode Q q)) :
    Image V₁ (J g) (J (zero C M)) (typedGroundCode (J Q) (e (p,t))) (typedGroundCode (J Q) (e (q,t))) := by
  let H := actualHighPool M AC hΩ hΩK hU hK.1.1 Q
  let tail : GroundType V₁ := typedGroundCode H t
  let headp : GroundType C := typedGroundCode Q p
  let headq : GroundType C := typedGroundCode Q q
  have hgl := (original_prior_row_fixed M AC hΩ hΩK hU hK hS hG g hg).2
  have him := (prior_image_transfer M AC hΩ hΩK hU g (zero C M) headp headq).2 hi
  have hTl := (actualHighPool_spec M AC hΩ hΩK hU hK.1.1 Q tail.val).1 (code_mem t)
  have hCond := (exact_conditions_transfer M AC hΩ hΩK hU Q A Ω L (bits C M) R hQ tail).1 hTl.1
  have hit : Image V₁ (J g) (J (zero C M)) tail tail :=
    high_image_identity hgl hTl.2 hCond.valid
  have hup := image_union Z₁ him hit
  have hfixp : (J headp).val = code p :=
    original_condition_code_fixed M AC hΩ hΩK hU hK hS headp ((hQ headp).1 (code_mem p))
  have hfixq : (J headq).val = code q :=
    original_condition_code_fixed M AC hΩ hΩK hU hK hS headq ((hQ headq).1 (code_mem q))
  have eqp : typedGroundCode (J Q) (e (p,t)) = conditionUnion Z₁ (J headp) tail :=
    Subtype.ext (by
      change code (e (p,t)) = (J headp).val ∪ code t
      rw [hu,hfixp])
  have eqq : typedGroundCode (J Q) (e (q,t)) = conditionUnion Z₁ (J headq) tail :=
    Subtype.ext (by
      change code (e (q,t)) = (J headq).val ∪ code t
      rw [hu,hfixq])
  exact eqp.symm ▸ eqq.symm ▸ hup

/-- The corresponding row-action entry in the actual target action table
is the same diagonal action, retaining the literal high tuple set. -/
theorem actual_factor_diagonal_actionEntry (hK : Regular C K) {A L R Q G : GroundType C}
    (hS : StageData C Ω K A L R)
    (hQ : ∀ p : GroundType C, p.val ∈ Q.val ↔ Condition C p A Ω L (bits C M) R)
    (hG : ∀ g : GroundType C, g.val ∈ G.val ↔
      Condition C g A Ω L (bits C M) R ∧ Rows C g A Ω L (zero C M))
    (e : Typed Q.val × Typed (actualHighPool M AC hΩ hΩK hU hK.1.1 Q).val ≃o Typed (J Q).val)
    (hu : ∀ p t, code (e (p,t)) = code p ∪ code t)
    (g : GroundType C) (hg : g.val ∈ G.val) (p q : Typed Q.val)
    (t : Typed (actualHighPool M AC hΩ hΩK hU hK.1.1 Q).val)
    (hi : Image C g (zero C M) (typedGroundCode Q p) (typedGroundCode Q q))
    (z : GroundType V₁) (hz : z.val = actionTag g.val (code (e (p,t))) (code (e (q,t)))) :
    ActionEntry V₁ z (J G) (J Q) (J (zero C M)) := by
  have hfix := (original_prior_row_fixed M AC hΩ hΩK hU hK hS hG g hg).1
  exact ⟨J g,typedGroundCode (J Q) (e (p,t)),typedGroundCode (J Q) (e (q,t)),hfix.symm ▸ hz,
    (j_mem_j M AC hΩ hΩK hU g G).2 hg,code_mem _,code_mem _,
    actual_factor_diagonal_image M AC hΩ hΩK hU hK hS hQ hG e hu g hg p q t hi⟩

#print axioms original_prior_row_fixed
#print axioms actual_factor_diagonal_image
#print axioms actual_factor_diagonal_actionEntry
end KYGroundModel.PriorEastonTransport
