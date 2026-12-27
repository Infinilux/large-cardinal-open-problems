import KYGroundRelationRecursion
import KYPriorEastonStages

set_option Elab.async false

/-! If a prior-owned relation is an actual wellorder, its literal
ordinal order type and its full collapse graph belong to the prior
ground. The proof uses the native internal recursion table, not an
ambient ordinal code admitted after the fact. -/
namespace KYGroundModel.PriorOwnedOrderType

open Set
open GroundDischarge GroundHS GroundOrbit GroundRelationRecursion
open KaragilaYuan.InternalLos
open PriorEastonStages (Bij)
open CriticalSentenceParts (GraphFunction)
open WBaseClosure (modelSep)
open scoped Classical

universe u
variable {P : Type u} {C : CodedGround P}

abbrev LiteralCarrier (D : GroundType C) := {x : GroundType C // x.val ∈ D.val}

def LiteralRel {D : GroundType C} (R : GroundType C) (a b : LiteralCarrier D) : Prop :=
  Edge C R a.val b.val

structure LiteralOrderType (D R O F : GroundType C) : Prop where
  ordinal : O.val.IsOrdinal
  bij : Bij C F D O
  preserves : ∀ (a b : LiteralCarrier D) (v w : GroundType C),
    Edge C F a.val v → Edge C F b.val w →
      (LiteralRel R a b ↔ v.val ∈ w.val)

theorem internalWF_of_literal (D R : GroundType C)
    (hWF : WellFounded (LiteralRel (D:=D) R)) : InternalWF C D R := by
  intro B sub hB
  let X : Set (LiteralCarrier D) := {a | a.val.val ∈ B.val}
  obtain ⟨a,ha⟩ := hB
  have ne : X.Nonempty := ⟨⟨a,sub ha⟩,ha⟩
  obtain ⟨q,hq,hmin⟩ := hWF.has_min X ne
  refine ⟨q.val,hq,?_⟩
  intro z hz hr
  let z' : LiteralCarrier D := ⟨z,sub hz⟩
  exact hmin z' hz hr

private theorem second_mem_sUnion_twice {a b L : ZFSet.{u}} (h : ZFSet.pair a b ∈ L) :
    b ∈ ZFSet.sUnion (ZFSet.sUnion L) :=
  ZFSet.mem_sUnion.2 ⟨{a,b},ZFSet.mem_sUnion.2
    ⟨ZFSet.pair a b,h,ZFSet.mem_pair.2 (.inr rfl)⟩,ZFSet.mem_pair.2 (.inr rfl)⟩

def rangeF : Formula 2 := .ex (pairMemAt 2 0 1)

theorem realize_rangeF (M : GroundModelZF C) (v F : GroundType C) :
    realize GroundMem rangeF (vec2 v F) ↔ ∃ a : GroundType C, Edge C F a v := by
  simp only [rangeF,Edge,realize,realize_pairMemAt C M]
  rfl

set_option maxHeartbeats 230000 in
theorem owned_literal_order_type (M : GroundModelZF C) (D R : GroundType C)
    (hWF : WellFounded (LiteralRel (D:=D) R))
    (hTrans : ∀ {a b c : LiteralCarrier D}, LiteralRel R a b → LiteralRel R b c → LiteralRel R a c)
    (hLinear : ∀ a b : LiteralCarrier D, a ≠ b → LiteralRel R a b ∨ LiteralRel R b a) :
    ∃ O F : GroundType C, LiteralOrderType D R O F := by
  obtain ⟨F,hF⟩ := ground_rank_exists C (M:=M) (internalWF_of_literal D R hWF)
  let v (a : LiteralCarrier D) : GroundType C := (hF.total a.val a.property).choose
  have hv (a : LiteralCarrier D) : Edge C F a.val (v a) := (hF.total a.val a.property).choose_spec
  have unique (a : LiteralCarrier D) (w : GroundType C) (hw : Edge C F a.val w) : w = v a := by
    apply Subtype.ext
    ext z
    constructor
    · intro hz
      let z' : GroundType C := ⟨z,C.transitive hz w.property⟩
      exact (hF.step a.val (v a) a.property (hv a) z').mpr
        ((hF.step a.val w a.property hw z').mp hz)
    · intro hz
      let z' : GroundType C := ⟨z,C.transitive hz (v a).property⟩
      exact (hF.step a.val w a.property hw z').mpr
        ((hF.step a.val (v a) a.property (hv a) z').mp hz)
  have members (a : LiteralCarrier D) (z : ZFSet.{u}) :
      z ∈ (v a).val ↔ ∃ b : LiteralCarrier D, LiteralRel R b a ∧ (v b).val = z := by
    constructor
    · intro hz
      let z' : GroundType C := ⟨z,C.transitive hz (v a).property⟩
      obtain ⟨b,hb,he,hw⟩ := (hF.step a.val (v a) a.property (hv a) z').mp hz
      exact ⟨⟨b,hb⟩,he,(congrArg Subtype.val (unique ⟨b,hb⟩ z' hw)).symm⟩
    · rintro ⟨b,hb,rfl⟩
      exact (hF.step a.val (v a) a.property (hv a) (v b)).mpr ⟨b.val,b.property,hb,hv b⟩
  have ord (a : LiteralCarrier D) : (v a).val.IsOrdinal := by
    induction a using hWF.induction with
    | h a ih =>
      refine ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr ⟨?_,?_⟩
      · intro y hy z hz
        obtain ⟨b,hab,rfl⟩ := (members a y).mp hy
        obtain ⟨d,hdb,rfl⟩ := (members b z).mp hz
        exact (members a (v d).val).mpr ⟨d,hTrans hdb hab,rfl⟩
      · intro y hy
        obtain ⟨b,hb,rfl⟩ := (members a y).mp hy
        exact ih b hb
  have strict (a b : LiteralCarrier D) (h : LiteralRel R a b) : (v a).val ∈ (v b).val :=
    (members b (v a).val).mpr ⟨a,h,rfl⟩
  have vinj {a b : LiteralCarrier D} (he : (v a).val = (v b).val) : a = b := by
    by_contra hne
    rcases hLinear a b hne with h|h
    · exact ZFSet.mem_irrefl _ (he ▸ strict a b h)
    · exact ZFSet.mem_irrefl _ (he.symm ▸ strict b a h)
  let bound : GroundType C := ⟨ZFSet.sUnion (ZFSet.sUnion F.val),
    sUnion_ground C M (sUnion_ground C M F.property)⟩
  obtain ⟨O,hO⟩ := modelSep (n:=1) C M rangeF (extend F emptyEnv) bound
  have rangeCode (z : ZFSet.{u}) : z ∈ O.val ↔ ∃ a : LiteralCarrier D, (v a).val = z := by
    constructor
    · intro hz
      let z' : GroundType C := ⟨z,C.transitive hz O.property⟩
      have r : realize GroundMem rangeF (vec2 z' F) := ((hO z').mp hz).2
      have hf := (realize_rangeF M z' F).mp r
      obtain ⟨a,ha⟩ := hf
      let p : GroundType C := ⟨_,C.transitive ha F.property⟩
      obtain ⟨a',w,ha',he⟩ := hF.shape p ha
      have eq : a = a' := Subtype.ext (ZFSet.pair_inj.1 he).1
      subst a'
      exact ⟨⟨a,ha'⟩,(congrArg Subtype.val (unique ⟨a,ha'⟩ z' ha)).symm⟩
    · rintro ⟨a,rfl⟩
      exact (hO (v a)).mpr ⟨second_mem_sUnion_twice (hv a),
        (realize_rangeF M (v a) F).mpr ⟨a.val,hv a⟩⟩
  have Oord : O.val.IsOrdinal := by
    refine ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr ⟨?_,?_⟩
    · intro y hy z hz
      obtain ⟨a,rfl⟩ := (rangeCode y).mp hy
      obtain ⟨b,_,rfl⟩ := (members a z).mp hz
      exact (rangeCode (v b).val).mpr ⟨b,rfl⟩
    · intro y hy
      obtain ⟨a,rfl⟩ := (rangeCode y).mp hy
      exact ord a
  have fn : GraphFunction F.val D.val O.val := by
    refine ⟨?_,?_,?_⟩
    · intro a ha
      let a' : LiteralCarrier D := ⟨⟨a,C.transitive ha D.property⟩,ha⟩
      exact ⟨(v a').val,(rangeCode _).mpr ⟨a',rfl⟩,hv a'⟩
    · intro p hp
      let p' : GroundType C := ⟨p,C.transitive hp F.property⟩
      obtain ⟨a,u,ha,he⟩ := hF.shape p' hp
      have hEdge : Edge C F a u := by
        change ZFSet.pair a.val u.val ∈ F.val
        change p = ZFSet.pair a.val u.val at he
        exact he ▸ hp
      have hu := unique ⟨a,ha⟩ u hEdge
      exact ⟨a.val,ha,u.val,(rangeCode _).mpr ⟨⟨a,ha⟩,(congrArg Subtype.val hu).symm⟩,he⟩
    · intro a y z hy hz
      have compsY := pair_components_ground C F.property hy
      have compsZ := pair_components_ground C F.property hz
      have aD : a ∈ D.val := by
        let p : GroundType C := ⟨_,C.transitive hy F.property⟩
        obtain ⟨a',_,ha',he⟩ := hF.shape p hy
        obtain ⟨e,_⟩ := ZFSet.pair_inj.mp he
        exact e.symm ▸ ha'
      let a' : LiteralCarrier D := ⟨⟨a,compsY.1⟩,aD⟩
      have ey := unique a' ⟨y,compsY.2⟩ hy
      have ez := unique a' ⟨z,compsZ.2⟩ hz
      exact congrArg Subtype.val (ey.trans ez.symm)
  refine ⟨O,F,Oord,⟨fn,?_ ,?_⟩,?_⟩
  · intro y hy
    obtain ⟨a,he⟩ := (rangeCode y.val).mp hy
    exact ⟨a.val,a.property,he ▸ hv a⟩
  · intro a ha b hb z _ h₁
    let a' : LiteralCarrier D := ⟨a,ha⟩
    let b' : LiteralCarrier D := ⟨b,hb⟩
    have e₁ := unique a' z h₁.1
    have e₂ := unique b' z h₁.2
    exact congrArg Subtype.val (vinj (congrArg Subtype.val (e₁.symm.trans e₂)))
  · intro a b p q hp hq
    have ep := unique a p hp
    have eq := unique b q hq
    subst p q
    constructor
    · exact strict a b
    · intro hm
      have hne : a ≠ b := fun h => ZFSet.mem_irrefl _ (h ▸ hm)
      rcases hLinear a b hne with h|h
      · exact h
      · exact (ZFSet.mem_wf.asymmetric _ _ (strict b a h) hm).elim

#print axioms internalWF_of_literal
#print axioms owned_literal_order_type
end KYGroundModel.PriorOwnedOrderType

