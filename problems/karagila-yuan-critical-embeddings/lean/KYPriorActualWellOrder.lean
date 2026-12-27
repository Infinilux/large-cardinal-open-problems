import KYPriorOwnedOrderType
import KYPriorGroundWellOrderTransfer
import KYPriorInternalInjectionArithmetic
import KYPriorDenseCandidates

set_option maxHeartbeats 1100000
set_option Elab.async false

/-! The ground's actual internal well-ordering principle supplies a
literal owned ordinal and bijection for each owned set. -/
namespace KYGroundModel.PriorActualWellOrder

open Set
open GroundDischarge GroundHS GroundOrbit GroundRelationRecursion
open KaragilaYuan.InternalLos
open PriorGroundUltrapower (GroundWellOrdering)
open PriorOwnedOrderType
open PriorEastonStages (Cardinal Bij)
open PriorInternalInjection (Injection)
open WBaseClosure (modelSep)
open scoped Classical

universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
local notation "T" => GroundType C

abbrev WellOrderOf (D R : T) : Prop :=
  ∀ B : T, B.val ⊆ D.val → (∃ a : T, a.val ∈ B.val) →
    ∃! a : T, a.val ∈ B.val ∧
      ∀ y : T, y.val ∈ B.val → y=a ∨ Edge C R a y

def strictEdge (R a b : T) : Prop := a ≠ b ∧ Edge C R a b

private def strictF : Formula 1 :=
  .ex (.ex ((pairAt 2 1 0).and (.not (.eq 1 0))))

include M in
private theorem strict_code (R : T) :
    ∃ S : T, ∀ a b : T, Edge C S a b ↔ strictEdge R a b := by
  obtain ⟨S,hS⟩ := modelSep (n:=0) C M strictF emptyEnv R
  refine ⟨S,fun a b => ?_⟩
  let z : T := ⟨ZFSet.pair a.val b.val,rawPair_ground C M a.property b.property⟩
  have hz := hS z
  have hneq : realize GroundMem strictF (extend z emptyEnv) ↔ a ≠ b := by
    simp only [strictF,realize,ground_realize_pairAt C M]
    change (∃ a' b' : T, z.val = ZFSet.pair a'.val b'.val ∧ a' ≠ b') ↔ _
    constructor
    · rintro ⟨a',b',h,hn⟩ hEq
      obtain ⟨ha,hb⟩ := ZFSet.pair_inj.mp h
      exact hn ((Subtype.ext ha : a=a').symm.trans (hEq.trans (Subtype.ext hb : b=b')))
    · exact fun h => ⟨a,b,rfl,h⟩
  exact hz.trans ((Iff.rfl.and hneq).trans and_comm)

private def pairObj (a b : T) : T := ⟨{a.val,b.val},pair_ground C M a.property b.property⟩

private theorem pairObj_mem (a b x : T) :
    x.val ∈ (pairObj M a b).val ↔ x=a ∨ x=b := by
  exact ZFSet.mem_pair.trans ⟨fun h => h.imp Subtype.ext Subtype.ext,
    fun h => h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩

private def tripleObj (a b c : T) : T :=
  ⟨{a.val,b.val} ∪ {c.val},by
    rw [← ZFSet.sUnion_pair]
    exact sUnion_ground C M (pair_ground C M (pairObj M a b).property (singleton_ground C M c.property))⟩

private theorem tripleObj_mem (a b c x : T) :
    x.val ∈ (tripleObj M a b c).val ↔ x=a ∨ x=b ∨ x=c := by
  have hs : x.val ∈ ({c.val} : ZFSet.{u}) ↔ x=c :=
    ZFSet.mem_singleton.trans ⟨Subtype.ext,congrArg Subtype.val⟩
  exact ZFSet.mem_union.trans (((pairObj_mem M a b x).or hs).trans or_assoc)

include M in
private theorem strict_asymm {D R : T} (well : WellOrderOf D R)
    {a b : T} (ha : a.val ∈ D.val) (hb : b.val ∈ D.val)
    (hab : strictEdge R a b) (hba : strictEdge R b a) : False := by
  let B := pairObj M a b
  have mem := pairObj_mem M a b
  have hsub : B.val ⊆ D.val := by
    intro z hz
    let x : T := ⟨z,C.transitive hz B.property⟩
    change x.val ∈ D.val
    rcases (mem x).mp hz with h|h
    · exact congrArg (fun z : T => z.val) h.symm ▸ ha
    · exact congrArg (fun z : T => z.val) h.symm ▸ hb
  have ham := (mem a).mpr (.inl rfl)
  have hbm := (mem b).mpr (.inr rfl)
  obtain ⟨v,_,hv⟩ := well B hsub ⟨a,ham⟩
  have h₁ := hv a ⟨ham,fun x hx => ((mem x).mp hx).elim Or.inl (fun h => .inr (h.symm ▸ hab.2))⟩
  have h₂ := hv b ⟨hbm,fun x hx => ((mem x).mp hx).elim (fun h => .inr (h.symm ▸ hba.2)) Or.inl⟩
  exact hab.1 (h₁.trans h₂.symm)

include M in
private theorem strict_linear {D R : T} (well : WellOrderOf D R)
    {a b : T} (ha : a.val ∈ D.val) (hb : b.val ∈ D.val) (hn : a ≠ b) :
    strictEdge R a b ∨ strictEdge R b a := by
  let B := pairObj M a b
  have mem := pairObj_mem M a b
  have hsub : B.val ⊆ D.val := by
    intro z hz
    let x : T := ⟨z,C.transitive hz B.property⟩
    change x.val ∈ D.val
    rcases (mem x).mp hz with h|h
    · exact congrArg (fun z : T => z.val) h.symm ▸ ha
    · exact congrArg (fun z : T => z.val) h.symm ▸ hb
  have ham := (mem a).mpr (.inl rfl)
  have hbm := (mem b).mpr (.inr rfl)
  obtain ⟨v,hv,_⟩ := well B hsub ⟨a,ham⟩
  rcases (mem v).mp hv.1 with h|h
  · subst v
    exact .inl ⟨hn, (hv.2 b hbm).resolve_left (Ne.symm hn)⟩
  · subst v
    exact .inr ⟨Ne.symm hn, (hv.2 a ham).resolve_left hn⟩

include M in
private theorem strict_trans {D R : T} (well : WellOrderOf D R)
    {a b c : T} (ha : a.val ∈ D.val) (hb : b.val ∈ D.val) (hc : c.val ∈ D.val)
    (hab : strictEdge R a b) (hbc : strictEdge R b c) :
    strictEdge R a c := by
  by_cases he : a=c
  · subst c; exact (strict_asymm M well ha hb hab hbc).elim
  rcases strict_linear M well ha hc he with h|hca
  · exact h
  let B := tripleObj M a b c
  have mem := tripleObj_mem M a b c
  have hsub : B.val ⊆ D.val := by
    intro z hz
    let x : T := ⟨z,C.transitive hz B.property⟩
    change x.val ∈ D.val
    rcases (mem x).mp hz with h|h|h
    · exact congrArg (fun z : T => z.val) h.symm ▸ ha
    · exact congrArg (fun z : T => z.val) h.symm ▸ hb
    · exact congrArg (fun z : T => z.val) h.symm ▸ hc
  have ham := (mem a).mpr (.inl rfl)
  have hbm := (mem b).mpr (.inr (.inl rfl))
  have hcm := (mem c).mpr (.inr (.inr rfl))
  obtain ⟨v,hv,_⟩ := well B hsub ⟨a,ham⟩
  rcases (mem v).mp hv.1 with h|h|h
  · subst v
    exact (strict_asymm M well hc ha hca ⟨Ne.symm hca.1,(hv.2 c hcm).resolve_left hca.1⟩).elim
  · subst v
    exact (strict_asymm M well ha hb hab ⟨Ne.symm hab.1,(hv.2 a ham).resolve_left hab.1⟩).elim
  · subst v
    exact (strict_asymm M well hb hc hbc ⟨Ne.symm hbc.1,(hv.2 b hbm).resolve_left hbc.1⟩).elim

include M in
theorem ground_owned_ordinal_bij (AC : GroundWellOrdering C) (D : T) :
    ∃ β F : T, β.val.IsOrdinal ∧ Bij C F D β := by
  obtain ⟨R,well⟩ := AC D
  obtain ⟨S,hS⟩ := strict_code M R
  have hWF : InternalWF C D S := by
    intro B hBD hne
    obtain ⟨a,ha,_⟩ := well B hBD hne
    refine ⟨a,ha.1,fun b hb hba => ?_⟩
    have hb' := (hS b a).mp hba
    exact strict_asymm M well (hBD hb) (hBD ha.1) hb'
      ⟨Ne.symm hb'.1,(ha.2 b hb).resolve_left hb'.1⟩
  obtain ⟨β,F,h⟩ := owned_literal_order_type M D S (external_wf_of_internal C M hWF)
    (by
      intro a b c h₁ h₂
      exact (hS _ _).mpr (strict_trans M well a.property b.property c.property ((hS _ _).mp h₁) ((hS _ _).mp h₂)))
    (by
      intro a b h
      exact (strict_linear M well a.property b.property (fun e => h (Subtype.ext e))).imp
        ((hS _ _).mpr) ((hS _ _).mpr))
  exact ⟨β,F,h.ordinal,h.bij⟩

private def composeInverseF : Formula 4 :=
  .ex (.ex ((pairAt 2 1 0).and (UltrapowerSentence.boundedEx 5
    ((pairMemAt 4 2 0).and (pairMemAt 5 1 0)))))

include M in
theorem bij_compose_inverse {F G A B D : T}
    (hF : Bij C F A B) (hG : Bij C G D B) :
    ∃ H : T, Bij C H A D := by
  let R (x z : T) := ∃ y : T, y.val ∈ B.val ∧
    ZFSet.pair x.val y.val ∈ F.val ∧ ZFSet.pair z.val y.val ∈ G.val
  obtain ⟨H,hH,read⟩ := PriorInternalInjection.injection_of_bounded_formula C M A D composeInverseF ![F,G,B] R (by
    intro p x z hp
    simp only [composeInverseF,realize,ground_realize_pairAt C M,UltrapowerSentence.realize_boundedEx C,realize_pairMemAt C M]
    change (∃ a b : T, p.val = ZFSet.pair a.val b.val ∧ R a b) ↔ R x z
    constructor
    · rintro ⟨a,b,he,h⟩
      obtain ⟨ha,hb⟩ := ZFSet.pair_inj.mp (he.symm.trans hp)
      rwa [show a=x from Subtype.ext ha,show b=z from Subtype.ext hb] at h
    · exact fun h => ⟨x,z,hp,h⟩) (by
    intro x hx
    obtain ⟨y,hy,he⟩ := hF.fn.total x.val hx
    let y' : T := ⟨y,C.transitive hy B.property⟩
    obtain ⟨z,hz,hze⟩ := hG.onto y' hy
    exact ⟨z,hz,y',hy,he,hze⟩)
    (by
      rintro x _ y z hy hz ⟨w,hw,h₁,h₂⟩ ⟨v,_,h₃,h₄⟩
      have e : w=v := Subtype.ext (hF.fn.single _ _ _ h₁ h₃)
      exact hG.one y hy z hz w hw ⟨h₂,e.symm ▸ h₄⟩)
    (by
      rintro x y hx hy z _ ⟨w,hw,h₁,h₂⟩ ⟨v,_,h₃,h₄⟩
      have e : w=v := Subtype.ext (hG.fn.single _ _ _ h₂ h₄)
      exact hF.one x hx y hy w hw ⟨h₁,e.symm ▸ h₃⟩)
  refine ⟨H,hH.1,?_,hH.2⟩
  intro z hz
  obtain ⟨y,hy,hzy⟩ := hG.fn.total z.val hz
  let y' : T := ⟨y,C.transitive hy B.property⟩
  obtain ⟨x,hx,hxy⟩ := hF.onto y' hy
  exact ⟨x,hx,(read x z).mpr ⟨hx,hz,y',hy,hxy,hzy⟩⟩

include M in
theorem least_ordinal_bij (D β : T) (hβ : β.val.IsOrdinal) (h : ∃ F : T, Bij C F D β) :
    ∃ κ F : T, Cardinal C κ ∧ κ.val ⊆ β.val ∧ Bij C F D κ := by
  let A : Set T := { a | a.val.IsOrdinal ∧ a.val ⊆ β.val ∧ ∃ F : T, Bij C F D a }
  have hn : A.Nonempty := ⟨β,hβ,fun _ hp => hp,h⟩
  obtain ⟨k,hk,least⟩ := (InvImage.wf (fun a : T => a.val) ZFSet.mem_wf).has_min A hn
  obtain ⟨F,hF⟩ := hk.2.2
  refine ⟨k,F,⟨hk.1,?_⟩,hk.2.1,hF⟩
  rintro a ha ⟨G,hG⟩
  have hao := hk.1.mem ha
  have has : a.val ⊆ β.val := fun _ hx => hk.2.1 (hk.1.mem_trans hx ha)
  exact least a ⟨hao,has,bij_compose_inverse M hF hG⟩ ha

#print axioms least_ordinal_bij
#print axioms ground_owned_ordinal_bij

end KYGroundModel.PriorActualWellOrder
