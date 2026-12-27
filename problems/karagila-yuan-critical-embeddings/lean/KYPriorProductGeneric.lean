import KYPriorNativeGeneric
import KYActualProductSections
import KYCodedPositiveZF
import KYPriorCollapseInPrior

/-! Literal product genericity over a proper prior ground. A D-section
is formed in the lifted ground; the projecting hit set is formed in
the prior ground using the actual prior-owned high filter PriorEastonForcingCodes.code.
Neither ground is asked to contain arbitrary ambient subsets. -/
namespace KYGroundModel.PriorProductGeneric

open Set
open GroundDischarge GroundForcing ForcingTransfer
open KYGroundModel.BoundedUltrapower (Tr Pairs pairs_of_zf)
open KYGroundModel.WBaseClosure (modelSep)
open KYGroundModel.PriorEastonForcingCodes
open KYGroundModel.PriorGenericTransport
open KaragilaYuan.InternalLos
open KaragilaYuan.GroundUltrapower.Actual
open KaragilaYuan.GroundUltrapower.Actual.GroundConditionCut
open KaragilaYuan.GroundUltrapower.Actual.ProductSections
open KaragilaYuan.GroundUltrapower.Actual.PosetPresentation (OrdinaryGeneric)
open scoped Classical

universe u v
variable {P₀ Q₀ : Type u} {C : CodedGround P₀} {D : CodedGround Q₀}

def unionEqAt {n : ℕ} (z a b : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 z.succ)
    (Axioms.disj (.mem 0 a.succ) (.mem 0 b.succ)))

theorem realize_unionEqAt (V : CodedGround P₀) {n : ℕ} (z a b : Fin n)
    (η : Fin n → GroundType V) :
    realize GroundMem (unionEqAt z a b) η ↔ (η z).val = (η a).val ∪ (η b).val := by
  simp only [unionEqAt,Axioms.realize_all,Axioms.realize_equiv,Axioms.realize_disj,realize]
  change (∀ x : GroundType V, x.val ∈ (η z).val ↔
    x.val ∈ (η a).val ∨ x.val ∈ (η b).val) ↔ _
  constructor
  · intro h
    ext x
    rw [ZFSet.mem_union]
    constructor
    · intro hx
      exact (h ⟨x,V.transitive hx (η z).property⟩).mp hx
    · intro hx
      have hx' : x ∈ V.ground := hx.elim
        (fun h => V.transitive h (η a).property) (fun h => V.transitive h (η b).property)
      exact (h ⟨x,hx'⟩).mpr hx
  · intro h x
    rw [h,ZFSet.mem_union]

/-- Source projection: head candidate, J PriorEastonForcingCodes.code, dense-set trace code.
The intermediate element of that trace is exactly the union of the
head and a high filter member. -/
def projectAt : Formula 3 :=
  .ex (.ex ((Formula.mem 1 3).and ((Formula.mem 0 4).and (unionEqAt 0 2 1))))

theorem realize_projectAt (V : CodedGround P₀) (p J E : GroundType V) :
    realize GroundMem projectAt (vec3 p J E) ↔
      ∃ t z : GroundType V, t.val ∈ J.val ∧ z.val ∈ E.val ∧ z.val = p.val ∪ t.val := by
  simp only [projectAt,realize,realize_unionEqAt V]
  rfl

variable (head : GroundType C) (tail full : GroundType D)

/-- An actual prior-owned high filter PriorEastonForcingCodes.code has no extraneous elements.
This is a set of literal condition codes, not a claim about all subsets. -/
def ExactHighCode (J : Set (Typed tail.val)) (S : GroundType C) : Prop :=
  ∀ z : ZFSet.{u}, z ∈ S.val ↔ ∃ t : (Typed tail.val), t ∈ J ∧ PriorEastonForcingCodes.code t = z

/-- Only exact traces on the literal full forcing are needed in the
prior ground. In particular, ground inclusion suffices, but it is
not built into the product-meeting lemma. -/
def FullTracesInPrior : Prop :=
  ∀ E : GroundType D, ∃ E₀ : GroundType C, ∀ q : (Typed full.val),
    PriorEastonForcingCodes.code q ∈ E₀.val ↔ PriorEastonForcingCodes.code q ∈ E.val

theorem fullTracesInPrior_of_ground_subset (sub : D.ground ⊆ C.ground) :
    FullTracesInPrior (C := C) full := by
  intro E
  exact ⟨⟨E.val,sub E.property⟩,fun _ => Iff.rfl⟩

/-- If the high carrier itself belongs to the prior ground, an ordinary
trace code for J can be trimmed to an exact literal code by Separation. -/
theorem exactHighCode_of_ground_trace (Z : GroundModelZF C)
    (hTail : tail.val ∈ C.ground) (J : Set (Typed tail.val)) (S : GroundType C)
    (hS : ∀ t : (Typed tail.val), PriorEastonForcingCodes.code t ∈ S.val ↔ t ∈ J) :
    ∃ S' : GroundType C, ExactHighCode tail J S' := by
  obtain ⟨D',hD'⟩ := modelSep (n:=1) C Z (.mem 0 1) (fun _ => S) ⟨tail.val,hTail⟩
  refine ⟨D',fun z => ?_⟩
  constructor
  · intro hz
    let z' : GroundType C := ⟨z,C.transitive hz D'.property⟩
    have hz' : z ∈ tail.val ∧ z ∈ S.val := (hD' z').mp hz
    obtain ⟨q,hq⟩ := code_surjective hz'.1
    exact ⟨q,(hS q).mp (hq.symm ▸ hz'.2),hq⟩
  · rintro ⟨q,hJ,rfl⟩
    have hq := code_mem q
    exact (hD' ⟨PriorEastonForcingCodes.code q,C.transitive hq hTail⟩).mpr ⟨hq,(hS q).mpr hJ⟩

variable (e : (Typed head.val) × (Typed tail.val) ≃o (Typed full.val))
variable (recombine : ∀ p t, PriorEastonForcingCodes.code (e (p,t)) = PriorEastonForcingCodes.code p ∪ PriorEastonForcingCodes.code t)

include e recombine in
/-- The hit-projection on the source belongs to the actual prior
model, computed from the literal recombination and prior-owned codes
for the high filter and one dense-set trace. -/
theorem source_projection (Z : GroundModelZF C) (J : Set (Typed tail.val)) (S : GroundType C)
    (hS : ExactHighCode tail J S) (E₀ : GroundType C) (E : GroundType D)
    (trace : ∀ q : (Typed full.val), PriorEastonForcingCodes.code q ∈ E₀.val ↔ PriorEastonForcingCodes.code q ∈ E.val) :
    ∃ B : GroundType C, ∀ p : (Typed head.val), PriorEastonForcingCodes.code p ∈ B.val ↔
      ∃ t ∈ J, PriorEastonForcingCodes.code (e (p,t)) ∈ E.val := by
  obtain ⟨B,hB⟩ := modelSep (n:=2) C Z projectAt (vec2 S E₀) head
  refine ⟨B,fun p => ?_⟩
  let p' : GroundType C := ⟨PriorEastonForcingCodes.code p,C.transitive (code_mem p) head.property⟩
  constructor
  · intro hp
    obtain ⟨t,z,ht,hz,he⟩ := (realize_projectAt C p' S E₀).mp ((hB p').mp hp).2
    obtain ⟨r,hr,er⟩ := (hS t.val).mp ht
    have eq : z.val = PriorEastonForcingCodes.code (e (p,r)) := he.trans ((recombine p r).trans
      (congrArg (fun x : ZFSet.{u} => PriorEastonForcingCodes.code p ∪ x) er)).symm
    exact ⟨r,hr,(trace (e (p,r))).mp (eq ▸ hz)⟩
  · rintro ⟨t,ht,hE⟩
    have hEt := (trace (e (p,t))).mpr hE
    have st := (hS (PriorEastonForcingCodes.code t)).mpr ⟨t,ht,rfl⟩
    let t' : GroundType C := ⟨PriorEastonForcingCodes.code t,C.transitive st S.property⟩
    let z' : GroundType C := ⟨PriorEastonForcingCodes.code (e (p,t)),C.transitive hEt E₀.property⟩
    exact (hB p').mpr ⟨code_mem p,(realize_projectAt C p' S E₀).mpr
      ⟨t',z',st,hEt,recombine p t⟩⟩

variable (k : GroundType D)
variable (headsAdmitted : ∀ p : (Typed head.val), PriorEastonForcingCodes.code p ∈ D.ground)
variable (low : ∀ (p : (Typed head.val)) x, x ∈ PriorEastonForcingCodes.code p → StageBelow k.val x)
variable (high : ∀ (t : (Typed tail.val)) x, x ∈ PriorEastonForcingCodes.code t → ¬ StageBelow k.val x)

include e recombine k low high in
private theorem high_cut_recombine (p : (Typed head.val)) (t : (Typed tail.val)) :
    (PriorEastonForcingCodes.code (e (p,t))).sep (fun x => ¬ StageBelow k.val x) = PriorEastonForcingCodes.code t := by
  rw [recombine p t]
  ext x
  rw [ZFSet.mem_sep,ZFSet.mem_union]
  constructor
  · rintro ⟨hx,hn⟩
    exact hx.elim (fun h => (hn (low p x h)).elim) id
  · intro hx
    exact ⟨.inr hx,high t x hx⟩

include e recombine k low high in
private theorem low_subset_recombine (p q : (Typed head.val)) (t : (Typed tail.val)) :
    PriorEastonForcingCodes.code p ⊆ PriorEastonForcingCodes.code (e (q,t)) ↔ q ≤ p := by
  rw [recombine q t,le_iff_code]
  constructor
  · intro h x hx
    exact (ZFSet.mem_union.mp (h hx)).elim id (fun ht =>
      (high t x ht (low p x hx)).elim)
  · intro h x hx
    exact ZFSet.mem_union.mpr (.inl (h hx))

include e recombine k headsAdmitted low high in
/-- The lifted D-section at a literal admitted head condition is formed
by actual Separation. There is no need for the set of *all* head
conditions to be admitted to the lifted model. -/
theorem lifted_tail_section (Z : GroundModelZF D) (p : (Typed head.val)) (E : GroundType D) :
    ∃ B : GroundType D, ∀ t : (Typed tail.val), PriorEastonForcingCodes.code t ∈ B.val ↔
      ∃ q ≤ p, PriorEastonForcingCodes.code (e (q,t)) ∈ E.val := by
  have tr : Tr D.ground := fun _ _ h₁ h₂ => D.transitive h₁ h₂
  have pairs : Pairs D.ground := pairs_of_zf tr Z
  let p' : GroundType D := ⟨PriorEastonForcingCodes.code p,headsAdmitted p⟩
  obtain ⟨S,hs⟩ := modelSep (n:=4) D Z sectionFormula (vec4 p' k E full) tail
  refine ⟨S,fun t => ?_⟩
  let t' : GroundType D := ⟨PriorEastonForcingCodes.code t,D.transitive (code_mem t) tail.property⟩
  constructor
  · intro ht
    obtain ⟨w,hwE,hwF,hpw,htw⟩ :=
      (realize_sectionFormula tr pairs t' p' k E full).mp ((hs t').mp ht).2
    obtain ⟨s,hs'⟩ := code_surjective hwF
    let q : (Typed head.val) := (e.symm s).1
    let r : (Typed tail.val) := (e.symm s).2
    have eq : PriorEastonForcingCodes.code (e (q,r)) = w.val := (congrArg PriorEastonForcingCodes.code (e.apply_symm_apply s)).trans hs'
    have he : PriorEastonForcingCodes.code t = PriorEastonForcingCodes.code r := htw.trans
      ((congrArg (fun z : ZFSet.{u} => z.sep (fun x => ¬ StageBelow k.val x)) eq).symm.trans
        (high_cut_recombine head tail full e recombine k low high q r))
    have htr : t = r := code_injective he
    refine ⟨q,(low_subset_recombine head tail full e recombine k low high p q r).mp (eq.symm ▸ hpw),?_⟩
    exact htr.symm ▸ (eq.symm ▸ hwE)
  · rintro ⟨q,hq,hE⟩
    let w : GroundType D := ⟨PriorEastonForcingCodes.code (e (q,t)),D.transitive (code_mem (e (q,t))) full.property⟩
    have hh := (low_subset_recombine head tail full e recombine k low high p q t).mpr hq
    have ht := (high_cut_recombine head tail full e recombine k low high q t).symm
    exact (hs t').mpr ⟨code_mem t,(realize_sectionFormula tr pairs t' p' k E full).mpr
      ⟨w,hE,code_mem (e (q,t)),hh,ht⟩⟩

include e recombine k headsAdmitted low high in
/-- One supplied ordinary native head generic and a source-owned
lifted tail generic give exact ordinary genericity on the combined
literal forcing. All density codes are native owned sets. -/
theorem prior_product_externalF (Z₀ : GroundModelZF C) (Z₁ : GroundModelZF D)
    (traces : FullTracesInPrior (C := C) full) {F : Set (Typed head.val)} {J : Set (Typed tail.val)}
    (gF : ExternalF C head F) (gJ : ExternalF D tail J)
    (S : GroundType C) (hS : ExactHighCode tail J S) :
    ExternalF D full (e '' (F ×ˢ J)) where
  nonempty := by
    obtain ⟨p,hp⟩ := gF.nonempty
    obtain ⟨t,ht⟩ := gJ.nonempty
    exact ⟨e (p,t), (p,t),⟨hp,ht⟩,rfl⟩
  up := by
    rintro _ q ⟨p,hp,rfl⟩ hpq
    have hpr : p ≤ e.symm q := e.le_iff_le.mp ((e.apply_symm_apply q).symm ▸ hpq)
    exact ⟨e.symm q,⟨gF.up hp.1 hpr.1,gJ.up hp.2 hpr.2⟩,e.apply_symm_apply q⟩
  directed := by
    rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    obtain ⟨a,ha,ha₁,ha₂⟩ := gF.directed hp.1 hq.1
    obtain ⟨b,hb,hb₁,hb₂⟩ := gJ.directed hp.2 hq.2
    exact ⟨e (a,b),⟨(a,b),⟨ha,hb⟩,rfl⟩,e.le_iff_le.mpr ⟨ha₁,hb₁⟩,
      e.le_iff_le.mpr ⟨ha₂,hb₂⟩⟩
  meet := by
    intro E dense
    obtain ⟨E₀,trace⟩ := traces E
    obtain ⟨B,spec⟩ := source_projection head tail full e recombine Z₀ J S hS E₀ E trace
    have hB (p : (Typed head.val)) : ∃ q ≤ p, PriorEastonForcingCodes.code q ∈ B.val := by
      obtain ⟨A,hA⟩ := lifted_tail_section head tail full e recombine k headsAdmitted low high Z₁ p E
      have hA' (t : (Typed tail.val)) : ∃ r ≤ t, PriorEastonForcingCodes.code r ∈ A.val := by
        obtain ⟨s,hs,hm⟩ := dense (e (p,t))
        let a := e.symm s
        have he : e a = s := e.apply_symm_apply s
        have hle : a ≤ (p,t) := e.le_iff_le.mp (he.symm ▸ hs)
        exact ⟨a.2,hle.2,(hA a.2).mpr ⟨a.1,hle.1,he.symm ▸ hm⟩⟩
      obtain ⟨r,hr,hAr⟩ := gJ.meet A hA'
      obtain ⟨q,hqp,he⟩ := (hA r).mp hAr
      exact ⟨q,hqp,(spec q).mpr ⟨r,hr,he⟩⟩
    obtain ⟨p,hp,hBp⟩ := gF.meet B hB
    obtain ⟨t,ht,he⟩ := (spec p).mp hBp
    exact ⟨e (p,t),⟨(p,t),⟨hp,ht⟩,rfl⟩,he⟩

variable {G : Type v} [Group G] [MulAction G (Typed full.val)]

include e recombine k headsAdmitted low high in
/-- Reuse the native proper-ground interface to feed the same actual
product F×J directly to the canonical lifted symmetric presentation. -/
theorem prior_product_ordinary (Z₀ : GroundModelZF C) (Z₁ : GroundModelZF D)
    (traces : FullTracesInPrior (C := C) full) {F : Set (Typed head.val)} {J : Set (Typed tail.val)}
    (gF : ExternalF C head F) (gJ : ExternalF D tail J)
    (S : GroundType C) (hS : ExactHighCode tail J S)
    (A : Presentation (Typed full.val) G) (carrier : A.carrier = D.ground)
    (literal : A.enc = PriorEastonForcingCodes.code (Q:=full.val)) :
    OrdinaryGeneric A (e '' (F ×ˢ J)) :=
  (externalF_iff_ordinary D full A carrier literal _).mp
    (prior_product_externalF head tail full e recombine k headsAdmitted low high Z₀ Z₁ traces gF gJ S hS)

section ActualPrior
open PriorGroundUltrapower (GroundWellOrdering)
open UltrapowerSentence (NormalOn)

variable {Ω K U : GroundType C}
variable (Z₀ : GroundModelZF C) (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
    (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

local notation "D₁" => PriorEastonTransport.liftedGround Z₀ AC hΩ hΩK hU

/-- Actual prior ultrapower application. Prior ownership of every
target dense-set code and of the actual tail condition set is proved
from the relative collapse, not an additional assumption. The prior
high-filter set need only initially give the exact membership trace
on the literal tail, as it can be trimmed internally. -/
theorem actual_prior_product_externalF
    (head : GroundType C) (tail full k : GroundType D₁)
    (e : Typed head.val × Typed tail.val ≃o Typed full.val)
    (recombine : ∀ p t, PriorEastonForcingCodes.code (e (p,t)) =
      PriorEastonForcingCodes.code p ∪ PriorEastonForcingCodes.code t)
    (literalHeadFixed : ∀ p : Typed head.val,
      (PriorEastonTransport.j Z₀ AC hΩ hΩK hU
        ⟨PriorEastonForcingCodes.code p,C.transitive (code_mem p) head.property⟩).val =
          PriorEastonForcingCodes.code p)
    (low : ∀ (p : Typed head.val) x, x ∈ PriorEastonForcingCodes.code p → StageBelow k.val x)
    (high : ∀ (t : Typed tail.val) x, x ∈ PriorEastonForcingCodes.code t → ¬ StageBelow k.val x)
    {F : Set (Typed head.val)} {J : Set (Typed tail.val)}
    (gF : ExternalF C head F) (gJ : ExternalF D₁ tail J)
    (S : GroundType C) (hS : ∀ t : Typed tail.val, PriorEastonForcingCodes.code t ∈ S.val ↔ t ∈ J) :
    ExternalF D₁ full (e '' (F ×ˢ J)) := by
  have sub := ActualPriorGroundCollapse.lifted_ground_subset_prior (M := Z₀) AC hΩ hΩK hU
  obtain ⟨S',hS'⟩ := exactHighCode_of_ground_trace tail Z₀ (sub tail.property) J S hS
  have hHead (p : Typed head.val) : PriorEastonForcingCodes.code p ∈ (D₁).ground := by
    let p' : GroundType C := ⟨PriorEastonForcingCodes.code p,C.transitive (code_mem p) head.property⟩
    have hp := (PriorEastonTransport.j Z₀ AC hΩ hΩK hU p').property
    exact (literalHeadFixed p) ▸ hp
  exact prior_product_externalF head tail full e recombine k hHead low high Z₀
    (PriorEastonTransport.liftedZF Z₀ AC hΩ hΩK hU) (fullTracesInPrior_of_ground_subset full sub)
    gF gJ S' hS'

end ActualPrior

#print axioms exactHighCode_of_ground_trace
#print axioms source_projection
#print axioms lifted_tail_section
#print axioms prior_product_externalF
#print axioms prior_product_ordinary
#print axioms actual_prior_product_externalF
end KYGroundModel.PriorProductGeneric
