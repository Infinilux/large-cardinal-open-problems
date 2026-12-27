import KYActualCheckImage
import KYActualLiftCore
import KYPriorLiteralSeed
import KYPriorGenericTransport

set_option quotPrecheck false

/-! Lift the actual prior elementary map between arbitrary paired transitive
presentations, not just the ambient full universe. Literal check names and the
same W's seed-defined measure are retained. -/
namespace KYGroundModel.ForcingTransfer.RelativeSeed

open Set
open KYGroundModel.GroundDischarge KYGroundModel.BoundedUltrapower
open KYGroundModel.WBaseClosure KYForcingNames
open UniformSupportChoice.ActualNameBridge
open KaragilaYuan.InternalLos
open KaragilaYuan.GroundUltrapower.Actual.PosetPresentation (OrdinaryGeneric actualWSet)
open scoped Classical

universe u v w
variable {P R : Type u} {G : Type v} {L : Type w}
variable [Preorder P] [Preorder R] [Group G] [Group L] [MulAction G P] [MulAction L (P × R)]
variable {A : Presentation P G} {B : Presentation (P × R) L}

section Check
variable {Q : Type u} {H : Type w} [Preorder Q] [Group H] [MulAction H Q]
variable (C : Presentation Q H)

theorem _checkHS (q : Q) (fix : ∀ g : H, g • q = q) (x : C.Object) :
    Name.HS (Generated C.chain) (Name.check q x.val) :=
  KYGroundModel.check_hs C.chain q fix x.val

theorem check_pool (q : Q) (fix : ∀ g : H, g • q = q) (x : C.Object) :
    Name.check q x.val ∈ C.Pool :=
  ⟨GroundCheck.arbitrary_checkName_admitted C.codeGround C.model
    (Transport.checkRootCoding C) q x.property,_checkHS C q fix x⟩

def checkValue (F : Set Q) (q : Q) (hq : q ∈ F) (fix : ∀ g : H, g • q = q) (x : C.Object) :
    actualWSet C F :=
  ⟨x.val,(inW_iff_image C.codeGround.arena (Generated C.chain) F x.val).2
    ⟨Name.check q x.val,check_pool C q fix x,Name.val_check hq _⟩⟩

theorem w_transitive (F : Set Q) : Tr (actualWSet C F) := by
  intro a b hab hb
  exact transitive hb hab

end Check

section Lift
variable (T : Transport A B) (r₁ : R)
variable (factorCode : ∀ p, (T.map (A.condition p)).val = B.enc (p,r₁))
variable (F : Set P) (J : Set R) (hr : r₁ ∈ J)
variable (gF : OrdinaryGeneric A F) (gFJ : OrdinaryGeneric B (F ×ˢ J))

local notation "W" => actualWSet A F
local notation "Y" => actualWSet B (F ×ˢ J)

noncomputable def pairedLiftData : FirstOrder.LiftData (P:=P) (R:=R) :=
  T.productLiftData r₁ factorCode F J hr gF.truthGeneric gFJ.truthGeneric

private def toValue (x : W) : FirstOrder.values A.Pool F :=
  ⟨x.val,(inW_iff_image A.codeGround.arena (Generated A.chain) F x.val).1 x.property⟩

private def ofValue (x : FirstOrder.values B.Pool (F ×ˢ J)) : Y :=
  ⟨x.val,(inW_iff_image B.codeGround.arena (Generated B.chain) (F ×ˢ J) x.val).2 x.property⟩

noncomputable def pairedLift : W → Y :=
  fun x => ofValue F J ((pairedLiftData T r₁ factorCode F J hr gF gFJ).elementaryLift (toValue F x))

local notation "e" => pairedLift T r₁ factorCode F J hr gF gFJ

theorem pairedLift_elementary {n : ℕ} (φ : Formula n) (ρ : Fin n → W) :
    realize (@Mem Y) φ (fun i => e (ρ i)) ↔ realize (@Mem W) φ ρ := by
  change realize (WMem (V := B.codeGround.arena) (S := Generated B.chain) (F := F ×ˢ J)) φ
      (fun i => e (ρ i)) ↔
    realize (WMem (V := A.codeGround.arena) (S := Generated A.chain) (F := F)) φ ρ
  have t := satW_translate B.codeGround.arena (Generated B.chain) (F ×ˢ J) φ (fun i => e (ρ i))
  have s := satW_translate A.codeGround.arena (Generated A.chain) F φ ρ
  have h := ((pairedLiftData T r₁ factorCode F J hr gF gFJ).elementaryLift_elementary
    (translateFormula φ) (fun i => toValue F (ρ i))).symm
  change FirstOrder.Sat (FirstOrder.values B.Pool (F ×ˢ J)) (translateFormula φ)
    (fun i => (e (ρ i)).val) ↔
    FirstOrder.Sat (FirstOrder.values A.Pool F) (translateFormula φ) (fun i => (ρ i).val) at h
  rw [admittedHS_values B.codeGround.arena (Generated B.chain) (F ×ˢ J),
    admittedHS_values A.codeGround.arena (Generated A.chain) F] at h
  exact t.symm.trans (h.trans s)

theorem pairedLift_check (p : P) (hp : p ∈ F) (hfix : ∀ g : G, g • p = p) (x : A.Object) :
    (e (checkValue A F p hp hfix x)).val = (T.map x).val := by
  let τ := Name.check p x.val
  let D := pairedLiftData T r₁ factorCode F J hr gF gFJ
  have eq : toValue F (checkValue A F p hp hfix x) =
      (⟨Name.val F τ,⟨τ,check_pool A p hfix x,rfl⟩⟩ : FirstOrder.values A.Pool F) :=
    Subtype.ext (Name.val_check hp _).symm
  change (D.elementaryLift (toValue F (checkValue A F p hp hfix x))).val = _
  refine (congrArg (fun a => (D.elementaryLift a).val) eq).trans ?_
  refine (D.elementaryLift_val τ (check_pool A p hfix x)).trans ?_
  have hi : T.map (A.condition p) = B.condition (p,r₁) := Subtype.ext (factorCode p)
  change Name.val (F ×ˢ J) (T.nameImage (Name.check p x.val)) = _
  rw [T.nameImage_check_literal p (p,r₁) hi x]
  have ht : (p,r₁) ∈ F ×ˢ J := ⟨hp,hr⟩
  exact Name.val_check ht _

def Amenable : Prop :=
  ∀ a : W, ∃ graph : W, ∀ z, z ∈ graph.val ↔
    ∃ x : W, x.val ∈ a.val ∧ z = ZFSet.pair x.val (e x).val

theorem pairedLift_value_source
    (am : Amenable T r₁ factorCode F J hr gF gFJ)
    (model : ZFSyntax.WModelOfZF (@Mem W)) (x : W) :
    (e x).val ∈ W := by
  let C := evaluatedSetCarrier A.codeGround.arena A.chain F
  let singleton : W := ⟨{x.val},singleton_ground C model x.property⟩
  obtain ⟨graph,hgraph⟩ := am singleton
  have h : ZFSet.pair x.val (e x).val ∈ graph.val :=
    (hgraph _).2 ⟨x,ZFSet.mem_singleton.2 rfl,rfl⟩
  exact (GroundHS.pair_components_ground C graph.property h).2

/-- The literal ordinal of the prior model supplies the actual index
and the literal target seed once the paired presentation is in place. -/
theorem pairedLift_seed_membership
    (p : P) (hp : p ∈ F) (hfix : ∀ g : G, g • p = p)
    (hfix' : ∀ g : L, g • (p,r₁) = (p,r₁))
    (K : A.Object) (hK' : K.val ∈ B.carrier)
    (seedIn : K.val ∈ (T.map K).val) :
    (checkValue B (F ×ˢ J) (p,r₁) ⟨hp,hr⟩ hfix' ⟨K.val,hK'⟩).val ∈
      (e (checkValue A F p hp hfix K)).val := by
  change K.val ∈ (e (checkValue A F p hp hfix K)).val
  rwa [pairedLift_check T r₁ factorCode F J hr gF gFJ p hp hfix K]

theorem pairedLift_fixes_below
    (p : P) (hp : p ∈ F) (hfix : ∀ g : G, g • p = p)
    (K : A.Object) (fixGround : ∀ a : A.Object, a.val ∈ K.val → (T.map a).val = a.val)
    (x : W) (hx : x.val ∈ K.val) : (e x).val = x.val := by
  let y : A.Object := ⟨x.val,A.transitive hx K.property⟩
  have ex : x = checkValue A F p hp hfix y := Subtype.ext rfl
  exact (congrArg (fun a : W => (e a).val) ex).trans
    ((pairedLift_check T r₁ factorCode F J hr gF gFJ p hp hfix y).trans (fixGround y hx))

/-- Apply source ZF Separation to the actual admitted relative lift graph
on the actual internal powerset. No measure set or graph admission for the
whole class is assumed. -/
theorem pairedLift_seed_measure
    (am : Amenable T r₁ factorCode F J hr gF gFJ)
    (model : ZFSyntax.WModelOfZF (@Mem W)) (K : W) :
    ∃ U : W, ∀ a : W, a.val ∈ U.val ↔ a.val ⊆ K.val ∧ K.val ∈ (e a).val := by
  obtain ⟨power,hPower⟩ := powers_of_zf (w_transitive A F) model K
  obtain ⟨graph,hgraph⟩ := am power
  obtain ⟨U,hU⟩ := sep_of_zf model (derivedSeedFormula applicationF) (vec2 K graph) power
  refine ⟨U,fun a => ?_⟩
  change Mem a U ↔ a.val ⊆ K.val ∧ K.val ∈ (e a).val
  rw [hU a,hPower a]
  change a.val ⊆ K.val ∧ realize Mem (derivedSeedFormula applicationF) (vec3 a K graph) ↔ _
  rw [realize_derivedSeedFormula]
  apply and_congr_right
  intro ha
  constructor
  · rintro ⟨y,hy,hs⟩
    have h := (applicationF_correct model graph a y).1 hy
    obtain ⟨x,_,hex⟩ := (hgraph _).1 h
    obtain ⟨hea,hey⟩ := ZFSet.pair_inj.1 hex
    have ex : a = x := Subtype.ext hea
    subst x
    change K.val ∈ y.val at hs
    rwa [hey] at hs
  · intro hs
    let y : W := ⟨(e a).val,pairedLift_value_source T r₁ factorCode F J hr gF gFJ am model a⟩
    exact ⟨y,(applicationF_correct model graph a y).2 ((hgraph _).2 ⟨a,(hPower a).2 ha,rfl⟩),hs⟩

end Lift

#print axioms check_pool
#print axioms pairedLift_check
#print axioms pairedLift_elementary
#print axioms pairedLift_seed_measure

end KYGroundModel.ForcingTransfer.RelativeSeed
