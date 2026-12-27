import KY.SymmetricTransfer

/-! Producing the forcing condition from a single realized lift.
One guarded truth lemma gives the condition. It forces all the ZF
instances by the support basis, regardless of the generic chosen. -/
namespace KY.Guarded
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel LargeCardinal Model.Forcing Model.Forcing.Internal
universe u v w

/-- Only the inclusion, critical/amenability data and the support
construction remain. The models of ZF and map elementarity are supplied
to the builder by the theorems in this package. -/
def Geometry {A B : Structure.{u}} (f : A.Domain → B.Domain) : Prop :=
  ∃ (i : B.Domain → A.Domain) (inj : Function.Injective i)
      (full : ∀ a y, A.mem y (i a) ↔ ∃ x, B.mem x a ∧ i x = y),
    ∀ (z : A.Models ZF) (w : B.Models ZF) (el : Pe_d (M := A) (N := B) f),
      Nonempty (Realization z w ⟨f,el,i,inj,full⟩)

variable {M : Structure.{u}} (C : M.Models ZFC) {κ U : M.Domain} (m : Nm_measure_d κ U)
  {K : Guard} {P : Order M} {H : M.Domain} {D : Type v}
  (b : Basis K P H D) {T : Type w} {R : PO_pre T}
local_alias "Z" => ZFC.models_zf_l C
local_alias "N" => ultrapowerGround C m
local_alias "c" => nu_models_zfc_l C (Nm_measure_d.ultra m)
local_alias "j" => diag C m
local_alias "el" => diagElementary C m
local_alias "Q" => imageOrder C c j el P
local_alias "A" => Basis.pool Z b
local_alias "B" => imagePool C c j el A

theorem conditionFromLift {G : M.Domain → Prop} {J : (N).Domain → Prop}
    (g : Generic_d M P.B P.R P.z G) (h : Generic_d (N) (j P.B) (j P.R) (j P.z) J)
    (accept : ∀ t, G t → J (j t))
    (data : Geometry (A := model A G) (B := model B J) (lift C c j el A accept)) :
    ∃ p : P.Pos, G p.val ∧ forcesSentence (hsGuard K) P constructionSentence p.val := by
  have z := b.zf Z g
  have elem : Pe_d (M := model A G) (N := model B J) (lift C c j el A accept) :=
    elementaryLift C c j el A accept g h
  have w := elementaryZF elem z (ext B (ZFC.models_zf_l c) h)
  obtain ⟨i,inj,full,builder⟩ := data
  let L : RealLift z w := ⟨_,elem,i,inj,full⟩
  obtain ⟨d⟩ := builder z w elem
  have modelC : (model A G).Models (Plus constructionSentence) :=
    constructionIff.mpr ⟨z,
      L.construct d.crit d.hw d.wk d.rank d.pow d.sub d.cof d.s d.r d.c d.ground⟩
  obtain ⟨p,hp,force⟩ := (truth A Z g constructionSentence).2.mpr
    (modelC.2 _ (.inr rfl))
  exact ⟨⟨p,g.proper p hp⟩,hp,force⟩

theorem conditionAfterTail (s : Split P Q R) {top : T}
    (greatest : ∀ t, R.le t top)
    (embed : ∀ p, (s.join p top).val = j p.val)
    (e : Nat → M.Domain) (he : Function.Surjective e)
    (J : PO_filter R) (ok : s.MeetsSections J) (p : P.Pos)
    (data : ∀ F : PO_filter P.pre, F.mem p → GoodHead C m s J F →
      Geometry (A := model A (P.raw F)) (B := model B ((Q).raw (s.product F J)))
        (lift C c j el A (s.accepts greatest embed F J))) :
    ∃ q : P.Pos, P.pre.le q p ∧
      ∀ σ, Plus constructionSentence σ → forcesSentence (hsGuard K) P σ q.val := by
  obtain ⟨F,hp,good⟩ := liftAfterTail C m s greatest embed e he J ok p
  have g := good.1
  obtain ⟨t,ht,force⟩ := conditionFromLift C m b g good.2.1
    (s.accepts greatest embed F J) (data F hp good)
  obtain ⟨r,hr,rp,rt⟩ := g.directed _ _ (show P.raw F p.val from ⟨p,hp,rfl⟩) ht
  have pos := g.proper _ hr
  let q : P.Pos := ⟨r,pos⟩
  refine ⟨q,rp,fun σ hσ => ?_⟩
  rcases hσ with hσ | rfl
  · exact b.forcesZF Z e he q σ hσ
  · exact (truth A Z g constructionSentence).1.1 t.val r t.property.1
      ⟨pos.1,pos.2,rt⟩ force
end KY.Guarded
