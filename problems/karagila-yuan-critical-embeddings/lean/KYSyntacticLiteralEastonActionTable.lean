import KYSyntacticLiteralEastonAction
import KYSyntacticLiteralEastonSupport
import KYPriorEastonForcingCodes

set_option Elab.async false
set_option maxHeartbeats 3550000

/-! The action graph consumed by native forcing is the actual
set of literal Easton condition images. The real transposition
therefore acts on the evaluated Cohen column used in §4. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open PortableMove
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "entry" => PortableCohen.tuple R M

def ActionEntry (G Q z₀ w : A) : Prop :=
  ∃ g p q, w=pair R M g (pair R M p q) ∧ R g G ∧ R p Q ∧ R q Q ∧ ConditionImage R M g z₀ p q

theorem realize_actionEntry {k} (w G Q z₀ : Fin k) (ρ : Fin k → A) :
    realize R (PriorEastonForcingCodes.actionEntryAt w G Q z₀) ρ ↔
      ActionEntry R M (ρ G) (ρ Q) (ρ z₀) (ρ w) := by
  simp only [PriorEastonForcingCodes.actionEntryAt,ActionEntry,realize,realize_pairAt_any R M,realize_conditionImage R M]
  constructor
  · rintro ⟨g,p,q,u,ew,eu,hg,hp,hq,hi⟩
    exact ⟨g,p,q,ew.trans (congrArg (pair R M g) eu),hg,hp,hq,hi⟩
  · rintro ⟨g,p,q,ew,hg,hp,hq,hi⟩
    exact ⟨g,p,q,_,ew,rfl,hg,hp,hq,hi⟩

def ActionTable (Act G Q z₀ : A) : Prop :=
  ∀ g p q, CondMove R M Act g p q ↔ R g G ∧ R p Q ∧ R q Q ∧ ConditionImage R M g z₀ p q

theorem exists_actionTable (G Q z₀ : A) : ∃ Act, ActionTable R M Act G Q z₀ := by
  let φ : Def R (ActionEntry R M G Q z₀) :=
    ⟨3,PriorEastonForcingCodes.actionEntryAt 0 1 2 3,![G,Q,z₀],fun w => realize_actionEntry R M 0 1 2 3 _⟩
  let B := product R M G (product R M Q Q)
  let Act := InternalZF.sep R M B φ
  have read (w : A) : R w Act ↔ ActionEntry R M G Q z₀ w := by
    refine (mem_sep R M B φ w).trans ⟨And.right,fun e => ⟨?_,e⟩⟩
    obtain ⟨g,p,q,rfl,hg,hp,hq,_⟩ := e
    exact (pair_mem_product R M _ _ _ _).mpr ⟨hg,(pair_mem_product R M _ _ _ _).mpr ⟨hp,hq⟩⟩
  refine ⟨Act,fun g p q => (read _).trans ⟨?_,?_⟩⟩
  · rintro ⟨g',p',q',e,hg,hp,hq,hi⟩
    obtain ⟨eg,er⟩ := pair_inj R M e
    obtain ⟨ep,eq⟩ := pair_inj R M er
    subst g'; subst p'; subst q'
    exact ⟨hg,hp,hq,hi⟩
  · rintro ⟨hg,hp,hq,hi⟩
    exact ⟨g,p,q,rfl,hg,hp,hq,hi⟩

theorem literal_action_total {Q D Ω C Bit Cuts G z₀ Act g : A}
    (P : Pool R M Q D Ω C Bit Cuts) (S : GroupPool R M G Q D Ω C z₀)
    (T : ActionTable R M Act G Q z₀) (hC : GraphOn R D C) (hg : R g G) :
    CondTotal R M Q Act g := by
  intro p hp
  obtain ⟨hgQ,hRows⟩ := (S g).mp hg
  have hG := (P g).mp hgQ
  have hP := (P p).mp hp
  obtain ⟨q,hImg,_⟩ := exists_image R M hC hRows hG.valid hP.valid
  have hq := (P q).mpr (image_of_condition R M hC hRows hG.valid hP hImg)
  exact ⟨q,hq,(T g p q).mpr ⟨hg,hp,hq,hImg⟩⟩

theorem literal_action_unique {Q G z₀ Act g : A} (T : ActionTable R M Act G Q z₀) :
    CondUnique R M Q Act g := by
  intro p q q' _ _ _ e e'
  have hq := ((T g p q).mp e).2.2.2
  have hq' := ((T g p q').mp e').2.2.2
  exact ext R M q q' (fun w => (hq w).trans (hq' w).symm)

theorem literal_action_order {Q D Ω C Bit Cuts G z₀ Act g p p' q q' : A}
    (P : Pool R M Q D Ω C Bit Cuts) (S : GroupPool R M G Q D Ω C z₀)
    (T : ActionTable R M Act G Q z₀) (hC : GraphOn R D C)
    (hp : CondMove R M Act g p p') (hq : CondMove R M Act g q q') :
    le R p q ↔ le R p' q' := by
  obtain ⟨hg,hp₀,_,hpI⟩ := (T g p p').mp hp
  obtain ⟨_,hq₀,_,hqI⟩ := (T g q q').mp hq
  obtain ⟨hgQ,hRows⟩ := (S g).mp hg
  exact image_order_iff R M hC hRows ((P g).mp hgQ).valid
    ((P q).mp hq₀).valid ((P p).mp hp₀).valid hqI hpI

theorem literal_action_topFixed {Q G Act z₀ : A} (T : ActionTable R M Act G Q z₀)
    (ht : R (InternalOmega.zero R M) Q) {g : A} (hg : R g G) :
    CondMove R M Act g (InternalOmega.zero R M) (InternalOmega.zero R M) :=
  (T _ _ _).mpr ⟨hg,ht,ht,fun y => ⟨fun h => (InternalOmega.not_mem_zero R M y h).elim,
    fun ⟨x,hx,_⟩ => (InternalOmega.not_mem_zero R M x hx).elim⟩⟩

theorem literal_action_identity {Q D Ω C Bit Cuts G Act z₀ : A}
    (P : Pool R M Q D Ω C Bit Cuts) (T : ActionTable R M Act G Q z₀)
    (hId : R (InternalOmega.zero R M) G) :
    ∀ p, R p Q → CondMove R M Act (InternalOmega.zero R M) p p := by
  intro p hp
  apply (T _ _ _).mpr
  refine ⟨hId,hp,hp,fun y => ⟨?_,?_⟩⟩
  · intro hy
    obtain ⟨a,n,i,δ,b,rfl,_⟩ := ((P p).mp hp).valid y hy
    exact ⟨_,hy,a,n,i,i,δ,b,rfl,rfl,.inr ⟨rfl,fun ⟨d,hd⟩ => InternalOmega.not_mem_zero R M _ hd⟩⟩
  · rintro ⟨x,hx,a,n,i,j,δ,b,ex,ey,hi⟩
    have e : i=j := hi.elim (fun h => (InternalOmega.not_mem_zero R M _ h).elim) And.left
    exact ey.symm ▸ (e ▸ (ex ▸ hx))

theorem literalSwap_cond_bitImage {Act G Q z₀ a n ξ ζ p q : A} (T : ActionTable R M Act G Q z₀)
    (hne : ξ≠ζ) (h : CondMove R M Act (PortableCohen.literalSwap R M a n ξ ζ z₀) p q) :
    PortableCohen.BitImage R M a n ξ ζ p q := by
  let g := PortableCohen.literalSwap R M a n ξ ζ z₀
  have read := ((T g p q).mp h).2.2.2
  intro s k i δ b
  let f := PortableCohen.swappedRow a n ξ ζ s k
  have inv : Function.Involutive f := PortableCohen.swappedRow_involutive hne s k
  have r (x y : A) := rowValue_literalSwap R M (a:=a) (n:=n) (z₀:=z₀) hne s k x y
  constructor
  · intro h
    obtain ⟨x,hx,hMove⟩ := (read _).mp h
    obtain ⟨j,ex,hj⟩ := (move_to_entry R M).mp hMove
    have e : j=f i := by
      have h := (r j i).mp hj
      exact (inv j).symm.trans (congrArg f h).symm
    subst x
    change R (entry s k (f i) δ b) p
    exact e ▸ hx
  · intro h
    exact (read _).mpr ⟨_,h,(move_to_entry R M).mpr ⟨f i,rfl,(r (f i) i).mpr (inv i).symm⟩⟩

#print axioms exists_actionTable
#print axioms literalSwap_cond_bitImage
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
