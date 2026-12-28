import KYPortableTailChecks

/-! Exact quotient comparison after tail slicing reduces to equality
alone: membership is forced by the actual root-entry equations and the
two ordinary-generic root readers. No membership-comparison axiom is
needed here. -/

set_option Elab.async false
set_option maxHeartbeats 1700000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax
open KYForcingNames.Atomic (GenericOver)

universe u v w x y
variable {A : Type u} {P : Type v} {Q : Type w} {N : Type x} {T : Type y}
variable [Preorder P] [Preorder Q]
variable (R : A → A → Prop) (M : WModelOfZF R)

/-- Target names may be the actual subgroup-symmetric pool of a proper
internal ultrapower; their carrier need not be all names in the source. -/
structure RootReader {X : Type*} {Y : Type*} [Preorder X]
    (B : Frame X Y) (F : Set X) (hF : GenericOver (obligations B) F)
    (p : X → A) (a : Y → A) : Prop where
  mem : ∀ (z : GenericModel B F hF) (r : Y), genericMem B F hF z (classOf B F hF r) ↔
    ∃ q∈F, ∃ b : Y, R (pair R M (p q) (a b)) (a r) ∧ z=classOf B F hF b

variable (Bₚ : Frame P N) (B_q : Frame Q T)
variable (Fₚ : Set P) (F_q : Set Q)
variable (fₚ : GenericOver (obligations Bₚ) Fₚ) (f_q : GenericOver (obligations B_q) F_q)
local notation "Vₚ" => GenericModel Bₚ Fₚ fₚ
local notation "Vq" => GenericModel B_q F_q f_q

def evalSlice (f : T → N)
    (hEq : ∀ a b, eventualEq B_q F_q a b → eventualEq Bₚ Fₚ (f a) (f b)) :
    Vq → Vₚ :=
  Quotient.map f (fun _ _ h => hEq _ _ h)

theorem evalSlice_class (f : T → N)
    (hEq : ∀ a b, eventualEq B_q F_q a b → eventualEq Bₚ Fₚ (f a) (f b)) (a : T) :
    evalSlice Bₚ B_q Fₚ F_q fₚ f_q f hEq (classOf B_q F_q f_q a) = classOf Bₚ Fₚ fₚ (f a) := rfl

theorem sliced_quotient_membership
    (Qset L : A) (p : P → A) (q : Q → A) (n : N → A) (t : T → A)
    (codeInj : Function.Injective n)
    (tgtCond : ∀ r, R r Qset ↔ ∃ x, q x=r)
    (src : RootReader R M Bₚ Fₚ fₚ p n) (tgt : RootReader R M B_q F_q f_q q t)
    (survive : ∀ j i, R (pair R M (q j) (p i)) L → (j∈F_q ↔ i∈Fₚ))
    (projTotal : ∀ j∈F_q, ∃ i, R (pair R M (q j) (p i)) L)
    (tgtChildren : ∀ (j : Q) (c : A) (b : T), R (pair R M (q j) c) (t b) → ∃ d, t d=c)
    (slice : T → N) (exact : ∀ a, Slice R M Qset L (t a) (n (slice a)))
    (he : ∀ a b, eventualEq B_q F_q a b ↔ eventualEq Bₚ Fₚ (slice a) (slice b)) :
    ∀ a b, genericMem B_q F_q f_q a b ↔
      genericMem Bₚ Fₚ fₚ
        (evalSlice Bₚ B_q Fₚ F_q fₚ f_q slice (fun u v => (he u v).mp) a)
        (evalSlice Bₚ B_q Fₚ F_q fₚ f_q slice (fun u v => (he u v).mp) b) := by
  let vp := classOf Bₚ Fₚ fₚ
  let vq := classOf B_q F_q f_q
  have eq (a b : T) : vq a=vq b ↔ vp (slice a)=vp (slice b) :=
    (classOf_eq B_q F_q f_q a b).trans ((he a b).trans ((classOf_eq Bₚ Fₚ fₚ _ _).symm))
  intro a b
  refine Quotient.inductionOn₂ a b (fun a b => ?_)
  change genericMem B_q F_q f_q (vq a) (vq b) ↔ genericMem Bₚ Fₚ fₚ (vp (slice a)) (vp (slice b))
  constructor
  · intro hm
    obtain ⟨j,hj,c,hjc,hEq⟩ := (tgt.mem (vq a) b).mp hm
    obtain ⟨i,hi⟩ := projTotal j hj
    have hQ := (tgtCond (q j)).mpr ⟨j,rfl⟩
    have hE : R (pair R M (p i) (n (slice c))) (n (slice b)) :=
      (slice_row_exact R M (exact b) _).mpr ⟨q j,t c,p i,n (slice c),hQ,hjc,hi,exact c,rfl⟩
    exact (src.mem (vp (slice a)) (slice b)).mpr ⟨i,(survive j i hi).mp hj,slice c,hE,(eq a c).mp hEq⟩
  · intro hm
    obtain ⟨i,hi,v,hiv,hEq⟩ := (src.mem (vp (slice a)) (slice b)).mp hm
    obtain ⟨r,c,p',s,hr,hrc,hp',hS,hE⟩ := (slice_row_exact R M (exact b) _).mp hiv
    obtain ⟨ep,es⟩ := pair_inj R M hE
    obtain ⟨j,rfl⟩ := (tgtCond r).mp hr
    obtain ⟨d,rfl⟩ := tgtChildren j c b hrc
    have hL : R (pair R M (q j) (p i)) L := ep.symm ▸ hp'
    have hsEq : n v=n (slice d) := es.trans (slice_unique R M hS (exact d))
    have hv : v=slice d := codeInj hsEq
    exact (tgt.mem (vq a) b).mpr ⟨j,(survive j i hL).mpr hi,d,hrc,(eq a d).mpr (hv ▸ hEq)⟩

#print axioms sliced_quotient_membership
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

