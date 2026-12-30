import Presentation

namespace HKSS
open Heyting

/-- Arbitrary presentation of the closure algebra on Nat. The witness is
an abstract algebra isomorphism, not assumed computable; the algorithms
below use only the operations on Nat. -/
structure ClosureCopy {H : Type} (A : Heyting H) where
  bot : Nat
  top : Nat
  neg : Nat → Nat
  meet : Nat → Nat → Nat
  join : Nat → Nat → Nat
  closure : Nat → Nat
  model : Nat → A.Envelope
  unmodel : A.Envelope → Nat
  left_inv : ∀ n, unmodel (model n)=n
  right_inv : ∀ x, model (unmodel x)=x
  model_bot : model bot=A.envBot
  model_top : model top=A.envTop
  model_neg : ∀ n, model (neg n)=A.envNeg (model n)
  model_meet : ∀ n m, model (meet n m)=A.envMeet (model n) (model m)
  model_join : ∀ n m, model (join n m)=A.envJoin (model n) (model m)
  model_closure : ∀ n, model (closure n)=A.closure (model n)

namespace ClosureCopy
variable {H : Type} {A : Heyting H} (D : ClosureCopy A)

theorem model_inj : Function.Injective D.model := by
  intro a b h
  have h' := congrArg D.unmodel h
  simpa only [D.left_inv] using h'

def interior (n : Nat) : Nat := D.neg (D.closure (D.neg n))

theorem model_interior (n : Nat) : D.model (D.interior n)=A.interior (D.model n) := by
  rw [interior,D.model_neg,D.model_closure,D.model_neg,Heyting.closure,A.envNeg_invol,A.envNeg_invol]

/-- The open-part domain is decidable directly from the atomic diagram. -/
def isOpen (n : Nat) : Bool := decide (D.interior n=n)
def Open := {n : Nat // D.interior n=n}

theorem open_iff_model (n : Nat) : D.interior n=n ↔ A.interior (D.model n)=D.model n := by
  rw [← D.model_interior]
  exact ⟨congrArg D.model,fun h => D.model_inj h⟩

variable (e : Nat → H) (he : ∀ a, ∃ n,e n=a)

noncomputable def openVal (x : D.Open) : H := A.interiorTerm (A.represent (D.model x.val))

theorem openVal_embed (x : D.Open) : A.embed (D.openVal x)=D.model x.val := by
  change A.interior (D.model x.val)=_
  exact (D.open_iff_model x.val).mp x.property

theorem openVal_inj : Function.Injective D.openVal := by
  intro x y h
  apply Subtype.ext
  apply D.model_inj
  rw [← D.openVal_embed,← D.openVal_embed,h]

include e he
def openOf (a : H) : D.Open :=
  ⟨D.unmodel (A.embed a),by
    apply (D.open_iff_model _).mpr
    rw [D.right_inv,A.interior_embed e he]⟩

theorem openVal_of (a : H) : D.openVal (D.openOf e he a)=a := by
  apply A.embed_injective e he
  rw [D.openVal_embed]
  exact D.right_inv _

theorem openOf_val (x : D.Open) : D.openOf e he (D.openVal x)=x :=
  D.openVal_inj (D.openVal_of e he _)

def openBot : D.Open := ⟨D.bot,by
  apply (D.open_iff_model _).mpr
  rw [D.model_bot,← A.embed_bot,A.interior_embed e he]⟩

def openTop : D.Open := ⟨D.top,by
  apply (D.open_iff_model _).mpr
  rw [D.model_top,A.interior_top e he]⟩

def openMeet (x y : D.Open) : D.Open := ⟨D.meet x.val y.val,by
  apply (D.open_iff_model _).mpr
  rw [D.model_meet,A.interior_meet e he,(D.open_iff_model _).mp x.property,
    (D.open_iff_model _).mp y.property]⟩

def openJoin (x y : D.Open) : D.Open := ⟨D.join x.val y.val,by
  apply (D.open_iff_model _).mpr
  rw [D.model_join,← D.openVal_embed,← D.openVal_embed,
    ← A.embed_join,A.interior_embed e he]⟩

def openImp (x y : D.Open) : D.Open := ⟨D.interior (D.join (D.neg x.val) y.val),by
  apply (D.open_iff_model _).mpr
  rw [D.model_interior,A.interior_idem e he]⟩

theorem openVal_bot : D.openVal (D.openBot e he)=A.bot := by
  apply A.embed_injective e he
  rw [D.openVal_embed,A.embed_bot]
  exact D.model_bot

theorem openVal_top : D.openVal (D.openTop e he)=A.top := by
  apply A.embed_injective e he
  rw [D.openVal_embed,A.embed_top]
  exact D.model_top

theorem openVal_meet (x y : D.Open) :
    D.openVal (D.openMeet e he x y)=A.meet (D.openVal x) (D.openVal y) := by
  apply A.embed_injective e he
  rw [D.openVal_embed,A.embed_meet,D.openVal_embed,D.openVal_embed]
  exact D.model_meet _ _

theorem openVal_join (x y : D.Open) :
    D.openVal (D.openJoin e he x y)=A.join (D.openVal x) (D.openVal y) := by
  apply A.embed_injective e he
  rw [D.openVal_embed,A.embed_join,D.openVal_embed,D.openVal_embed]
  exact D.model_join _ _

theorem openVal_imp (x y : D.Open) :
    D.openVal (D.openImp e he x y)=A.imp (D.openVal x) (D.openVal y) := by
  apply A.embed_injective e he
  rw [D.openVal_embed,← A.implication_recovered e he,D.openVal_embed,D.openVal_embed]
  change D.model (D.interior (D.join (D.neg x.val) y.val))=_
  rw [D.model_interior,D.model_join,D.model_neg]

def openLE (x y : D.Open) : Prop := D.meet x.val y.val=x.val

theorem openLE_iff (x y : D.Open) : D.openLE x y ↔ A.le (D.openVal x) (D.openVal y) := by
  have h : D.openLE x y ↔ D.openMeet e he x y=x :=
    ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  rw [h]
  constructor
  · intro hh; have hv := congrArg D.openVal hh
    rw [D.openVal_meet e he] at hv
    have hl := A.meet_le_right (D.openVal x) (D.openVal y)
    rwa [hv] at hl
  · intro h
    apply D.openVal_inj
    rw [D.openVal_meet e he,A.meet_eq_left h]

/-- Recovered Heyting algebra has executable operations on the decidable open
domain; the abstract model is used only in proofs of its laws. -/
def recover : Heyting D.Open where
  le := D.openLE
  bot := D.openBot e he
  top := D.openTop e he
  meet := D.openMeet e he
  join := D.openJoin e he
  imp := D.openImp e he
  refl := fun a => (D.openLE_iff e he _ _).mpr (A.refl _)
  trans := fun h k => (D.openLE_iff e he _ _).mpr
    (A.trans ((D.openLE_iff e he _ _).mp h) ((D.openLE_iff e he _ _).mp k))
  antisymm := fun h k => D.openVal_inj
    (A.antisymm ((D.openLE_iff e he _ _).mp h) ((D.openLE_iff e he _ _).mp k))
  bot_le := by intro a; rw [D.openLE_iff e he,D.openVal_bot e he]; exact A.bot_le _
  le_top := by intro a; rw [D.openLE_iff e he,D.openVal_top e he]; exact A.le_top _
  meet_le_left := by intro a b; rw [D.openLE_iff e he,D.openVal_meet e he]; exact A.meet_le_left _ _
  meet_le_right := by intro a b; rw [D.openLE_iff e he,D.openVal_meet e he]; exact A.meet_le_right _ _
  le_meet := by
    intro a b c h k
    rw [D.openLE_iff e he,D.openVal_meet e he]
    exact A.le_meet ((D.openLE_iff e he _ _).mp h) ((D.openLE_iff e he _ _).mp k)
  le_join_left := by intro a b; rw [D.openLE_iff e he,D.openVal_join e he]; exact A.le_join_left _ _
  le_join_right := by intro a b; rw [D.openLE_iff e he,D.openVal_join e he]; exact A.le_join_right _ _
  join_le := by
    intro a b c h k
    rw [D.openLE_iff e he,D.openVal_join e he]
    exact A.join_le ((D.openLE_iff e he _ _).mp h) ((D.openLE_iff e he _ _).mp k)
  distribute := by
    intro a b c
    apply D.openVal_inj
    simp only [D.openVal_meet e he,D.openVal_join e he,A.distribute]
  adjoint := by
    intro a b c
    simp only [D.openLE_iff e he,D.openVal_meet e he,D.openVal_imp e he,A.adjoint]

/-- The open-part recovery is an actual Heyting isomorphism. -/
noncomputable def recoveryIso : HeytingIso (D.recover e he) A where
  toHom := ⟨D.openVal,fun h => (D.openLE_iff e he _ _).mp h,
    D.openVal_bot e he,D.openVal_top e he,D.openVal_meet e he,
    D.openVal_join e he,D.openVal_imp e he⟩
  fromHom := {
    fn := D.openOf e he
    order := by intro a b h; change D.openLE _ _; rw [D.openLE_iff e he,D.openVal_of e he,D.openVal_of e he]; exact h
    bot := by apply D.openVal_inj; rw [D.openVal_of e he]; exact (D.openVal_bot e he).symm
    top := by apply D.openVal_inj; rw [D.openVal_of e he]; exact (D.openVal_top e he).symm
    meet := by intro a b; apply D.openVal_inj; change D.openVal (D.openOf e he _) = D.openVal (D.openMeet e he _ _); rw [D.openVal_of e he,D.openVal_meet e he,D.openVal_of e he,D.openVal_of e he]
    join := by intro a b; apply D.openVal_inj; change D.openVal (D.openOf e he _) = D.openVal (D.openJoin e he _ _); rw [D.openVal_of e he,D.openVal_join e he,D.openVal_of e he,D.openVal_of e he]
    imp := by intro a b; apply D.openVal_inj; change D.openVal (D.openOf e he _) = D.openVal (D.openImp e he _ _); rw [D.openVal_of e he,D.openVal_imp e he,D.openVal_of e he,D.openVal_of e he] }
  left_inv := D.openOf_val e he
  right_inv := D.openVal_of e he

omit e he in
def evalTerm : BTerm Nat → Nat
  | .atom n => n
  | .bot => D.bot
  | .top => D.top
  | .neg t => D.neg (evalTerm t)
  | .meet s t => D.meet (evalTerm s) (evalTerm t)
  | .join s t => D.join (evalTerm s) (evalTerm t)

omit e he in
def validTerm : BTerm Nat → Bool
  | .atom n => D.isOpen n
  | .bot | .top => true
  | .neg t => validTerm t
  | .meet s t | .join s t => validTerm s && validTerm t

/-- Every member of every copy is a finite Boolean term in its decidable
open domain, with actual computable term evaluation. -/
theorem eval_openOf (t : BTerm H) :
    D.model (D.evalTerm (t.map fun a => (D.openOf e he a).val))=A.ofTerm t := by
  induction t with
  | atom a => exact D.right_inv _
  | bot => exact D.model_bot
  | top => exact D.model_top
  | neg t ih => rw [BTerm.map,evalTerm,D.model_neg,ih]; rfl
  | meet s t hs ht => rw [BTerm.map,evalTerm,D.model_meet,hs,ht]; rfl
  | join s t hs ht => rw [BTerm.map,evalTerm,D.model_join,hs,ht]; rfl

theorem valid_openOf (t : BTerm H) :
    D.validTerm (t.map fun a => (D.openOf e he a).val)=true := by
  induction t with
  | atom a =>
    change decide (D.interior (D.openOf e he a).val=(D.openOf e he a).val)=true
    exact decide_eq_true (D.openOf e he a).property
  | bot | top => rfl
  | neg t ih => exact ih
  | meet s t hs ht | join s t hs ht => exact Bool.and_eq_true_iff.mpr ⟨hs,ht⟩

theorem generated_open (n : Nat) : ∃ t : BTerm Nat,D.validTerm t=true ∧ D.evalTerm t=n := by
  refine ⟨(A.represent (D.model n)).map (fun a => (D.openOf e he a).val),D.valid_openOf e he _,?_⟩
  apply D.model_inj
  rw [D.eval_openOf e he,A.represent_eq]

omit e he in
def decodeStage (n bound : Nat) : Option Nat :=
  (List.range bound).find? fun k => D.validTerm (decodeTerm k) && decide (D.evalTerm (decodeTerm k)=n)

theorem decodeStage_total (n : Nat) :
    ∃ bound k, D.decodeStage n bound=some k := by
  obtain ⟨t,ht,heq⟩ := D.generated_open e he n
  generalize hh : D.decodeStage n (t.code+1)=r
  cases r with
  | some k => exact ⟨_,k,hh⟩
  | none =>
    have hn := List.find?_eq_none.mp hh t.code (List.mem_range.mpr (Nat.lt_succ_self _))
    rw [decode_code,ht,heq] at hn
    simp at hn

omit e he in
theorem decodeStage_correct {n bound k : Nat} (h : D.decodeStage n bound=some k) :
    D.validTerm (decodeTerm k)=true ∧ D.evalTerm (decodeTerm k)=n := by
  have hp := List.find?_some h
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using hp

#print axioms recoveryIso
#print axioms generated_open
#print axioms decodeStage_total

end ClosureCopy
end HKSS
