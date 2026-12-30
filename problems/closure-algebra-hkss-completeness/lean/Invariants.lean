import RoundTrip

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
namespace HKSS

/-- The concrete operations that a relative algorithm must be able to compute.
A fixed oracle is represented by its unary/binary function classes and
decidable/c.e. relation classes. -/
structure OracleClass where
  unary : (Nat → Nat) → Prop
  binary : (Nat → Nat → Nat) → Prop
  decidable : (Nat → Prop) → Prop
  enumerable : (Nat → Prop) → Prop

namespace OracleClass

def hOps (O : OracleClass) (A : Heyting Nat) : Prop :=
  O.binary A.meet ∧ O.binary A.join ∧ O.binary A.imp

def cOps (O : OracleClass) {A : Heyting Nat} (D : ClosureCopy A) : Prop :=
  O.unary D.neg ∧ O.binary D.meet ∧ O.binary D.join ∧ O.unary D.closure

def hIso (O : OracleClass) {A B : Heyting Nat} (f : HeytingIso A B) : Prop :=
  O.unary f.toHom.fn ∧ O.unary f.fromHom.fn

def cIso (O : OracleClass) {A B : Heyting Nat} {D : ClosureCopy A} {E : ClosureCopy B}
    (f : CopyIso D E) : Prop :=
  O.unary f.toHom.fn ∧ O.unary f.fromHom.fn

end OracleClass

/-- Computational closure facts used by the transport theorem. Each is
an algorithmic closure fact for an explicitly implemented construction;
none asserts an equality of degree spectra or dimensions. Instantiating
this interface with ordinary oracle Turing computation uses standard
closure under finite syntax manipulation, composition, and terminating
search. That machine-level instantiation is separate from this module. -/
structure OracleRules (O : OracleClass) : Prop where
  ident : O.unary id
  comp : ∀ {f g}, O.unary f → O.unary g → O.unary (g ∘ f)
  preimage : ∀ {R : Nat → Prop} {f : Nat → Nat}, O.decidable R → O.unary f → O.decidable (fun n => R (f n))
  inter : ∀ {R S : Nat → Prop}, O.decidable R → O.decidable S → O.decidable (fun n => R n ∧ S n)
  ce_preimage : ∀ {R : Nat → Prop} {f : Nat → Nat}, O.enumerable R → O.unary f → O.enumerable (fun n => R (f n))
  ce_image : ∀ {R : Nat → Prop} {f : Nat → Nat}, O.enumerable R → O.unary f →
    O.enumerable (fun n => ∃ a, R a ∧ f a=n)
  code_ops : ∀ (A : Heyting Nat) [DecidableRel A.le], O.hOps A → O.cOps A.natCopy
  recover_ops : ∀ {A : Heyting Nat} (D : ClosureCopy A), O.cOps D → O.hOps D.natRecover
  code_map : ∀ {A B : Heyting Nat} [DecidableRel A.le] [DecidableRel B.le]
    (f : HeytingIso A B), O.hOps A → O.hOps B → O.unary f.toHom.fn → O.unary f.natMap
  restrict_map : ∀ {A B : Heyting Nat} {D : ClosureCopy A} {E : ClosureCopy B}
    (f : CopyHom D E), O.cOps D → O.cOps E → O.unary f.fn → O.unary f.restrictNat
  extend_map : ∀ {A B : Heyting Nat} {D : ClosureCopy A} {E : ClosureCopy B}
    (f : HeytingIso D.natRecover E.natRecover), O.cOps D → O.cOps E → O.hIso f →
    O.cIso f.extendIso
  round_h_to : ∀ (A : Heyting Nat) [DecidableRel A.le], O.hOps A → O.unary A.roundTo
  round_h_from : ∀ (A : Heyting Nat) [DecidableRel A.le], O.hOps A → O.unary A.roundFrom
  round_c : ∀ {A : Heyting Nat} (D : ClosureCopy A), O.cOps D → O.cIso D.roundIso
  open_test : ∀ {A : Heyting Nat} (D : ClosureCopy A), O.cOps D → O.decidable (fun n => D.isOpen n=true)
  open_rank : ∀ {A : Heyting Nat} (D : ClosureCopy A), O.cOps D → O.unary (rank D.isOpen)
  open_include : ∀ {A : Heyting Nat} (D : ClosureCopy A), O.cOps D → O.unary (fun n => (D.natToOpen n).val)
  code_embed : ∀ (A : Heyting Nat) [DecidableRel A.le], O.hOps A → O.unary A.roundOpenRaw

namespace HeytingIso
variable {A B C : Heyting Nat}

def reflIso (A : Heyting Nat) : HeytingIso A A :=
  let f : HeytingHom A A := ⟨id,fun h => h,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  ⟨f,f,fun _ => rfl,fun _ => rfl⟩

end HeytingIso

namespace ClosureCopy
variable {A B : Heyting Nat} (D : ClosureCopy A)

/-- Change only the abstract model, leaving all presentation operations
unchanged. This allows presentations over different isomorphic Heyting
algebras to be compared as copies of one fixed original model. -/
noncomputable def transport (f : HeytingIso A B) : ClosureCopy B where
  bot := D.bot
  top := D.top
  neg := D.neg
  meet := D.meet
  join := D.join
  closure := D.closure
  model := fun n => f.toHom.envMap (D.model n)
  unmodel := fun x => D.unmodel (f.fromHom.envMap x)
  left_inv := by intro n; rw [f.map_left,D.left_inv]
  right_inv := by intro x; rw [D.right_inv,f.map_right]
  model_bot := by rw [D.model_bot,f.toHom.map_bot]
  model_top := by rw [D.model_top,f.toHom.map_top]
  model_neg := by intro n; rw [D.model_neg,f.toHom.map_neg]
  model_meet := by intro n m; rw [D.model_meet,f.toHom.map_meet]
  model_join := by intro n m; rw [D.model_join,f.toHom.map_join]
  model_closure := by intro n; rw [D.model_closure,f.map_closure id (fun x => ⟨x,rfl⟩) id (fun x => ⟨x,rfl⟩)]

/-- The recovery is insensitive to the abstract model, since its operations
use only the raw closure diagram. -/
theorem transport_ops (f : HeytingIso A B) (O : OracleClass) :
    O.cOps (D.transport f) ↔ O.cOps D := Iff.rfl

end ClosureCopy

structure HCopy (A : Heyting Nat) where
  alg : Heyting Nat
  iso : HeytingIso alg A

namespace HCopy
variable {A : Heyting Nat} (X : HCopy A)

noncomputable def envelope : ClosureCopy A :=
  @ClosureCopy.transport X.alg A (@Heyting.natCopy X.alg X.alg.decOrder) X.iso

def original (A : Heyting Nat) : HCopy A := ⟨A,HeytingIso.reflIso A⟩

end HCopy

namespace ClosureCopy
variable {A : Heyting Nat} (D : ClosureCopy A)

noncomputable def recoverCopy : HCopy A := ⟨D.natRecover,D.natRecoverIso⟩

end ClosureCopy

/-- The underlying diagram of a closure copy, excluding all abstract
model witnesses. -/
structure RawClosure where
  bot : Nat
  top : Nat
  neg : Nat → Nat
  meet : Nat → Nat → Nat
  join : Nat → Nat → Nat
  closure : Nat → Nat

def ClosureCopy.raw {A : Heyting Nat} (D : ClosureCopy A) : RawClosure :=
  ⟨D.bot,D.top,D.neg,D.meet,D.join,D.closure⟩

/-- An isomorphism can be retagged along presentations with identical raw
operations (abstract model maps play no role). -/
def CopyHom.retag {A B C D : Heyting Nat} {X : ClosureCopy A} {Y : ClosureCopy B}
    {X' : ClosureCopy C} {Y' : ClosureCopy D} (f : CopyHom X Y)
    (hX : X.raw=X'.raw) (hY : Y.raw=Y'.raw) : CopyHom X' Y' where
  fn := f.fn
  bot := by
    have hx := congrArg RawClosure.bot hX
    have hy := congrArg RawClosure.bot hY
    change X.bot=X'.bot at hx; change Y.bot=Y'.bot at hy
    rw [← hx,← hy,f.bot]
  top := by
    have hx := congrArg RawClosure.top hX
    have hy := congrArg RawClosure.top hY
    change X.top=X'.top at hx; change Y.top=Y'.top at hy
    rw [← hx,← hy,f.top]
  neg := by
    have hx := congrArg RawClosure.neg hX
    have hy := congrArg RawClosure.neg hY
    change X.neg=X'.neg at hx; change Y.neg=Y'.neg at hy
    rw [← hx,← hy]; exact f.neg
  meet := by
    have hx := congrArg RawClosure.meet hX
    have hy := congrArg RawClosure.meet hY
    change X.meet=X'.meet at hx; change Y.meet=Y'.meet at hy
    rw [← hx,← hy]; exact f.meet
  join := by
    have hx := congrArg RawClosure.join hX
    have hy := congrArg RawClosure.join hY
    change X.join=X'.join at hx; change Y.join=Y'.join at hy
    rw [← hx,← hy]; exact f.join
  closure := by
    have hx := congrArg RawClosure.closure hX
    have hy := congrArg RawClosure.closure hY
    change X.closure=X'.closure at hx; change Y.closure=Y'.closure at hy
    rw [← hx,← hy]; exact f.closure

def CopyIso.retag {A B C D : Heyting Nat} {X : ClosureCopy A} {Y : ClosureCopy B}
    {X' : ClosureCopy C} {Y' : ClosureCopy D} (f : CopyIso X Y)
    (hX : X.raw=X'.raw) (hY : Y.raw=Y'.raw) : CopyIso X' Y' :=
  ⟨f.toHom.retag hX hY,f.fromHom.retag hY hX,f.left_inv,f.right_inv⟩

def CopyIso.reflIso {A : Heyting Nat} (D : ClosureCopy A) : CopyIso D D :=
  let f : CopyHom D D := ⟨id,rfl,rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  ⟨f,f,fun _ => rfl,fun _ => rfl⟩

def CopyIso.symm {A B : Heyting Nat} {D : ClosureCopy A} {E : ClosureCopy B}
    (f : CopyIso D E) : CopyIso E D :=
  ⟨f.fromHom,f.toHom,f.right_inv,f.left_inv⟩

def CopyHom.comp {A B C : Heyting Nat} {D : ClosureCopy A} {E : ClosureCopy B} {F : ClosureCopy C}
    (g : CopyHom E F) (f : CopyHom D E) : CopyHom D F where
  fn := g.fn ∘ f.fn
  bot := by change g.fn (f.fn D.bot)=_; rw [f.bot,g.bot]
  top := by change g.fn (f.fn D.top)=_; rw [f.top,g.top]
  neg := by intro n; change g.fn (f.fn (D.neg n))=_; rw [f.neg,g.neg]; rfl
  meet := by intro n m; change g.fn (f.fn (D.meet n m))=_; rw [f.meet,g.meet]; rfl
  join := by intro n m; change g.fn (f.fn (D.join n m))=_; rw [f.join,g.join]; rfl
  closure := by intro n; change g.fn (f.fn (D.closure n))=_; rw [f.closure,g.closure]; rfl

def CopyIso.comp {A B C : Heyting Nat} {D : ClosureCopy A} {E : ClosureCopy B} {F : ClosureCopy C}
    (g : CopyIso E F) (f : CopyIso D E) : CopyIso D F where
  toHom := g.toHom.comp f.toHom
  fromHom := f.fromHom.comp g.fromHom
  left_inv := by intro n; change f.fromHom.fn (g.fromHom.fn (g.toHom.fn (f.toHom.fn n)))=n; rw [g.left_inv,f.left_inv]
  right_inv := by intro n; change g.toHom.fn (f.toHom.fn (f.fromHom.fn (g.fromHom.fn n)))=n; rw [f.right_inv,g.right_inv]

namespace HCopy
variable {A : Heyting Nat}

/-- On raw diagrams, the envelope of a copy is its own numerical envelope. -/
theorem envelope_raw (X : HCopy A) :
    X.envelope.raw=(@Heyting.natCopy X.alg X.alg.decOrder).raw := rfl

noncomputable def mapIso {X Y : HCopy A} (f : HeytingIso X.alg Y.alg) :
    CopyIso X.envelope Y.envelope :=
  (@HeytingIso.natIso X.alg Y.alg X.alg.decOrder Y.alg.decOrder f).retag
    X.envelope_raw.symm Y.envelope_raw.symm

end HCopy

namespace OracleRules
variable {O : OracleClass} (hO : OracleRules O)
include hO

theorem envelope_computable {A : Heyting Nat} (X : HCopy A) (h : O.hOps X.alg) :
    O.cOps X.envelope :=
  @OracleRules.code_ops O hO X.alg X.alg.decOrder h

theorem recover_computable {A : Heyting Nat} (D : ClosureCopy A) (h : O.cOps D) :
    O.hOps D.recoverCopy.alg := hO.recover_ops D h

theorem envelope_iso_computable {A : Heyting Nat} {X Y : HCopy A}
    (hX : O.hOps X.alg) (hY : O.hOps Y.alg) (f : HeytingIso X.alg Y.alg) (hf : O.hIso f) :
    O.cIso (HCopy.mapIso f) := by
  have h₁ := @OracleRules.code_map O hO X.alg Y.alg X.alg.decOrder Y.alg.decOrder f hX hY hf.1
  have h₂ := @OracleRules.code_map O hO Y.alg X.alg Y.alg.decOrder X.alg.decOrder f.symm hY hX hf.2
  refine ⟨?_,?_⟩
  · have he : (HCopy.mapIso (X := X) (Y := Y) f).toHom.fn =
        @HeytingIso.natMap X.alg Y.alg X.alg.decOrder Y.alg.decOrder f :=
      funext (fun n => @HeytingIso.natMap_eq X.alg Y.alg X.alg.decOrder Y.alg.decOrder f n)
    rw [he]; exact h₁
  · have he : (HCopy.mapIso (X := X) (Y := Y) f).fromHom.fn =
        @HeytingIso.natMap Y.alg X.alg Y.alg.decOrder X.alg.decOrder f.symm :=
      funext (fun n => @HeytingIso.natMap_inv_eq X.alg Y.alg X.alg.decOrder Y.alg.decOrder f n)
    rw [he]; exact h₂

theorem recover_iso_computable {A : Heyting Nat} {D E : ClosureCopy A}
    (hD : O.cOps D) (hE : O.cOps E) (f : CopyIso D E) (hf : O.cIso f) :
    O.hIso f.restrictIso :=
  ⟨hO.restrict_map f.toHom hD hE hf.1,hO.restrict_map f.fromHom hE hD hf.2⟩

end OracleRules


namespace HCopy
variable {A : Heyting Nat} (X : HCopy A)

theorem recover_envelope_alg : X.envelope.recoverCopy.alg=(@Heyting.natCopy X.alg X.alg.decOrder).natRecover := rfl

/-- Natural round-trip comparison, with the explicit algorithms of
RoundTrip.lean. The raw recovery operations are definitionally model-free. -/
noncomputable def roundIso : HeytingIso X.alg X.envelope.recoverCopy.alg :=
  (@Heyting.natCopy X.alg X.alg.decOrder).natRecoverIso.symm

end HCopy

namespace ClosureCopy
variable {A : Heyting Nat} (D : ClosureCopy A)

theorem envelope_recover_raw : D.recoverCopy.envelope.raw = D.roundCopy.raw := rfl

noncomputable def roundTrip : CopyIso D D.recoverCopy.envelope :=
  D.roundIso.retag rfl D.envelope_recover_raw.symm

end ClosureCopy

namespace OracleRules
variable {O : OracleClass} (hO : OracleRules O)
include hO

theorem roundH_computable {A : Heyting Nat} (X : HCopy A) (hX : O.hOps X.alg) :
    O.hIso X.roundIso := by
  refine ⟨?_,?_⟩
  · change O.unary (@ClosureCopy.natRecoverIso X.alg (@Heyting.natCopy X.alg X.alg.decOrder)).fromHom.fn
    have h : (@ClosureCopy.natRecoverIso X.alg (@Heyting.natCopy X.alg X.alg.decOrder)).fromHom.fn =
        @Heyting.roundTo X.alg X.alg.decOrder := funext (@Heyting.roundTo_model X.alg X.alg.decOrder)
    rw [h]; exact @OracleRules.round_h_to O hO X.alg X.alg.decOrder hX
  · change O.unary (@ClosureCopy.natRecoverIso X.alg (@Heyting.natCopy X.alg X.alg.decOrder)).toHom.fn
    have h : (@ClosureCopy.natRecoverIso X.alg (@Heyting.natCopy X.alg X.alg.decOrder)).toHom.fn =
        @Heyting.roundFrom X.alg X.alg.decOrder := funext (@Heyting.roundFrom_model X.alg X.alg.decOrder)
    rw [h]; exact @OracleRules.round_h_from O hO X.alg X.alg.decOrder hX

theorem roundC_computable {A : Heyting Nat} (D : ClosureCopy A) (hD : O.cOps D) :
    O.cIso D.roundTrip := hO.round_c D hD

/-- Oracle presentation spectra: degrees/oracles computing a copy. -/
theorem oracleSpectrum_iff (A : Heyting Nat) :
    (∃ X : HCopy A,O.hOps X.alg) ↔ ∃ D : ClosureCopy A,O.cOps D := by
  constructor
  · rintro ⟨X,hX⟩
    exact ⟨X.envelope,hO.envelope_computable X hX⟩
  · rintro ⟨D,hD⟩
    exact ⟨D.recoverCopy,hO.recover_computable D hD⟩

end OracleRules

/-- d-computable copies, with the model witness deliberately not part of the
computability condition. -/
def HC (A : Heyting Nat) (O : OracleClass) := {X : HCopy A // O.hOps X.alg}
def CC (A : Heyting Nat) (O : OracleClass) := {D : ClosureCopy A // O.cOps D}

def HEquivalent {A : Heyting Nat} {O : OracleClass} (X Y : HC A O) : Prop :=
  ∃ f : HeytingIso X.val.alg Y.val.alg,O.hIso f

def CEquivalent {A : Heyting Nat} {O : OracleClass} (D E : CC A O) : Prop :=
  ∃ f : CopyIso D.val E.val,O.cIso f

namespace OracleRules
variable {O : OracleClass} (hO : OracleRules O)
include hO

def HSetoid (A : Heyting Nat) : Setoid (HC A O) where
  r := HEquivalent
  iseqv := {
    refl := fun X => ⟨HeytingIso.reflIso X.val.alg,hO.ident,hO.ident⟩
    symm := by intro X Y h; obtain ⟨f,hf⟩ := h; exact ⟨f.symm,hf.2,hf.1⟩
    trans := by
      intro X Y Z h k
      obtain ⟨f,hf⟩ := h; obtain ⟨g,hg⟩ := k
      exact ⟨g.comp f,hO.comp (f := f.toHom.fn) (g := g.toHom.fn) hf.1 hg.1,hO.comp (f := g.fromHom.fn) (g := f.fromHom.fn) hg.2 hf.2⟩ }

def CSetoid (A : Heyting Nat) : Setoid (CC A O) where
  r := CEquivalent
  iseqv := {
    refl := fun D => ⟨CopyIso.reflIso D.val,hO.ident,hO.ident⟩
    symm := by intro D E h; obtain ⟨f,hf⟩ := h; exact ⟨f.symm,hf.2,hf.1⟩
    trans := by
      intro D E F h k
      obtain ⟨f,hf⟩ := h; obtain ⟨g,hg⟩ := k
      exact ⟨g.comp f,hO.comp (f := f.toHom.fn) (g := g.toHom.fn) hf.1 hg.1,hO.comp (f := g.fromHom.fn) (g := f.fromHom.fn) hg.2 hf.2⟩ }

noncomputable def encode {A : Heyting Nat} (X : HC A O) : CC A O :=
  ⟨X.val.envelope,hO.envelope_computable _ X.property⟩

noncomputable def decode {A : Heyting Nat} (D : CC A O) : HC A O :=
  ⟨D.val.recoverCopy,hO.recover_computable _ D.property⟩

theorem encode_respects {A : Heyting Nat} {X Y : HC A O} (h : HEquivalent X Y) :
    CEquivalent (hO.encode X) (hO.encode Y) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨HCopy.mapIso f,hO.envelope_iso_computable X.property Y.property f hf⟩

theorem decode_respects {A : Heyting Nat} {D E : CC A O} (h : CEquivalent D E) :
    HEquivalent (hO.decode D) (hO.decode E) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f.restrictIso,hO.recover_iso_computable D.property E.property f hf⟩

theorem roundH_equiv {A : Heyting Nat} (X : HC A O) :
    HEquivalent X (hO.decode (hO.encode X)) :=
  ⟨X.val.roundIso,hO.roundH_computable X.val X.property⟩

theorem roundC_equiv {A : Heyting Nat} (D : CC A O) :
    CEquivalent D (hO.encode (hO.decode D)) :=
  ⟨D.val.roundTrip,hO.roundC_computable D.val D.property⟩

/-- Actual quotient of d-computable presentations modulo d-computable
isomorphisms, not a chosen numerical invariant. -/
abbrev HDimension (A : Heyting Nat) := Quotient (hO.HSetoid A)
abbrev CDimension (A : Heyting Nat) := Quotient (hO.CSetoid A)

noncomputable def dimForward {A : Heyting Nat} : hO.HDimension A → hO.CDimension A :=
  Quotient.lift (fun X => Quotient.mk (hO.CSetoid A) (hO.encode X))
    (fun _ _ h => Quotient.sound (hO.encode_respects h))

noncomputable def dimBackward {A : Heyting Nat} : hO.CDimension A → hO.HDimension A :=
  Quotient.lift (fun X => Quotient.mk (hO.HSetoid A) (hO.decode X))
    (fun _ _ h => Quotient.sound (hO.decode_respects h))

theorem dimension_left {A : Heyting Nat} (x : hO.HDimension A) :
    hO.dimBackward (hO.dimForward x)=x := by
  induction x using Quotient.inductionOn with
  | h X =>
    exact Quotient.sound ((hO.HSetoid A).iseqv.symm (hO.roundH_equiv X))

theorem dimension_right {A : Heyting Nat} (x : hO.CDimension A) :
    hO.dimForward (hO.dimBackward x)=x := by
  induction x using Quotient.inductionOn with
  | h X => exact Quotient.sound ((hO.CSetoid A).iseqv.symm (hO.roundC_equiv X))

theorem dimension_bijection (A : Heyting Nat) :
    ∃ f : hO.HDimension A → hO.CDimension A, Function.Injective f ∧ Function.Surjective f := by
  refine ⟨hO.dimForward,?_,?_⟩
  · intro x y h
    have hh := congrArg (@dimBackward O hO A) h
    simpa only [hO.dimension_left] using hh
  · intro y; exact ⟨hO.dimBackward y,hO.dimension_right y⟩

end OracleRules

#print axioms OracleRules.oracleSpectrum_iff
#print axioms OracleRules.dimension_bijection

end HKSS
