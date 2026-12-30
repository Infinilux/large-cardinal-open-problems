import Invariants
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
namespace HKSS

def HCopy.name {A : Heyting Nat} (X : HCopy A) (a : Nat) := X.iso.fromHom.fn a
def ClosureCopy.name {A : Heyting Nat} (D : ClosureCopy A) (a : Nat) := D.unmodel (A.embed a)

theorem ClosureCopy.name_isOpen {A : Heyting Nat} (D : ClosureCopy A) (a : Nat) :
    D.isOpen (D.name a)=true := by
  apply decide_eq_true
  apply (D.open_iff_model _).mpr
  unfold name
  rw [D.right_inv,A.interior_embed id (fun x => ⟨x,rfl⟩)]

theorem ClosureCopy.recover_name {A : Heyting Nat} (D : ClosureCopy A) (a : Nat) :
    D.recoverCopy.name a=rank D.isOpen (D.name a) := rfl

theorem HCopy.envelope_name {A : Heyting Nat} (X : HCopy A) (a : Nat) :
    X.envelope.name a = @Heyting.roundOpenRaw X.alg X.alg.decOrder (X.name a) := by
  letI := X.alg.decOrder
  apply X.alg.natCopy.model_inj
  change X.alg.natCopy.model (X.alg.natCopy.unmodel (X.iso.fromHom.envMap (A.embed a)))=
    X.alg.natCopy.model (X.alg.roundOpenRaw (X.name a))
  rw [X.alg.natCopy.right_inv,X.iso.fromHom.map_embed,X.alg.roundOpen_model]
  rfl

theorem HeytingIso.natIso_name {A B : Heyting Nat} [DecidableRel A.le] [DecidableRel B.le]
    (f : HeytingIso A B) (a : Nat) :
    f.natIso.toHom.fn (A.roundOpenRaw a)=B.roundOpenRaw (f.toHom.fn a) := by
  apply B.natCopy.model_inj
  change B.natCopy.model (B.natCopy.unmodel (f.toHom.envMap (A.natCopy.model (A.roundOpenRaw a))))=_
  rw [B.natCopy.right_inv,A.roundOpen_model,f.toHom.map_embed,B.roundOpen_model]

def HNamed {A : Heyting Nat} (O : OracleClass) (xs : List Nat) (X Y : HC A O) : Prop :=
  ∃ f : HeytingIso X.val.alg Y.val.alg, O.hIso f ∧ ∀ a ∈ xs,
    f.toHom.fn (X.val.name a)=Y.val.name a

def CNamed {A : Heyting Nat} (O : OracleClass) (xs : List Nat) (D E : CC A O) : Prop :=
  ∃ f : CopyIso D.val E.val, O.cIso f ∧ ∀ a ∈ xs,
    f.toHom.fn (D.val.name a)=E.val.name a

namespace OracleRules
variable {O : OracleClass} (hO : OracleRules O)
include hO

theorem named_encode {A : Heyting Nat} {xs : List Nat} {X Y : HC A O}
    (h : HNamed O xs X Y) : CNamed O xs (hO.encode X) (hO.encode Y) := by
  obtain ⟨f,hf,hn⟩ := h
  refine ⟨HCopy.mapIso f,hO.envelope_iso_computable X.property Y.property f hf,?_⟩
  intro a ha
  change (HCopy.mapIso f).toHom.fn (X.val.envelope.name a)=Y.val.envelope.name a
  rw [X.val.envelope_name,Y.val.envelope_name]
  change (@HeytingIso.natIso X.val.alg Y.val.alg X.val.alg.decOrder Y.val.alg.decOrder f).toHom.fn
    (@Heyting.roundOpenRaw X.val.alg X.val.alg.decOrder (X.val.name a))=_
  exact (@HeytingIso.natIso_name X.val.alg Y.val.alg X.val.alg.decOrder Y.val.alg.decOrder f (X.val.name a)).trans (congrArg (@Heyting.roundOpenRaw Y.val.alg Y.val.alg.decOrder) (hn a ha))

theorem named_decode {A : Heyting Nat} {xs : List Nat} {D E : CC A O}
    (h : CNamed O xs D E) : HNamed O xs (hO.decode D) (hO.decode E) := by
  obtain ⟨f,hf,hn⟩ := h
  refine ⟨f.restrictIso,hO.recover_iso_computable D.property E.property f hf,?_⟩
  intro a ha
  change f.restrictIso.toHom.fn (D.val.recoverCopy.name a)=E.val.recoverCopy.name a
  let x : D.val.Open := ⟨D.val.name a,of_decide_eq_true (D.val.name_isOpen a)⟩
  change E.val.openToNat (f.toHom.openMap (D.val.natToOpen (D.val.openToNat x)))=_
  rw [D.val.natToOpen_openToNat,E.val.recover_name]
  change rank E.val.isOpen (f.toHom.fn (D.val.name a))=_
  rw [hn a ha]

theorem named_roundH {A : Heyting Nat} (xs : List Nat) (X : HC A O) :
    HNamed O xs X (hO.decode (hO.encode X)) := by
  refine ⟨X.val.roundIso,hO.roundH_computable X.val X.property,?_⟩
  intro a _
  change X.val.roundIso.toHom.fn (X.val.name a)=X.val.envelope.recoverCopy.name a
  rw [X.val.envelope.recover_name,X.val.envelope_name]
  change (@ClosureCopy.natRecoverIso X.val.alg (@Heyting.natCopy X.val.alg X.val.alg.decOrder)).fromHom.fn _=_
  rw [Heyting.roundTo_model]
  rfl

theorem named_roundC {A : Heyting Nat} (xs : List Nat) (D : CC A O) :
    CNamed O xs D (hO.encode (hO.decode D)) := by
  refine ⟨D.val.roundTrip,hO.roundC_computable D.val D.property,?_⟩
  intro a _
  change D.val.roundTrip.toHom.fn (D.val.name a)=D.val.recoverCopy.envelope.name a
  rw [D.val.recoverCopy.envelope_name]
  change D.val.roundIso.toHom.fn (D.val.name a)=_
  have hh := D.val.roundForward_term (.atom (D.val.name a)) (D.val.name_isOpen a)
  exact hh.trans rfl

def HNamedSetoid (A : Heyting Nat) (xs : List Nat) : Setoid (HC A O) where
  r := HNamed O xs
  iseqv := {
    refl := fun X => ⟨HeytingIso.reflIso X.val.alg,⟨hO.ident,hO.ident⟩,fun _ _ => rfl⟩
    symm := by
      intro X Y h; obtain ⟨f,hf,hn⟩ := h
      refine ⟨f.symm,⟨hf.2,hf.1⟩,?_⟩
      intro a ha
      change f.fromHom.fn (Y.val.name a)=_
      rw [← hn a ha,f.left_inv]
    trans := by
      intro X Y Z h k
      obtain ⟨f,hf,hn⟩ := h; obtain ⟨g,hg,hm⟩ := k
      refine ⟨g.comp f,⟨hO.comp (f := f.toHom.fn) (g := g.toHom.fn) hf.1 hg.1,
        hO.comp (f := g.fromHom.fn) (g := f.fromHom.fn) hg.2 hf.2⟩,?_⟩
      intro a ha
      change g.toHom.fn (f.toHom.fn (X.val.name a))=_
      rw [hn a ha,hm a ha] }

def CNamedSetoid (A : Heyting Nat) (xs : List Nat) : Setoid (CC A O) where
  r := CNamed O xs
  iseqv := {
    refl := fun X => ⟨CopyIso.reflIso X.val,⟨hO.ident,hO.ident⟩,fun _ _ => rfl⟩
    symm := by
      intro X Y h; obtain ⟨f,hf,hn⟩ := h
      refine ⟨f.symm,⟨hf.2,hf.1⟩,?_⟩
      intro a ha
      change f.fromHom.fn (Y.val.name a)=_
      rw [← hn a ha,f.left_inv]
    trans := by
      intro X Y Z h k
      obtain ⟨f,hf,hn⟩ := h; obtain ⟨g,hg,hm⟩ := k
      refine ⟨g.comp f,⟨hO.comp (f := f.toHom.fn) (g := g.toHom.fn) hf.1 hg.1,
        hO.comp (f := g.fromHom.fn) (g := f.fromHom.fn) hg.2 hf.2⟩,?_⟩
      intro a ha
      change g.toHom.fn (f.toHom.fn (X.val.name a))=_
      rw [hn a ha,hm a ha] }

noncomputable def namedForward {A : Heyting Nat} (xs : List Nat) :
    Quotient (hO.HNamedSetoid A xs) → Quotient (hO.CNamedSetoid A xs) :=
  Quotient.lift (fun X => Quotient.mk (hO.CNamedSetoid A xs) (hO.encode X))
    (fun _ _ h => Quotient.sound (hO.named_encode h))

noncomputable def namedBackward {A : Heyting Nat} (xs : List Nat) :
    Quotient (hO.CNamedSetoid A xs) → Quotient (hO.HNamedSetoid A xs) :=
  Quotient.lift (fun X => Quotient.mk (hO.HNamedSetoid A xs) (hO.decode X))
    (fun _ _ h => Quotient.sound (hO.named_decode h))

theorem named_left {A : Heyting Nat} (xs : List Nat) (x : Quotient (hO.HNamedSetoid A xs)) :
    hO.namedBackward xs (hO.namedForward xs x)=x := by
  induction x using Quotient.inductionOn with
  | h X => exact Quotient.sound ((hO.HNamedSetoid A xs).iseqv.symm (hO.named_roundH xs X))

theorem named_right {A : Heyting Nat} (xs : List Nat) (x : Quotient (hO.CNamedSetoid A xs)) :
    hO.namedForward xs (hO.namedBackward xs x)=x := by
  induction x using Quotient.inductionOn with
  | h X => exact Quotient.sound ((hO.CNamedSetoid A xs).iseqv.symm (hO.named_roundC xs X))

theorem named_dimension_bijection (A : Heyting Nat) (xs : List Nat) :
    ∃ f : Quotient (hO.HNamedSetoid A xs) → Quotient (hO.CNamedSetoid A xs),
      Function.Injective f ∧ Function.Surjective f := by
  refine ⟨hO.namedForward xs,?_,?_⟩
  · intro a b h
    have hh := congrArg (hO.namedBackward xs) h
    simpa only [hO.named_left] using hh
  · intro b; exact ⟨hO.namedBackward xs b,hO.named_right xs b⟩

end OracleRules

#print axioms OracleRules.named_dimension_bijection
end HKSS
