import Transfer

namespace HKSS.Heyting
variable (A : Heyting Nat) [DecidableRel A.le]

/-- The effective natural comparison from H to the open part recovered
from its canonical envelope. -/
def roundOpenRaw (a : Nat) : Nat := A.codeToNat (A.codeEmbed a)

theorem roundOpen_model (a : Nat) :
    A.natCopy.model (A.roundOpenRaw a)=A.embed a := by
  change A.codeValue (A.natToCode (A.codeToNat (A.codeEmbed a)))=_
  rw [A.natToCode_codeToNat,A.codeEmbed_value]

theorem roundOpen_isOpen (a : Nat) :
    A.natCopy.interior (A.roundOpenRaw a)=A.roundOpenRaw a := by
  apply (A.natCopy.open_iff_model _).mpr
  rw [A.roundOpen_model,A.interior_embed id (fun x => ⟨x,rfl⟩)]

def roundOpen (a : Nat) : A.natCopy.Open :=
  ⟨A.roundOpenRaw a,A.roundOpen_isOpen a⟩

noncomputable def roundTo (a : Nat) : Nat := A.natCopy.openToNat (A.roundOpen a)

noncomputable def roundFrom (n : Nat) : Nat :=
  A.codeDecode (A.natToCode (A.natCopy.natToOpen n).val)

theorem roundTo_model (a : Nat) :
    A.natCopy.natRecoverIso.fromHom.fn a=A.roundTo a := by
  change A.natCopy.openToNat (A.natCopy.openOf id _ a)=A.roundTo a
  apply congrArg A.natCopy.openToNat; apply Subtype.ext
  apply A.natCopy.model_inj
  rw [show (A.natCopy.openOf id (fun x => ⟨x,rfl⟩) a).val=A.natCopy.unmodel (A.embed a) from rfl,
    A.natCopy.right_inv]
  exact (A.roundOpen_model a).symm

theorem roundFrom_model (n : Nat) :
    A.natCopy.natRecoverIso.toHom.fn n=A.roundFrom n := by
  apply A.embed_injective id (fun x => ⟨x,rfl⟩)
  change A.embed (A.natCopy.openVal (A.natCopy.natToOpen n)) =
    A.embed (A.codeDecode (A.natToCode (A.natCopy.natToOpen n).val))
  rw [A.natCopy.openVal_embed]
  have h := (A.natCopy.open_iff_model _).mp (A.natCopy.natToOpen n).property
  change A.interior (A.codeValue (A.natToCode (A.natCopy.natToOpen n).val)) =
    A.codeValue (A.natToCode (A.natCopy.natToOpen n).val) at h
  let c := A.natToCode (A.natCopy.natToOpen n).val
  change A.codeValue c=A.embed (A.codeDecode c)
  have hc : A.codeValue (A.codeInterior c)=A.codeValue c := (A.codeInterior_value c).trans h
  exact hc.symm.trans (A.codeEmbed_value _)

#print axioms roundTo_model
#print axioms roundFrom_model

end HKSS.Heyting

namespace HKSS.Heyting

theorem le_iff_meet_eq {H : Type} (A : Heyting H) (a b : H) :
    A.le a b ↔ A.meet a b=a := by
  constructor
  · exact A.meet_eq_left
  · intro h
    have hh := A.meet_le_right a b
    rwa [h] at hh

/-- Order on a numerical presentation is decidable from its meet operation. -/
@[instance_reducible] def decOrder (A : Heyting Nat) : DecidableRel A.le :=
  fun a b => decidable_of_iff (A.meet a b=a) (A.le_iff_meet_eq a b).symm

end HKSS.Heyting

namespace HKSS.HeytingIso
variable {A B : Heyting Nat} {D : ClosureCopy A} {E : ClosureCopy B}

/-- Transport a closure copy through an arbitrary abstract Heyting isomorphism. -/
noncomputable def abstractCopyIso (g : HeytingIso A B) : CopyIso D E where
  toHom := abstractHom g
  fromHom := abstractHom g.symm
  left_inv := by
    intro n
    change D.unmodel (g.fromHom.envMap (E.model (E.unmodel (g.toHom.envMap (D.model n)))))=n
    rw [E.right_inv,g.map_left,D.left_inv]
  right_inv := by
    intro n
    change E.unmodel (g.toHom.envMap (D.model (D.unmodel (g.fromHom.envMap (E.model n)))))=n
    rw [D.right_inv,g.map_right,E.left_inv]

end HKSS.HeytingIso

namespace HKSS.ClosureCopy
variable {A : Heyting Nat} (D : ClosureCopy A)

noncomputable local instance : DecidableRel D.natRecover.le := D.natRecover.decOrder

/-- The canonical envelope of the recovered Nat-domain Heyting algebra. -/
noncomputable def roundCopy : ClosureCopy D.natRecover := D.natRecover.natCopy

noncomputable def roundIso : CopyIso D D.roundCopy :=
  HeytingIso.abstractCopyIso D.natRecoverIso.symm

/-- Explicit reverse evaluation: decode the canonical term and evaluate it
on the corresponding open elements of the original copy. -/
noncomputable def roundBack (n : Nat) : Nat :=
  D.evalTerm ((decodeTerm (D.natRecover.natToCode n).val).map
    (fun a => (D.natToOpen a).val))

theorem roundBack_model (n : Nat) :
    D.roundIso.fromHom.fn n=D.roundBack n := by
  apply D.model_inj
  change D.model (D.unmodel (D.natRecoverIso.toHom.envMap (D.roundCopy.model n)))=_
  rw [D.right_inv]
  let t := decodeTerm (D.natRecover.natToCode n).val
  change D.natRecoverIso.toHom.envMap (D.natRecover.ofTerm t)=
    D.model (D.evalTerm (t.map (fun a => (D.natToOpen a).val)))
  rw [D.natRecoverIso.toHom.map_term]
  induction t with
  | atom a =>
    change A.embed (D.openVal (D.natToOpen a))=D.model (D.natToOpen a).val
    exact D.openVal_embed _
  | bot => exact D.model_bot.symm
  | top => exact D.model_top.symm
  | neg t ih => simp only [BTerm.map,evalTerm,D.model_neg,← ih]; rfl
  | meet s t hs ht => simp only [BTerm.map,evalTerm,D.model_meet,← hs,← ht]; rfl
  | join s t hs ht => simp only [BTerm.map,evalTerm,D.model_join,← hs,← ht]; rfl

/-- Forward canonicalization from a discovered open-atom term. -/
noncomputable def roundForwardTerm (t : BTerm Nat) : Nat :=
  D.natRecover.codeToNat (D.natRecover.canon (t.map (rank D.isOpen)))

theorem roundForward_term (t : BTerm Nat) (h : D.validTerm t=true) :
    D.roundIso.toHom.fn (D.evalTerm t)=D.roundForwardTerm t := by
  apply D.roundCopy.model_inj
  change D.roundCopy.model (D.roundCopy.unmodel
    (D.natRecoverIso.fromHom.envMap (D.model (D.evalTerm t))))=_
  rw [D.roundCopy.right_inv]
  change D.natRecoverIso.fromHom.envMap (D.model (D.evalTerm t)) =
    D.natRecover.codeValue (D.natRecover.natToCode
      (D.natRecover.codeToNat (D.natRecover.canon (t.map (rank D.isOpen)))))
  rw [D.natRecover.natToCode_codeToNat,D.natRecover.canon_value]
  induction t with
  | atom n =>
    let x : D.Open := ⟨n,of_decide_eq_true h⟩
    have hx := D.openVal_embed x
    change D.natRecoverIso.fromHom.envMap (D.model n)=D.natRecover.embed (D.openToNat x)
    rw [← hx,D.natRecoverIso.fromHom.map_embed]
    change D.natRecover.embed (D.openToNat (D.openOf id _ (D.openVal x)))=_
    rw [D.openOf_val]
  | bot => rw [evalTerm,D.model_bot,D.natRecoverIso.fromHom.map_bot]; rfl
  | top => rw [evalTerm,D.model_top,D.natRecoverIso.fromHom.map_top]; rfl
  | neg t ih => simp only [evalTerm,D.model_neg,D.natRecoverIso.fromHom.map_neg,ih h,BTerm.map]; rfl
  | meet s t hs ht =>
    simp only [validTerm,Bool.and_eq_true] at h
    simp only [evalTerm,D.model_meet,D.natRecoverIso.fromHom.map_meet,hs h.1,ht h.2,BTerm.map]; rfl
  | join s t hs ht =>
    simp only [validTerm,Bool.and_eq_true] at h
    simp only [evalTerm,D.model_join,D.natRecoverIso.fromHom.map_join,hs h.1,ht h.2,BTerm.map]; rfl

theorem roundForward_stage (n b k : Nat) (h : D.decodeStage n b=some k) :
    D.roundIso.toHom.fn n=D.roundForwardTerm (decodeTerm k) := by
  obtain ⟨hv,he⟩ := D.decodeStage_correct h
  rw [← he]
  exact D.roundForward_term _ hv

#print axioms roundBack_model
#print axioms roundForward_stage

end HKSS.ClosureCopy

namespace HKSS.HeytingIso
variable {A B : Heyting Nat} [DecidableRel A.le] [DecidableRel B.le]
variable (f : HeytingIso A B)

noncomputable def natMap (n : Nat) : Nat :=
  B.codeToNat (A.codeMap B f.toHom.fn (A.natToCode n))

noncomputable def natIso : CopyIso A.natCopy B.natCopy :=
  abstractCopyIso f

theorem natMap_eq (n : Nat) : f.natIso.toHom.fn n=f.natMap n := by
  apply B.natCopy.model_inj
  change B.natCopy.model (B.natCopy.unmodel (f.toHom.envMap (A.natCopy.model n)))=
    B.codeValue (B.natToCode (B.codeToNat (A.codeMap B f.toHom.fn (A.natToCode n))))
  rw [B.natCopy.right_inv,B.natToCode_codeToNat,A.codeMap_value]
  rfl

theorem natMap_inv_eq (n : Nat) : f.natIso.fromHom.fn n=f.symm.natMap n :=
  f.symm.natMap_eq n

end HKSS.HeytingIso
