import Reindex

namespace HKSS

namespace HeytingIso
variable {H K L : Type} {A : Heyting H} {B : Heyting K} {C : Heyting L}

def compHom (g : HeytingHom B C) (f : HeytingHom A B) : HeytingHom A C where
  fn := g.fn ∘ f.fn
  order := fun h => g.order (f.order h)
  bot := by change g.fn (f.fn A.bot)=_; rw [f.bot,g.bot]
  top := by change g.fn (f.fn A.top)=_; rw [f.top,g.top]
  meet := by intro a b; change g.fn (f.fn (A.meet a b))=_; rw [f.meet,g.meet]; rfl
  join := by intro a b; change g.fn (f.fn (A.join a b))=_; rw [f.join,g.join]; rfl
  imp := by intro a b; change g.fn (f.fn (A.imp a b))=_; rw [f.imp,g.imp]; rfl

def comp (g : HeytingIso B C) (f : HeytingIso A B) : HeytingIso A C where
  toHom := compHom g.toHom f.toHom
  fromHom := compHom f.fromHom g.fromHom
  left_inv := by intro a; change f.fromHom.fn (g.fromHom.fn (g.toHom.fn (f.toHom.fn a)))=a; rw [g.left_inv,f.left_inv]
  right_inv := by intro c; change g.toHom.fn (f.toHom.fn (f.fromHom.fn (g.fromHom.fn c)))=c; rw [f.right_inv,g.right_inv]

end HeytingIso

namespace ClosureCopy
variable {A : Heyting Nat} (D : ClosureCopy A)

/-- Reindexing open elements preserves the recovered Heyting algebra. -/
noncomputable def natRecoverIso : HeytingIso D.natRecover A where
  toHom := {
    fn := fun n => D.openVal (D.natToOpen n)
    order := fun h => (D.openLE_iff id (fun x => ⟨x,rfl⟩) _ _).mp h
    bot := by change D.openVal (D.natToOpen (D.openToNat (D.openBot id _)))=_; rw [D.natToOpen_openToNat,D.openVal_bot]
    top := by change D.openVal (D.natToOpen (D.openToNat (D.openTop id _)))=_; rw [D.natToOpen_openToNat,D.openVal_top]
    meet := by intro a b; change D.openVal (D.natToOpen (D.openToNat (D.openMeet id _ _ _)))=_; rw [D.natToOpen_openToNat,D.openVal_meet]
    join := by intro a b; change D.openVal (D.natToOpen (D.openToNat (D.openJoin id _ _ _)))=_; rw [D.natToOpen_openToNat,D.openVal_join]
    imp := by intro a b; change D.openVal (D.natToOpen (D.openToNat (D.openImp id _ _ _)))=_; rw [D.natToOpen_openToNat,D.openVal_imp] }
  fromHom := {
    fn := fun a => D.openToNat (D.openOf id (fun x => ⟨x,rfl⟩) a)
    order := by
      intro a b h
      change D.openLE (D.natToOpen (D.openToNat _)) (D.natToOpen (D.openToNat _))
      rw [D.natToOpen_openToNat,D.natToOpen_openToNat,D.openLE_iff id (fun x => ⟨x,rfl⟩),
        D.openVal_of,D.openVal_of]
      exact h
    bot := by
      apply congrArg D.openToNat
      apply D.openVal_inj
      rw [D.openVal_of,D.openVal_bot]
    top := by apply congrArg D.openToNat; apply D.openVal_inj; rw [D.openVal_of,D.openVal_top]
    meet := by
      intro a b
      change D.openToNat (D.openOf id _ _) = D.openToNat (D.openMeet id _ (D.natToOpen (D.openToNat _)) (D.natToOpen (D.openToNat _)))
      rw [D.natToOpen_openToNat,D.natToOpen_openToNat]
      apply congrArg D.openToNat; apply D.openVal_inj
      rw [D.openVal_of,D.openVal_meet,D.openVal_of,D.openVal_of]
    join := by
      intro a b
      change D.openToNat (D.openOf id _ _) = D.openToNat (D.openJoin id _ (D.natToOpen (D.openToNat _)) (D.natToOpen (D.openToNat _)))
      rw [D.natToOpen_openToNat,D.natToOpen_openToNat]
      apply congrArg D.openToNat; apply D.openVal_inj
      rw [D.openVal_of,D.openVal_join,D.openVal_of,D.openVal_of]
    imp := by
      intro a b
      change D.openToNat (D.openOf id _ _) = D.openToNat (D.openImp id _ (D.natToOpen (D.openToNat _)) (D.natToOpen (D.openToNat _)))
      rw [D.natToOpen_openToNat,D.natToOpen_openToNat]
      apply congrArg D.openToNat; apply D.openVal_inj
      rw [D.openVal_of,D.openVal_imp,D.openVal_of,D.openVal_of] }
  left_inv := by intro n; change D.openToNat (D.openOf id _ (D.openVal (D.natToOpen n)))=n; rw [D.openOf_val,D.openToNat_natToOpen]
  right_inv := by intro a; change D.openVal (D.natToOpen (D.openToNat (D.openOf id _ a)))=a; rw [D.natToOpen_openToNat,D.openVal_of]

end ClosureCopy

/-- Actual isomorphism between arbitrary presentations in the closure
language. Both functions on Nat may be used as oracle input. -/
structure CopyHom {A B : Heyting Nat} (D : ClosureCopy A) (E : ClosureCopy B) where
  fn : Nat → Nat
  bot : fn D.bot=E.bot
  top : fn D.top=E.top
  neg : ∀ a, fn (D.neg a)=E.neg (fn a)
  meet : ∀ a b, fn (D.meet a b)=E.meet (fn a) (fn b)
  join : ∀ a b, fn (D.join a b)=E.join (fn a) (fn b)
  closure : ∀ a, fn (D.closure a)=E.closure (fn a)

structure CopyIso {A B : Heyting Nat} (D : ClosureCopy A) (E : ClosureCopy B) where
  toHom : CopyHom D E
  fromHom : CopyHom E D
  left_inv : ∀ n, fromHom.fn (toHom.fn n)=n
  right_inv : ∀ n, toHom.fn (fromHom.fn n)=n

namespace CopyHom
variable {A B : Heyting Nat} {D : ClosureCopy A} {E : ClosureCopy B} (f : CopyHom D E)

theorem interior (n : Nat) : f.fn (D.interior n)=E.interior (f.fn n) := by
  unfold ClosureCopy.interior
  rw [f.neg,f.closure,f.neg]

def openMap (x : D.Open) : E.Open :=
  ⟨f.fn x.val,by rw [← f.interior,x.property]⟩

/-- Effective restriction: rank the image of an open atom. -/
noncomputable def restrictNat (n : Nat) : Nat := E.openToNat (f.openMap (D.natToOpen n))

end CopyHom

namespace CopyIso
variable {A B : Heyting Nat} {D : ClosureCopy A} {E : ClosureCopy B} (f : CopyIso D E)

noncomputable def restrictIso : HeytingIso D.natRecover E.natRecover where
  toHom := {
    fn := f.toHom.restrictNat
    order := by
      intro a b h
      change D.meet (D.natToOpen a).val (D.natToOpen b).val=(D.natToOpen a).val at h
      change E.openLE (E.natToOpen (E.openToNat _)) (E.natToOpen (E.openToNat _))
      rw [E.natToOpen_openToNat,E.natToOpen_openToNat]
      change E.meet (f.toHom.fn _) (f.toHom.fn _)=f.toHom.fn _
      rw [← f.toHom.meet,h]
    bot := by
      change E.openToNat (f.toHom.openMap (D.natToOpen (D.openToNat _)))=_
      rw [D.natToOpen_openToNat]; apply congrArg E.openToNat; apply Subtype.ext; exact f.toHom.bot
    top := by
      change E.openToNat (f.toHom.openMap (D.natToOpen (D.openToNat _)))=_
      rw [D.natToOpen_openToNat]; apply congrArg E.openToNat; apply Subtype.ext; exact f.toHom.top
    meet := by
      intro a b
      change E.openToNat (f.toHom.openMap (D.natToOpen (D.openToNat _)))=E.openToNat (E.openMeet id _ (E.natToOpen (E.openToNat _)) (E.natToOpen (E.openToNat _)))
      rw [D.natToOpen_openToNat,E.natToOpen_openToNat,E.natToOpen_openToNat]
      apply congrArg E.openToNat; apply Subtype.ext; exact f.toHom.meet _ _
    join := by
      intro a b
      change E.openToNat (f.toHom.openMap (D.natToOpen (D.openToNat _)))=E.openToNat (E.openJoin id _ (E.natToOpen (E.openToNat _)) (E.natToOpen (E.openToNat _)))
      rw [D.natToOpen_openToNat,E.natToOpen_openToNat,E.natToOpen_openToNat]
      apply congrArg E.openToNat; apply Subtype.ext; exact f.toHom.join _ _
    imp := by
      intro a b
      change E.openToNat (f.toHom.openMap (D.natToOpen (D.openToNat _)))=E.openToNat (E.openImp id _ (E.natToOpen (E.openToNat _)) (E.natToOpen (E.openToNat _)))
      rw [D.natToOpen_openToNat,E.natToOpen_openToNat,E.natToOpen_openToNat]
      apply congrArg E.openToNat; apply Subtype.ext
      change f.toHom.fn (D.interior (D.join (D.neg _) _))=E.interior (E.join (E.neg (f.toHom.fn _)) (f.toHom.fn _))
      rw [f.toHom.interior,f.toHom.join,f.toHom.neg] }
  fromHom := {
    fn := f.fromHom.restrictNat
    order := by
      intro a b h
      change E.meet (E.natToOpen a).val (E.natToOpen b).val=(E.natToOpen a).val at h
      change D.openLE (D.natToOpen (D.openToNat _)) (D.natToOpen (D.openToNat _))
      rw [D.natToOpen_openToNat,D.natToOpen_openToNat]
      change D.meet (f.fromHom.fn _) (f.fromHom.fn _)=f.fromHom.fn _
      rw [← f.fromHom.meet,h]
    bot := by
      change D.openToNat (f.fromHom.openMap (E.natToOpen (E.openToNat _)))=_
      rw [E.natToOpen_openToNat]; apply congrArg D.openToNat; apply Subtype.ext; exact f.fromHom.bot
    top := by
      change D.openToNat (f.fromHom.openMap (E.natToOpen (E.openToNat _)))=_
      rw [E.natToOpen_openToNat]; apply congrArg D.openToNat; apply Subtype.ext; exact f.fromHom.top
    meet := by
      intro a b
      change D.openToNat (f.fromHom.openMap (E.natToOpen (E.openToNat _)))=D.openToNat (D.openMeet id _ (D.natToOpen (D.openToNat _)) (D.natToOpen (D.openToNat _)))
      rw [E.natToOpen_openToNat,D.natToOpen_openToNat,D.natToOpen_openToNat]
      apply congrArg D.openToNat; apply Subtype.ext; exact f.fromHom.meet _ _
    join := by
      intro a b
      change D.openToNat (f.fromHom.openMap (E.natToOpen (E.openToNat _)))=D.openToNat (D.openJoin id _ (D.natToOpen (D.openToNat _)) (D.natToOpen (D.openToNat _)))
      rw [E.natToOpen_openToNat,D.natToOpen_openToNat,D.natToOpen_openToNat]
      apply congrArg D.openToNat; apply Subtype.ext; exact f.fromHom.join _ _
    imp := by
      intro a b
      change D.openToNat (f.fromHom.openMap (E.natToOpen (E.openToNat _)))=D.openToNat (D.openImp id _ (D.natToOpen (D.openToNat _)) (D.natToOpen (D.openToNat _)))
      rw [E.natToOpen_openToNat,D.natToOpen_openToNat,D.natToOpen_openToNat]
      apply congrArg D.openToNat; apply Subtype.ext
      change f.fromHom.fn (E.interior (E.join (E.neg _) _))=D.interior (D.join (D.neg (f.fromHom.fn _)) (f.fromHom.fn _))
      rw [f.fromHom.interior,f.fromHom.join,f.fromHom.neg] }
  left_inv := by
    intro n; change D.openToNat (f.fromHom.openMap (E.natToOpen (E.openToNat _)))=n
    rw [E.natToOpen_openToNat,← D.openToNat_natToOpen n]
    apply congrArg D.openToNat; apply Subtype.ext; rw [D.natToOpen_openToNat]; exact f.left_inv _
  right_inv := by
    intro n; change E.openToNat (f.toHom.openMap (D.natToOpen (D.openToNat _)))=n
    rw [D.natToOpen_openToNat,← E.openToNat_natToOpen n]
    apply congrArg E.openToNat; apply Subtype.ext; rw [E.natToOpen_openToNat]; exact f.right_inv _

end CopyIso


namespace CopyHom
variable {A B : Heyting Nat} {D : ClosureCopy A} {E : ClosureCopy B} (f : CopyHom D E)

theorem eval_map (t : BTerm Nat) :
    f.fn (D.evalTerm t)=E.evalTerm (t.map f.fn) := by
  induction t with
  | atom a => rfl
  | bot => exact f.bot
  | top => exact f.top
  | neg t ih => simp only [ClosureCopy.evalTerm,BTerm.map,f.neg,ih]
  | meet s t hs ht => simp only [ClosureCopy.evalTerm,BTerm.map,f.meet,hs,ht]
  | join s t hs ht => simp only [ClosureCopy.evalTerm,BTerm.map,f.join,hs,ht]

theorem determined_by_open (g : CopyHom D E) (h : ∀ x : D.Open,f.fn x.val=g.fn x.val) (n : Nat) :
    f.fn n=g.fn n := by
  obtain ⟨t,ht,he⟩ := D.generated_open id (fun a => ⟨a,rfl⟩) n
  rw [← he,f.eval_map,g.eval_map]
  clear he
  induction t with
  | atom a => exact h ⟨a,of_decide_eq_true ht⟩
  | bot | top => rfl
  | neg t ih => exact congrArg E.neg (ih ht)
  | meet s t hs htv =>
    simp only [ClosureCopy.validTerm,Bool.and_eq_true] at ht
    simp only [BTerm.map,ClosureCopy.evalTerm,hs ht.1,htv ht.2]
  | join s t hs htv =>
    simp only [ClosureCopy.validTerm,Bool.and_eq_true] at ht
    simp only [BTerm.map,ClosureCopy.evalTerm,hs ht.1,htv ht.2]

end CopyHom

-- Transfer a recovered Heyting isomorphism into the two abstract envelope models.
namespace HeytingIso
variable {A B : Heyting Nat} {D : ClosureCopy A} {E : ClosureCopy B}
variable (f : HeytingIso D.natRecover E.natRecover)

noncomputable def abstractIso : HeytingIso A B :=
  E.natRecoverIso.comp (f.comp D.natRecoverIso.symm)

noncomputable def abstractHom (g : HeytingIso A B) : CopyHom D E where
  fn := fun n => E.unmodel (g.toHom.envMap (D.model n))
  bot := by rw [D.model_bot,g.toHom.map_bot,← E.model_bot,E.left_inv]
  top := by rw [D.model_top,g.toHom.map_top,← E.model_top,E.left_inv]
  neg := by intro a; apply E.model_inj; rw [E.right_inv,D.model_neg,g.toHom.map_neg,E.model_neg,E.right_inv]
  meet := by intro a b; apply E.model_inj; rw [E.right_inv,D.model_meet,g.toHom.map_meet,E.model_meet,E.right_inv,E.right_inv]
  join := by intro a b; apply E.model_inj; rw [E.right_inv,D.model_join,g.toHom.map_join,E.model_join,E.right_inv,E.right_inv]
  closure := by
    intro a
    apply E.model_inj
    rw [E.right_inv,D.model_closure,g.map_closure id (fun x => ⟨x,rfl⟩) id (fun x => ⟨x,rfl⟩),E.model_closure,E.right_inv]

noncomputable def extendIso : CopyIso D E where
  toHom := abstractHom f.abstractIso
  fromHom := abstractHom f.abstractIso.symm
  left_inv := by
    intro n
    change D.unmodel (f.abstractIso.fromHom.envMap
      (E.model (E.unmodel (f.abstractIso.toHom.envMap (D.model n)))))=n
    rw [E.right_inv,f.abstractIso.map_left,D.left_inv]
  right_inv := by
    intro n
    change E.unmodel (f.abstractIso.toHom.envMap
      (D.model (D.unmodel (f.abstractIso.fromHom.envMap (E.model n)))))=n
    rw [D.right_inv,f.abstractIso.map_right,E.left_inv]

/-- The abstract extension agrees with the computable rank/nth transport
of each open element. -/
theorem extend_open (x : D.Open) :
    f.extendIso.toHom.fn x.val=(E.natToOpen (f.toHom.fn (D.openToNat x))).val := by
  apply E.model_inj
  change E.model (E.unmodel (f.abstractIso.toHom.envMap (D.model x.val)))=_
  rw [E.right_inv,← D.openVal_embed,f.abstractIso.toHom.map_embed,← E.openVal_embed]
  apply congrArg B.embed
  change E.openVal (E.natToOpen (f.toHom.fn (D.openToNat (D.openOf id _ (D.openVal x)))))=_
  rw [D.openOf_val]

/-- A raw atom map, using only the computable open predicates, rank/search,
and given recovered isomorphism. Values at nonopen atoms are irrelevant. -/
noncomputable def rawMap (n : Nat) : Nat :=
  (E.natToOpen (f.toHom.fn (rank D.isOpen n))).val

theorem extend_terms (t : BTerm Nat) (ht : D.validTerm t=true) :
    f.extendIso.toHom.fn (D.evalTerm t)=E.evalTerm (t.map f.rawMap) := by
  rw [f.extendIso.toHom.eval_map]
  induction t with
  | atom n =>
    exact f.extend_open ⟨n,of_decide_eq_true ht⟩
  | top | bot => rfl
  | neg t ih => exact congrArg E.neg (ih ht)
  | meet u v hu hv =>
    simp only [ClosureCopy.validTerm,Bool.and_eq_true] at ht
    simp only [ClosureCopy.evalTerm,BTerm.map,hu ht.1,hv ht.2]
  | join u v hu hv =>
    simp only [ClosureCopy.validTerm,Bool.and_eq_true] at ht
    simp only [ClosureCopy.evalTerm,BTerm.map,hu ht.1,hv ht.2]

/-- The extension is computed by the terminating bounded-stage decoder
followed by actual Boolean-term evaluation. -/
theorem extension_algorithm (n bound k : Nat) (h : D.decodeStage n bound=some k) :
    f.extendIso.toHom.fn n=E.evalTerm ((decodeTerm k).map f.rawMap) := by
  obtain ⟨ht,he⟩ := D.decodeStage_correct h
  rw [← he]
  exact f.extend_terms _ ht

theorem extend_restrict (n : Nat) :
    f.extendIso.restrictIso.toHom.fn n=f.toHom.fn n := by
  have h := f.extend_open (D.natToOpen n)
  change E.openToNat (f.extendIso.toHom.openMap (D.natToOpen n))=_
  have h' : f.extendIso.toHom.openMap (D.natToOpen n)=E.natToOpen (f.toHom.fn n) := by
    apply Subtype.ext
    rw [D.openToNat_natToOpen] at h
    exact h
  rw [h',E.openToNat_natToOpen]

end HeytingIso

theorem CopyIso.restrict_extend {A B : Heyting Nat} {D : ClosureCopy A} {E : ClosureCopy B}
    (f : CopyIso D E) (n : Nat) :
    f.restrictIso.extendIso.toHom.fn n=f.toHom.fn n := by
  apply CopyHom.determined_by_open
  intro x
  rw [f.restrictIso.extend_open]
  change (E.natToOpen (E.openToNat (f.toHom.openMap (D.natToOpen (D.openToNat x))))).val=_
  rw [E.natToOpen_openToNat,D.natToOpen_openToNat]
  rfl

/-- Relation transport is exact on the open part with all nonopen elements
excluded; its decoding and encoding maps are the same effective maps. -/
def ClosureCopy.liftRelation {A : Heyting Nat} (D : ClosureCopy A) (R : Nat → Prop) (n : Nat) : Prop :=
  D.isOpen n=true ∧ R (rank D.isOpen n)

theorem ClosureCopy.relation_roundtrip {A : Heyting Nat} (D : ClosureCopy A)
    (R : Nat → Prop) (n : Nat) :
    D.liftRelation R (D.natToOpen n).val ↔ R n := by
  have h : D.isOpen (D.natToOpen n).val=true := decide_eq_true (D.natToOpen n).property
  have hr : rank D.isOpen (D.natToOpen n).val=n := D.openToNat_natToOpen n
  simp [ClosureCopy.liftRelation,h,hr]

theorem CopyIso.relation_transport {A B : Heyting Nat} {D : ClosureCopy A} {E : ClosureCopy B}
    (f : CopyIso D E) (R S : Nat → Prop)
    (h : ∀ n,R n ↔ S (f.restrictIso.toHom.fn n)) (n : Nat) :
    D.liftRelation R n ↔ E.liftRelation S (f.toHom.fn n) := by
  have ho : D.isOpen n=true ↔ E.isOpen (f.toHom.fn n)=true := by
    simp only [ClosureCopy.isOpen,decide_eq_true_eq]
    constructor
    · intro h; rw [← f.toHom.interior,h]
    · intro h
      have hh := congrArg f.fromHom.fn h
      rw [← f.toHom.interior,f.left_inv,f.left_inv] at hh
      exact hh
  by_cases hn : D.isOpen n=true
  · have hn' := ho.mp hn
    simp only [ClosureCopy.liftRelation,hn,hn',true_and]
    have hh := h (rank D.isOpen n)
    let z : D.Open := ⟨n,of_decide_eq_true hn⟩
    change R (rank D.isOpen n) ↔ S (E.openToNat (f.toHom.openMap (D.natToOpen (D.openToNat z)))) at hh
    rw [D.natToOpen_openToNat] at hh
    exact hh
  · have hn' : ¬ E.isOpen (f.toHom.fn n)=true := fun h => hn (ho.mpr h)
    simp [ClosureCopy.liftRelation,hn,hn']

#print axioms HeytingIso.extension_algorithm
#print axioms CopyIso.restrict_extend
#print axioms CopyIso.relation_transport


/-- Nontriviality in the sense needed for Knight's degree-spectrum theorem:
for every finite set a permutation fixing it fails to preserve an operation. -/
def swap (b c n : Nat) : Nat := if n=b then c else if n=c then b else n

theorem swap_invol {b c : Nat} (h : b≠c) (n : Nat) : swap b c (swap b c n)=n := by
  by_cases hn : n=b
  · subst n; simp [swap,Ne.symm h]
  · by_cases hn' : n=c
    · subst n; simp [swap,Ne.symm h]
    · simp [swap,hn,hn']

theorem exists_outside (xs : List Nat) : ∃ n, n ∉ xs := by
  cases hm : xs.max? with
  | none => have h := List.max?_eq_none_iff.mp hm; subst xs; exact ⟨0,by simp⟩
  | some m =>
    refine ⟨m+1,fun h => ?_⟩
    have := (List.max?_eq_some_iff.mp hm).2 _ h
    omega

theorem Heyting.nat_nontrivial (A : Heyting Nat) : ¬ A.le A.top A.bot := by
  intro h
  have h' : ∀ a b : Nat, A.le a b :=
    fun a b => A.trans (A.le_top a) (A.trans h (A.bot_le b))
  have hf : (0 : Nat)=1 := A.antisymm (h' 0 1) (h' 1 0)
  omega

theorem ClosureCopy.neg_invol {A : Heyting Nat} (D : ClosureCopy A) (n : Nat) :
    D.neg (D.neg n)=n :=
  D.model_inj (by rw [D.model_neg,D.model_neg,A.envNeg_invol])

theorem ClosureCopy.neg_not_fixed {A : Heyting Nat} (D : ClosureCopy A) (n : Nat) :
    D.neg n≠n := by
  intro h
  obtain ⟨P,_,_⟩ := A.prime_separation id (fun x => ⟨x,rfl⟩) A.nat_nontrivial
  have hh := congrArg D.model h
  rw [D.model_neg] at hh
  have he := congrArg (fun x : A.Envelope => x.val P) hh
  change (¬ (D.model n).val P) = (D.model n).val P at he
  by_cases hp : (D.model n).val P
  · exact (Eq.mp he.symm hp) hp
  · exact hp (Eq.mp he hp)

theorem ClosureCopy.nontrivial {A : Heyting Nat} (D : ClosureCopy A) (F : List Nat) :
    ∃ s : Nat → Nat, (∀ n,s (s n)=n) ∧ (∀ n ∈ F,s n=n) ∧
      ∃ n,s (D.neg n)≠D.neg (s n) := by
  obtain ⟨a,ha⟩ := exists_outside (F++F.map D.neg)
  have haF : a∉F := fun hm => ha (List.mem_append.mpr (.inl hm))
  have hbF : D.neg a∉F := by
    intro h
    apply ha
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨D.neg a,h,D.neg_invol a⟩))
  obtain ⟨c,hc⟩ := exists_outside (a::D.neg a::F)
  have hca : c≠a := by intro h; subst c; simp at hc
  have hcb : c≠D.neg a := by intro h; subst c; simp at hc
  have hcF : c∉F := fun h => hc (by simp [h])
  refine ⟨swap (D.neg a) c,swap_invol hcb.symm,?_,a,?_⟩
  · intro n hn
    have h₁ : n≠D.neg a := fun h => hbF (h ▸ hn)
    have h₂ : n≠c := fun h => hcF (h ▸ hn)
    simp [swap,h₁,h₂]
  · have hab : a≠D.neg a := (D.neg_not_fixed a).symm
    simp [swap,hab,hca.symm,hcb]

#print axioms ClosureCopy.nontrivial

end HKSS
