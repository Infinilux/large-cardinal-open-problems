import KYPortableSliceRootEval
import KYPortableCheckEval

/-! Literal name-level unordered pairs and Kuratowski pairs for the
arbitrary-model forcing construction. Pairing and Separation here are
instances of the actual source membership structure's ZF axioms. -/

set_option Elab.async false
set_option maxHeartbeats 1700000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableSlice

open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundHS GroundNameAction GroundDischarge CanonicalDecoder
open KYForcingNames.Atomic (GenericOver)

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def doubleName (t a b : A) : A :=
  upair R M (pair R M t a) (pair R M t b)

def pairName (t a b : A) : A :=
  doubleName R M t (doubleName R M t a a) (doubleName R M t a b)

theorem mem_doubleName (t a b z : A) :
    R z (doubleName R M t a b) ↔ z=pair R M t a ∨ z=pair R M t b :=
  mem_upair R M _ _ _

theorem edge_doubleName (t a b p y : A) :
    R (pair R M p y) (doubleName R M t a b) ↔ p=t ∧ (y=a ∨ y=b) := by
  rw [mem_doubleName R M]
  constructor
  · rintro (h|h)
    · exact ⟨(pair_inj R M h).1,.inl (pair_inj R M h).2⟩
    · exact ⟨(pair_inj R M h).1,.inr (pair_inj R M h).2⟩
  · rintro ⟨rfl,rfl|rfl⟩
    · exact .inl rfl
    · exact .inr rfl

def doubleNameAt {n : ℕ} (t a b x : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 x.succ)
    (Axioms.disj (pairAt 0 t.succ a.succ) (pairAt 0 t.succ b.succ)))

theorem realize_doubleNameAt {n : ℕ} (t a b x : Fin n) (ρ : Fin n → A) :
    realize R (doubleNameAt t a b x) ρ ↔ ρ x=doubleName R M (ρ t) (ρ a) (ρ b) := by
  simp only [doubleNameAt,Axioms.realize_all,Axioms.realize_equiv,Axioms.realize_disj,
    realize,realize_pairAt_any R M]
  exact ⟨fun h => ext R M _ _ (fun z => (h z).trans (mem_doubleName R M _ _ _ z).symm),
    fun h z => by
      change R z (ρ x) ↔ z=pair R M (ρ t) (ρ a) ∨ z=pair R M (ρ t) (ρ b)
      rw [h,mem_doubleName R M]⟩

def pairNameAt {n : ℕ} (t a b x : Fin n) : Formula n :=
  let s (i : Fin n) := i.succ.succ
  .ex (.ex ((doubleNameAt (s t) (s a) (s a) 1).and
    ((doubleNameAt (s t) (s a) (s b) 0).and (doubleNameAt (s t) 1 0 (s x)))))

theorem realize_pairNameAt {n : ℕ} (t a b x : Fin n) (ρ : Fin n → A) :
    realize R (pairNameAt t a b x) ρ ↔ ρ x=pairName R M (ρ t) (ρ a) (ρ b) := by
  simp only [pairNameAt,realize,realize_doubleNameAt R M]
  constructor
  · rintro ⟨a',b',ha,hb,hx⟩
    change a'=doubleName R M (ρ t) (ρ a) (ρ a) at ha
    change b'=doubleName R M (ρ t) (ρ a) (ρ b) at hb
    change ρ x=doubleName R M (ρ t) a' b' at hx
    exact hx.trans (congrArg₂ (doubleName R M (ρ t)) ha hb)
  · intro h
    exact ⟨doubleName R M (ρ t) (ρ a) (ρ a),doubleName R M (ρ t) (ρ a) (ρ b),rfl,rfl,h⟩

theorem closedHS_of_local_children {a Q G I C Act z : A}
    (localOK : LocalNameOK R a Q G I C Act z)
    (children : ∀ b, child R M Q b a → ClosedHS R M b Q G I C Act z) :
    ClosedHS R M a Q G I C Act z := by
  obtain ⟨D,hD,had,_⟩ := childCover_of_ZF R M Q a a
  let test : InternalZF.Def R (fun b => b=a ∨ ClosedHS R M b Q G I C Act z) :=
    ⟨7,Axioms.disj (.eq 0 1) (admittedHSAt 0 2 3 4 5 6 7),![a,Q,G,I,C,Act,z],fun b => by
      simp only [Axioms.realize_disj,realize,realize_admittedHSAt_any R M];rfl⟩
  let E := InternalZF.sep R M D test
  have hE (b : A) : R b E ↔ R b D ∧ (b=a ∨ ClosedHS R M b Q G I C Act z) :=
    mem_sep R M D test b
  refine ⟨E,(hE a).mpr ⟨had,.inl rfl⟩,?_,?_⟩
  · intro b hb c hc
    obtain ⟨hbD,hB⟩ := (hE b).mp hb
    refine (hE c).mpr ⟨hD b hbD c hc,.inr ?_⟩
    exact hB.elim (fun he => children c (he ▸ hc)) (fun hs => closedHS_child R M hs hc)
  · intro b hb
    exact ((hE b).mp hb).2.elim (fun h => h.symm ▸ localOK) (fun h => by
      obtain ⟨e,he,_,hOk⟩ := h
      exact hOk b he)

theorem doubleName_move {Q Act g z t a b a' b' : A}
    (ht : R t Q) (hfix : PortableMove.CondMove R M Act g t t)
    (ha : PortableMove.Moves R M Q Act g z a a') (hb : PortableMove.Moves R M Q Act g z b b') :
    PortableMove.Moves R M Q Act g z (doubleName R M t a b) (doubleName R M t a' b') := by
  apply (PortableMove.moves_iff_steps R M Q Act g z _ _).mpr
  constructor
  · intro p c _ h
    obtain ⟨hp,hc⟩ := (edge_doubleName R M t a b p c).mp h
    subst p
    rcases hc with rfl|rfl
    · exact ⟨t,a',ht,(edge_doubleName R M t a' b' t a').mpr ⟨rfl,.inl rfl⟩,hfix,ha⟩
    · exact ⟨t,b',ht,(edge_doubleName R M t a' b' t b').mpr ⟨rfl,.inr rfl⟩,hfix,hb⟩
  · intro p c _ h
    obtain ⟨hp,hc⟩ := (edge_doubleName R M t a' b' p c).mp h
    subst p
    rcases hc with rfl|rfl
    · exact ⟨t,a,ht,(edge_doubleName R M t a b t a).mpr ⟨rfl,.inl rfl⟩,hfix,ha⟩
    · exact ⟨t,b,ht,(edge_doubleName R M t a b t b).mpr ⟨rfl,.inr rfl⟩,hfix,hb⟩

theorem pairName_move {Q Act g z t a b a' b' : A}
    (ht : R t Q) (hfix : PortableMove.CondMove R M Act g t t)
    (ha : PortableMove.Moves R M Q Act g z a a') (hb : PortableMove.Moves R M Q Act g z b b') :
    PortableMove.Moves R M Q Act g z (pairName R M t a b) (pairName R M t a' b') :=
  doubleName_move R M ht hfix (doubleName_move R M ht hfix ha ha) (doubleName_move R M ht hfix ha hb)

def MeetSupports (G I C : A) : Prop :=
  ∀ i j, R i I → R j I → ∃ k, R k I ∧ ∀ g, R g G → R (pair R M k g) C →
    R (pair R M i g) C ∧ R (pair R M j g) C

theorem localOK_of_rows {x Q G I C Act z : A} (hre : ∀ w, R w x → ∃ p, R p Q ∧ ∃ y, w=pair R M p y)
    (hs : ∃ i, R i I ∧ ∀ g, R g G → R (pair R M i g) C → PortableMove.Moves R M Q Act g z x x) :
    LocalNameOK R x Q G I C Act z := by
  refine ⟨?_,(PortableMove.uniformSym_exact R M x Q G I C Act z).mpr hs⟩
  simp only [rootLabelledAt,Axioms.realize_all,Axioms.realize_imp,realize,realize_pairAt_any R M]
  exact hre

theorem doubleName_closedHS {Q G I C Act z t a b : A}
    (ht : R t Q) (hfix : ∀ g, R g G → PortableMove.CondMove R M Act g t t)
    (meet : MeetSupports R M G I C)
    (ha : ClosedHS R M a Q G I C Act z) (hb : ClosedHS R M b Q G I C Act z) :
    ClosedHS R M (doubleName R M t a b) Q G I C Act z := by
  have sa := ((closedHS_iff_every_internal_descendant R M a Q G I C Act z).mp ha a (fun _ h _ => h)).2
  have sb := ((closedHS_iff_every_internal_descendant R M b Q G I C Act z).mp hb b (fun _ h _ => h)).2
  obtain ⟨i,hi,hIa⟩ := (PortableMove.uniformSym_exact R M a Q G I C Act z).mp sa
  obtain ⟨j,hj,hJb⟩ := (PortableMove.uniformSym_exact R M b Q G I C Act z).mp sb
  obtain ⟨k,hk,hK⟩ := meet i j hi hj
  apply closedHS_of_local_children R M
  · refine localOK_of_rows R M (fun w hw => ?_) ⟨k,hk,fun g hg hh => ?_⟩
    · rcases (mem_doubleName R M t a b w).mp hw with h|h
      · exact ⟨t,ht,a,h⟩
      · exact ⟨t,ht,b,h⟩
    · exact doubleName_move R M ht (hfix g hg) (hIa g hg (hK g hg hh).1) (hJb g hg (hK g hg hh).2)
  · rintro c ⟨p,_,h⟩
    rcases ((edge_doubleName R M t a b p c).mp h).2 with rfl|rfl
    · exact ha
    · exact hb

section Generic
variable (Q G I C Act t : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I C Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,C,Act,z₀])) := ⟨native_code_laws R M Q G I C Act⟩
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I C Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I C Act)

theorem native_iff_closedHS (x : A) :
    realize R nativeLanguage.hs (extend x d) ↔ ClosedHS R M x Q G I C Act z₀ :=
  realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend x d)

variable (ht : R t Q) (hfix : ∀ g, R g G → PortableMove.CondMove R M Act g t t)
variable (hSupport : MeetSupports R M G I C)

def pairHS2 (a b : A₀) : A₀ :=
  ⟨doubleName R M t a.val b.val,(native_iff_closedHS R M Q G I C Act _).mpr
    (doubleName_closedHS R M ht hfix hSupport
      ((native_iff_closedHS R M Q G I C Act _).mp a.property)
      ((native_iff_closedHS R M Q G I C Act _).mp b.property))⟩

def pairHS (a b : A₀) : A₀ :=
  let p := pairHS2 R M Q G I C Act t ht hfix hSupport
  p (p a a) (p a b)

theorem pairHS2_eval_members
    (htop : ∀ p, R p Q → le R p t)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (a b : A₀) (x : GenericModel B₀ F hF) :
    genericMem B₀ F hF x (classOf B₀ F hF (pairHS2 R M Q G I C Act t ht hfix hSupport a b)) ↔
      x=classOf B₀ F hF a ∨ x=classOf B₀ F hF b := by
  let w := pairHS2 R M Q G I C Act t ht hfix hSupport a b
  have hroot : genericMem B₀ F hF x (classOf B₀ F hF w) ↔
      ∃ childName : A₀, R (pair R M t childName.val) w.val ∧ x=classOf B₀ F hF childName :=
    top_root_eval_atomic_ground R M nativeHSGuard Q (canonicalTags R M)
      ![G,I,C,Act,z₀] w t ht htop
      (fun q y h => ((edge_doubleName R M t a.val b.val q y).mp h).1)
      (fun y h => native_HSCode_child R M Q G I C Act w y ⟨t,ht,h⟩) F hF meet x
  refine hroot.trans ⟨?_,?_⟩
  · rintro ⟨y,hy,hx⟩
    rcases ((edge_doubleName R M t a.val b.val t y.val).mp hy).2 with hp|hp
    · exact .inl (hx.trans (congrArg (classOf B₀ F hF) (Subtype.ext hp)))
    · exact .inr (hx.trans (congrArg (classOf B₀ F hF) (Subtype.ext hp)))
  · rintro (ha|hb)
    · exact ⟨a,(edge_doubleName R M t a.val b.val t a.val).mpr ⟨rfl,.inl rfl⟩,ha⟩
    · exact ⟨b,(edge_doubleName R M t a.val b.val t b.val).mpr ⟨rfl,.inr rfl⟩,hb⟩

theorem pairHS_eval
    (htop : ∀ p, R p Q → le R p t)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (ZFV : WModelOfZF (genericMem B₀ F hF)) (a b : A₀) :
    classOf B₀ F hF (pairHS R M Q G I C Act t ht hfix hSupport a b) =
      pair (genericMem B₀ F hF) ZFV (classOf B₀ F hF a) (classOf B₀ F hF b) := by
  let p := pairHS2 R M Q G I C Act t ht hfix hSupport
  let val := classOf B₀ F hF
  let S := genericMem B₀ F hF
  have hp (a b : A₀) : val (p a b)=upair S ZFV (val a) (val b) :=
    ext S ZFV _ _ (fun x =>
      (pairHS2_eval_members R M Q G I C Act t ht hfix hSupport htop F hF meet a b x).trans
        (mem_upair S ZFV _ _ x).symm)
  change val (p (p a a) (p a b)) = pair S ZFV (val a) (val b)
  rw [hp,hp,hp]
  rfl

#print axioms pairHS_eval
#print axioms closedHS_of_local_children
end Generic
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableSlice

