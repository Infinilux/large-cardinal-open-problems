import ClassicalCollapse
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option maxSynthPendingDepth 32
set_option synthInstance.maxHeartbeats 1000000

/-!
Sato, arXiv:2608.29708v2, Problem 6.30.
The eight diamond-only fragments of CK+Ax, Ax ⊆ {N◇, C◇, FS2},
are ordered precisely by inclusion of Ax.

We import the syntax and axiom formulas from Problem 6.31, but use an
intuitionistic Hilbert calculus, with NO excluded-middle constructor.
Uniform substitution is proved admissible. A fresh property of the
proof calculus gives the known equality of the {N◇,C◇} fragment with
iK◇ (source Cor. 6.17), without using a completeness theorem.
-/
namespace SatoDiamondFragments

open SatoClassicalCollapse

inductive Extra where
  | N | C | FS
  deriving DecidableEq

def axform : Extra → Form → Form → Form
  | .N => schema .NDia
  | .C => schema .CDia
  | .FS => schema .FS2

def Pure : Form → Prop
  | .atom _ | .bot => True
  | .imp p q | .conj p q | .disj p q => Pure p ∧ Pure q
  | .dia p => Pure p
  | .box _ => False

structure Theory where
  allowed : Form → Prop
  hasBox : Prop
  hasKD : Prop
  hasMD : Prop
  extras : Extra → Prop

def CKT (Ax : Extra → Prop) : Theory := ⟨fun _ => True, True, True, False, Ax⟩
def NC : Extra → Prop := fun a => a = .N ∨ a = .C
def iKT : Theory := ⟨Pure, False, False, True, NC⟩

/-- Same propositional Hilbert axioms as in the P6.31 file (without
EM). A language restriction to Pure yields precisely iK◇. -/
inductive Proof (T : Theory) : Form → Prop where
  | impK {p q : Form} (hp : T.allowed p) (hq : T.allowed q) :
      Proof T (p ⇒ₘ q ⇒ₘ p)
  | impS {p q r : Form} (hp : T.allowed p) (hq : T.allowed q) (hr : T.allowed r) :
      Proof T ((p ⇒ₘ q ⇒ₘ r) ⇒ₘ (p ⇒ₘ q) ⇒ₘ p ⇒ₘ r)
  | conjI {p q : Form} (hp : T.allowed p) (hq : T.allowed q) :
      Proof T (p ⇒ₘ q ⇒ₘ p ⋏ₘ q)
  | conjL {p q : Form} (hp : T.allowed p) (hq : T.allowed q) :
      Proof T (p ⋏ₘ q ⇒ₘ p)
  | conjR {p q : Form} (hp : T.allowed p) (hq : T.allowed q) :
      Proof T (p ⋏ₘ q ⇒ₘ q)
  | disjL {p q : Form} (hp : T.allowed p) (hq : T.allowed q) :
      Proof T (p ⇒ₘ p ⋎ₘ q)
  | disjR {p q : Form} (hp : T.allowed p) (hq : T.allowed q) :
      Proof T (q ⇒ₘ p ⋎ₘ q)
  | disjE {p q r : Form} (hp : T.allowed p) (hq : T.allowed q) (hr : T.allowed r) :
      Proof T ((p ⇒ₘ r) ⇒ₘ (q ⇒ₘ r) ⇒ₘ p ⋎ₘ q ⇒ₘ r)
  | exFalso {p : Form} (hp : T.allowed p) : Proof T (⊥ₘ ⇒ₘ p)
  | mp {p q : Form} : Proof T (p ⇒ₘ q) → Proof T p → Proof T q
  | boxMono {p q : Form} (h : T.hasBox) :
      Proof T (p ⇒ₘ q) → Proof T (□ₘp ⇒ₘ □ₘq)
  | boxTop (h : T.hasBox) : Proof T (□ₘ⊤ₘ)
  | boxConj (h : T.hasBox) (p q : Form) :
      Proof T (□ₘp ⋏ₘ □ₘq ⇒ₘ □ₘ(p ⋏ₘ q))
  | kd (h : T.hasKD) (p q : Form) : Proof T (kDiamond p q)
  | diaMono {p q : Form} (h : T.hasMD) :
      Proof T (p ⇒ₘ q) → Proof T (◇ₘp ⇒ₘ ◇ₘq)
  | optional (a : Extra) (h : T.extras a) {p q : Form}
      (hp : T.allowed p) (hq : T.allowed q) : Proof T (axform a p q)

abbrev CKProof (Ax : Extra → Prop) := Proof (CKT Ax)
abbrev IProof := Proof iKT

theorem subst_axform (σ : Nat → Form) (a : Extra) (p q : Form) :
    subst σ (axform a p q) = axform a (subst σ p) (subst σ q) := by
  cases a <;> rfl

theorem subst_closed {T : Theory} (σ : Nat → Form)
    (hs : ∀ p, T.allowed p → T.allowed (subst σ p)) {p : Form} (h : Proof T p) :
    Proof T (subst σ p) := by
  induction h with
  | impK hp hq => exact .impK (hs _ hp) (hs _ hq)
  | impS hp hq hr => exact .impS (hs _ hp) (hs _ hq) (hs _ hr)
  | conjI hp hq => exact .conjI (hs _ hp) (hs _ hq)
  | conjL hp hq => exact .conjL (hs _ hp) (hs _ hq)
  | conjR hp hq => exact .conjR (hs _ hp) (hs _ hq)
  | disjL hp hq => exact .disjL (hs _ hp) (hs _ hq)
  | disjR hp hq => exact .disjR (hs _ hp) (hs _ hq)
  | disjE hp hq hr => exact .disjE (hs _ hp) (hs _ hq) (hs _ hr)
  | exFalso hp => exact .exFalso (hs _ hp)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | boxMono h _ ih => exact .boxMono h ih
  | boxTop h => exact .boxTop h
  | boxConj h p q => exact .boxConj h (subst σ p) (subst σ q)
  | kd h p q => exact .kd h (subst σ p) (subst σ q)
  | diaMono h _ ih => exact .diaMono h ih
  | optional a h hp hq =>
    rw [subst_axform]
    exact .optional a h (hs _ hp) (hs _ hq)

theorem pure_subst (σ : Nat → Form) (hσ : ∀ n, Pure (σ n)) (p : Form) :
    Pure p → Pure (subst σ p) := by
  induction p <;> simp_all [Pure, subst]

theorem CK_subst (Ax : Extra → Prop) (σ : Nat → Form) {p : Form} (h : CKProof Ax p) :
    CKProof Ax (subst σ p) := subst_closed σ (fun _ _ => trivial) h

theorem iK_subst (σ : Nat → Form) (hσ : ∀ n, Pure (σ n)) {p : Form}
    (h : IProof p) : IProof (subst σ p) := subst_closed σ (pure_subst σ hσ) h

theorem CK_id (Ax : Extra → Prop) (p : Form) : CKProof Ax (p ⇒ₘ p) := by
  have h₁ : CKProof Ax (p ⇒ₘ (p ⇒ₘ p) ⇒ₘ p) := .impK trivial trivial
  have h₂ : CKProof Ax (p ⇒ₘ p ⇒ₘ p) := .impK trivial trivial
  have hs : CKProof Ax ((p ⇒ₘ (p ⇒ₘ p) ⇒ₘ p) ⇒ₘ
      (p ⇒ₘ p ⇒ₘ p) ⇒ₘ p ⇒ₘ p) := .impS trivial trivial trivial
  exact .mp (.mp hs h₁) h₂

theorem I_id (p : Form) (hp : Pure p) : IProof (p ⇒ₘ p) := by
  have h₁ : IProof (p ⇒ₘ (p ⇒ₘ p) ⇒ₘ p) := .impK hp ⟨hp, hp⟩
  have h₂ : IProof (p ⇒ₘ p ⇒ₘ p) := .impK hp hp
  have hs : IProof ((p ⇒ₘ (p ⇒ₘ p) ⇒ₘ p) ⇒ₘ
      (p ⇒ₘ p ⇒ₘ p) ⇒ₘ p ⇒ₘ p) := .impS hp ⟨hp, hp⟩ hp
  exact .mp (.mp hs h₁) h₂

theorem I_top : IProof ⊤ₘ := I_id _ trivial

theorem CK_necessitate {Ax : Extra → Prop} {p : Form} (h : CKProof Ax p) :
    CKProof Ax (□ₘp) := by
  have hi : CKProof Ax (⊤ₘ ⇒ₘ p) := .mp (.impK trivial trivial) h
  exact .mp (.boxMono trivial hi) (.boxTop trivial)

theorem CK_diaMono {Ax : Extra → Prop} {p q : Form} (h : CKProof Ax (p ⇒ₘ q)) :
    CKProof Ax (◇ₘp ⇒ₘ ◇ₘq) := .mp (.kd trivial p q) (CK_necessitate h)

theorem CK_mono {Ax Bx : Extra → Prop} (hs : ∀ a, Ax a → Bx a) {p : Form}
    (h : CKProof Ax p) : CKProof Bx p := by
  induction h with
  | impK _ _ => exact .impK trivial trivial
  | impS _ _ _ => exact .impS trivial trivial trivial
  | conjI _ _ => exact .conjI trivial trivial
  | conjL _ _ => exact .conjL trivial trivial
  | conjR _ _ => exact .conjR trivial trivial
  | disjL _ _ => exact .disjL trivial trivial
  | disjR _ _ => exact .disjR trivial trivial
  | disjE _ _ _ => exact .disjE trivial trivial trivial
  | exFalso _ => exact .exFalso trivial
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | boxMono _ _ ih => exact .boxMono trivial ih
  | boxTop _ => exact .boxTop trivial
  | boxConj _ p q => exact .boxConj trivial p q
  | kd _ p q => exact .kd trivial p q
  | diaMono h _ _ => exact False.elim h
  | optional a h _ _ => exact .optional a (hs a h) trivial trivial

theorem iK_to_CK {Ax : Extra → Prop} (hN : Ax .N) (hC : Ax .C) {p : Form}
    (h : IProof p) : CKProof Ax p := by
  induction h with
  | impK _ _ => exact .impK trivial trivial
  | impS _ _ _ => exact .impS trivial trivial trivial
  | conjI _ _ => exact .conjI trivial trivial
  | conjL _ _ => exact .conjL trivial trivial
  | conjR _ _ => exact .conjR trivial trivial
  | disjL _ _ => exact .disjL trivial trivial
  | disjR _ _ => exact .disjR trivial trivial
  | disjE _ _ _ => exact .disjE trivial trivial trivial
  | exFalso _ => exact .exFalso trivial
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | boxMono h _ _ => exact False.elim h
  | boxTop h => exact False.elim h
  | boxConj h _ _ => exact False.elim h
  | kd h _ _ => exact False.elim h
  | diaMono _ _ ih => exact CK_diaMono ih
  | optional a h _ _ =>
    change a = .N ∨ a = .C at h
    rcases h with e | e
    · subst a
      exact .optional .N hN trivial trivial
    · subst a
      exact .optional .C hC trivial trivial

-- A direct syntactic conservativity proof. In the Lindenbaum algebra of
-- iK◇, the new box tests whether its argument equals the top element.
-- The use of uniform substitution is dealt with above, not by assuming
-- this translation commutes with substitution.
noncomputable def test (p : Form) : Form :=
  @ite Form (IProof p) (Classical.propDecidable _) ⊤ₘ ⊥ₘ

noncomputable def tr : Form → Form
  | .atom n => .atom n
  | .bot => .bot
  | .imp p q => .imp (tr p) (tr q)
  | .conj p q => .conj (tr p) (tr q)
  | .disj p q => .disj (tr p) (tr q)
  | .dia p => .dia (tr p)
  | .box p => test (tr p)

theorem tr_pure (p : Form) : Pure (tr p) := by
  induction p <;> simp_all [tr, Pure]
  unfold test
  split <;> trivial

theorem tr_eq_of_pure (p : Form) (hp : Pure p) : tr p = p := by
  induction p with
  | atom _ => rfl
  | bot => rfl
  | imp p q ih₁ ih₂ => simp [tr, ih₁ hp.1, ih₂ hp.2]
  | conj p q ih₁ ih₂ => simp [tr, ih₁ hp.1, ih₂ hp.2]
  | disj p q ih₁ ih₂ => simp [tr, ih₁ hp.1, ih₂ hp.2]
  | dia p ih => simp [tr, ih hp]
  | box _ _ => exact False.elim hp

theorem I_syll {p q r : Form} (hp : Pure p) (hq : Pure q) (hr : Pure r)
    (h₁ : IProof (p ⇒ₘ q)) (h₂ : IProof (q ⇒ₘ r)) : IProof (p ⇒ₘ r) :=
  .mp (.mp (.impS hp hq hr) (.mp (.impK ⟨hq, hr⟩ hp) h₂)) h₁

theorem I_conj {p q : Form} (hp : Pure p) (hq : Pure q)
    (h₁ : IProof p) (h₂ : IProof q) : IProof (p ⋏ₘ q) :=
  .mp (.mp (.conjI hp hq) h₁) h₂

theorem I_const {p q : Form} (hp : Pure p) (hq : Pure q)
    (h : IProof q) : IProof (p ⇒ₘ q) := .mp (.impK hq hp) h

theorem testYes (p : Form) (h : IProof p) :
    test p = ⊤ₘ :=
  @ite_eq_left (IProof p) (Classical.propDecidable _) h Form ⊤ₘ ⊥ₘ

theorem testNo (p : Form) (h : ¬ IProof p) :
    test p = ⊥ₘ :=
  @ite_eq_right (IProof p) (Classical.propDecidable _) h Form ⊤ₘ ⊥ₘ

theorem tr_boxMono {p q : Form} (h : IProof (tr p ⇒ₘ tr q)) :
    IProof (tr (□ₘp ⇒ₘ □ₘq)) := by
  classical
  simp only [tr]
  by_cases hp : IProof (tr p)
  · have hq : IProof (tr q) := .mp h hp
    simp only [testYes (tr p) hp, testYes (tr q) hq]
    exact I_id _ (by trivial)
  · simp only [testNo (tr p) hp]
    exact .exFalso (tr_pure (□ₘq))

theorem tr_boxConj (p q : Form) :
    IProof (tr (□ₘp ⋏ₘ □ₘq ⇒ₘ □ₘ(p ⋏ₘ q))) := by
  classical
  simp only [tr]
  by_cases hp : IProof (tr p)
  · by_cases hq : IProof (tr q)
    · have hpq : IProof (tr p ⋏ₘ tr q) :=
        I_conj (tr_pure p) (tr_pure q) hp hq
      simp only [testYes (tr p) hp, testYes (tr q) hq]
      rw [testYes (tr p ⋏ₘ tr q) hpq]
      exact I_const (by trivial) (by trivial) I_top
    · simp only [testYes (tr p) hp, testNo (tr q) hq]
      exact I_syll (by trivial) (by trivial) (tr_pure (□ₘ(p ⋏ₘ q)))
        (.conjR (by trivial) (by trivial)) (.exFalso (tr_pure (□ₘ(p ⋏ₘ q))))
  · simp only [testNo (tr p) hp]
    exact I_syll ⟨by trivial, tr_pure (□ₘq)⟩ (by trivial)
      (tr_pure (□ₘ(p ⋏ₘ q))) (.conjL (by trivial) (tr_pure (□ₘq)))
      (.exFalso (tr_pure (□ₘ(p ⋏ₘ q))))

theorem tr_kd (p q : Form) : IProof (tr (kDiamond p q)) := by
  classical
  simp only [kDiamond, tr]
  by_cases h : IProof (tr p ⇒ₘ tr q)
  · rw [testYes (tr p ⇒ₘ tr q) h]
    exact I_const (by trivial) ⟨tr_pure p, tr_pure q⟩ (.diaMono trivial h)
  · rw [testNo (tr p ⇒ₘ tr q) h]
    exact .exFalso ⟨tr_pure p, tr_pure q⟩

theorem CK_NC_translate {p : Form} (h : CKProof NC p) : IProof (tr p) := by
  induction h with
  | @impK p q _ _ => exact .impK (tr_pure p) (tr_pure q)
  | @impS p q r _ _ _ => exact .impS (tr_pure p) (tr_pure q) (tr_pure r)
  | @conjI p q _ _ => exact .conjI (tr_pure p) (tr_pure q)
  | @conjL p q _ _ => exact .conjL (tr_pure p) (tr_pure q)
  | @conjR p q _ _ => exact .conjR (tr_pure p) (tr_pure q)
  | @disjL p q _ _ => exact .disjL (tr_pure p) (tr_pure q)
  | @disjR p q _ _ => exact .disjR (tr_pure p) (tr_pure q)
  | @disjE p q r _ _ _ => exact .disjE (tr_pure p) (tr_pure q) (tr_pure r)
  | @exFalso p _ => exact .exFalso (tr_pure p)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | boxMono _ _ ih => exact tr_boxMono ih
  | boxTop _ =>
    classical
    simp only [tr]
    rw [testYes ⊤ₘ I_top]
    exact I_top
  | boxConj _ p q => exact tr_boxConj p q
  | kd _ p q => exact tr_kd p q
  | diaMono h _ _ => exact False.elim h
  | @optional a h p q _ _ =>
    change a = .N ∨ a = .C at h
    rcases h with e | e
    · subst a
      exact .optional .N (Or.inl rfl) (p := tr p) (q := tr q) (tr_pure p) (tr_pure q)
    · subst a
      exact .optional .C (Or.inr rfl) (tr_pure p) (tr_pure q)

theorem NC_conservative (p : Form) (hp : Pure p) :
    CKProof NC p ↔ IProof p := by
  constructor
  · intro h
    rw [← tr_eq_of_pure p hp]
    exact CK_NC_translate h
  · exact iK_to_CK (Or.inl rfl) (Or.inr rfl)

-- Propositional local reasoning for CK, with modal rules restricted to
-- global proofs. The deduction theorem follows directly from K and S.
inductive LocalCK (Ax : Extra → Prop) (Γ : List Form) : Form → Prop where
  | global {p : Form} : CKProof Ax p → LocalCK Ax Γ p
  | hyp {p : Form} : p ∈ Γ → LocalCK Ax Γ p
  | mp {p q : Form} : LocalCK Ax Γ (p ⇒ₘ q) → LocalCK Ax Γ p → LocalCK Ax Γ q

namespace LocalCK
variable {Ax : Extra → Prop} {Γ : List Form} {p q : Form}

theorem deduce (h : LocalCK Ax (p :: Γ) q) : LocalCK Ax Γ (p ⇒ₘ q) := by
  induction h with
  | @global a h => exact .mp (.global (.impK trivial trivial)) (.global h)
  | @hyp a ha =>
    rcases List.mem_cons.mp ha with e | hm
    · subst a
      exact .global (CK_id Ax p)
    · exact .mp (.global (.impK trivial trivial)) (.hyp hm)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.global (.impS trivial trivial trivial)) ih₁) ih₂

theorem close (h : LocalCK Ax [] p) : CKProof Ax p := by
  induction h with
  | global h => exact h
  | hyp h => exact False.elim (List.not_mem_nil h)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

theorem left (h : LocalCK Ax Γ (p ⋏ₘ q)) : LocalCK Ax Γ p :=
  .mp (.global (.conjL trivial trivial)) h
theorem right (h : LocalCK Ax Γ (p ⋏ₘ q)) : LocalCK Ax Γ q :=
  .mp (.global (.conjR trivial trivial)) h

end LocalCK

def nSep : Form := axform .N ⊥ₘ ⊥ₘ
def cSep : Form := axform .C (.atom 0) (.atom 1)
def fsAnte (p : Form) : Form := ◇ₘ(∼ₘ(∼ₘp)) ⋏ₘ ∼ₘ(◇ₘp)
def fsSep (p : Form) : Form := fsAnte p ⇒ₘ ◇ₘ⊥ₘ

theorem CK_triple_neg {Ax : Extra → Prop} (p : Form) :
    CKProof Ax (∼ₘp ⇒ₘ ∼ₘ(∼ₘ(∼ₘp))) := by
  apply LocalCK.close
  apply LocalCK.deduce
  apply LocalCK.deduce
  have h : LocalCK Ax [∼ₘ(∼ₘp), ∼ₘp] (∼ₘ(∼ₘp)) := .hyp (by simp)
  exact .mp h (.hyp (by simp))

theorem CK_FS_separator (Ax : Extra → Prop) (hFS : Ax .FS) (p : Form) :
    CKProof Ax (fsSep p) := by
  apply LocalCK.close
  apply LocalCK.deduce
  have ha : LocalCK Ax [fsAnte p] (fsAnte p) := .hyp (by simp)
  have hk : LocalCK Ax [fsAnte p] (◇ₘp ⇒ₘ □ₘ⊥ₘ) := by
    apply LocalCK.deduce
    have hh : LocalCK Ax [◇ₘp, fsAnte p] (fsAnte p) := .hyp (by simp)
    exact .mp (.global (.exFalso trivial)) (.mp hh.right (.hyp (by simp)))
  have hf : LocalCK Ax [fsAnte p] (axform .FS p ⊥ₘ) := .global
    (.optional .FS hFS trivial trivial)
  have hn : LocalCK Ax [fsAnte p] (□ₘ(∼ₘp)) := .mp hf hk
  have hnn : LocalCK Ax [fsAnte p] (□ₘ(∼ₘ(∼ₘ(∼ₘp)))) :=
    .mp (.global (.boxMono trivial (CK_triple_neg p))) hn
  exact .mp (.mp (.global (.kd trivial (∼ₘ(∼ₘp)) ⊥ₘ)) hnn) ha.left

-- Source Definition 4.4--4.6: constructive forcing, including the
-- permitted fallible worlds. No excluded middle at nonmaximal worlds.
structure Frame (W : Type) where
  le : W → W → Prop
  rel : W → W → Prop
  bot : W → Prop
  refl : ∀ x, le x x
  trans : ∀ x y z, le x y → le y z → le x z
  botLe : ∀ x y, bot x → le x y → bot y
  botRel : ∀ x y, bot x → rel x y → bot y
  botSerial : ∀ x, bot x → ∃ y, rel x y ∧ bot y

structure Valuation {W : Type} (F : Frame W) where
  atom : Nat → W → Prop
  mono : ∀ n x y, F.le x y → atom n x → atom n y
  exploding : ∀ n x, F.bot x → atom n x

def Holds {W : Type} (F : Frame W) (v : Valuation F) : Form → W → Prop
  | .atom n, x => v.atom n x
  | .bot, x => F.bot x
  | .imp p q, x => ∀ y, F.le x y → Holds F v p y → Holds F v q y
  | .conj p q, x => Holds F v p x ∧ Holds F v q x
  | .disj p q, x => Holds F v p x ∨ Holds F v q x
  | .box p, x => ∀ y, F.le x y → ∀ z, F.rel y z → Holds F v p z
  | .dia p, x => ∀ y, F.le x y → ∃ z, F.rel y z ∧ Holds F v p z

theorem persistent {W : Type} {F : Frame W} (v : Valuation F) (p : Form)
    {x y : W} (hxy : F.le x y) (hx : Holds F v p x) : Holds F v p y := by
  induction p generalizing x y with
  | atom n => exact v.mono n x y hxy hx
  | bot => exact F.botLe x y hx hxy
  | imp p q _ _ => exact fun z hyz hp => hx z (F.trans x y z hxy hyz) hp
  | conj p q ih₁ ih₂ => exact ⟨ih₁ hxy hx.1, ih₂ hxy hx.2⟩
  | disj p q ih₁ ih₂ =>
    rcases hx with hp | hq
    · exact Or.inl (ih₁ hxy hp)
    · exact Or.inr (ih₂ hxy hq)
  | box p _ => exact fun z hyz u hzu => hx z (F.trans x y z hxy hyz) u hzu
  | dia p _ => exact fun z hyz => hx z (F.trans x y z hxy hyz)

theorem explosion {W : Type} {F : Frame W} (v : Valuation F) (p : Form)
    {x : W} (hx : F.bot x) : Holds F v p x := by
  induction p generalizing x with
  | atom n => exact v.exploding n x hx
  | bot => exact hx
  | imp p q _ ih => exact fun y hxy _ => ih (F.botLe x y hx hxy)
  | conj p q ih₁ ih₂ => exact ⟨ih₁ hx, ih₂ hx⟩
  | disj p q ih₁ _ => exact Or.inl (ih₁ hx)
  | box p ih =>
    exact fun y hxy z hyz => ih (F.botRel y z (F.botLe x y hx hxy) hyz)
  | dia p ih =>
    intro y hxy
    obtain ⟨z, hr, hb⟩ := F.botSerial y (F.botLe x y hx hxy)
    exact ⟨z, hr, ih hb⟩

/-- Soundness of every CK Hilbert proof for a forcing model validating
the selected extras. Substitution was established as an admissible
rule, so all proofs reduce to this substitution-free presentation. -/
theorem sound_CK {W : Type} {F : Frame W} (v : Valuation F)
    {Ax : Extra → Prop}
    (hs : ∀ a, Ax a → ∀ p q x, Holds F v (axform a p q) x)
    {p : Form} (h : CKProof Ax p) : ∀ x, Holds F v p x := by
  induction h with
  | @impK p q _ _ =>
    intro x y _ hp z hyz _
    exact persistent v p hyz hp
  | @impS p q r _ _ _ =>
    intro x y _ h₁ z hyz h₂ u hzu hp
    exact h₁ u (F.trans y z u hyz hzu) hp u (F.refl u) (h₂ u hzu hp)
  | @conjI p q _ _ =>
    intro x y _ hp z hyz hq
    exact ⟨persistent v p hyz hp, hq⟩
  | conjL _ _ => exact fun _ _ _ h => h.1
  | conjR _ _ => exact fun _ _ _ h => h.2
  | disjL _ _ => exact fun _ _ _ h => Or.inl h
  | disjR _ _ => exact fun _ _ _ h => Or.inr h
  | disjE _ _ _ =>
    intro x y _ h₁ z hyz h₂ u hzu h
    rcases h with hp | hq
    · exact h₁ u (F.trans y z u hyz hzu) hp
    · exact h₂ u hzu hq
  | @exFalso p _ => exact fun _ _ _ h => explosion v p h
  | mp _ _ ih₁ ih₂ => exact fun x => ih₁ x x (F.refl x) (ih₂ x)
  | boxMono _ _ ih =>
    intro x y _ h z hyz u hzu
    exact ih u u (F.refl u) (h z hyz u hzu)
  | boxTop _ => exact fun _ _ _ _ _ _ _ hb => hb
  | boxConj _ _ _ => exact fun _ _ _ h y hy z hyr => ⟨h.1 y hy z hyr, h.2 y hy z hyr⟩
  | kd _ _ _ =>
    intro x y _ hb z hyz hd u hzu
    obtain ⟨w, hw, hp⟩ := hd u hzu
    exact ⟨w, hw, hb u (F.trans y z u hyz hzu) w hw w (F.refl w) hp⟩
  | diaMono h _ _ => exact False.elim h
  | @optional a h p q _ _ => exact hs a h p q

abbrev Maximal {W : Type} (F : Frame W) (x : W) : Prop :=
  ∀ y, F.le x y → y = x

abbrev CCond {W : Type} (F : Frame W) : Prop :=
  ∀ x, Maximal F x ∨ ∃ y, F.le x y ∧ ∀ z, ¬ F.rel y z

abbrev FSCond {W : Type} (F : Frame W) : Prop :=
  ∀ x y, F.rel x y →
    Maximal F y ∧ ∃ x', F.le x x' ∧ Maximal F x' ∧ F.rel x' y

theorem valid_N {W : Type} {F : Frame W} (v : Valuation F)
    (h : ∀ x, ¬ F.bot x) (p q : Form) (x : W) : Holds F v (axform .N p q) x := by
  intro y _ hd
  obtain ⟨z, _, hz⟩ := hd y (F.refl y)
  exact False.elim (h z hz)

theorem valid_C {W : Type} {F : Frame W} (v : Valuation F)
    (h : CCond F) (p q : Form) (x : W) : Holds F v (axform .C p q) x := by
  intro y _ hd
  rcases h y with hm | ⟨z, hyz, hnone⟩
  · obtain ⟨z, hr, hz⟩ := hd y (F.refl y)
    rcases hz with hp | hq
    · left
      intro u hyu
      rw [hm u hyu]
      exact ⟨z, hr, hp⟩
    · right
      intro u hyu
      rw [hm u hyu]
      exact ⟨z, hr, hq⟩
  · obtain ⟨u, hu, _⟩ := hd z hyz
    exact False.elim (hnone u hu)

theorem valid_FS {W : Type} {F : Frame W} (v : Valuation F)
    (h : FSCond F) (p q : Form) (x : W) : Holds F v (axform .FS p q) x := by
  intro y _ hf u hyu z hr w hzw hp
  obtain ⟨hmz, u', huu', hmu', hru'⟩ := h u z hr
  have he : w = z := hmz w hzw
  subst w
  have hd : Holds F v (◇ₘp) u' := by
    intro a ha
    rw [hmu' a ha]
    exact ⟨z, hru', hp⟩
  exact hf u' (F.trans y u u' hyu huu') hd u' (F.refl u') z hru'

-- Finite explicit counterframes. All checks of frame conditions below
-- are kernel-computed finite decidable statements.
abbrev nLe (x y : Fin 2) : Prop := x = y
abbrev nRel (_x y : Fin 2) : Prop := y = 1
abbrev nBot (x : Fin 2) : Prop := x = 1
abbrev nFrame : Frame (Fin 2) where
  le := nLe
  rel := nRel
  bot := nBot
  refl := by decide
  trans := by decide
  botLe := by decide
  botRel := by decide
  botSerial := by decide

-- 0=x, 1=x₁, 2=x₂, 3=y₁, 4=y₂; only 0 has proper extensions.
abbrev cLe (x y : Fin 5) : Prop := x = y ∨ (x = 0 ∧ (y = 1 ∨ y = 2))
abbrev cRel (x y : Fin 5) : Prop :=
  ((x = 0 ∨ x = 1) ∧ y = 3) ∨ (x = 2 ∧ y = 4)
abbrev cFrame : Frame (Fin 5) where
  le := cLe
  rel := cRel
  bot := fun _ => False
  refl := by decide
  trans := by decide
  botLe := by decide
  botRel := by decide
  botSerial := by decide

-- 0=x, 1=y, 2=y′, xRy and y<y′. No source but x has edges.
abbrev fLe (x y : Fin 3) : Prop := x = y ∨ (x = 1 ∧ y = 2)
abbrev fRel (x y : Fin 3) : Prop := x = 0 ∧ y = 1
abbrev fFrame : Frame (Fin 3) where
  le := fLe
  rel := fRel
  bot := fun _ => False
  refl := by decide
  trans := by decide
  botLe := by decide
  botRel := by decide
  botSerial := by decide

theorem nCCond : CCond nFrame := by decide
theorem nFSCond : FSCond nFrame := by decide
theorem cFSCond : FSCond cFrame := by decide
theorem fCCond : CCond fFrame := by decide

abbrev nVal : Valuation nFrame where
  atom := fun _ x => nBot x
  mono := fun _ _ _ hl hb => nFrame.botLe _ _ hb hl
  exploding := fun _ _ h => h

abbrev cAtom (n : Nat) (x : Fin 5) : Prop :=
  (n = 0 ∧ x = 3) ∨ (n = 1 ∧ x = 4)
abbrev cVal : Valuation cFrame where
  atom := cAtom
  mono := by
    intro n x y hle h
    rcases h with ⟨hn, hx⟩ | ⟨hn, hx⟩
    · subst x
      have he : y = 3 := (show ∀ a : Fin 5, cLe 3 a → a = 3 by decide) y hle
      exact Or.inl ⟨hn, he⟩
    · subst x
      have he : y = 4 := (show ∀ a : Fin 5, cLe 4 a → a = 4 by decide) y hle
      exact Or.inr ⟨hn, he⟩
  exploding := fun _ _ h => False.elim h

abbrev fVal : Valuation fFrame where
  atom := fun n x => n = 0 ∧ x = 2
  mono := by
    intro n x y hle h
    obtain ⟨hn, hx⟩ := h
    subst x
    exact ⟨hn, (show ∀ a : Fin 3, fLe 2 a → a = 2 by decide) y hle⟩
  exploding := fun _ _ h => False.elim h

/-- Computable forcing on finite frames with decidable atoms and
relations. Recursion reduces each formula to finite world quantifiers.
This is used only for the three specified witness formulas. -/
def holdsDec {n : Nat} (F : Frame (Fin n)) (v : Valuation F)
    [dLe : DecidableRel F.le] [dRel : DecidableRel F.rel]
    [dBot : DecidablePred F.bot] [dAt : ∀ m x, Decidable (v.atom m x)] :
    (p : Form) → (x : Fin n) → Decidable (Holds F v p x)
  | .atom m, x => dAt m x
  | .bot, x => dBot x
  | .imp p q, x => by
    letI : DecidablePred (Holds F v p) := holdsDec F v p
    letI : DecidablePred (Holds F v q) := holdsDec F v q
    change Decidable (∀ y, F.le x y → Holds F v p y → Holds F v q y)
    infer_instance
  | .conj p q, x => by
    letI : Decidable (Holds F v p x) := holdsDec F v p x
    letI : Decidable (Holds F v q x) := holdsDec F v q x
    change Decidable (Holds F v p x ∧ Holds F v q x)
    infer_instance
  | .disj p q, x => by
    letI : Decidable (Holds F v p x) := holdsDec F v p x
    letI : Decidable (Holds F v q x) := holdsDec F v q x
    change Decidable (Holds F v p x ∨ Holds F v q x)
    infer_instance
  | .box p, x => by
    letI : DecidablePred (Holds F v p) := holdsDec F v p
    change Decidable (∀ y, F.le x y → ∀ z, F.rel y z → Holds F v p z)
    infer_instance
  | .dia p, x => by
    letI : DecidablePred (Holds F v p) := holdsDec F v p
    change Decidable (∀ y, F.le x y → ∃ z, F.rel y z ∧ Holds F v p z)
    infer_instance

theorem nCounter : ¬ Holds nFrame nVal nSep 0 := by
  let : Decidable (Holds nFrame nVal nSep 0) :=
    @holdsDec 2 nFrame nVal (fun _ _ => inferInstance) (fun _ _ => inferInstance)
      (fun _ => inferInstance) (fun _ _ => inferInstance) nSep 0
  decide

theorem cCounter : ¬ Holds cFrame cVal cSep 0 := by
  let : Decidable (Holds cFrame cVal cSep 0) :=
    @holdsDec 5 cFrame cVal (fun _ _ => inferInstance) (fun _ _ => inferInstance)
      (fun _ => inferInstance) (fun _ _ => inferInstance) cSep 0
  decide

theorem fCounter : ¬ Holds fFrame fVal (fsSep (.atom 0)) 0 := by
  let : Decidable (Holds fFrame fVal (fsSep (.atom 0)) 0) :=
    @holdsDec 3 fFrame fVal (fun _ _ => inferInstance) (fun _ _ => inferInstance)
      (fun _ => inferInstance) (fun _ _ => inferInstance) (fsSep (.atom 0)) 0
  decide

theorem absent_N (Ax : Extra → Prop) (hN : ¬ Ax .N) : ¬ CKProof Ax nSep := by
  intro h
  apply nCounter
  apply sound_CK nVal _ h 0
  intro a ha p q x
  cases a with
  | N => exact False.elim (hN ha)
  | C => exact valid_C nVal nCCond p q x
  | FS => exact valid_FS nVal nFSCond p q x

theorem absent_C (Ax : Extra → Prop) (hC : ¬ Ax .C) : ¬ CKProof Ax cSep := by
  intro h
  apply cCounter
  apply sound_CK cVal _ h 0
  intro a ha p q x
  cases a with
  | N => exact valid_N cVal (fun _ h => h) p q x
  | C => exact False.elim (hC ha)
  | FS => exact valid_FS cVal cFSCond p q x

theorem absent_FS (Ax : Extra → Prop) (hFS : ¬ Ax .FS) :
    ¬ CKProof Ax (fsSep (.atom 0)) := by
  intro h
  apply fCounter
  apply sound_CK fVal _ h 0
  intro a ha p q x
  cases a with
  | N => exact valid_N fVal (fun _ h => h) p q x
  | C => exact valid_C fVal fCCond p q x
  | FS => exact False.elim (hFS ha)

def sep : Extra → Form
  | .N => nSep
  | .C => cSep
  | .FS => fsSep (.atom 0)

theorem sep_pure (a : Extra) : Pure (sep a) := by
  cases a <;> simp [sep, Pure, nSep, cSep, fsSep, fsAnte, axform, schema]

theorem present_sep {Ax : Extra → Prop} (a : Extra) (h : Ax a) :
    CKProof Ax (sep a) := by
  cases a with
  | N => exact .optional .N h (p := ⊥ₘ) (q := ⊥ₘ) trivial trivial
  | C => exact .optional .C h (p := .atom 0) (q := .atom 1) trivial trivial
  | FS => exact CK_FS_separator Ax h (.atom 0)

theorem absent_sep {Ax : Extra → Prop} (a : Extra) (h : ¬ Ax a) :
    ¬ CKProof Ax (sep a) := by
  cases a with
  | N => exact absent_N Ax h
  | C => exact absent_C Ax h
  | FS => exact absent_FS Ax h

def Fragment (Ax : Extra → Prop) (p : Form) : Prop := Pure p ∧ CKProof Ax p

/-- Complete answer to Problem 6.30: order reflection as well as
preservation, for all subsets, not only a comparison of the full
two-modality logics. -/
theorem problem_6_30 (Ax Bx : Extra → Prop) :
    (∀ p, Fragment Ax p → Fragment Bx p) ↔ (∀ a, Ax a → Bx a) := by
  constructor
  · intro h a ha
    apply Classical.byContradiction
    intro hn
    exact absent_sep a hn (h (sep a) ⟨sep_pure a, present_sep a ha⟩).2
  · intro h p hp
    exact ⟨hp.1, CK_mono h hp.2⟩

theorem fragment_eq_iff (Ax Bx : Extra → Prop) :
    (∀ p, Fragment Ax p ↔ Fragment Bx p) ↔ (∀ a, Ax a ↔ Bx a) := by
  constructor
  · intro h a
    exact ⟨(problem_6_30 Ax Bx).mp (fun p => (h p).mp) a,
      (problem_6_30 Bx Ax).mp (fun p => (h p).mpr) a⟩
  · intro h p
    exact ⟨(problem_6_30 Ax Bx).mpr (fun a => (h a).mp) p,
      (problem_6_30 Bx Ax).mpr (fun a => (h a).mpr) p⟩

theorem I_pure {p : Form} (h : IProof p) : Pure p := by
  induction h with
  | impK hp hq => exact ⟨hp, hq, hp⟩
  | impS hp hq hr => exact ⟨⟨hp, hq, hr⟩, ⟨hp, hq⟩, hp, hr⟩
  | conjI hp hq => exact ⟨hp, hq, hp, hq⟩
  | conjL hp hq => exact ⟨⟨hp, hq⟩, hp⟩
  | conjR hp hq => exact ⟨⟨hp, hq⟩, hq⟩
  | disjL hp hq => exact ⟨hp, hp, hq⟩
  | disjR hp hq => exact ⟨hq, hp, hq⟩
  | disjE hp hq hr => exact ⟨⟨hp, hr⟩, ⟨hq, hr⟩, ⟨hp, hq⟩, hr⟩
  | exFalso hp => exact ⟨trivial, hp⟩
  | mp _ _ ih₁ _ => exact ih₁.2
  | boxMono h _ _ => exact False.elim h
  | boxTop h => exact False.elim h
  | boxConj h _ _ => exact False.elim h
  | kd h _ _ => exact False.elim h
  | diaMono _ _ ih => exact ih
  | optional a h hp hq =>
    change a = .N ∨ a = .C at h
    rcases h with e | e
    · subst a
      exact ⟨trivial, trivial⟩
    · subst a
      exact ⟨⟨hp, hq⟩, hp, hq⟩

/-- The source already proves this equality in Cor. 6.17. Here it has
an independent syntactic proof via the truth-test box translation. -/
theorem NC_fragment_iK (p : Form) : Fragment NC p ↔ IProof p := by
  exact ⟨fun h => (NC_conservative p h.1).mp h.2,
    fun h => ⟨I_pure h, (NC_conservative p (I_pure h)).mpr h⟩⟩

/-- Exactly one of the eight fragments is iK◇. -/
theorem fragment_iK_iff (Ax : Extra → Prop) :
    (∀ p, Fragment Ax p ↔ IProof p) ↔ Ax .N ∧ Ax .C ∧ ¬ Ax .FS := by
  constructor
  · intro h
    have hh : ∀ p, Fragment Ax p ↔ Fragment NC p :=
      fun p => (h p).trans (NC_fragment_iK p).symm
    have ha := (fragment_eq_iff Ax NC).mp hh
    exact ⟨(ha .N).mpr (Or.inl rfl), (ha .C).mpr (Or.inr rfl),
      fun hs => by
        have he := (ha .FS).mp hs
        rcases he with e | e <;> contradiction⟩
  · intro ⟨hN, hC, hFS⟩
    have ha : ∀ a, Ax a ↔ NC a := by
      intro a
      cases a with
      | N => exact ⟨fun _ => Or.inl rfl, fun _ => hN⟩
      | C => exact ⟨fun _ => Or.inr rfl, fun _ => hC⟩
      | FS =>
        exact ⟨fun h => False.elim (hFS h), fun h => by rcases h with e | e <;> contradiction⟩
    exact fun p => ((fragment_eq_iff Ax NC).mpr ha p).trans (NC_fragment_iK p)

#print axioms problem_6_30
#print axioms fragment_eq_iff
#print axioms NC_fragment_iK
#print axioms fragment_iK_iff
#print axioms sound_CK

end SatoDiamondFragments
