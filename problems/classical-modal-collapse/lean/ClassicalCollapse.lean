import Lean

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
Sato, arXiv:2608.29708v2, Problem 6.31.
Exact syntactic classification of CK + Ax + excluded middle = K, for
Ax a subset of {N◇, N◇□, C◇, FS2, wCD, CD}.

The proof uses a standard finite Hilbert presentation of Int, with EM
adjoined, and the source's Table 2 and Def. 2.12 rules. In particular ◇
is primitive, rather than defined by □. All local propositional rules
used below are derived from the explicit Hilbert calculus.

The two negative directions use Boolean modal algebras, without
assuming the operators dual in CK. Every rule, including substitution,
is sound for the relevant counteralgebra.
-/

namespace SatoClassicalCollapse

inductive Form where
  | atom : Nat → Form
  | bot : Form
  | imp : Form → Form → Form
  | conj : Form → Form → Form
  | disj : Form → Form → Form
  | box : Form → Form
  | dia : Form → Form

infixr:50 " ⇒ₘ " => Form.imp
infixr:60 " ⋏ₘ " => Form.conj
infixr:55 " ⋎ₘ " => Form.disj
prefix:max "□ₘ" => Form.box
prefix:max "◇ₘ" => Form.dia
notation "⊥ₘ" => Form.bot
abbrev neg (p : Form) : Form := p ⇒ₘ ⊥ₘ
prefix:max "∼ₘ" => neg
notation "⊤ₘ" => (⊥ₘ ⇒ₘ ⊥ₘ)
def iffForm (p q : Form) : Form := (p ⇒ₘ q) ⋏ₘ (q ⇒ₘ p)
infix:45 " ⇔ₘ " => iffForm

def subst (σ : Nat → Form) : Form → Form
  | .atom n => σ n
  | .bot => .bot
  | .imp p q => .imp (subst σ p) (subst σ q)
  | .conj p q => .conj (subst σ p) (subst σ q)
  | .disj p q => .disj (subst σ p) (subst σ q)
  | .box p => .box (subst σ p)
  | .dia p => .dia (subst σ p)

inductive Optional where
  | NDia | NDiaBox | CDia | FS2 | wCD | CD
  deriving DecidableEq

def schema (a : Optional) (p q : Form) : Form :=
  match a with
  | .NDia => ∼ₘ(◇ₘ⊥ₘ)
  | .NDiaBox => ◇ₘ⊥ₘ ⇒ₘ □ₘ⊥ₘ
  | .CDia => ◇ₘ(p ⋎ₘ q) ⇒ₘ (◇ₘp ⋎ₘ ◇ₘq)
  | .FS2 => (◇ₘp ⇒ₘ □ₘq) ⇒ₘ □ₘ(p ⇒ₘ q)
  | .wCD => □ₘ(p ⋎ₘ q) ⇒ₘ ((◇ₘp ⇒ₘ □ₘq) ⇒ₘ □ₘq)
  | .CD => □ₘ(p ⋎ₘ q) ⇒ₘ (◇ₘp ⋎ₘ □ₘq)

def dualFormula (p : Form) : Form := ◇ₘp ⇔ₘ ∼ₘ(□ₘ(∼ₘp))
def kDiamond (p q : Form) : Form := □ₘ(p ⇒ₘ q) ⇒ₘ (◇ₘp ⇒ₘ ◇ₘq)

structure System where
  kDia : Prop
  dual : Prop
  extra : Optional → Prop

def CK (Ax : Optional → Prop) : System := ⟨True, False, Ax⟩
def K : System := ⟨False, True, fun _ => False⟩

/-- Source Def. 2.2--2.4, Table 1, Table 2 and Def. 4.1.
The Int basis is K, S, conjunction, disjunction and ex falso. EM is
present in both systems (the problem compares CK+Ax+EM with K).
K is the source's classical box logic plus Dual□, Def. 2.12. -/
inductive Proves (T : System) : Form → Prop where
  | impK (p q : Form) : Proves T (p ⇒ₘ q ⇒ₘ p)
  | impS (p q r : Form) : Proves T ((p ⇒ₘ q ⇒ₘ r) ⇒ₘ (p ⇒ₘ q) ⇒ₘ p ⇒ₘ r)
  | conjI (p q : Form) : Proves T (p ⇒ₘ q ⇒ₘ p ⋏ₘ q)
  | conjL (p q : Form) : Proves T (p ⋏ₘ q ⇒ₘ p)
  | conjR (p q : Form) : Proves T (p ⋏ₘ q ⇒ₘ q)
  | disjL (p q : Form) : Proves T (p ⇒ₘ p ⋎ₘ q)
  | disjR (p q : Form) : Proves T (q ⇒ₘ p ⋎ₘ q)
  | disjE (p q r : Form) : Proves T ((p ⇒ₘ r) ⇒ₘ (q ⇒ₘ r) ⇒ₘ p ⋎ₘ q ⇒ₘ r)
  | exFalso (p : Form) : Proves T (⊥ₘ ⇒ₘ p)
  | em (p : Form) : Proves T (p ⋎ₘ ∼ₘp)
  | mp {p q : Form} : Proves T (p ⇒ₘ q) → Proves T p → Proves T q
  | substitution {p : Form} (σ : Nat → Form) : Proves T p → Proves T (subst σ p)
  | boxMono {p q : Form} : Proves T (p ⇒ₘ q) → Proves T (□ₘp ⇒ₘ □ₘq)
  | boxTop : Proves T (□ₘ⊤ₘ)
  | boxConj (p q : Form) : Proves T (□ₘp ⋏ₘ □ₘq ⇒ₘ □ₘ(p ⋏ₘ q))
  | kd (h : T.kDia) (p q : Form) : Proves T (kDiamond p q)
  | dual (h : T.dual) (p : Form) : Proves T (dualFormula p)
  | optional (a : Optional) (h : T.extra a) (p q : Form) : Proves T (schema a p q)

/-- Local modus-ponens calculus. No modal inference on local assumptions
is permitted. In particular, the deduction theorem here does not
incorrectly move a modal rule inside a conditional proof. -/
inductive Local (T : System) (Γ : List Form) : Form → Prop where
  | global {p : Form} : Proves T p → Local T Γ p
  | hyp {p : Form} : p ∈ Γ → Local T Γ p
  | mp {p q : Form} : Local T Γ (p ⇒ₘ q) → Local T Γ p → Local T Γ q

namespace Local

variable {T : System} {Γ Δ : List Form} {p q r : Form}

theorem weaken (h : Local T Γ p) (hsub : ∀ x, x ∈ Γ → x ∈ Δ) : Local T Δ p := by
  induction h with
  | global h => exact .global h
  | hyp h => exact .hyp (hsub _ h)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

theorem push (h : Local T Γ p) (q : Form) : Local T (q :: Γ) p :=
  h.weaken (fun _ hx => List.mem_cons_of_mem _ hx)

theorem idImp (p : Form) : Proves T (p ⇒ₘ p) :=
  .mp (.mp (.impS p (p ⇒ₘ p) p) (.impK p (p ⇒ₘ p))) (.impK p p)

theorem deduce (h : Local T (p :: Γ) q) : Local T Γ (p ⇒ₘ q) := by
  induction h with
  | @global a h => exact .mp (.global (.impK a p)) (.global h)
  | @hyp a ha =>
    rcases List.mem_cons.mp ha with e | hm
    · subst a
      exact .global (idImp p)
    · exact .mp (.global (.impK a p)) (.hyp hm)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.global (.impS _ _ _)) ih₁) ih₂

theorem close (h : Local T [] p) : Proves T p := by
  induction h with
  | global h => exact h
  | hyp h => exact False.elim (List.not_mem_nil h)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

theorem conj (h₁ : Local T Γ p) (h₂ : Local T Γ q) : Local T Γ (p ⋏ₘ q) :=
  .mp (.mp (.global (.conjI p q)) h₁) h₂

theorem left (h : Local T Γ (p ⋏ₘ q)) : Local T Γ p :=
  .mp (.global (.conjL p q)) h

theorem right (h : Local T Γ (p ⋏ₘ q)) : Local T Γ q :=
  .mp (.global (.conjR p q)) h

theorem orLeft (h : Local T Γ p) (q : Form) : Local T Γ (p ⋎ₘ q) :=
  .mp (.global (.disjL p q)) h

theorem orRight (h : Local T Γ q) (p : Form) : Local T Γ (p ⋎ₘ q) :=
  .mp (.global (.disjR p q)) h

theorem orElim (h : Local T Γ (p ⋎ₘ q)) (h₁ : Local T (p :: Γ) r)
    (h₂ : Local T (q :: Γ) r) : Local T Γ r :=
  .mp (.mp (.mp (.global (.disjE p q r)) h₁.deduce) h₂.deduce) h

theorem abort (h : Local T Γ ⊥ₘ) (p : Form) : Local T Γ p :=
  .mp (.global (.exFalso p)) h

theorem casesEM (p : Form) (h₁ : Local T (p :: Γ) r)
    (h₂ : Local T (∼ₘp :: Γ) r) : Local T Γ r :=
  orElim (.global (.em p)) h₁ h₂

theorem byContra (h : Local T (∼ₘp :: Γ) ⊥ₘ) : Local T Γ p :=
  casesEM p (.hyp (by simp)) (h.abort p)

theorem dne (h : Local T Γ (∼ₘ(∼ₘp))) : Local T Γ p :=
  byContra (.mp (h.push (∼ₘp)) (.hyp (by simp)))

end Local

variable {T : System}

-- The handful of propositional consequences needed by the modal argument.
theorem p_apply (p q : Form) : Proves T (((p ⇒ₘ q) ⋏ₘ p) ⇒ₘ q) := by
  apply Local.close
  apply Local.deduce
  have h : Local T [((p ⇒ₘ q) ⋏ₘ p)] ((p ⇒ₘ q) ⋏ₘ p) := .hyp (by simp)
  exact .mp h.left h.right

theorem p_fromNot (p q : Form) : Proves T (∼ₘp ⇒ₘ p ⇒ₘ q) := by
  apply Local.close
  apply Local.deduce
  apply Local.deduce
  have hn : Local T [p, ∼ₘp] (∼ₘp) := .hyp (by simp)
  exact Local.abort (.mp hn (.hyp (by simp))) q

theorem p_fromRight (p q : Form) : Proves T (q ⇒ₘ p ⇒ₘ q) :=
  .impK q p

theorem p_contraPair (p q : Form) : Proves T (((p ⇒ₘ q) ⋏ₘ ∼ₘq) ⇒ₘ ∼ₘp) := by
  apply Local.close
  apply Local.deduce
  apply Local.deduce
  have h : Local T [p, (p ⇒ₘ q) ⋏ₘ ∼ₘq] ((p ⇒ₘ q) ⋏ₘ ∼ₘq) := .hyp (by simp)
  exact .mp h.right (.mp h.left (.hyp (by simp)))

theorem p_neither (p q : Form) : Proves T ((∼ₘp ⋏ₘ ∼ₘq) ⇒ₘ ∼ₘ(p ⋎ₘ q)) := by
  apply Local.close
  apply Local.deduce
  apply Local.deduce
  have h : Local T [p ⋎ₘ q, ∼ₘp ⋏ₘ ∼ₘq] (∼ₘp ⋏ₘ ∼ₘq) := .hyp (by simp)
  exact Local.orElim (.hyp (by simp))
    (.mp (h.left.push p) (.hyp (by simp)))
    (.mp (h.right.push q) (.hyp (by simp)))

theorem p_disjNot (p q : Form) : Proves T (((p ⋎ₘ q) ⋏ₘ ∼ₘp) ⇒ₘ q) := by
  apply Local.close
  apply Local.deduce
  have h : Local T [(p ⋎ₘ q) ⋏ₘ ∼ₘp] ((p ⋎ₘ q) ⋏ₘ ∼ₘp) := .hyp (by simp)
  exact Local.orElim h.left ((Local.mp (h.right.push p) (.hyp (by simp))).abort q)
    (.hyp (by simp))

theorem necessitate {p : Form} (h : Proves T p) : Proves T (□ₘp) :=
  .mp (.boxMono (.mp (.impK p ⊤ₘ) h)) .boxTop

theorem Local.boxPair {Γ : List Form} {p q r : Form}
    (h : Proves T ((p ⋏ₘ q) ⇒ₘ r))
    (hp : Local T Γ (□ₘp)) (hq : Local T Γ (□ₘq)) : Local T Γ (□ₘr) :=
  .mp (.global (.boxMono h)) (.mp (.global (.boxConj p q)) (hp.conj hq))

-- Duality equivalently gives the two implications □¬p ↔ ¬◇p.
theorem weakOfDual (p : Form) (h : Proves T (dualFormula p)) :
    Proves T (□ₘ(∼ₘp) ⇒ₘ ∼ₘ(◇ₘp)) := by
  apply Local.close
  apply Local.deduce
  apply Local.deduce
  have hd : Local T [◇ₘp, □ₘ(∼ₘp)] (dualFormula p) := .global h
  exact .mp (.mp hd.left (.hyp (by simp))) (.hyp (by simp))

theorem reverseOfDual (p : Form) (h : Proves T (dualFormula p)) :
    Proves T (∼ₘ(◇ₘp) ⇒ₘ □ₘ(∼ₘp)) := by
  apply Local.close
  apply Local.deduce
  apply Local.byContra
  have hd : Local T [∼ₘ(□ₘ(∼ₘp)), ∼ₘ(◇ₘp)] (dualFormula p) := .global h
  exact .mp (.hyp (by simp)) (.mp hd.right (.hyp (by simp)))

theorem dualOfWeakReverse (p : Form)
    (hw : Proves T (□ₘ(∼ₘp) ⇒ₘ ∼ₘ(◇ₘp)))
    (hr : Proves T (∼ₘ(◇ₘp) ⇒ₘ □ₘ(∼ₘp))) :
    Proves T (dualFormula p) := by
  apply Local.close
  refine Local.conj ?_ ?_
  · apply Local.deduce
    apply Local.deduce
    exact .mp (.mp (.global hw) (.hyp (by simp))) (.hyp (by simp))
  · apply Local.deduce
    apply Local.byContra
    exact .mp (.hyp (by simp)) (.mp (.global hr) (.hyp (by simp)))

theorem CK_weak (Ax : Optional → Prop) (hN : Ax .NDia) (p : Form) :
    Proves (CK Ax) (□ₘ(∼ₘp) ⇒ₘ ∼ₘ(◇ₘp)) := by
  apply Local.close
  apply Local.deduce
  apply Local.deduce
  have hk : Local (CK Ax) [◇ₘp, □ₘ(∼ₘp)] (kDiamond p ⊥ₘ) :=
    .global (.kd trivial p ⊥ₘ)
  have hn : Local (CK Ax) [◇ₘp, □ₘ(∼ₘp)] (∼ₘ(◇ₘ⊥ₘ)) :=
    .global (.optional .NDia hN p p)
  exact .mp hn (.mp (.mp hk (.hyp (by simp))) (.hyp (by simp)))

theorem CK_reverse_FS2 (Ax : Optional → Prop) (hFS : Ax .FS2) (p : Form) :
    Proves (CK Ax) (∼ₘ(◇ₘp) ⇒ₘ □ₘ(∼ₘp)) := by
  apply Local.close
  apply Local.deduce
  have h : Local (CK Ax) [∼ₘ(◇ₘp)] (◇ₘp ⇒ₘ □ₘ⊥ₘ) := by
    apply Local.deduce
    have hn : Local (CK Ax) [◇ₘp, ∼ₘ(◇ₘp)] (∼ₘ(◇ₘp)) := .hyp (by simp)
    exact (.mp hn (.hyp (by simp)) : Local (CK Ax) [◇ₘp, ∼ₘ(◇ₘp)] ⊥ₘ).abort _
  exact .mp (.global (.optional .FS2 hFS p ⊥ₘ)) h

theorem CK_reverse_wCD (Ax : Optional → Prop) (hw : Ax .wCD) (p : Form) :
    Proves (CK Ax) (∼ₘ(◇ₘp) ⇒ₘ □ₘ(∼ₘp)) := by
  apply Local.close
  apply Local.deduce
  have hb : Local (CK Ax) [∼ₘ(◇ₘp)] (□ₘ(p ⋎ₘ ∼ₘp)) :=
    .global (necessitate (.em p))
  have ha : Local (CK Ax) [∼ₘ(◇ₘp)] (schema .wCD p (∼ₘp)) :=
    .global (.optional .wCD hw p (∼ₘp))
  have h : Local (CK Ax) [∼ₘ(◇ₘp)] (◇ₘp ⇒ₘ □ₘ(∼ₘp)) := by
    apply Local.deduce
    have hn : Local (CK Ax) [◇ₘp, ∼ₘ(◇ₘp)] (∼ₘ(◇ₘp)) := .hyp (by simp)
    exact (.mp hn (.hyp (by simp)) : Local (CK Ax) [◇ₘp, ∼ₘ(◇ₘp)] ⊥ₘ).abort _
  exact .mp (.mp ha hb) h

theorem CK_reverse_CD (Ax : Optional → Prop) (hCD : Ax .CD) (p : Form) :
    Proves (CK Ax) (∼ₘ(◇ₘp) ⇒ₘ □ₘ(∼ₘp)) := by
  apply Local.close
  apply Local.deduce
  have hb : Local (CK Ax) [∼ₘ(◇ₘp)] (□ₘ(p ⋎ₘ ∼ₘp)) :=
    .global (necessitate (.em p))
  have ha : Local (CK Ax) [∼ₘ(◇ₘp)] (schema .CD p (∼ₘp)) :=
    .global (.optional .CD hCD p (∼ₘp))
  apply Local.orElim (.mp ha hb)
  · have hn : Local (CK Ax) [◇ₘp, ∼ₘ(◇ₘp)] (∼ₘ(◇ₘp)) := .hyp (by simp)
    exact (.mp hn (.hyp (by simp)) : Local (CK Ax) [◇ₘp, ∼ₘ(◇ₘp)] ⊥ₘ).abort _
  · exact .hyp (by simp)

theorem CK_dual (Ax : Optional → Prop) (hN : Ax .NDia)
    (h : Ax .FS2 ∨ Ax .wCD ∨ Ax .CD) (p : Form) :
    Proves (CK Ax) (dualFormula p) := by
  apply dualOfWeakReverse p (CK_weak Ax hN p)
  rcases h with hFS | hw | hCD
  · exact CK_reverse_FS2 Ax hFS p
  · exact CK_reverse_wCD Ax hw p
  · exact CK_reverse_CD Ax hCD p

-- Prove all CK and optional rules in the source's axiomatization of K.
theorem K_dual (p : Form) : Proves K (dualFormula p) := .dual trivial p

theorem K_weak (p : Form) : Proves K (□ₘ(∼ₘp) ⇒ₘ ∼ₘ(◇ₘp)) :=
  weakOfDual p (K_dual p)

theorem K_reverse (p : Form) : Proves K (∼ₘ(◇ₘp) ⇒ₘ □ₘ(∼ₘp)) :=
  reverseOfDual p (K_dual p)

theorem K_kDiamond (p q : Form) : Proves K (kDiamond p q) := by
  apply Local.close
  apply Local.deduce
  apply Local.deduce
  apply Local.byContra
  have hnot : Local K [∼ₘ(◇ₘq), ◇ₘp, □ₘ(p ⇒ₘ q)] (∼ₘ(◇ₘq)) := .hyp (by simp)
  have hbox : Local K [∼ₘ(◇ₘq), ◇ₘp, □ₘ(p ⇒ₘ q)] (□ₘ(∼ₘq)) :=
    .mp (.global (K_reverse q)) hnot
  have hnotp : Local K [∼ₘ(◇ₘq), ◇ₘp, □ₘ(p ⇒ₘ q)] (□ₘ(∼ₘp)) :=
    Local.boxPair (p_contraPair p q) (.hyp (by simp)) hbox
  exact .mp (.mp (.global (K_weak p)) hnotp) (.hyp (by simp))

theorem K_NDia : Proves K (∼ₘ(◇ₘ⊥ₘ)) := .mp (K_weak ⊥ₘ) .boxTop

theorem K_NDiaBox : Proves K (◇ₘ⊥ₘ ⇒ₘ □ₘ⊥ₘ) := by
  apply Local.close
  apply Local.deduce
  exact Local.abort (.mp (.global K_NDia) (.hyp (by simp))) _

theorem K_CDia (p q : Form) : Proves K (schema .CDia p q) := by
  apply Local.close
  apply Local.deduce
  apply Local.casesEM (◇ₘp)
  · exact Local.orLeft (.hyp (by simp)) _
  · apply Local.casesEM (◇ₘq)
    · exact Local.orRight (.hyp (by simp)) _
    · have hnp : Local K [∼ₘ(◇ₘq), ∼ₘ(◇ₘp), ◇ₘ(p ⋎ₘ q)] (□ₘ(∼ₘp)) :=
        .mp (.global (K_reverse p)) (.hyp (by simp))
      have hnq : Local K [∼ₘ(◇ₘq), ∼ₘ(◇ₘp), ◇ₘ(p ⋎ₘ q)] (□ₘ(∼ₘq)) :=
        .mp (.global (K_reverse q)) (.hyp (by simp))
      have hnot : Local K [∼ₘ(◇ₘq), ∼ₘ(◇ₘp), ◇ₘ(p ⋎ₘ q)] (□ₘ(∼ₘ(p ⋎ₘ q))) :=
        Local.boxPair (p_neither p q) hnp hnq
      exact Local.abort (.mp (.mp (.global (K_weak (p ⋎ₘ q))) hnot) (.hyp (by simp))) _

theorem K_FS2 (p q : Form) : Proves K (schema .FS2 p q) := by
  apply Local.close
  apply Local.deduce
  apply Local.casesEM (◇ₘp)
  · have hi : Local K [◇ₘp, ◇ₘp ⇒ₘ □ₘq] (◇ₘp ⇒ₘ □ₘq) := .hyp (by simp)
    have hb : Local K [◇ₘp, ◇ₘp ⇒ₘ □ₘq] (□ₘq) :=
      .mp hi (.hyp (by simp))
    exact .mp (.global (.boxMono (p_fromRight p q))) hb
  · have hb : Local K [∼ₘ(◇ₘp), ◇ₘp ⇒ₘ □ₘq] (□ₘ(∼ₘp)) :=
      .mp (.global (K_reverse p)) (.hyp (by simp))
    exact .mp (.global (.boxMono (p_fromNot p q))) hb

theorem K_CD (p q : Form) : Proves K (schema .CD p q) := by
  apply Local.close
  apply Local.deduce
  apply Local.casesEM (◇ₘp)
  · exact Local.orLeft (.hyp (by simp)) _
  · have hb : Local K [∼ₘ(◇ₘp), □ₘ(p ⋎ₘ q)] (□ₘ(∼ₘp)) :=
      .mp (.global (K_reverse p)) (.hyp (by simp))
    exact Local.orRight (Local.boxPair (p_disjNot p q) (.hyp (by simp)) hb) _

theorem K_wCD (p q : Form) : Proves K (schema .wCD p q) := by
  apply Local.close
  apply Local.deduce
  apply Local.deduce
  have hb : Local K [◇ₘp ⇒ₘ □ₘq, □ₘ(p ⋎ₘ q)] (◇ₘp ⋎ₘ □ₘq) :=
    .mp (.global (K_CD p q)) (.hyp (by simp))
  apply Local.orElim hb
  · have hi : Local K [◇ₘp, ◇ₘp ⇒ₘ □ₘq, □ₘ(p ⋎ₘ q)] (◇ₘp ⇒ₘ □ₘq) := .hyp (by simp)
    exact .mp hi (.hyp (by simp))
  · exact .hyp (by simp)

theorem K_optional (a : Optional) (p q : Form) : Proves K (schema a p q) := by
  cases a with
  | NDia => exact K_NDia
  | NDiaBox => exact K_NDiaBox
  | CDia => exact K_CDia p q
  | FS2 => exact K_FS2 p q
  | wCD => exact K_wCD p q
  | CD => exact K_CD p q

theorem CK_subset_K (Ax : Optional → Prop) {p : Form} (h : Proves (CK Ax) p) :
    Proves K p := by
  induction h with
  | impK p q => exact .impK p q
  | impS p q r => exact .impS p q r
  | conjI p q => exact .conjI p q
  | conjL p q => exact .conjL p q
  | conjR p q => exact .conjR p q
  | disjL p q => exact .disjL p q
  | disjR p q => exact .disjR p q
  | disjE p q r => exact .disjE p q r
  | exFalso p => exact .exFalso p
  | em p => exact .em p
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | substitution σ _ ih => exact .substitution σ ih
  | boxMono _ ih => exact .boxMono ih
  | boxTop => exact .boxTop
  | boxConj p q => exact .boxConj p q
  | kd _ p q => exact K_kDiamond p q
  | dual h _ => exact False.elim h
  | optional a _ p q => exact K_optional a p q

theorem K_subset_CK (Ax : Optional → Prop) (hN : Ax .NDia)
    (hAx : Ax .FS2 ∨ Ax .wCD ∨ Ax .CD) {p : Form} (h : Proves K p) :
    Proves (CK Ax) p := by
  induction h with
  | impK p q => exact .impK p q
  | impS p q r => exact .impS p q r
  | conjI p q => exact .conjI p q
  | conjL p q => exact .conjL p q
  | conjR p q => exact .conjR p q
  | disjL p q => exact .disjL p q
  | disjR p q => exact .disjR p q
  | disjE p q r => exact .disjE p q r
  | exFalso p => exact .exFalso p
  | em p => exact .em p
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | substitution σ _ ih => exact .substitution σ ih
  | boxMono _ ih => exact .boxMono ih
  | boxTop => exact .boxTop
  | boxConj p q => exact .boxConj p q
  | kd h _ _ => exact False.elim h
  | dual _ p => exact CK_dual Ax hN hAx p
  | optional _ h _ _ => exact False.elim h

-- Boolean algebra semantics for the two strictness cases.

structure BoolModal where
  box : Bool → Bool
  dia : Bool → Bool

def bimp (a b : Bool) : Bool := !a || b

def eval (M : BoolModal) (v : Nat → Bool) : Form → Bool
  | .atom n => v n
  | .bot => false
  | .imp p q => bimp (eval M v p) (eval M v q)
  | .conj p q => eval M v p && eval M v q
  | .disj p q => eval M v p || eval M v q
  | .box p => M.box (eval M v p)
  | .dia p => M.dia (eval M v p)

def Valid (M : BoolModal) (p : Form) : Prop :=
  ∀ v : Nat → Bool, eval M v p = true

theorem eval_subst (M : BoolModal) (v : Nat → Bool) (σ : Nat → Form) (p : Form) :
    eval M v (subst σ p) = eval M (fun n => eval M v (σ n)) p := by
  induction p <;> simp_all [eval, subst]

/-- Precisely the semantic conditions needed to validate each of the
modal schemes and the theorem-level monotonicity rule of CK. -/
structure CKSatisfies (M : BoolModal) (Ax : Optional → Prop) : Prop where
  top : M.box true = true
  mono : ∀ a b : Bool, bimp a b = true → bimp (M.box a) (M.box b) = true
  conj : ∀ a b : Bool, bimp (M.box a && M.box b) (M.box (a && b)) = true
  kd : ∀ a b : Bool, bimp (M.box (bimp a b)) (bimp (M.dia a) (M.dia b)) = true
  optional : ∀ a : Optional, Ax a → ∀ p q : Form, Valid M (schema a p q)

/-- Soundness for all finite proofs, not merely for the truth tables of
the optional axioms. Uniform substitution is explicitly checked. -/
theorem CK_sound {M : BoolModal} {Ax : Optional → Prop} (hM : CKSatisfies M Ax)
    {p : Form} (h : Proves (CK Ax) p) : Valid M p := by
  induction h with
  | impK p q =>
    intro v
    simp only [eval]
    cases eval M v p <;> cases eval M v q <;> rfl
  | impS p q r =>
    intro v
    simp only [eval]
    cases eval M v p <;> cases eval M v q <;> cases eval M v r <;> rfl
  | conjI p q =>
    intro v
    simp only [eval]
    cases eval M v p <;> cases eval M v q <;> rfl
  | conjL p q =>
    intro v
    simp only [eval]
    cases eval M v p <;> cases eval M v q <;> rfl
  | conjR p q =>
    intro v
    simp only [eval]
    cases eval M v p <;> cases eval M v q <;> rfl
  | disjL p q =>
    intro v
    simp only [eval]
    cases eval M v p <;> cases eval M v q <;> rfl
  | disjR p q =>
    intro v
    simp only [eval]
    cases eval M v p <;> cases eval M v q <;> rfl
  | disjE p q r =>
    intro v
    simp only [eval]
    cases eval M v p <;> cases eval M v q <;> cases eval M v r <;> rfl
  | exFalso p =>
    intro v
    rfl
  | em p =>
    intro v
    simp only [eval]
    cases eval M v p <;> rfl
  | mp _ _ ih₁ ih₂ =>
    intro v
    have ha := ih₁ v
    have hb := ih₂ v
    simpa [eval, bimp, hb] using ha
  | substitution σ _ ih =>
    intro v
    rw [eval_subst]
    exact ih _
  | boxMono _ ih =>
    intro v
    exact hM.mono _ _ (ih v)
  | boxTop =>
    intro v
    exact hM.top
  | boxConj p q =>
    intro v
    exact hM.conj _ _
  | kd _ p q =>
    intro v
    exact hM.kd _ _
  | dual h _ => exact False.elim h
  | optional a ha p q => exact hM.optional a ha p q

def allTrue : BoolModal := ⟨fun _ => true, fun _ => true⟩
def idZero : BoolModal := ⟨id, fun _ => false⟩

theorem allTrue_sound (Ax : Optional → Prop) (hN : ¬ Ax .NDia) :
    CKSatisfies allTrue Ax := by
  constructor
  · rfl
  · intro a b _
    rfl
  · intro a b
    rfl
  · intro a b
    rfl
  · intro a ha p q v
    cases a with
    | NDia => exact False.elim (hN ha)
    | NDiaBox => rfl
    | CDia => rfl
    | FS2 => rfl
    | wCD => rfl
    | CD => rfl

theorem idZero_sound (Ax : Optional → Prop)
    (hFS : ¬ Ax .FS2) (hw : ¬ Ax .wCD) (hCD : ¬ Ax .CD) :
    CKSatisfies idZero Ax := by
  constructor
  · rfl
  · intro a b h
    exact h
  · intro a b
    cases a <;> cases b <;> rfl
  · intro a b
    cases a <;> cases b <;> rfl
  · intro a ha p q v
    cases a with
    | NDia => rfl
    | NDiaBox => rfl
    | CDia => rfl
    | FS2 => exact False.elim (hFS ha)
    | wCD => exact False.elim (hw ha)
    | CD => exact False.elim (hCD ha)

def dualCounterexample : Form := dualFormula (.atom 0)

theorem allTrue_not_dual : ¬ Valid allTrue dualCounterexample := by
  intro h
  have hv := h (fun _ => true)
  change false = true at hv
  contradiction

theorem idZero_not_dual : ¬ Valid idZero dualCounterexample := by
  intro h
  have hv := h (fun _ => true)
  change false = true at hv
  contradiction

/-- Exact answer to Problem 6.31. Both sides denote entire Hilbert
logics (all formulas), and Ax ranges over all subsets of the six
optional axiom schemes. -/
theorem problem_6_31 (Ax : Optional → Prop) :
    (∀ p : Form, Proves (CK Ax) p ↔ Proves K p) ↔
      Ax .NDia ∧ (Ax .FS2 ∨ Ax .wCD ∨ Ax .CD) := by
  constructor
  · intro heq
    have hc : Proves (CK Ax) dualCounterexample :=
      (heq dualCounterexample).mpr (K_dual (.atom 0))
    constructor
    · apply Classical.byContradiction
      intro hN
      exact allTrue_not_dual (CK_sound (allTrue_sound Ax hN) hc)
    · apply Classical.byContradiction
      intro h
      have hFS : ¬ Ax .FS2 := fun hf => h (Or.inl hf)
      have hw : ¬ Ax .wCD := fun hf => h (Or.inr (Or.inl hf))
      have hCD : ¬ Ax .CD := fun hf => h (Or.inr (Or.inr hf))
      exact idZero_not_dual (CK_sound (idZero_sound Ax hFS hw hCD) hc)
  · intro h p
    exact ⟨CK_subset_K Ax, K_subset_CK Ax h.1 h.2⟩

#print axioms problem_6_31
#print axioms CK_dual
#print axioms CK_sound

end SatoClassicalCollapse
