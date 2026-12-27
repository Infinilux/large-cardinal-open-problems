import KYStandardForcingReflection

set_option quotPrecheck false

/-! Standard forcing reflection and basic ZF axioms in the syntactic
quotient. The sufficient local name-code conditions below do not assume
well foundedness of the ground or any extension model. -/
namespace KaragilaYuan.SyntacticForcingModel
open Set InternalLos
open KYGroundModel KYGroundModel.Axioms
open KYForcingNames.Atomic (DenseBelow GenericOver)

universe u v
variable {P : Type u} {A : Type v} [Preorder P] (B : Frame P A)

def twoNames (a b : A) : Fin 2 → A :=
  extend a (extend b Fin.elim0)
def eqTwo : Formula 2 := .eq 0 1
def apartMembers : Formula 3 := Axioms.disj
  (.and (.mem 0 1) (.not (.mem 0 2))) (.and (.mem 0 2) (.not (.mem 0 1)))

theorem force_disj_of_left {n : ℕ} {p : P} (φ ψ : Formula n)
    (ρ : Fin n → A) (h : Force B φ p ρ) : Force B (Axioms.disj φ ψ) p ρ := by
  intro q hqp hq
  exact hq.1 q le_rfl (force_mono B φ ρ hqp h)

theorem force_disj_of_right {n : ℕ} {p : P} (φ ψ : Formula n)
    (ρ : Fin n → A) (h : Force B ψ p ρ) : Force B (Axioms.disj φ ψ) p ρ := by
  intro q hqp hq
  exact hq.2 q le_rfl (force_mono B ψ ρ hqp h)

/-- Local operational atom laws sufficient to certify Extensionality,
Empty, and Pairing in any syntactic quotient. The separation of membership
queries in apart is dense below each forced inequality, not an assumed
extensionality axiom of the generic model. -/
structure ObjectLaws : Prop where
  apart : ∀ p a b, (∀ q≤p, ¬ B.eqF q a b) →
    ∃ q≤p, ∃ x, (B.memF q x a ∧ ∀ r≤q, ¬ B.memF r x b) ∨
      (B.memF q x b ∧ ∀ r≤q, ¬ B.memF r x a)
  empty : ∃ a, ∀ p x, ¬ B.memF p x a
  pair : ∀ a b, ∃ z, (∀ p x, B.memF p x z →
    DenseBelow {q | B.eqF q x a ∨ B.eqF q x b} p) ∧
    (∀ p x, B.eqF p x a ∨ B.eqF p x b → B.memF p x z)

variable (F : Set P) (hF : GenericOver (obligations B) F)

include hF in
theorem not_eq_decided {a b : A} (h : ¬ eventualEq B F a b) :
    ∃ p∈F, ∀ q≤p, ¬ B.eqF q a b := by
  have hn : ¬ realize (genericMem B F hF) eqTwo (classOf B F hF ∘ twoNames a b) := by
    change ¬ classOf B F hF a = classOf B F hF b
    exact fun he => h ((classOf_eq B F hF a b).1 he)
  exact (truth B F hF (.not eqTwo) (twoNames a b)).2 hn

theorem generic_extensionality (law : ObjectLaws B) :
    realize (genericMem B F hF) axExtensionality emptyEnv := by
  apply (realize_axExtensionality _).2
  intro a b
  refine Quotient.inductionOn₂ a b (fun a b same => ?_)
  by_contra! he
  have hNe : ¬ eventualEq B F a b := fun h => he ((classOf_eq B F hF a b).2 h)
  obtain ⟨p,hp,hapart⟩ := not_eq_decided B F hF hNe
  have hw : Force B (.ex apartMembers) p (twoNames a b) := by
    intro q hqp
    obtain ⟨r,hr,x,hx⟩ := law.apart q a b (fun s hs => hapart s (hs.trans hqp))
    refine ⟨r,hr,x,?_⟩
    rcases hx with h | h
    · exact force_disj_of_left B _ _ _ h
    · exact force_disj_of_right B _ _ _ h
  obtain ⟨x,hx⟩ := (truth B F hF (.ex apartMembers) (twoNames a b)).1 ⟨p,hp,hw⟩
  have cases := (realize_disj _ _ _ _).1 hx
  rcases cases with h | h
  · exact h.2 ((same x).1 h.1)
  · exact h.2 ((same x).2 h.1)

theorem generic_empty (law : ObjectLaws B) :
    realize (genericMem B F hF) axEmpty emptyEnv := by
  apply (realize_axEmpty _).2
  obtain ⟨a,ha⟩ := law.empty
  refine ⟨classOf B F hF a,fun x => Quotient.inductionOn x (fun b => ?_)⟩
  rintro ⟨p,_,h⟩
  exact ha p b h

theorem generic_pairing (law : ObjectLaws B) :
    realize (genericMem B F hF) axPairing emptyEnv := by
  apply (realize_axPairing _).2
  intro a b
  refine Quotient.inductionOn₂ a b (fun a b => ?_)
  obtain ⟨z,hZ,hI⟩ := law.pair a b
  refine ⟨classOf B F hF z,fun x => Quotient.inductionOn x (fun x => ?_)⟩
  change eventualMem B F x z ↔ classOf B F hF x=classOf B F hF a ∨
    classOf B F hF x=classOf B F hF b
  rw [classOf_eq,classOf_eq]
  constructor
  · rintro ⟨p,hp,hm⟩
    by_contra! hn
    obtain ⟨qa,hqa,ha⟩ := not_eq_decided B F hF hn.1
    obtain ⟨qb,hqb,hb⟩ := not_eq_decided B F hF hn.2
    obtain ⟨q,hq,hqa',hqb'⟩ := hF.directed hqa hqb
    obtain ⟨r,_,hrp,hrq⟩ := hF.directed hp hq
    obtain ⟨s,hs,hm⟩ := hZ p x hm r hrp
    rcases hm with ea | eb
    · exact ha s (hs.trans (hrq.trans hqa')) ea
    · exact hb s (hs.trans (hrq.trans hqb')) eb
  · rintro (⟨p,hp,h⟩ | ⟨p,hp,h⟩)
    · exact ⟨p,hp,hI p x (.inl h)⟩
    · exact ⟨p,hp,hI p x (.inr h)⟩

theorem force_basicZF [Countable P] [Countable A]
    (reg : AtomicRegular B) (law : ObjectLaws B) (p : P) :
    Force B axExtensionality p Fin.elim0 ∧ Force B axEmpty p Fin.elim0 ∧
      Force B axPairing p Fin.elim0 := by
  refine ⟨(force_iff_all_generic_realize B reg _ _ _).2 ?_,
    (force_iff_all_generic_realize B reg _ _ _).2 ?_,
    (force_iff_all_generic_realize B reg _ _ _).2 ?_⟩
  · intro F hF _
    exact generic_extensionality B F hF law
  · intro F hF _
    exact generic_empty B F hF law
  · intro F hF _
    exact generic_pairing B F hF law

#print axioms force_basicZF
end KaragilaYuan.SyntacticForcingModel
