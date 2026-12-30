import Std

/-!
# Cai–Tsaprounis 3.17. Preservation at possibly singular ranks

Use the stronger rank lemma of the ultrastrong paper. The uniform
parameter of the ground dense set is a *name* τ. Its interpretation a
is used only in the truth lemma. All forcing predicates are for sets.
-/

namespace Correct
open Std
universe u
variable {O : Type u} [LE O] [LT O] [IsLinearOrder O] [LawfulOrderLT O]

/-- A formula at level n is a Π_n formula in one tuple parameter.
Universal closures are encoded as negated existentials. -/
structure Syntax (O : Type u) [LT O] where
  X : Type u
  F : Type u
  inside : O → X → Prop
  mono : ∀ {a b x}, a < b → inside a x → inside b x
  bounded : ∀ x, ∃ a, inside a x
  pair : X → X → X
  pi : Nat → F → Prop
  full : F → X → Prop
  atRank : O → F → X → Prop
  decompose : ∀ n φ, pi (n+1) φ → ∃ ψ, pi n ψ ∧
    (∀ a, full φ a ↔ ¬ ∃ b, full ψ (pair b a)) ∧
    (∀ t a, (∀ x y, inside t x → inside t y → inside t (pair x y)) → inside t a →
      (atRank t φ a ↔ ¬ ∃ b, inside t b ∧ atRank t ψ (pair b a)))

variable (S : Syntax O)
def CorrectAt (n : Nat) (t : O) :=
  ∀ φ a, S.pi n φ → S.inside t a → (S.atRank t φ a ↔ S.full φ a)

def ExAt (t : O) (ψ : S.F) (a : S.X) :=
  ∃ b, S.inside t b ∧ S.atRank t ψ (S.pair b a)

structure Ground (O : Type u) [LT O] where
  inac : O → Prop
  C : Nat → O → Prop
  lower : ∀ m t, C (m+1) t → C m t
  sigma : Nat → O → (O → Prop) → Prop
  reflect : ∀ m t R, C m t → sigma m t R → (∃ a, R a) → ∃ a, a < t ∧ R a
  /-- This instance of reflection includes absoluteness for the
  returned witnesses. The bound on all extra witnesses is suppressed. -/
  club : ∀ m a, ∃ b, a < b ∧ C m b ∧ ∀ x, x < b → ∃ y, x < y ∧ y < b ∧ inac y

variable (G : Ground O)
def Limit (t : O) := ∀ x, x < t → ∃ y, x < y ∧ y < t ∧ G.inac y
def Eligible (n : Nat) (t : O) := G.C n t ∧ Limit G t

/-- P contains codes for conditions of bounded initial iterations.
The rank interpretation is a set name, obtained by union over lower
inaccessible cutoffs. The predicate groundSet restricts genericity
to sets belonging to the ground universe. -/
structure Forcing where
  closed : ∀ t, Limit G t → ∀ x y, S.inside t x → S.inside t y → S.inside t (S.pair x y)
  P : Type u
  Name : Type u
  cond : O → P → Prop
  below : P → P → Prop
  refl : ∀ p, below p p
  trans : ∀ {p q r}, below p q → below q r → below p r
  gen : O → P → Prop
  generic_valid : ∀ {a p}, gen a p → cond a p
  groundSet : (P → Prop) → Prop
  meet : ∀ a q D, gen a q → groundSet D →
    (∀ r, cond a r → below r q → ∃ p, cond a p ∧ D p ∧ below p r) → ∃ p, gen a p ∧ D p
  early : O → Name → Prop
  val : Name → S.X
  name : ∀ t x, Limit G t → S.inside t x →
    ∃ α τ, α < t ∧ G.inac α ∧ early α τ ∧ val τ = x ∧ S.inside α x
  proj : O → P → P
  restriction : ∀ {α β p}, α < β → cond β p → cond α (proj α p)
  project_gen : ∀ {α β p}, α < β → gen β p → gen α (proj α p)
  project_le : ∀ {α β p r}, α < β → cond β p → cond α r → below p r → below (proj α p) r
  includeCond : ∀ {α β r}, α < β → cond α r → cond β r
  force : O → P → S.F → Name → Prop
  truth : ∀ {β α τ ψ}, α < β → Limit G β → early α τ →
    ExAt S β ψ (val τ) → ∃ p, gen β p ∧ force β p ψ τ
  hom : ∀ {β α p τ ψ}, α < β → Limit G β → early α τ → cond β p →
    force β p ψ τ → force β (proj α p) ψ τ
  strengthen : ∀ {β p q ψ τ}, cond β p → below p q → force β q ψ τ → force β p ψ τ
  sound : ∀ {β α p τ ψ}, α < β → Limit G β → early α τ → gen α p →
    force β p ψ τ → ExAt S β ψ (val τ)
  base : ∀ θ, Limit G θ → G.C 1 θ → CorrectAt S 1 θ

variable {S G} (P : Forcing S G)

/-- A witness of A_m at β. The inaccessible set stage for the
calculation can be chosen above β in the ground. -/
def Test (n : Nat) (α : O) (τ : P.Name) (ψ : S.F) (r : P.P) (β : O) :=
  α < β ∧ Eligible G n β ∧ ∃ η, β < η ∧ G.inac η ∧
    ∃ p, P.cond β p ∧ P.below p r ∧ P.force β p ψ τ

def DenseSet (n : Nat) (α θ : O) (τ : P.Name) (ψ : S.F) (q p : P.P) :=
  P.cond α p ∧ P.below p q ∧ ∃ β, α < β ∧ β < θ ∧ Eligible G n β ∧ P.force β p ψ τ

/-- Definability of the displayed ground test with its parameters in
V_θ, and Separation. No preservation conclusion is assumed. -/
structure Codes : Prop where
  complexity : ∀ n α θ τ ψ r, 1 ≤ n → α < θ → G.inac α → P.early α τ → S.pi n ψ →
    P.cond α r → G.C (n+1) θ → G.sigma (n+1) θ (Test P n α τ ψ r)
  separate : ∀ n α θ τ ψ q, P.groundSet (DenseSet P n α θ τ ψ q)

omit [LE O] [IsLinearOrder O] [LawfulOrderLT O] in
/-- A ground test true above the parameter stage yields a dense set
at that same stage. In particular the new witness β need not be regular. -/
theorem reflect_dense (C : Codes P) {n α θ τ ψ q β₀}
    (hn : 1 ≤ n) (hc : G.C (n+1) θ) (ha : α < θ) (hi : G.inac α) (ht : P.early α τ)
    (form : S.pi n ψ) (hq : P.gen α q) (h₀ : α < β₀) (e₀ : Eligible G n β₀)
    (f₀ : P.force β₀ q ψ τ) :
    ∃ β, α < β ∧ β < θ ∧ Eligible G n β ∧ ExAt S β ψ (P.val τ) := by
  have dense : ∀ r, P.cond α r → P.below r q →
      ∃ p, P.cond α p ∧ DenseSet P n α θ τ ψ q p ∧ P.below p r := by
    intro r hr le
    have assertion : ∃ β, Test P n α τ ψ r β := by
      obtain ⟨γ,hγ,_,lim⟩ := G.club n β₀
      obtain ⟨η,hη,_,inac⟩ := lim _ hγ
      have hr' := P.includeCond h₀ hr
      exact ⟨β₀,h₀,e₀,η,hη,inac,r,hr',P.refl _,P.strengthen hr' le f₀⟩
    obtain ⟨β,hβ,hab,good,_,_,_,p,hp,hpr,force⟩ :=
      G.reflect _ _ _ hc (C.complexity _ _ _ _ _ _ hn ha hi ht form hr hc) assertion
    have hle := P.project_le hab hp hr hpr
    exact ⟨_,P.restriction hab hp,⟨P.restriction hab hp,P.trans hle le,β,hab,hβ,good,P.hom hab good.2 ht hp force⟩,hle⟩
  obtain ⟨p,hp,_,_,β,hab,hβ,good,force⟩ := P.meet _ _ _ hq (C.separate ..) dense
  exact ⟨β,hab,hβ,good,P.sound hab good.2 ht hp force⟩
end Correct

namespace Correct
open Std
universe u
variable {O : Type u} [LE O] [LT O] [IsLinearOrder O] [LawfulOrderLT O]
variable {S : Syntax O} {G : Ground O} (P : Forcing S G)

/-- Descend once via β₀, and return via a possibly different β below
θ. Both β and θ need the lower-level correctness assertion. -/
theorem lower_one (C : Codes P) {n θ} (hn : 1 ≤ n)
    (ih : ∀ β, Eligible G n β → CorrectAt S n β)
    (hc : Eligible G (n+1) θ) {ψ a} (form : S.pi n ψ) (ha : S.inside θ a) :
    ExAt S θ ψ a ↔ ∃ b, S.full ψ (S.pair b a) := by
  have atθ := ih θ ⟨G.lower n _ hc.1,hc.2⟩
  constructor
  · rintro ⟨b,hb,h⟩
    exact ⟨b,(atθ ψ _ form (P.closed _ hc.2 _ _ hb ha)).mp h⟩
  · rintro ⟨b,hb⟩
    obtain ⟨α,τ,hat,hi,ht,rfl,ha'⟩ := P.name _ _ hc.2 ha
    obtain ⟨γ,hγ⟩ := S.bounded b
    have high : ∃ β, α < β ∧ γ < β ∧ Eligible G n β := by
      rcases (le_total : α ≤ γ ∨ γ ≤ α) with h|h
      · obtain ⟨β,he,hc,hl⟩ := G.club n γ
        exact ⟨β,lt_of_le_of_lt h he,he,hc,hl⟩
      · obtain ⟨β,he,hc,hl⟩ := G.club n α
        exact ⟨β,he,lt_of_le_of_lt h he,hc,hl⟩
    obtain ⟨β₀,h₀,hγ₀,e₀⟩ := high
    have hb₀ := S.mono hγ₀ hγ
    have ex : ExAt S β₀ ψ (P.val τ) :=
      ⟨b,hb₀,(ih _ e₀ ψ _ form (P.closed _ e₀.2 _ _ hb₀ (S.mono h₀ ha'))).mpr hb⟩
    obtain ⟨p,hp,force⟩ := P.truth h₀ e₀.2 ht ex
    have f₀ := P.hom h₀ e₀.2 ht (P.generic_valid hp) force
    obtain ⟨β,hab,hβ,good,b',hb',sat⟩ :=
      reflect_dense P C hn hc.1 hat hi ht form (P.project_gen h₀ hp) h₀ e₀ f₀
    have real := (ih _ good ψ _ form (P.closed _ good.2 _ _ hb' (S.mono hab ha'))).mp sat
    exact ⟨_,S.mono hβ hb',(atθ ψ _ form (P.closed _ hc.2 _ _ (S.mono hβ hb') ha)).mpr real⟩

theorem preservation (C : Codes P) (m : Nat) (h : 1 ≤ m) :
    ∀ θ, Eligible G m θ → CorrectAt S m θ := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact fun θ ht => P.base θ ht.2 ht.1
    intro θ ht φ a form ha
    obtain ⟨ψ,hψ,full,rank⟩ := S.decompose n φ form
    rw [full,rank θ a (P.closed _ ht.2) ha]
    exact not_congr (lower_one P C (n := n) (by omega) (ih (by omega)) ht hψ ha)

/-- Friedman preserves the ordinary superstrong witness with its exact
target. The target may be singular, so the only additional check here
is correctness at this very ordinal. -/
theorem global (C : Codes P) {n : Nat} (hn : 1 ≤ n) (κ : O)
    (ground lifted : O → Prop)
    (supply : ∀ l, κ ≤ l → ∃ t, l < t ∧ ground t ∧ G.C n t)
    (unbounded_in_rank : ∀ t, ground t → ∀ a, a < t → ∃ b, a < b ∧ b < t ∧ G.inac b)
    (friedman : ∀ t, ground t → lifted t) :
    ∀ l, κ ≤ l → ∃ t, l < t ∧ lifted t ∧ CorrectAt S n t := by
  intro l hl
  obtain ⟨t,ht,hg,hc⟩ := supply l hl
  exact ⟨t,ht,friedman t hg,preservation P C _ hn _ ⟨hc,unbounded_in_rank _ hg⟩⟩

end Correct
