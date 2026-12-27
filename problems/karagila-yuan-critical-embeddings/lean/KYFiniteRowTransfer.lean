import KYGroundHSFormula

/-! Fixed membership formulas used in the negative row argument of §5.
This interprets ordinary first-order formulas in any membership structure;
there is no Tarski predicate, transitivity or assumption on its `ω`. -/

namespace KYGroundModel.FiniteRowTransfer

open KaragilaYuan.InternalLos
open GroundDischarge GroundHS
open Axioms
open scoped Classical

universe u v
variable {A : Type u} {B : Type v}

/-- A literal internally coded Kuratowski pair. -/
def NativePair (R : A → A → Prop) (p a b : A) : Prop :=
  ∃ s t, (∀ x, R x s ↔ x=a) ∧ (∀ x, R x t ↔ x=a ∨ x=b) ∧
    (∀ x, R x p ↔ x=s ∨ x=t)

def Edge (R : A → A → Prop) (f a b : A) : Prop :=
  ∃ p, R p f ∧ NativePair R p a b

theorem realize_pair {n} (R : A → A → Prop) (p a b : Fin n) (ρ : Fin n → A) :
    realize R (pairAt p a b) ρ ↔ NativePair R (ρ p) (ρ a) (ρ b) := by
  simp only [NativePair,pairAt,realize,realize_all,realize_equiv,realize_disj]
  rfl

theorem realize_edge {n} (R : A → A → Prop) (f a b : Fin n) (ρ : Fin n → A) :
    realize R (pairMemAt f a b) ρ ↔ Edge R (ρ f) (ρ a) (ρ b) := by
  simp only [Edge,pairMemAt,realize,realize_pair]
  rfl

def ba {n} (a : Fin n) (φ : Formula (n+1)) : Formula n :=
  all (imp (.mem 0 a.succ) φ)

def be {n} (a : Fin n) (φ : Formula (n+1)) : Formula n :=
  .ex (.and (.mem 0 a.succ) φ)

theorem realize_ba {n} (R : A → A → Prop) (a : Fin n) (φ : Formula (n+1)) (ρ : Fin n → A) :
    realize R (ba a φ) ρ ↔ ∀ x, R x (ρ a) → realize R φ (extend x ρ) := by
  simp only [ba,realize_all,realize_imp,realize]
  rfl

theorem realize_be {n} (R : A → A → Prop) (a : Fin n) (φ : Formula (n+1)) (ρ : Fin n → A) :
    realize R (be a φ) ρ ↔ ∃ x, R x (ρ a) ∧ realize R φ (extend x ρ) := by
  rfl

def OrdinalLike (R : A → A → Prop) (k : A) : Prop :=
  (∀ x y, R x k → R y x → R y k) ∧
  (∀ x y, R x k → R y k → R x y ∨ x=y ∨ R y x)

def ordinalAt {n} (k : Fin n) : Formula n :=
  (ba k (all (imp (.mem 0 1) (.mem 0 k.succ.succ)))).and
    (ba k (ba k.succ (disj (.mem 1 0) (disj (.eq 1 0) (.mem 0 1)))))

theorem realize_ordinal {n} (R : A → A → Prop) (k : Fin n) (ρ : Fin n → A) :
    realize R (ordinalAt k) ρ ↔ OrdinalLike R (ρ k) := by
  simp only [OrdinalLike,ordinalAt,realize,realize_ba,realize_all,realize_imp,realize_disj]
  change ((∀ x, R x (ρ k) → ∀ y, R y x → R y (ρ k)) ∧
    (∀ x, R x (ρ k) → ∀ y, R y (ρ k) → R x y ∨ x=y ∨ R y x)) ↔ _
  exact and_congr ⟨fun h x y hx hy => h x hx y hy,fun h x hx y hy => h x y hx hy⟩
    ⟨fun h x y hx hy => h x hx y hy,fun h x hx y hy => h x y hx hy⟩

def Subset (R : A → A → Prop) (a k : A) : Prop :=
  ∀ x, R x a → R x k

def subsetAt {n} (a k : Fin n) : Formula n := ba a (.mem 0 k.succ)

theorem realize_subset {n} (R : A → A → Prop) (a k : Fin n) (ρ : Fin n → A) :
    realize R (subsetAt a k) ρ ↔ Subset R (ρ a) (ρ k) := by
  simp only [Subset,subsetAt,realize_ba,realize]
  rfl

def Cofinal (R : A → A → Prop) (a k : A) : Prop :=
  ∀ x, R x k → ∃ y, R y a ∧ (R x y ∨ x=y)

def cofinalAt {n} (a k : Fin n) : Formula n :=
  ba k (be a.succ (disj (.mem 1 0) (.eq 1 0)))

theorem realize_cofinal {n} (R : A → A → Prop) (a k : Fin n) (ρ : Fin n → A) :
    realize R (cofinalAt a k) ρ ↔ Cofinal R (ρ a) (ρ k) := by
  simp only [Cofinal,cofinalAt,realize_ba,realize_be,realize_disj,realize]
  rfl

def Functional (R : A → A → Prop) (f : A) : Prop :=
  ∀ i x y, Edge R f i x → Edge R f i y → x=y

def functionalAt {n} (f : Fin n) : Formula n :=
  all (all (all (imp
    ((pairMemAt f.succ.succ.succ 2 1).and (pairMemAt f.succ.succ.succ 2 0)) (.eq 1 0))))

theorem realize_functional {n} (R : A → A → Prop) (f : Fin n) (ρ : Fin n → A) :
    realize R (functionalAt f) ρ ↔ Functional R (ρ f) := by
  simp only [Functional,functionalAt,realize_all,realize_imp,realize,realize_edge]
  change (∀ i x y, Edge R (ρ f) i x ∧ Edge R (ρ f) i y → x=y) ↔ _
  aesop

def Choice (R : A → A → Prop) (d w : A) : Prop :=
  (∀ p, R p w → ∃ i b y, NativePair R p i y ∧ Edge R d i b ∧ R y b) ∧
  (∀ i b, Edge R d i b → ∃ y, R y b ∧ Edge R w i y) ∧ Functional R w

def choiceAt {n} (d w : Fin n) : Formula n :=
  (ba w (.ex (.ex (.ex ((pairAt 3 2 0).and
    ((pairMemAt d.succ.succ.succ.succ 2 1).and (.mem 0 1))))))).and
    ((all (all (imp (pairMemAt d.succ.succ 1 0)
      (.ex ((Formula.mem 0 1).and (pairMemAt w.succ.succ.succ 2 0)))))).and (functionalAt w))

theorem realize_choice {n} (R : A → A → Prop) (d w : Fin n) (ρ : Fin n → A) :
    realize R (choiceAt d w) ρ ↔ Choice R (ρ d) (ρ w) := by
  simp only [Choice,choiceAt,realize_ba,realize_all,realize_imp,realize,realize_edge,
    realize_pair,realize_functional]
  rfl

def AllRows (R : A → A → Prop) (a c i : A) : Prop :=
  ∀ x, R x a → ∃ d, Edge R c x d ∧
    (∀ n b, Edge R d n b → R n i) ∧ Functional R d ∧ ¬∃ w, Choice R d w

def domainAt {n} (d i : Fin n) : Formula n :=
  all (all (imp (pairMemAt d.succ.succ 1 0) (.mem 1 i.succ.succ)))

theorem realize_domain {n} (R : A → A → Prop) (d i : Fin n) (ρ : Fin n → A) :
    realize R (domainAt d i) ρ ↔ (∀ n b, Edge R (ρ d) n b → R n (ρ i)) := by
  simp only [domainAt,realize_all,realize_imp,realize,realize_edge]
  rfl

def rowsAt {n} (a c i : Fin n) : Formula n :=
  ba a (.ex ((pairMemAt c.succ.succ 1 0).and ((domainAt 0 i.succ.succ).and
    ((functionalAt 0).and (.not (.ex (choiceAt 1 0)))))))

theorem realize_rows {n} (R : A → A → Prop) (a c i : Fin n) (ρ : Fin n → A) :
    realize R (rowsAt a c i) ρ ↔ AllRows R (ρ a) (ρ c) (ρ i) := by
  simp only [AllRows,rowsAt,realize_ba,realize,realize_edge,realize_domain,
    realize_functional,realize_choice]
  rfl

def Selector (R : A → A → Prop) (a c f n : A) : Prop :=
  ∀ x, R x a → ∃ d b y, Edge R c x d ∧ Edge R d n b ∧ Edge R f x y ∧ R y b

def selectorAt {n} (a c f i : Fin n) : Formula n :=
  ba a (.ex (.ex (.ex ((pairMemAt c.succ.succ.succ.succ 3 2).and
    ((pairMemAt 2 i.succ.succ.succ.succ 1).and
      ((pairMemAt f.succ.succ.succ.succ 3 0).and (.mem 0 1)))))))

theorem realize_selector {n} (R : A → A → Prop) (a c f i : Fin n) (ρ : Fin n → A) :
    realize R (selectorAt a c f i) ρ ↔ Selector R (ρ a) (ρ c) (ρ f) (ρ i) := by
  simp only [Selector,selectorAt,realize_ba,realize,realize_edge]
  rfl

def Tail (R : A → A → Prop) (f g a b : A) : Prop :=
  ∀ i, R i a → (R b i ∨ b=i) → ∃ y, Edge R f i y ∧ Edge R g i y

def tailAt {n} (f g a b : Fin n) : Formula n :=
  ba a (imp (disj (.mem b.succ 0) (.eq b.succ 0))
    (.ex ((pairMemAt f.succ.succ 1 0).and (pairMemAt g.succ.succ 1 0))))

theorem realize_tail {n} (R : A → A → Prop) (f g a b : Fin n) (ρ : Fin n → A) :
    realize R (tailAt f g a b) ρ ↔ Tail R (ρ f) (ρ g) (ρ a) (ρ b) := by
  simp only [Tail,tailAt,realize_ba,realize_imp,realize_disj,realize,realize_edge]
  rfl

inductive Test where
  | mem | ordinal | subset | cofinal | functional | rows | selector | tail

abbrev Test.arity : Test → ℕ
  | .ordinal | .functional => 1
  | .mem | .subset | .cofinal => 2
  | .rows => 3
  | .selector | .tail => 4

def Test.formula : (t : Test) → Formula t.arity
  | .mem => .mem 0 1
  | .ordinal => ordinalAt 0
  | .subset => subsetAt 0 1
  | .cofinal => cofinalAt 0 1
  | .functional => functionalAt 0
  | .rows => rowsAt 0 1 2
  | .selector => selectorAt 0 1 2 3
  | .tail => tailAt 0 1 2 3

def Test.holds (R : A → A → Prop) : (t : Test) → (Fin t.arity → A) → Prop
  | .mem, ρ => R (ρ 0) (ρ 1)
  | .ordinal, ρ => OrdinalLike R (ρ 0)
  | .subset, ρ => Subset R (ρ 0) (ρ 1)
  | .cofinal, ρ => Cofinal R (ρ 0) (ρ 1)
  | .functional, ρ => Functional R (ρ 0)
  | .rows, ρ => AllRows R (ρ 0) (ρ 1) (ρ 2)
  | .selector, ρ => Selector R (ρ 0) (ρ 1) (ρ 2) (ρ 3)
  | .tail, ρ => Tail R (ρ 0) (ρ 1) (ρ 2) (ρ 3)

theorem Test.realize_iff (R : A → A → Prop) (t : Test) (ρ : Fin t.arity → A) :
    realize R t.formula ρ ↔ t.holds R ρ := by
  cases t <;> simp only [Test.formula,Test.holds,realize,realize_ordinal,realize_subset,
    realize_cofinal,realize_functional,realize_rows,realize_selector,realize_tail]

/-- The finite, standard list consumed by the proof, not elementarity
for internally coded formulas. -/
def Preserves (R : A → A → Prop) (S : B → B → Prop) (e : A → B) : Prop :=
  ∀ (t : Test) (ρ : Fin t.arity → A), realize R t.formula ρ → realize S t.formula (e ∘ ρ)

theorem of_elementary {R : A → A → Prop} {S : B → B → Prop} {e : A → B}
    (h : ∀ {n} (φ : Formula n) (ρ : Fin n → A), realize R φ ρ ↔ realize S φ (e ∘ ρ)) :
    Preserves R S e :=
  fun t ρ => (h t.formula ρ).mp

theorem transfer {R : A → A → Prop} {S : B → B → Prop} {e : A → B}
    (h : Preserves R S e) (t : Test) (ρ : Fin t.arity → A) :
    t.holds R ρ → t.holds S (e ∘ ρ) :=
  fun hρ => (t.realize_iff S _).mp (h t ρ ((t.realize_iff R _).mpr hρ))

#print axioms Test.realize_iff
#print axioms of_elementary
end KYGroundModel.FiniteRowTransfer
