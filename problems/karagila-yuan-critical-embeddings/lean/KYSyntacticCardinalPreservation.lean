import KYSyntacticOrdinalTransport

/-! If no subsets of the old domain square are added, a new bijection
between old ordinals would yield an old well-order of the same type.
The only as-yet external input here is the old model's internal order-type
theorem for an owned well-order; it is not external well-foundedness. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (S : B → B → Prop)
variable (e : EndExtension R S) (M : WModelOfZF R) (N : WModelOfZF S)

structure OwnedOrderType (d rel : A) where
  ord : A
  graph : A
  value : A → A
  ord_trans : ∀ x y, R x y → R y ord → R x ord
  into : ∀ x, R x d → R (value x) ord
  inj : ∀ x y, R x d → R y d → value x = value y → x = y
  onto : ∀ y, R y ord → ∃ x, R x d ∧ value x = y
  graph_iff : ∀ x y, R x d → (R (pair R M x y) graph ↔ y = value x)
  graph_domain : ∀ x y, R (pair R M x y) graph → R x d
  order : ∀ x y, R x d → R y d → (R (value x) (value y) ↔ R (pair R M x y) rel)

/-- The construction transfers an arbitrary coded extension bijection into
an old internally well-ordered ordinal to a ground-owned bijection. -/
theorem EndExtension.ground_bijection_of_noNewSquare
    {d a : A} {F : B} (k : B → B)
    (hNoNew : NoNewSubsetsAt R S e (product R M d d))
    (haTrans : ∀ x y, R x y → R y a → R x a)
    (haWF : SetWF S (e.map a) S)
    (haLinear : ∀ x y, S x (e.map a) → S y (e.map a) →
      x = y ∨ S x y ∨ S y x)
    (hkInto : ∀ x, S x (e.map d) → S (k x) (e.map a))
    (hkInj : ∀ x y, S x (e.map d) → S y (e.map d) → k x = k y → x = y)
    (hkOnto : ∀ y, S y (e.map a) → ∃ x, S x (e.map d) ∧ k x = y)
    (hkF : ∀ x y, S x (e.map d) → (S (pair S N x y) F ↔ y = k x))
    (hOrderType : ∀ rel : A, sub R rel (product R M d d) →
      SetWF R d (fun x y => R (pair R M x y) rel) →
      (∀ x y, R x d → R y d → x = y ∨
        R (pair R M x y) rel ∨ R (pair R M y x) rel) →
      Nonempty (OwnedOrderType R M d rel)) :
    ∃ f : A, ∃ g : A → A,
      (∀ x, R x d → R (g x) a) ∧
      (∀ x y, R x d → R y d → g x = g y → x = y) ∧
      (∀ y, R y a → ∃ x, R x d ∧ g x = y) ∧
      (∀ x y, R x d → (R (pair R M x y) f ↔ y = g x)) ∧
      (∀ x y, R (pair R M x y) f → R x d) := by
  obtain ⟨rel,hrel,hr,hwf⟩ :=
    e.owned_pullback_order R S M N k hNoNew hkInto hkF haWF
  have hlin (x y : A) (hx : R x d) (hy : R y d) :
      x = y ∨ R (pair R M x y) rel ∨ R (pair R M y x) rel := by
    have hx' := (e.mem_iff _ _).2 hx
    have hy' := (e.mem_iff _ _).2 hy
    rcases haLinear _ _ (hkInto _ hx') (hkInto _ hy') with he | hlt | hgt
    · exact .inl (e.map.injective (hkInj _ _ hx' hy' he))
    · exact .inr (.inl ((hr _ _ hx hy).2 hlt))
    · exact .inr (.inr ((hr _ _ hy hx).2 hgt))
  obtain ⟨typ⟩ := hOrderType rel hrel hwf hlin
  have he : typ.ord = a := e.map.injective
    (e.ordinal_type_agrees R S M N typ.value k typ.ord_trans
      (e.transitive_map R S haTrans) typ.into typ.inj typ.onto typ.graph_iff
      typ.graph_domain hkInto hkOnto hkF
      (fun x y hx hy => ⟨typ.order x y hx hy,(hr x y hx hy).symm⟩))
  exact ⟨typ.graph,typ.value,he ▸ typ.into,typ.inj,he ▸ typ.onto,typ.graph_iff,typ.graph_domain⟩

/-- An old ordinal with no internal bijection from a shorter ordinal cannot
acquire one if the extension adds no subsets of κ and each shorter
ordinal square admits an old coded injection into κ. The final bounded
formula stating "bijection" can use exactly the graph clauses below. -/
theorem EndExtension.no_smaller_bijection_of_noNewSubsets
    {a κ : A} (hκ : NoNewSubsetsAt R S e κ)
    (haTrans : ∀ x y, R x y → R y a → R x a)
    (haWF : SetWF S (e.map a) S)
    (haLinear : ∀ x y, S x (e.map a) → S y (e.map a) →
      x = y ∨ S x y ∨ S y x)
    (hSmall : ∀ d, R d a → ∃ (c : A) (g : A → A),
      (∀ x, R x (product R M d d) → R (g x) κ) ∧
      (∀ x y, R x (product R M d d) → R y κ →
        (R (pair R M x y) c ↔ y = g x)) ∧
      (∀ x y, R x (product R M d d) → R y (product R M d d) →
        g x = g y → x = y))
    (hOrderType : ∀ d rel : A, R d a → sub R rel (product R M d d) →
      SetWF R d (fun x y => R (pair R M x y) rel) →
      (∀ x y, R x d → R y d → x = y ∨
        R (pair R M x y) rel ∨ R (pair R M y x) rel) →
      Nonempty (OwnedOrderType R M d rel))
    (hCard : ∀ d, R d a → ¬ ∃ (F : A) (k : A → A),
      (∀ x, R x d → R (k x) a) ∧
      (∀ x y, R x d → R y d → k x = k y → x = y) ∧
      (∀ y, R y a → ∃ x, R x d ∧ k x = y) ∧
      (∀ x y, R x d → (R (pair R M x y) F ↔ y = k x)) ∧
      (∀ x y, R (pair R M x y) F → R x d)) :
    ∀ d, S d (e.map a) → ¬ ∃ (F : B) (k : B → B),
      (∀ x, S x d → S (k x) (e.map a)) ∧
      (∀ x y, S x d → S y d → k x = k y → x = y) ∧
      (∀ y, S y (e.map a) → ∃ x, S x d ∧ k x = y) ∧
      (∀ x y, S x d → (S (pair S N x y) F ↔ y = k x)) := by
  intro d hd hbij
  obtain ⟨d, hda, rfl⟩ := e.lift_member a d hd
  obtain ⟨f, k, hInto, hInj, hOnto, hGraph⟩ := hbij
  obtain ⟨c, g, hIntoκ, hGraphκ, hInjκ⟩ := hSmall d hda
  have hNoNew := e.noNewSubsetsAt_of_old_injection R S M N hκ g hIntoκ hGraphκ hInjκ
  exact hCard d hda (e.ground_bijection_of_noNewSquare R S M N k hNoNew
    haTrans haWF haLinear hInto hInj hOnto hGraph (fun r => hOrderType d r hda))

#print axioms EndExtension.ground_bijection_of_noNewSquare
#print axioms EndExtension.no_smaller_bijection_of_noNewSubsets
end KaragilaYuan.SyntacticForcingModel.InternalZF
