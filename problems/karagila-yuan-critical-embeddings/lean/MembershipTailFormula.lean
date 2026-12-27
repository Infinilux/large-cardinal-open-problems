import TailElementaryTransfer

/-! Explicit membership-language coding of the formulas used in §5. In
particular, equality of the two values is expressed through Kuratowski
pairs in the graphs; it is not a primitive relation of the language. -/
namespace KYTailTransfer
open FirstOrder
open scoped FirstOrder

variable {L : Language} {α M N : Type*}
variable [L.Structure M] [L.Structure N]
variable (mem : L.Relations 2)

private def lift (t : L.Term α) : L.Term (α ⊕ Unit) := t.relabel Sum.inl
private def bound : L.Term (α ⊕ Unit) := .var (.inr ())

private theorem allUnit_realize (φ : L.Formula (α ⊕ Unit)) (v : α → M) :
    (φ.iAlls Unit).Realize v ↔ ∀ x : M, φ.Realize (Sum.elim v (fun _ => x)) := by
  rw [Language.Formula.realize_iAlls]
  constructor
  · intro h x
    exact h (fun _ => x)
  · intro h f
    convert h (f ()) using 1

private theorem exUnit_realize (φ : L.Formula (α ⊕ Unit)) (v : α → M) :
    (φ.iExs Unit).Realize v ↔ ∃ x : M, φ.Realize (Sum.elim v (fun _ => x)) := by
  rw [Language.Formula.realize_iExs]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f (), ?_⟩
    convert hf using 1
  · rintro ⟨x,hx⟩
    exact ⟨fun _ => x, hx⟩

noncomputable def unorderedPair (s x y : L.Term α) : L.Formula α :=
  (((mem.formula₂ bound (lift s)).iff ((bound.equal (lift x)) ⊔
    (bound.equal (lift y)))).iAlls Unit)

def IsPair (E : M → M → Prop) (s x y : M) : Prop :=
  ∀ z, E z s ↔ z = x ∨ z = y

theorem realize_unorderedPair (s x y : L.Term α) (v : α → M) :
    (unorderedPair mem s x y).Realize v ↔
    IsPair (fun a b : M => Language.Structure.RelMap mem ![a,b])
      (s.realize v) (x.realize v) (y.realize v) := by
  simp only [unorderedPair, allUnit_realize, Language.Formula.realize_iff,
    Language.Formula.realize_sup, Language.Formula.realize_equal,
    Language.Formula.realize_rel₂, bound, lift, Language.Term.realize_var,
    Language.Term.realize_relabel]
  simp [IsPair, Function.comp_def]

noncomputable def kuratowski (p x y : L.Term α) : L.Formula α :=
  let inner : L.Formula ((α ⊕ Unit) ⊕ Unit) :=
    ((unorderedPair mem (lift bound) (lift (lift x)) (lift (lift x))) ⊓
      (unorderedPair mem bound (lift (lift x)) (lift (lift y)))) ⊓
      (unorderedPair mem (lift (lift p)) (lift bound) bound)
  (inner.iExs Unit).iExs Unit

def IsKuratowski (E : M → M → Prop) (p x y : M) : Prop :=
  ∃ s t, IsPair E s x x ∧ IsPair E t x y ∧ IsPair E p s t

theorem realize_kuratowski (p x y : L.Term α) (v : α → M) :
    (kuratowski mem p x y).Realize v ↔
    IsKuratowski (fun a b : M => Language.Structure.RelMap mem ![a,b])
      (p.realize v) (x.realize v) (y.realize v) := by
  simp only [kuratowski, IsKuratowski, exUnit_realize, Language.Formula.realize_inf,
    realize_unorderedPair, bound, lift, Language.Term.realize_var,
    Language.Term.realize_relabel, Function.comp_def, Sum.elim_inl, Sum.elim_inr, and_assoc]

noncomputable def graphValue (f i y : L.Term α) : L.Formula α :=
  ((mem.formula₂ bound (lift f)) ⊓
    kuratowski mem bound (lift i) (lift y)).iExs Unit

def GraphValue (E : M → M → Prop) (f i y : M) : Prop :=
  ∃ p, E p f ∧ IsKuratowski E p i y

theorem realize_graphValue (f i y : L.Term α) (v : α → M) :
    (graphValue mem f i y).Realize v ↔
    GraphValue (fun a b : M => Language.Structure.RelMap mem ![a,b])
      (f.realize v) (i.realize v) (y.realize v) := by
  simp only [graphValue, GraphValue, exUnit_realize, Language.Formula.realize_inf,
    Language.Formula.realize_rel₂, realize_kuratowski, bound, lift,
    Language.Term.realize_var, Language.Term.realize_relabel, Function.comp_def, Sum.elim_inl, Sum.elim_inr]

noncomputable def sameValue (f g i : L.Term α) : L.Formula α :=
  ((graphValue mem (lift f) (lift i) bound) ⊓
    (graphValue mem (lift g) (lift i) bound)).iExs Unit

noncomputable def tailFormula (f g coord b : L.Term α) : L.Formula α :=
  bindTail
    ((mem.formula₂ bound (lift coord)) ⊓
      ((mem.formula₂ (lift b) bound) ⊔ ((lift b).equal bound)))
    (sameValue mem (lift f) (lift g) bound)

theorem realize_tailFormula (f g coord b : L.Term α) (v : α → M) :
    (tailFormula mem f g coord b).Realize v ↔
    let E : M → M → Prop := fun a b => Language.Structure.RelMap mem ![a,b]
    ∀ i, E i (coord.realize v) ∧ (E (b.realize v) i ∨ b.realize v = i) →
      ∃ y, GraphValue E (f.realize v) i y ∧ GraphValue E (g.realize v) i y := by
  simp only [tailFormula, realize_bindTail, sameValue, exUnit_realize,
    Language.Formula.realize_inf, Language.Formula.realize_sup,
    Language.Formula.realize_equal, Language.Formula.realize_rel₂, realize_graphValue, bound, lift,
    Language.Term.realize_var, Language.Term.realize_relabel, Function.comp_def, Sum.elim_inl, Sum.elim_inr]

theorem elementary_preserves_coded_tail (e : M ↪ₑ[L] N) (f g coord b : L.Term α) (v : α → M) :
    (tailFormula mem f g coord b).Realize v →
    (tailFormula mem f g coord b).Realize (e ∘ v) :=
  (e.map_formula _ _).2

#print axioms realize_tailFormula
#print axioms elementary_preserves_coded_tail

end KYTailTransfer
