import FreezeMatrix
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Arithmetic.HamkinsStonestrom
open Bootstrapping Bootstrapping.Arithmetic

abbrev EdgeMatrix := 𝚺ᴬ₀.Semisentence 3

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def Down (E : EdgeMatrix) (d u : V) : Prop :=
  ∀ x < d, ∀ y < d, ∀ w < d, V ⊧/![w,x,y] E.val → y ∈ u → x ∈ u

noncomputable def downGraph (E : EdgeMatrix) : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “d u. ∀ x < d, ∀ y < d, ∀ w < d, !E w x y → y ∈ u → x ∈ u”

instance down_defined (E : EdgeMatrix) :
    𝚺ᴬ₀-Relation[V] (Down E) via downGraph E := .mk fun v ↦ by
  simp [downGraph, Down]

def Good (E : EdgeMatrix) (b : Bool) (e d u : V) : Prop :=
  Down E d u ∧ ∃ i < d, ∃ j < d, ∃ p < d, j ∈ u ∧ i ∉ u ∧
    Proof 𝗣𝗔 p (cmpCode b e i j)

noncomputable def goodGraph (E : EdgeMatrix) (b : Bool) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “e d u. !(downGraph E) d u ∧ ∃ i < d, ∃ j < d, ∃ p < d,
    j ∈ u ∧ i ∉ u ∧ !(certYes b) e i j p”

noncomputable def badGraph (E : EdgeMatrix) (b : Bool) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “e d u. ¬!(downGraph E) d u ∨ ∀ i < d, ∀ j < d, ∀ p < d,
    j ∉ u ∨ i ∈ u ∨ !(certNo b) e i j p”

instance certYes_defined (b : Bool) :
    Bounding.HierarchySymbol.Defined
        (fun v : Fin 4 → V ↦ Proof 𝗣𝗔 (v 3) (cmpCode b (v 0) (v 1) (v 2)))
        (certYes b) := .mk (cert_yes_spec b)
instance certNo_defined (b : Bool) :
    Bounding.HierarchySymbol.Defined
        (fun v : Fin 4 → V ↦ ¬Proof 𝗣𝗔 (v 3) (cmpCode b (v 0) (v 1) (v 2)))
        (certNo b) := .mk (cert_no_spec b)

instance good_defined (E : EdgeMatrix) (b : Bool) :
    Bounding.HierarchySymbol.Defined (fun v : Fin 3 → V ↦ Good E b (v 0) (v 1) (v 2))
      (goodGraph E b) := .mk fun v ↦ by simp [goodGraph, Good]
instance bad_defined (E : EdgeMatrix) (b : Bool) :
    Bounding.HierarchySymbol.Defined (fun v : Fin 3 → V ↦ ¬Good E b (v 0) (v 1) (v 2))
      (badGraph E b) := .mk fun v ↦ by
  classical
  simp [badGraph, Good]
  constructor
  · rintro (hn|h) hd i hi j hj p hp hju hiu
    · exact False.elim (hn hd)
    · rcases h i hi j hj p hp with a|a|a
      · exact False.elim (a hju)
      · exact False.elim (hiu a)
      · exact a
  · intro h
    by_cases hd : Down E (v 1) (v 2)
    · right; intro i hi j hj p hp
      exact or_iff_not_imp_left.mpr (fun hju ↦
        or_iff_not_imp_left.mpr (fun hiu ↦ h hd i hi j hj p hp (not_not.mp hju) hiu))
    · exact Or.inl hd

def FirstColor (E : EdgeMatrix) (b : Bool) (e d u : V) : Prop :=
  u < Exp.exp d ∧ Good E b e d u ∧
  (∀ v < u, ¬Good E b e d v) ∧
  (∀ t < d, ∀ v < Exp.exp t, ¬ Good E b e t v)

noncomputable def firstGraph (E : EdgeMatrix) (b : Bool) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “e d u. (∃ k, !expDef k d ∧ u < k) ∧ !(goodGraph E b) e d u ∧
    (∀ v < u, !(badGraph E b) e d v) ∧
    (∀ t < d, ∃ k, !expDef k t ∧ ∀ v < k, !(badGraph E b) e t v)”

instance first_defined (E : EdgeMatrix) (b : Bool) :
    Bounding.HierarchySymbol.Defined (fun v : Fin 3 → V ↦ FirstColor E b (v 0) (v 1) (v 2))
      (firstGraph E b) := .mk fun v ↦ by simp [firstGraph, FirstColor]

noncomputable def tagGraph : Bool → 𝚺ᴬ₀.Semisentence 2
  | true => .mkSigma “n u. n ∉ u”
  | false => .mkSigma “n u. n ∈ u”

def Tag (b : Bool) (n u : V) : Prop := if b then n ∉ u else n ∈ u
instance tag_defined (b : Bool) : 𝚺ᴬ₀-Relation[V] (Tag b) via tagGraph b :=
  .mk fun v ↦ by cases b <;> simp [Tag, tagGraph]

noncomputable def machine (E : EdgeMatrix) (b : Bool) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “e n. ∃ d, ∃ u, !(firstGraph E b) e d u ∧ !(tagGraph b) n u”
theorem machine_spec (E : EdgeMatrix) (b : Bool) (v : Fin 2 → V) :
   V ⊧/v (machine E b).val ↔ ∃ d u, FirstColor E b (v 0) d u ∧ Tag b (v 1) u := by simp [machine]

theorem first_unique {E : EdgeMatrix} {b : Bool} {e d u d' u' : V}
    (h : FirstColor E b e d u) (h' : FirstColor E b e d' u') : d = d' ∧ u = u' := by
  rcases lt_trichotomy d d' with hl|rfl|hg
  · exact False.elim (h'.2.2.2 d hl u h.1 h.2.1)
  · refine ⟨rfl, ?_⟩
    rcases lt_trichotomy u u' with hl|he|hg
    · exact False.elim (h'.2.2.1 u hl h.2.1)
    · exact he
    · exact False.elim (h.2.2.1 u' hg h'.2.1)
  · exact False.elim (h.2.2.2 d' hg u' h'.1 h'.2.1)

#print axioms machine_spec
#print axioms first_unique
end FFL.FirstOrder.Arithmetic.HamkinsStonestrom
