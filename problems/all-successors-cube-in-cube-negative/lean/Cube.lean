module

public import Cube.Rank

/-!
# Garti's cube-in-cube question, for all infinite cardinals

The carrier of a cardinal here is the well-order of its initial
ordinal. The colour type Bool has two elements. No regularity, square,
cardinal arithmetic assumptions or large cardinal hypotheses are used.
-/
@[expose] public section

namespace Cube
open Set Cardinal Ordinal
universe u

/-- Every prescribed colour occurs on a triple of distinct coordinates. -/
def Sees {X : Type u} (F : X → X → X → Bool) (A B C : Set X) (w : Bool) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ F a b c = w

/-- The stronger statement with lower bounds on cardinalities. -/
theorem successor_cubes (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    ∃ F : Points κ → Points κ → Points κ → Bool,
      ∀ A B C : Set (Points κ), κ ≤ #A → κ ≤ #B → κ ≤ #C →
        ∀ w : Bool, Sees F A B C w := by
  refine ⟨color (rank hκ), ?_⟩
  intro A B C ha hb hc w
  have ne {S : Set (Points κ)} (h : κ ≤ #S) : S.Nonempty :=
    (aleph0_le_mk_set.mp (hκ.trans h)).nonempty
  by_contra hn
  apply nonconstant (rank_subadditive hκ) (ne ha) (ne hb) (ne hc)
    (large_set hκ ha) (large_set hκ hb) (large_set hκ hc) (!w)
  intro a hA b hB c hC l m n
  have e : color (rank hκ) a b c ≠ w := fun eq => hn ⟨a,hA,b,hB,c,hC,l,m,n,eq⟩
  cases w <;> cases h : color (rank hκ) a b c <;> first | rfl | exact False.elim (e h)

/-- The literal two-colour instance of the relation cic(λ,κ,2) in
Garti, Definition 3.2. All order types are computed in the inherited order. -/
def CIC (lam κ : Cardinal.{u}) : Prop :=
  ∀ F : lam.ord.ToType → lam.ord.ToType → lam.ord.ToType → Bool,
    ∃ A B C : Set lam.ord.ToType,
      typeLT A = κ.ord ∧ typeLT B = κ.ord ∧ typeLT C = κ.ord ∧
      ∃ v, ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, F a b c = v

theorem size_of_initial {X : Type u} [LinearOrder X] [WellFoundedLT X] {A : Set X}
    {κ : Cardinal.{u}} (h : typeLT A = κ.ord) : #A = κ :=
  (congrArg Ordinal.card h).trans (Cardinal.card_ord κ)

/-- Garti, Question 3.3. In particular this includes every singular κ. -/
theorem not_cic_succ (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) : ¬ CIC (Order.succ κ) κ := by
  intro h
  obtain ⟨F,hF⟩ := successor_cubes κ hκ
  obtain ⟨A,B,C,ha,hb,hc,v,mono⟩ := h F
  obtain ⟨a,x,b,y,c,z,_,_,_,he⟩ :=
    hF A B C (size_of_initial ha).ge (size_of_initial hb).ge (size_of_initial hc).ge (!v)
  have bad := (mono a x b y c z).symm.trans he
  cases v <;> contradiction

end Cube
