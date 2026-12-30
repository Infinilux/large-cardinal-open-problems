import Std

/-! PS1C, §2 singular-prefix preservation.
If there is no cofinal map to the target indexed by a bounded initial
segment of τ, a cofinal map indexed by τ can be shortened along any
cofinal family in τ. Cofinal means strictly unbounded. -/
namespace PS1CSingularLimit
universe u v w
variable {T : Type u} {A : Type v} {B : Type w} [LT A] [LT B]

def Cofinal {X : Type u} (f : X → B) : Prop := ∀ y, ∃ x, y < f x

theorem shorten_cofinal
    (trans : ∀ {a b c : B}, a < b → b < c → a < c)
    (f : A → B) (hf : Cofinal f)
    (s : T → A) (hs : ∀ i, ∃ t, i < s t)
    (noShort : ∀ i : A, ¬ Cofinal (fun x : {j : A // j < i} => f x.val))
    (tri : ∀ a b : B, a < b ∨ a = b ∨ b < a) :
    ∃ g : T → B, Cofinal g := by
  classical
  have bounds : ∀ t : T, ∃ y : B, ∀ i, i < s t → ¬ y < f i := by
    intro t
    have h := noShort (s t)
    unfold Cofinal at h
    by_cases h' : ∃ y : B, ∀ i, i < s t → ¬ y < f i
    · exact h'
    · exfalso
      apply h
      intro y
      by_cases h'' : ∃ i, i < s t ∧ y < f i
      · obtain ⟨i,hi,hiy⟩ := h''
        exact ⟨⟨i,hi⟩,hiy⟩
      · exact False.elim (h' ⟨y,fun i hi hy => h'' ⟨i,hi,hy⟩⟩)
  let g : T → B := fun t => Classical.choose (bounds t)
  refine ⟨g,?_⟩
  intro y
  obtain ⟨i,hi⟩ := hf y
  obtain ⟨t,ht⟩ := hs i
  have hg := Classical.choose_spec (bounds t) i ht
  refine ⟨t,?_⟩
  rcases tri (f i) (g t) with h | h | h
  · exact trans hi h
  · exact h ▸ hi
  · exact False.elim (hg h)

end PS1CSingularLimit
#print axioms PS1CSingularLimit.shorten_cofinal
