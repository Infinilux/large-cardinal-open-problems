/-
Formalization of the surjective-coloring connectivity lemma from §1 of
`adjacent-math/tverberg-nerve-probability/paper/OneDimensionalConnectivity.md`
in the xiaoti-kuangzuo repository.

Scope: only the lemma stated in §1 — surjective r-colorings of a set of
m > r elements are connected by single-element changes which preserve
surjectivity.  The Tverberg partition application (the sets C_s, the
threshold n = 2r, and sharpness) is NOT formalized here.

Proof: induction on the number of elements where the current coloring
disagrees with the target.  If some disagreeing element's color class has
another member, recolor it to its target color directly.  Otherwise every
disagreeing element is alone in its color class; since m > r some agreeing
element z shares its color class.  For a disagreeing element a, the target
color g a equals f a' for another disagreeing element a' (a counting
argument: f and g have the same image on the disagreement set).  Then
recolor z to f a, a to g a, and a' to g a'; all steps preserve
surjectivity and the number of disagreements drops by one.
-/
import Mathlib

namespace SurjectiveColoringConnectivity

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- One move: recolor a single element, both colorings surjective. -/
def Step (f g : α → β) : Prop :=
  Function.Surjective f ∧ Function.Surjective g ∧ ∃ a, ∀ x, x ≠ a → f x = g x

/-- Recoloring one element is a step, provided both colorings are surjective. -/
theorem step_update {f : α → β} (hf : Function.Surjective f) (a : α) (c : β)
    (h : Function.Surjective (Function.update f a c)) :
    Step f (Function.update f a c) :=
  ⟨hf, h, a, fun x hx => (Function.update_of_ne hx c f).symm⟩

/-- Recoloring `a` preserves surjectivity if another element shares `a`'s color. -/
theorem surjective_update_of_exists {f : α → β} (hf : Function.Surjective f)
    {a : α} (h : ∃ b, b ≠ a ∧ f b = f a) (c : β) :
    Function.Surjective (Function.update f a c) := by
  intro y
  by_cases hy : y = c
  · exact ⟨a, by rw [Function.update_self]; exact hy.symm⟩
  · obtain ⟨b, hb⟩ := hf y
    by_cases hba : b = a
    · obtain ⟨b', hb'ne, hb'⟩ := h
      exact ⟨b', by rw [Function.update_of_ne hb'ne]; rw [hb', ← hba]; exact hb⟩
    · exact ⟨b, by rw [Function.update_of_ne hba]; exact hb⟩

/-- The disagreement set of `f` against the target `g`. -/
def disagreements (f g : α → β) : Finset α :=
  Finset.univ.filter (fun x => f x ≠ g x)

theorem mem_disagreements {f g : α → β} {x : α} :
    x ∈ disagreements f g ↔ f x ≠ g x := by
  simp [disagreements]

/-- Auxiliary induction: from any surjective coloring, reach `g` in steps,
by induction on an upper bound for the number of disagreements. -/
theorem reachable_aux {g : α → β} (hg : Function.Surjective g)
    (hcard : Fintype.card β < Fintype.card α) :
    ∀ n f, Function.Surjective f → (disagreements f g).card ≤ n →
      Relation.ReflTransGen Step f g := by
  intro n
  induction n with
  | zero =>
    intro f _ hn
    have hempty : disagreements f g = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hn)
    have hfg : f = g := by
      funext x
      by_contra hx
      have : x ∈ disagreements f g := mem_disagreements.mpr hx
      rw [hempty] at this
      exact Finset.not_mem_empty x this
    rw [hfg]
  | succ n ih =>
    intro f hf hn
    by_cases hempty : disagreements f g = ∅
    · have hfg : f = g := by
        funext x
        by_contra hx
        have : x ∈ disagreements f g := mem_disagreements.mpr hx
        rw [hempty] at this
        exact Finset.not_mem_empty x this
      rw [hfg]
    · obtain ⟨a₀, ha₀⟩ := Finset.nonempty_of_ne_empty hempty
      -- Case distinction: is there a disagreeing element whose color
      -- class has another member?
      by_cases hcase : ∃ a ∈ disagreements f g, ∃ b, b ≠ a ∧ f b = f a
      · -- Direct move: recolor that element to its target color.
        obtain ⟨a, haD, b, hbne, hb⟩ := hcase
        have hsurj : Function.Surjective (Function.update f a (g a)) :=
          surjective_update_of_exists hf ⟨b, hbne, hb⟩ (g a)
        have hsub : disagreements (Function.update f a (g a)) g ⊆
            (disagreements f g).erase a := by
          intro x hx
          rw [mem_disagreements] at hx
          rw [Finset.mem_erase]
          constructor
          · intro hxa
            subst hxa
            rw [Function.update_self] at hx
            exact hx rfl
          · rw [mem_disagreements]
            have hxa : x ≠ a := fun h => by
              subst h; rw [Function.update_self] at hx; exact hx rfl
            rwa [Function.update_of_ne hxa] at hx
        have hcard' : (disagreements (Function.update f a (g a)) g).card ≤ n := by
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem haD] at h1
          have hpos : 0 < (disagreements f g).card :=
            Finset.card_pos.mpr ⟨a, haD⟩
          omega
        exact Relation.ReflTransGen.head (step_update hf a (g a) hsurj)
          (ih _ hsurj hcard')
      · -- Every disagreeing element is alone in its color class.
        push_neg at hcase
        have hsingleton : ∀ a ∈ disagreements f g, ∀ b, f b = f a → b = a := by
          intro a haD b hb
          by_contra hba
          exact hcase a haD b hba hb
        -- Some element shares its color class, since card β < card α.
        obtain ⟨z, w, hwne, hw⟩ : ∃ z, ∃ w, w ≠ z ∧ f w = f z := by
          by_contra hcon
          push_neg at hcon
          have hinj : Function.Injective f := by
            intro x y hxy
            by_contra hne
            exact hcon y x (Ne.symm hne) hxy
          have := Fintype.card_le_of_injective f hinj
          omega
        -- That element z agrees with g (else it would be a singleton).
        have hzD : z ∉ disagreements f g := by
          intro hz
          exact hwne (hsingleton z hz w hw)
        have hzg : f z = g z := by
          by_contra h
          exact hzD (mem_disagreements.mpr h)
        -- Pick a disagreeing element a.
        obtain ⟨a, haD⟩ := Finset.nonempty_of_ne_empty hempty
        have ha : f a ≠ g a := mem_disagreements.mp haD
        -- f and g have the same image on the disagreement set.
        have hfinj : Set.InjOn f (disagreements f g) := by
          intro x hx y hy hxy
          exact hsingleton x (Finset.mem_coe.mp hx) y hxy.symm
        have hcard_image_f :
            ((disagreements f g).image f).card = (disagreements f g).card :=
          Finset.card_image_of_injOn hfinj
        have hsub_image : (disagreements f g).image f ⊆
            (disagreements f g).image g := by
          intro y hy
          rw [Finset.mem_image] at hy ⊢
          obtain ⟨x, hxD, rfl⟩ := hy
          obtain ⟨b, hb⟩ := hg (f x)
          have hbD : b ∈ disagreements f g := by
            rw [mem_disagreements]
            intro hbg
            -- f b = g b = f x, so b = x by singleton-ness,
            -- but then g x = f x, contradicting x ∈ D.
            have hfb : f b = f x := by rw [hbg, hb]
            have hbx : b = x := hsingleton x hxD b hfb
            have hx : f x ≠ g x := mem_disagreements.mp hxD
            apply hx
            rw [← hb, hbx]
          exact ⟨b, hbD, hb⟩
        have heq_image : (disagreements f g).image f =
            (disagreements f g).image g := by
          apply Finset.eq_of_subset_of_card_le hsub_image
          rw [hcard_image_f]
          exact Finset.card_image_le
        -- Hence g a = f a' for some disagreeing a' ≠ a.
        obtain ⟨a', ha'D, ha'⟩ : ∃ a' ∈ disagreements f g, f a' = g a := by
          have hmem : g a ∈ (disagreements f g).image g :=
            Finset.mem_image.mpr ⟨a, haD, rfl⟩
          rw [← heq_image] at hmem
          rw [Finset.mem_image] at hmem
          obtain ⟨a', ha'D, ha'⟩ := hmem
          exact ⟨a', ha'D, ha'⟩
        have ha'ne : a' ≠ a := by
          intro h
          subst h
          exact ha ha'.symm
        have hza : z ≠ a := by
          intro h
          subst h
          exact hzD haD
        have hza' : z ≠ a' := by
          intro h
          subst h
          exact hzD ha'D
        -- Three moves: z ↦ f a, then a ↦ g a, then a' ↦ g a'.
        set f₁ := Function.update f z (f a) with hf₁
        set f₂ := Function.update f₁ a (g a) with hf₂
        set f₃ := Function.update f₂ a' (g a') with hf₃
        have hsurj₁ : Function.Surjective f₁ :=
          surjective_update_of_exists hf ⟨w, hwne, hw⟩ (f a)
        have hf₁a : f₁ a = f a := Function.update_of_ne (Ne.symm hza) _ _
        have hf₁z : f₁ z = f a := Function.update_self _ _ _
        have hsurj₂ : Function.Surjective f₂ :=
          surjective_update_of_exists hsurj₁ ⟨z, hza, by rw [hf₁z, hf₁a]⟩ (g a)
        have hf₂a : f₂ a = g a := Function.update_self _ _ _
        have hf₂a' : f₂ a' = f a' := by
          rw [hf₂, Function.update_of_ne ha'ne, hf₁,
            Function.update_of_ne (Ne.symm hza')]
        have hsurj₃ : Function.Surjective f₃ :=
          surjective_update_of_exists hsurj₂
            ⟨a, Ne.symm ha'ne, by rw [hf₂a, hf₂a', ha']⟩ (g a')
        -- The disagreement count drops: a and a' now agree, z now
        -- disagrees, everything else is unchanged.
        have hsub : disagreements f₃ g ⊆
            insert z ((disagreements f g).erase a |>.erase a') := by
          intro x hx
          rw [mem_disagreements] at hx
          by_cases hxz : x = z
          · subst hxz
            exact Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            rw [Finset.mem_erase, Finset.mem_erase]
            have hxa' : x ≠ a' := by
              intro h
              subst h
              rw [hf₃, Function.update_self] at hx
              exact hx rfl
            have hxa : x ≠ a := by
              intro h
              subst h
              have : f₃ a = g a := by
                rw [hf₃, Function.update_of_ne (Ne.symm ha'ne)]
                exact hf₂a
              exact hx this
            refine ⟨hxa', hxa, ?_⟩
            rw [mem_disagreements]
            have hfx : f₃ x = f x := by
              rw [hf₃, Function.update_of_ne hxa', hf₂,
                Function.update_of_ne hxa, hf₁, Function.update_of_ne hxz]
            rwa [hfx] at hx
        have hcard' : (disagreements f₃ g).card ≤ n := by
          have h1 := Finset.card_le_card hsub
          have h2 : (insert z ((disagreements f g).erase a |>.erase a')).card ≤
              ((disagreements f g).erase a |>.erase a').card + 1 :=
            Finset.card_insert_le _ _
          have h3 : ((disagreements f g).erase a |>.erase a').card =
              (disagreements f g).card - 2 := by
            rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem haD]
            · omega
            · rw [Finset.mem_erase]
              exact ⟨ha'ne, ha'D⟩
          have hpos : 2 ≤ (disagreements f g).card := by
            have := Finset.one_lt_card.mpr ⟨a, haD, a', ha'D, Ne.symm ha'ne⟩
            omega
          omega
        exact Relation.ReflTransGen.head (step_update hf z (f a) hsurj₁)
          (Relation.ReflTransGen.head (step_update hsurj₁ a (g a) hsurj₂)
            (Relation.ReflTransGen.head (step_update hsurj₂ a' (g a') hsurj₃)
              (ih _ hsurj₃ hcard')))

/-- Main lemma (§1 of the paper): if `m > r`, any two surjective
r-colorings of an m-element set are connected by single-element changes
preserving surjectivity. -/
theorem reachable_of_card_lt {f g : α → β}
    (hcard : Fintype.card β < Fintype.card α)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Relation.ReflTransGen Step f g :=
  reachable_aux hg hcard _ f hf le_rfl

end SurjectiveColoringConnectivity
