/-
Scope: this file formalizes only the elementary graph-theoretic sub-result
used in §3 of `adjacent-math/edge-ideal-v-numbers/paper/ExactSquareClassification.md`:

  "A finite simple graph with pairwise intersecting edges is either a star
   (possibly one edge) or a triangle plus isolates: two edges ab, ac force
   every edge through a or equal bc, and if bc occurs no edge ad outside the
   triangle can occur."

Edges are modelled as 2-element finsets. The classification is stated as:
a nonempty pairwise-intersecting family of 2-element sets either has a
common point (star), or consists of edges of a single triangle
{ {a,b}, {a,c}, {b,c} } for three distinct vertices a, b, c.

Not formalized: edge ideals, v-numbers, symbolic/ordinary squares, colon
ideals, and the main theorem of the paper.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Push

namespace EdgeIdealVNumbers

variable {α : Type*} [DecidableEq α]

/-- A family of 2-element sets is pairwise intersecting. -/
def PairwiseIntersecting (F : Finset (Finset α)) : Prop :=
  ∀ e ∈ F, ∀ f ∈ F, (e ∩ f).Nonempty

/-- Helper: a 2-element set meeting each of the three pairs of a triangle
`{a, b, c}` (with `a, b, c` distinct) is one of those three pairs. -/
theorem eq_pair_of_meets_triangle {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {e : Finset α} (he : e.card = 2)
    (h1 : (e ∩ {a, b}).Nonempty) (h2 : (e ∩ {a, c}).Nonempty)
    (h3 : (e ∩ {b, c}).Nonempty) :
    e = {a, b} ∨ e = {a, c} ∨ e = {b, c} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he
  -- x and y each lie in {a, b, c}: otherwise the other one would have to
  -- meet all three pairs, which is impossible.
  have key : ∀ z ∈ ({x, y} : Finset α), z = a ∨ z = b ∨ z = c := by
    intro z hz
    by_contra hz'
    push_neg at hz'
    -- The other element w of the pair meets all three pairs.
    obtain ⟨w, hw⟩ : ∃ w, ({x, y} : Finset α) = {z, w} ∧ w ≠ z := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨y, rfl, fun h => hxy h.symm⟩
      · exact ⟨x, Finset.pair_comm x z, hxy⟩
    -- In each case the meeting point t lies in {z, w}; t ≠ z since z avoids
    -- the pair, so t = w and w lies in the pair.
    have meet : ∀ {u v : α}, (({x, y} : Finset α) ∩ {u, v}).Nonempty →
        z ≠ u → z ≠ v → w = u ∨ w = v := by
      intro u v hmeet hzu hzv
      obtain ⟨t, ht⟩ := hmeet
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ht
      have htmem : t ∈ ({z, w} : Finset α) := by
        rw [← hw.1]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ht.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at htmem
      rcases htmem with rfl | rfl
      · exact absurd ht.2 (by simp [hzu, hzv])
      · exact ht.2
    have hw1 : w = a ∨ w = b := meet h1 hz'.1 hz'.2.1
    have hw2 : w = a ∨ w = c := meet h2 hz'.1 hz'.2.2
    have hw3 : w = b ∨ w = c := meet h3 hz'.2.1 hz'.2.2
    rcases hw1 with rfl | rfl <;> rcases hw2 with h | h <;> rcases hw3 with h' | h' <;>
      simp_all
  have hx := key x (by simp)
  have hy := key y (by simp)
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp_all [Finset.pair_comm]

/-- **Classification of pairwise intersecting edge families** (§3 of the paper):
a nonempty family of 2-element sets, pairwise intersecting, is either a star
(all members share a common point) or is contained in the three edges of a
single triangle on three distinct vertices. -/
theorem star_or_triangle {F : Finset (Finset α)} (hF : F.Nonempty)
    (hcard : ∀ e ∈ F, e.card = 2) (hint : PairwiseIntersecting F) :
    (∃ a, ∀ e ∈ F, a ∈ e) ∨
      ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ∀ e ∈ F, e = {a, b} ∨ e = {a, c} ∨ e = {b, c} := by
  obtain ⟨e₀, he₀⟩ := hF
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hcard e₀ he₀)
  by_cases hstar_a : ∀ e ∈ F, a ∈ e
  · exact Or.inl ⟨a, hstar_a⟩
  push_neg at hstar_a
  obtain ⟨e₁, he₁, ha₁⟩ := hstar_a
  -- e₁ meets {a, b} but does not contain a, so it contains b.
  have hb₁ : b ∈ e₁ := by
    obtain ⟨t, ht⟩ := hint e₁ he₁ {a, b} he₀
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht.2 with rfl | rfl
    · exact absurd ht.1 ha₁
    · exact ht.1
  -- Write e₁ = {b, c} with c ≠ b, via erasing b.
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (show (e₁.erase b).card = 1 by
    rw [Finset.card_erase_of_mem hb₁, hcard e₁ he₁])
  have hc_mem : c ∈ e₁ := Finset.mem_of_mem_erase (by rw [hc]; simp)
  have hcb : c ≠ b := by
    have : c ∈ e₁.erase b := by rw [hc]; simp
    exact (Finset.mem_erase.mp this).1
  have hca : c ≠ a := by
    intro h; exact ha₁ (h ▸ hc_mem)
  have he₁_eq : e₁ = {b, c} := by
    have h := Finset.insert_erase hb₁
    rw [hc] at h
    exact h.symm
  by_cases hstar_b : ∀ e ∈ F, b ∈ e
  · exact Or.inl ⟨b, hstar_b⟩
  push_neg at hstar_b
  obtain ⟨e₂, he₂, hb₂⟩ := hstar_b
  -- e₂ meets {a, b} avoiding b, so a ∈ e₂; e₂ meets {b, c} avoiding b,
  -- so c ∈ e₂. Hence e₂ = {a, c} and every edge meets all three pairs.
  have ha₂ : a ∈ e₂ := by
    obtain ⟨t, ht⟩ := hint e₂ he₂ {a, b} he₀
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht.2 with rfl | rfl
    · exact ht.1
    · exact absurd ht.1 hb₂
  have hc₂ : c ∈ e₂ := by
    obtain ⟨t, ht⟩ := hint e₂ he₂ e₁ he₁
    rw [he₁_eq] at ht
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht.2 with rfl | rfl
    · exact absurd ht.1 hb₂
    · exact ht.1
  have hac : a ≠ c := fun h => hca h.symm
  have he₂_eq : e₂ = {a, c} := by
    have hsub : ({a, c} : Finset α) ⊆ e₂ := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ha₂
      · exact hc₂
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [hcard e₂ he₂, Finset.card_pair hac])).symm
  refine Or.inr ⟨a, b, c, hab, hac, fun h => hcb h.symm, fun e he => ?_⟩
  apply eq_pair_of_meets_triangle hab hac (fun h => hcb h.symm) (hcard e he)
  · exact hint e he {a, b} he₀
  · rw [← he₂_eq]; exact hint e he e₂ he₂
  · rw [← he₁_eq]; exact hint e he e₁ he₁

/-- Corollary in the form used in the paper: if moreover no point lies in
every edge (in particular if the minimum vertex cover has size at least two),
then the family is contained in a single triangle. -/
theorem triangle_of_no_common_point {F : Finset (Finset α)} (hF : F.Nonempty)
    (hcard : ∀ e ∈ F, e.card = 2) (hint : PairwiseIntersecting F)
    (hno : ∀ a, ∃ e ∈ F, a ∉ e) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ e ∈ F, e = {a, b} ∨ e = {a, c} ∨ e = {b, c} := by
  rcases star_or_triangle hF hcard hint with ⟨a, ha⟩ | h
  · obtain ⟨e, he, hae⟩ := hno a
    exact absurd (ha e he) hae
  · exact h

end EdgeIdealVNumbers
