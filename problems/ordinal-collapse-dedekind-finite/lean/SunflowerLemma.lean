/-
Formalization of Fact 2 (the finite sunflower lemma) from §1 of
`problems/ordinal-collapse-dedekind-finite/paper/OrdinalCollapseDedekindFiniteness.md`
in the repository Infinilux/xiaoti-kuangzuo.

Fact 2: if `ℱ` is an infinite family of `k`-element sets, there is a finite
root `t` such that `ℱ` contains arbitrarily large finite sunflowers with
root `t`, i.e. finite subfamilies whose distinct members pairwise intersect
exactly in `t`.

Only Fact 2 is formalized here. Fact 1 of §1 and all of the forcing
argument (the collapse forcing `Col(A, κ)`, antichains, Dedekind-finiteness
preservation, extremal disconnectedness, and the converse construction)
are not formalized.

The proof follows the paper: induction on `k`. Either there are
arbitrarily large finite pairwise disjoint subfamilies (root `∅`), or the
sizes of pairwise disjoint subfamilies are bounded, in which case a finite
hitting set meets every member of `ℱ` (the union of a maximal disjoint
subfamily in the paper; here obtained by induction on the bound). Some
point `a` of the hitting set lies in infinitely many members; deleting `a`
from those gives an infinite family of `(k-1)`-element sets, and the
induction hypothesis supplies sunflowers there, to whose root and members
`a` is adjoined.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Push

namespace SunflowerLemma

noncomputable section

attribute [local instance] Classical.decEq

/-- A finite family `G` is a sunflower with root `t` if `t` is contained in
every member and distinct members intersect exactly in `t`. -/
def IsSunflower {α : Type*} (t : Finset α) (G : Finset (Finset α)) : Prop :=
  (∀ s ∈ G, t ⊆ s) ∧ ∀ s ∈ G, ∀ u ∈ G, s ≠ u → s ∩ u = t

/-- If the sizes of finite pairwise disjoint subfamilies of `F` are bounded
by `N`, then some finite set `H` meets every member of `F`. This is the
hitting-set step of the paper's proof (there `H` is the union of a maximal
pairwise disjoint subfamily); here it is proved by induction on `N`. -/
theorem exists_hitting_finset_of_bounded_disjoint {α : Type*}
    (F : Set (Finset α)) (hne : ∀ s ∈ F, s.Nonempty) :
    ∀ N : ℕ,
      (∀ G : Finset (Finset α), ↑G ⊆ F →
        (∀ s ∈ G, ∀ u ∈ G, s ≠ u → Disjoint s u) → G.card ≤ N) →
      ∃ H : Finset α, ∀ s ∈ F, ∃ a ∈ H, a ∈ s := by
  intro N
  induction N generalizing F with
  | zero =>
    intro hbound
    refine ⟨∅, fun s hs => ?_⟩
    have h := hbound {s} (by simpa using hs) (by simp)
    simp at h
  | succ N ih =>
    intro hbound
    by_cases hF : ∃ s₀ ∈ F, True
    · obtain ⟨s₀, hs₀, -⟩ := hF
      -- Members disjoint from `s₀` form a family with bound `N`.
      obtain ⟨H', hH'⟩ := ih {s ∈ F | Disjoint s s₀}
        (fun s hs => hne s hs.1) (fun G hG hdisj => by
          have hs₀G : s₀ ∉ G := by
            intro hmem
            have hd : Disjoint s₀ s₀ := (hG (Finset.mem_coe.mpr hmem)).2
            obtain ⟨a, ha⟩ := hne s₀ hs₀
            exact Finset.disjoint_left.mp hd ha ha
          have h := hbound (insert s₀ G) (by
            intro s hs
            rw [Finset.coe_insert, Set.mem_insert_iff] at hs
            rcases hs with rfl | hs
            · exact hs₀
            · exact (hG hs).1) (by
            intro s hs u hu hne'
            simp only [Finset.mem_insert] at hs hu
            rcases hs with rfl | hs
            · rcases hu with rfl | hu
              · exact absurd rfl hne'
              · exact ((hG (Finset.mem_coe.mpr hu)).2).symm
            · rcases hu with rfl | hu
              · exact (hG (Finset.mem_coe.mpr hs)).2
              · exact hdisj s hs u hu hne')
          rw [Finset.card_insert_of_notMem hs₀G] at h
          omega)
      refine ⟨H' ∪ s₀, fun s hs => ?_⟩
      by_cases hd : Disjoint s s₀
      · obtain ⟨a, haH, has⟩ := hH' s ⟨hs, hd⟩
        exact ⟨a, Finset.mem_union_left s₀ haH, has⟩
      · obtain ⟨a, has, has₀⟩ := Finset.not_disjoint_iff.mp hd
        exact ⟨a, Finset.mem_union_right H' has₀, has⟩
    · refine ⟨∅, fun s hs => ?_⟩
      exact absurd ⟨s, hs, trivial⟩ hF

/-- **Fact 2 (finite sunflower lemma).** An infinite family `F` of
`k`-element sets contains arbitrarily large finite sunflowers with a fixed
finite root `t`. -/
theorem exists_root_arbitrarily_large_sunflower {α : Type*} :
    ∀ (k : ℕ) (F : Set (Finset α)), F.Infinite →
      (∀ s ∈ F, s.card = k) →
      ∃ t : Finset α, ∀ n : ℕ, ∃ G : Finset (Finset α),
        n ≤ G.card ∧ ↑G ⊆ F ∧ IsSunflower t G := by
  intro k
  induction k with
  | zero =>
    intro F hF hk
    exfalso
    apply hF
    apply Set.Finite.subset (Set.finite_singleton (∅ : Finset α))
    intro s hs
    have : s = ∅ := Finset.card_eq_zero.mp (hk s hs)
    simp [this]
  | succ k ih =>
    intro F hF hk
    by_cases hdisj : ∀ n : ℕ, ∃ G : Finset (Finset α),
        n ≤ G.card ∧ ↑G ⊆ F ∧
          ∀ s ∈ G, ∀ u ∈ G, s ≠ u → Disjoint s u
    · -- Arbitrarily large disjoint subfamilies: root `∅`.
      refine ⟨∅, fun n => ?_⟩
      obtain ⟨G, hcard, hsub, hpair⟩ := hdisj n
      exact ⟨G, hcard, hsub, fun s _ => Finset.empty_subset s,
        fun s hs u hu hne' =>
          Finset.disjoint_iff_inter_eq_empty.mp (hpair s hs u hu hne')⟩
    · -- Disjoint subfamily sizes are bounded: find a hitting set.
      push Not at hdisj
      obtain ⟨n, hn⟩ := hdisj
      obtain ⟨H, hH⟩ := exists_hitting_finset_of_bounded_disjoint F
        (fun s hs => Finset.card_pos.mp (by rw [hk s hs]; omega)) n
        (fun G hsub hpair => by
          by_contra hgt
          push Not at hgt
          obtain ⟨s, hs, u, hu, hne', hnd⟩ := hn G (le_of_lt hgt) hsub
          exact hnd (hpair s hs u hu hne'))
      -- Some point of `H` lies in infinitely many members of `F`.
      obtain ⟨a, -, haF⟩ : ∃ a ∈ H, {s ∈ F | a ∈ s}.Infinite := by
        by_contra hcon
        push Not at hcon
        apply hF
        apply Set.Finite.subset
          (H.finite_toSet.biUnion (fun a ha =>
            hcon a ha))
        intro s hs
        obtain ⟨a, haH, has⟩ := hH s hs
        exact Set.mem_biUnion (Finset.mem_coe.mpr haH) ⟨hs, has⟩
      -- Delete `a`: an infinite family of `k`-element sets.
      set F' := (fun s => s.erase a) '' {s ∈ F | a ∈ s} with hF'def
      have hF' : F'.Infinite := by
        apply haF.image
        intro s hs u hu h
        have hs' : s = insert a (s.erase a) := (Finset.insert_erase hs.2).symm
        have hu' : u = insert a (u.erase a) := (Finset.insert_erase hu.2).symm
        have h' : s.erase a = u.erase a := h
        rw [hs', hu', h']
      have hk' : ∀ s' ∈ F', s'.card = k := by
        rintro s' ⟨s, ⟨hsF, has⟩, rfl⟩
        rw [Finset.card_erase_of_mem has, hk s hsF]
        omega
      obtain ⟨t', ht'⟩ := ih F' hF' hk'
      refine ⟨insert a t', fun n => ?_⟩
      obtain ⟨G', hcard, hsub, hroot, hpair⟩ := ht' (max n 1)
      -- Adjoin `a` to every member of the sunflower in `F'`.
      have ha_not_mem : ∀ s' ∈ G', a ∉ s' := by
        intro s' hs' hmem
        obtain ⟨s, ⟨-, -⟩, rfl⟩ := hsub hs'
        exact Finset.notMem_erase a s hmem
      refine ⟨G'.image (insert a), ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injOn]
        · exact le_trans (le_max_left n 1) hcard
        · intro s' hs' u' hu' h
          have e1 : (insert a s').erase a = s' :=
            Finset.erase_insert (ha_not_mem s' hs')
          have e2 : (insert a u').erase a = u' :=
            Finset.erase_insert (ha_not_mem u' hu')
          rw [← e1, ← e2, h]
      · intro s hs
        obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨s₀, ⟨hs₀F, has₀⟩, hs'eq⟩ := hsub hs'
        rw [← hs'eq, Finset.insert_erase has₀]
        exact hs₀F
      · intro s hs
        obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
        exact Finset.insert_subset_insert a (hroot s' hs')
      · intro s hs u hu hne'
        obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
        have hne'' : s' ≠ u' := fun h => hne' (by rw [h])
        rw [← Finset.insert_inter_distrib, hpair s' hs' u' hu' hne'']

end

end SunflowerLemma
