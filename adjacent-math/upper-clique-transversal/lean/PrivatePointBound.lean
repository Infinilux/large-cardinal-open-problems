/-
Formalization of §1 ("Bounding the active selected vertices") of
`adjacent-math/upper-clique-transversal/paper/SimultaneousIntervalXP.md`
in Infinilux/xiaoti-kuangzuo.

Scope: only §1.  Given a simultaneous interval representation of number `d`
(each vertex `v` has a closed interval `[l v, r v]` and a label set
`L v ⊆ Fin d`; adjacency = intervals intersect and labels intersect) and an
inclusion-minimal clique transversal `S`, we prove:
  * every `v ∈ S` has a private maximal clique `K` with `K ∩ S = {v}`;
  * the intervals of a (nonempty) clique have a common point (interval Helly);
  * every selected interval with nonempty label has a private point, i.e. a
    point not covered by any other selected interval of the same label type
    (empty-label vertices are deleted first in the paper, hence the nonempty
    hypothesis);
  * at any point, at most two selected intervals of one (nonempty) label type
    cover the point;
  * hence at most `2 * (2^d - 1)` selected vertices are active at any point
    (assuming no selected vertex has empty label, as after the deletion step).
§2 枚举见 CliqueEnumeration.lean，§3 扫描 DP 见 SweepDP.lean 与
SweepMain.lean，空标签删除见 Deletion.lean；整题已补齐。
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic

namespace UpperCliqueTransversal

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
variable (l r : V → ℝ) (L : V → Finset (Fin d))

/-- Adjacency in the graph of a simultaneous interval representation. -/
def Adj (u v : V) : Prop :=
  u ≠ v ∧ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty ∧ (L u ∩ L v).Nonempty

/-- A clique: pairwise adjacent distinct vertices. -/
def IsClique (K : Finset V) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, u ≠ v → Adj l r L u v

/-- A maximal clique. -/
def IsMaximalClique (K : Finset V) : Prop :=
  IsClique l r L K ∧ ∀ K' : Finset V, IsClique l r L K' → K ⊆ K' → K' ⊆ K

/-- A clique transversal: meets every maximal clique. -/
def IsTransversal (S : Finset V) : Prop :=
  ∀ K : Finset V, IsMaximalClique l r L K → (K ∩ S).Nonempty

/-- An inclusion-minimal clique transversal. -/
def IsMinimalTransversal (S : Finset V) : Prop :=
  IsTransversal l r L S ∧ ∀ T : Finset V, T ⊂ S → ¬ IsTransversal l r L T

/-- Every selected vertex has a private maximal clique. -/
theorem exists_private_clique {S : Finset V} (hS : IsMinimalTransversal l r L S)
    {v : V} (hv : v ∈ S) :
    ∃ K : Finset V, IsMaximalClique l r L K ∧ K ∩ S = {v} := by
  have hnot : ¬ IsTransversal l r L (S \ {v}) :=
    hS.2 _ (Finset.sdiff_ssubset (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v))
  rw [IsTransversal] at hnot
  obtain ⟨K, hK, hKempty⟩ :
      ∃ K, IsMaximalClique l r L K ∧ ¬ (K ∩ (S \ {v})).Nonempty := by
    by_contra h
    apply hnot
    intro K hK
    by_contra hne
    exact h ⟨K, hK, hne⟩
  rw [Finset.not_nonempty_iff_eq_empty] at hKempty
  refine ⟨K, hK, ?_⟩
  have hmeet : (K ∩ S).Nonempty := hS.1 K hK
  ext x
  simp only [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨hxK, hxS⟩
    by_contra hxne
    have : x ∈ K ∩ (S \ {v}) := Finset.mem_inter.mpr ⟨hxK, Finset.mem_sdiff.mpr ⟨hxS, by simp [hxne]⟩⟩
    rw [hKempty] at this
    simp at this
  · rintro rfl
    obtain ⟨y, hy⟩ := hmeet
    obtain ⟨hyK, hyS⟩ := Finset.mem_inter.mp hy
    by_cases hy : y = x
    · exact ⟨hy ▸ hyK, hv⟩
    · exfalso
      have : y ∈ K ∩ (S \ {x}) := Finset.mem_inter.mpr ⟨hyK, Finset.mem_sdiff.mpr ⟨hyS, by simp [hy]⟩⟩
      rw [hKempty] at this
      simp at this

/-- Interval Helly: the intervals of a nonempty clique have a common point. -/
theorem exists_common_point (hlr : ∀ v, l v ≤ r v) {K : Finset V}
    (hK : IsClique l r L K) (hne : K.Nonempty) :
    ∃ p : ℝ, ∀ v ∈ K, p ∈ Set.Icc (l v) (r v) := by
  obtain ⟨v₀, hv₀⟩ := hne
  refine ⟨(K.image l).max' ⟨l v₀, Finset.mem_image.mpr ⟨v₀, hv₀, rfl⟩⟩, ?_⟩
  intro v hv
  constructor
  · exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
  · obtain ⟨u, hu, hlu⟩ := Finset.mem_image.mp
      (Finset.max'_mem (K.image l) ⟨l v₀, Finset.mem_image.mpr ⟨v₀, hv₀, rfl⟩⟩)
    rw [← hlu]
    by_cases huv : u = v
    · exact huv ▸ hlr v
    · obtain ⟨t, ht⟩ := (hK u hu v hv huv).2.1
      exact le_trans ht.1.1 ht.2.2

/-- Every selected interval with nonempty label has a private point: a point
not covered by any other selected interval of the same label type. -/
theorem exists_private_point (hlr : ∀ v, l v ≤ r v) {S : Finset V}
    (hS : IsMinimalTransversal l r L S) {v : V} (hv : v ∈ S) (hLv : (L v).Nonempty) :
    ∃ p ∈ Set.Icc (l v) (r v),
      ∀ w ∈ S, w ≠ v → L w = L v → p ∉ Set.Icc (l w) (r w) := by
  obtain ⟨K, hK, hKS⟩ := exists_private_clique l r L hS hv
  have hvK : v ∈ K := by
    have : v ∈ K ∩ S := by rw [hKS]; exact Finset.mem_singleton_self v
    exact (Finset.mem_inter.mp this).1
  obtain ⟨p, hp⟩ := exists_common_point l r L hlr hK.1 ⟨v, hvK⟩
  refine ⟨p, hp v hvK, ?_⟩
  intro w hwS hwv hLw hpw
  -- `w` is adjacent to every member of `K`, contradicting maximality.
  have hwK : w ∉ K := by
    intro hw
    have : w ∈ K ∩ S := Finset.mem_inter.mpr ⟨hw, hwS⟩
    rw [hKS] at this
    exact hwv (Finset.mem_singleton.mp this)
  have hadj : ∀ u ∈ K, Adj l r L w u := by
    intro u hu
    have hwu : w ≠ u := fun h => hwK (h ▸ hu)
    refine ⟨hwu, ⟨p, hpw, hp u hu⟩, ?_⟩
    by_cases huv : u = v
    · subst huv
      rw [hLw]
      obtain ⟨x, hx⟩ := hLv
      exact ⟨x, Finset.mem_inter.mpr ⟨hx, hx⟩⟩
    · obtain ⟨x, hx⟩ := (hK.1 v hvK u hu (Ne.symm huv)).2.2
      exact ⟨x, Finset.mem_inter.mpr
        ⟨hLw ▸ (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩⟩
  have hclique : IsClique l r L (insert w K) := by
    intro a ha b hb hab
    simp only [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact hadj b hb
    · obtain ⟨h1, ⟨t, ht⟩, ⟨x, hx⟩⟩ := hadj a ha
      exact ⟨Ne.symm h1, ⟨t, ht.2, ht.1⟩,
        ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩⟩⟩
    · exact hK.1 a ha b hb hab
  have hsub := hK.2 (insert w K) hclique (Finset.subset_insert w K)
  exact hwK (hsub (Finset.mem_insert_self w K))

/-- At any point, at most two selected intervals of one nonempty label type
cover the point. -/
theorem card_le_two (hlr : ∀ v, l v ≤ r v) {S : Finset V}
    (hS : IsMinimalTransversal l r L S) (p : ℝ) {T : Finset (Fin d)}
    (hT : T.Nonempty) :
    (S.filter (fun v => p ∈ Set.Icc (l v) (r v) ∧ L v = T)).card ≤ 2 := by
  by_contra hcard
  set A := S.filter (fun v => p ∈ Set.Icc (l v) (r v) ∧ L v = T) with hA
  -- Pick three distinct elements `a, b, c` of `A`.
  have h3 : 3 ≤ A.card := by omega
  obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b, hb, hba⟩ : ∃ b ∈ A, b ≠ a := by
    by_contra h
    have hall : ∀ x ∈ A, x = a := by
      intro x hx
      by_contra hne
      exact h ⟨x, hx, hne⟩
    have : A ⊆ {a} := fun x hx => Finset.mem_singleton.mpr (hall x hx)
    have := Finset.card_le_card this
    simp at this
    omega
  obtain ⟨c, hc, hca, hcb⟩ : ∃ c ∈ A, c ≠ a ∧ c ≠ b := by
    by_contra h
    have hall : ∀ x ∈ A, x ≠ a → x = b := by
      intro x hx hxa
      by_contra hxb
      exact h ⟨x, hx, hxa, hxb⟩
    have : A ⊆ {a, b} := by
      intro x hx
      by_cases hxa : x = a
      · simp [hxa]
      · simp [hall x hx hxa]
    have := Finset.card_le_card this
    have : ({a, b} : Finset V).card ≤ 2 := Finset.card_insert_le _ _
    omega
  have hmem : ∀ x ∈ ({a, b, c} : Finset V), x ∈ S ∧ p ∈ Set.Icc (l x) (r x) ∧ L x = T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_filter.mp (by assumption)
  -- Extremes: `x` with leftmost left endpoint, `y` with rightmost right endpoint.
  obtain ⟨x, hx, hxmin⟩ := Finset.exists_min_image ({a, b, c} : Finset V) l
    ⟨a, by simp⟩
  obtain ⟨y, hy, hymax⟩ := Finset.exists_max_image ({a, b, c} : Finset V) r
    ⟨a, by simp⟩
  -- Some `z ∈ {a, b, c}` differs from both extremes.
  have hcard3 : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm hba, Ne.symm hca]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hcb]), Finset.card_singleton]
  obtain ⟨z, hz, hzxy⟩ : ∃ z ∈ ({a, b, c} : Finset V), z ∉ ({x, y} : Finset V) := by
    by_contra h
    have hsub : ({a, b, c} : Finset V) ⊆ {x, y} := by
      intro w hw
      by_contra hw2
      exact h ⟨w, hw, hw2⟩
    have hle := Finset.card_le_card hsub
    rw [hcard3] at hle
    have h2 : ({x, y} : Finset V).card ≤ 2 := by
      have := Finset.card_insert_le x ({y} : Finset V)
      simpa using this
    omega
  have hzx : z ≠ x := fun h => hzxy (by simp [h])
  have hzy : z ≠ y := fun h => hzxy (by simp [h])
  obtain ⟨hzS, hzp, hzL⟩ := hmem z hz
  obtain ⟨hxS, hxp, hxL⟩ := hmem x hx
  obtain ⟨hyS, hyp, hyL⟩ := hmem y hy
  -- Private point of `z`.
  obtain ⟨q, hqz, hqpriv⟩ := exists_private_point l r L hlr hS hzS (hzL ▸ hT)
  have hqx : q ∉ Set.Icc (l x) (r x) :=
    hqpriv x hxS (Ne.symm hzx) (by rw [hxL, hzL])
  have hqy : q ∉ Set.Icc (l y) (r y) :=
    hqpriv y hyS (Ne.symm hzy) (by rw [hyL, hzL])
  -- But `I_z ⊆ I_x ∪ I_y`: the extremes jointly cover `I_z`.
  by_cases hqp : q ≤ p
  · exact hqx ⟨le_trans (hxmin z hz) hqz.1, le_trans hqp hxp.2⟩
  · exact hqy ⟨le_trans hyp.1 (le_of_lt (lt_of_not_ge hqp)),
      le_trans hqz.2 (hymax z hz)⟩

/-- At every point there are at most `2 * (2^d - 1)` active selected vertices
(assuming, as after the paper's deletion step, no selected vertex has empty
label). -/
theorem card_active_le (hlr : ∀ v, l v ≤ r v) {S : Finset V}
    (hS : IsMinimalTransversal l r L S) (hL : ∀ v ∈ S, (L v).Nonempty) (p : ℝ) :
    (S.filter (fun v => p ∈ Set.Icc (l v) (r v))).card ≤ 2 * (2 ^ d - 1) := by
  set A := S.filter (fun v => p ∈ Set.Icc (l v) (r v)) with hA
  set Types : Finset (Finset (Fin d)) :=
    Finset.univ.filter (fun T => T.Nonempty) with hTypes
  have hmaps : ∀ v ∈ A, L v ∈ Types := by
    intro v hv
    have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
    simp [hTypes, hL v hvS]
  have hfiber : ∀ T ∈ Types, (A.filter (fun v => L v = T)).card ≤ 2 := by
    intro T hT
    have hTne : T.Nonempty := by
      simpa [hTypes] using hT
    have heq : A.filter (fun v => L v = T)
        = S.filter (fun v => p ∈ Set.Icc (l v) (r v) ∧ L v = T) := by
      ext v
      simp [hA, and_assoc]
    rw [heq]
    exact card_le_two l r L hlr hS p hTne
  have hle : A.card ≤ 2 * Types.card :=
    Finset.card_le_mul_card_image_of_maps_to hmaps 2 hfiber
  have htypes : Types.card = 2 ^ d - 1 := by
    have h1 : Types = Finset.univ \ {∅} := by
      ext T
      simp [hTypes, Finset.nonempty_iff_ne_empty]
    rw [h1, Finset.card_sdiff]
    simp [Fintype.card_finset, Fintype.card_fin]
  omega

end UpperCliqueTransversal
