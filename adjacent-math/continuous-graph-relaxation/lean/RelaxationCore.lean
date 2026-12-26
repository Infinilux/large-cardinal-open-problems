import Lean

set_option autoImplicit false

namespace ContinuousGraphGaps

universe u v

/-- The shortest path via a nonincident vertex must cross a full edge
and a final half-edge. Rational arithmetic is exact. The paper proves
the identical inequality for real coordinates. -/
theorem midpoint_nonincident (offset d : Rat)
    (offset_nonneg : 0 ≤ offset) (between_distinct : 1 ≤ d) :
    ¬ offset + d + 1/2 ≤ 1 := by grind

/-- Endpoints of the supporting edge; a vertex center can be represented
by a doubled endpoint. Duplicates do not affect membership. -/
def rounded {V : Type u} {P : Type v} (support : P → V × V)
    (centers : List P) : List V :=
  centers.flatMap fun p => [(support p).1, (support p).2]

theorem rounded_length {V : Type u} {P : Type v}
    (support : P → V × V) (centers : List P) :
    (rounded support centers).length = 2 * centers.length := by
  induction centers with
  | nil => rfl
  | cons p ps ih =>
    simp only [rounded, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

theorem rounding_cover {V : Type u} {P : Type v} (edge : V → V → Prop)
    (support : P → V × V) (centers : List P)
    (coversMidpoint : P → V → V → Prop)
    (cover : ∀ x y, edge x y → ∃ p ∈ centers, coversMidpoint p x y)
    (incident : ∀ p x y, coversMidpoint p x y →
      (support p).1 = x ∨ (support p).1 = y ∨
      (support p).2 = x ∨ (support p).2 = y) :
    ∃ C : List V, C.length ≤ 2 * centers.length ∧
      ∀ x y, edge x y → x ∈ C ∨ y ∈ C := by
  refine ⟨rounded support centers, by simp [rounded_length], ?_⟩
  intro x y e
  obtain ⟨p, hp, hmid⟩ := cover x y e
  have inc := incident p x y hmid
  have mem1 : (support p).1 ∈ rounded support centers := by
    exact List.mem_flatMap.mpr ⟨p, hp, by simp⟩
  have mem2 : (support p).2 ∈ rounded support centers := by
    exact List.mem_flatMap.mpr ⟨p, hp, by simp⟩
  rcases inc with h | h | h | h
  · exact Or.inl (h ▸ mem1)
  · exact Or.inr (h ▸ mem1)
  · exact Or.inl (h ▸ mem2)
  · exact Or.inr (h ▸ mem2)

def disjointLists {V : Type u} (xs ys : List V) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y

theorem flatMap_nodup {V : Type u} {P : Type v} (R : P → List V)
    (ps : List P) (hN : ∀ p ∈ ps, (R p).Nodup)
    (hD : ps.Pairwise (fun p q => disjointLists (R p) (R q))) :
    (ps.flatMap R).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.pairwise_cons] at hD
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hN p (by simp), ih (fun q hq => hN q (by simp [hq])) hD.2, ?_⟩
    intro x hx y hy
    obtain ⟨q, hq, hyq⟩ := List.mem_flatMap.mp hy
    exact hD.1 q hq x hx y hyq

theorem flatMap_lower {V : Type u} {P : Type v} (R : P → List V)
    (ps : List P) (k : Nat) (h : ∀ p ∈ ps, k ≤ (R p).length) :
    k * ps.length ≤ (ps.flatMap R).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
    have hp := h p (by simp)
    have ht := ih (fun q hq => h q (by simp [hq]))
    omega

theorem bound_packing {V : Type u} {P : Type v} (vertices : List V)
    (R : P → List V) (ps : List P) (k : Nat)
    (hN : ∀ p ∈ ps, (R p).Nodup)
    (hD : ps.Pairwise (fun p q => disjointLists (R p) (R q)))
    (hL : ∀ p ∈ ps, k ≤ (R p).length)
    (contained : ∀ p ∈ ps, ∀ x ∈ R p, x ∈ vertices) :
    k * ps.length ≤ vertices.length := by
  have sub : ps.flatMap R ⊆ vertices := by
    intro x hx
    obtain ⟨p, hp, hx'⟩ := List.mem_flatMap.mp hx
    exact contained p hp x hx'
  exact Nat.le_trans (flatMap_lower R ps k hL)
    ((flatMap_nodup R ps hN hD).length_le_of_subset sub)

theorem singleton_of_mem_of_length_le_one {V : Type u}
    (xs : List V) (x : V) (hm : x ∈ xs) (hl : xs.length ≤ 1) :
    xs = [x] := by
  cases xs with
  | nil => simp at hm
  | cons a as =>
    cases as with
    | nil => simp at hm; simp [hm]
    | cons b bs => simp at hl

/-- If every center has some nearby vertex and these sets are disjoint,
equality of the packing size and vertex count forces singleton supports.
A single edge rules out that equality via the strict metric estimate in
the paper. -/
theorem strict_packing {V : Type u} {P : Type v} (vertices : List V)
    (R : P → List V) (ps : List P) (u v : V)
    (hu : u ∈ vertices) (hv : v ∈ vertices)
    (hN : ∀ p ∈ ps, (R p).Nodup)
    (hD : ps.Pairwise (fun p q => disjointLists (R p) (R q)))
    (hL : ∀ p ∈ ps, 1 ≤ (R p).length)
    (contained : ∀ p ∈ ps, ∀ x ∈ R p, x ∈ vertices)
    (edge_obstruction : ∀ p ∈ ps, ∀ q ∈ ps, R p = [u] → R q = [v] → False) :
    ps.length < vertices.length := by
  have sub : ps.flatMap R ⊆ vertices := by
    intro x hx
    obtain ⟨p, hp, hx'⟩ := List.mem_flatMap.mp hx
    exact contained p hp x hx'
  have nodup := flatMap_nodup R ps hN hD
  have h₁ := flatMap_lower R ps 1 hL
  have h₂ := nodup.length_le_of_subset sub
  simp only [Nat.one_mul] at h₁
  apply Classical.byContradiction
  intro hn
  have hEq : (ps.flatMap R).length = vertices.length := by omega
  have allMem : ∀ x ∈ vertices, x ∈ ps.flatMap R := by
    intro x hx
    apply Classical.byContradiction
    intro hn'
    have nodup' : (x :: ps.flatMap R).Nodup := List.nodup_cons.mpr ⟨hn', nodup⟩
    have sub' : x :: ps.flatMap R ⊆ vertices := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact sub hy
    have hh := nodup'.length_le_of_subset sub'
    simp only [List.length_cons] at hh
    omega
  have singletonLength : ∀ p ∈ ps, (R p).length ≤ 1 := by
    have aux : ∀ (ls : List P), (∀ x ∈ ls, 1 ≤ (R x).length) →
        (ls.flatMap R).length ≤ ls.length → ∀ p ∈ ls, (R p).length ≤ 1 := by
      intro ls
      induction ls with
      | nil => simp
      | cons a as ih =>
        intro hpos hupper p hp
        have lower := flatMap_lower R as 1 (fun x hx => hpos x (by simp [hx]))
        simp only [Nat.one_mul] at lower
        have ha := hpos a (by simp)
        simp only [List.flatMap_cons, List.length_append, List.length_cons] at hupper
        rcases List.mem_cons.mp hp with rfl | hmem
        · omega
        · exact ih (fun x hx => hpos x (by simp [hx])) (by omega) p hmem
    exact aux ps hL (by omega)
  obtain ⟨p, hp, hup⟩ := List.mem_flatMap.mp (allMem u hu)
  obtain ⟨q, hq, hvq⟩ := List.mem_flatMap.mp (allMem v hv)
  exact edge_obstruction p hp q hq
    (singleton_of_mem_of_length_le_one (R p) u hup (singletonLength p hp))
    (singleton_of_mem_of_length_le_one (R q) v hvq (singletonLength q hq))

/-- Integer cross-multiplied bound for the noncomplete case. -/
theorem noncomplete_ratio (n a r : Nat) (ha : 2 ≤ a) (hr : r < n) :
    r ≤ a * (n / 2) := by
  have h : r ≤ 2 * (n / 2) := by omega
  exact Nat.le_trans h (Nat.mul_le_mul_right (n / 2) ha)

#print axioms midpoint_nonincident
#print axioms rounding_cover
#print axioms bound_packing
#print axioms strict_packing
#print axioms noncomplete_ratio

end ContinuousGraphGaps
