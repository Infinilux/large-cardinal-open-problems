import Mathlib.Tactic

/-!
# Symmetric definite languages: the ideal factorization

Formalization of the first half of §1 of
`adjacent-math/subregular-membership/paper/SymmetricDefiniteAndPowerSeparating.md`
in Infinilux/xiaoti-kuangzuo.

A language `L` is symmetric definite if `L = G Σ* H` for some
languages `G, H` (in the paper `G, H` are regular; regularity is not
formalized here, only the algebraic factorization content).  Writing
`R = G Σ*` and `T = Σ* H`, these are respectively a right and a left
ideal and `L = R T`.  Conversely any such factorization
`L = R T` with `R` a right ideal and `T` a left ideal gives a
symmetric definite representation.

For nonempty `L = G Σ* H`, a shortest word `w ∈ L` splits as
`w = g h` with `g` a shortest word of `G` and `h` a shortest word
of `H`, and then `R = L / h = {u | u h ∈ L}` and
`T = g⁻¹ L = {v | g v ∈ L}`: the quotient description used by the
paper's membership algorithms.

The complexity classification (PSPACE/NL completeness) and §2
(power-separating languages) are not formalized here.

No `sorry`, no custom axioms.
-/

namespace SymmetricDefinite

variable {α : Type*}

/-- Concatenation product of languages over alphabet `α`;
words are lists, `Σ*` is `Set.univ`. -/
def cat (L M : Set (List α)) : Set (List α) :=
  {w | ∃ u ∈ L, ∃ v ∈ M, w = u ++ v}

theorem mem_cat {L M : Set (List α)} {w : List α} :
    w ∈ cat L M ↔ ∃ u ∈ L, ∃ v ∈ M, w = u ++ v := Iff.rfl

/-- A right ideal: closed under appending arbitrary words,
`R Σ* ⊆ R`. -/
def IsRightIdeal (R : Set (List α)) : Prop :=
  ∀ u ∈ R, ∀ x : List α, u ++ x ∈ R

/-- A left ideal: closed under prepending arbitrary words,
`Σ* T ⊆ T`. -/
def IsLeftIdeal (T : Set (List α)) : Prop :=
  ∀ v ∈ T, ∀ x : List α, x ++ v ∈ T

/-- Symmetric definite in the algebraic sense of the paper:
`L = G Σ* H` for some languages `G, H` (regularity of `G, H`
in the original definition is not formalized). -/
def IsSymmetricDefinite (L : Set (List α)) : Prop :=
  ∃ G H : Set (List α), L = cat (cat G Set.univ) H

theorem isSymmetricDefinite_empty : IsSymmetricDefinite (∅ : Set (List α)) := by
  refine ⟨∅, ∅, ?_⟩
  ext w
  simp [cat]

/-- Conversely, any factorization `L = R T` with `R` a right ideal
and `T` a left ideal implies symmetric definiteness: a right ideal
satisfies `R = R Σ*` and a left ideal satisfies `T = Σ* T`. -/
theorem isSymmetricDefinite_of_factorization {L R T : Set (List α)}
    (hR : IsRightIdeal R) (_hT : IsLeftIdeal T) (hL : L = cat R T) :
    IsSymmetricDefinite L := by
  refine ⟨R, T, ?_⟩
  rw [hL]
  ext w
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨u, ⟨u, hu, [], trivial, by simp⟩, v, hv, rfl⟩
  · rintro ⟨u, ⟨u', hu', x, -, rfl⟩, v, hv, rfl⟩
    exact ⟨u' ++ x, hR u' hu' x, v, hv, by simp [List.append_assoc]⟩

/-- The right quotient `L / h = {u | u h ∈ L}`. -/
def rightQuotient (L : Set (List α)) (h : List α) : Set (List α) :=
  {u | u ++ h ∈ L}

/-- The left quotient `g⁻¹ L = {v | g v ∈ L}`. -/
def leftQuotient (g : List α) (L : Set (List α)) : Set (List α) :=
  {v | g ++ v ∈ L}

/-- If `a ++ b = c ++ d` and `|c| ≤ |a|`, then `c` is a prefix
of `a`. -/
theorem exists_append_of_append_eq {a b c d : List α}
    (h : a ++ b = c ++ d) (hlen : c.length ≤ a.length) :
    ∃ e, a = c ++ e := by
  refine ⟨a.drop c.length, ?_⟩
  conv_lhs => rw [← List.take_append_drop c.length a]
  congr 1
  have h1 : (a ++ b).take c.length = c := by
    rw [h, List.take_left' (by simp)]
  have h2 : (a ++ b).take c.length = a.take c.length :=
    List.take_append_of_le_length hlen
  rw [← h2, h1]

/-- **Decomposition lemma** (§1 of the paper).  Let
`L = G Σ* H` be nonempty, `w` a shortest word of `L`.  Then
`w = g h` with `g` a shortest word of `G` and `h` a shortest
word of `H`, and for `R = G Σ*`, `T = Σ* H`:
`L = R T`, `R` is a right ideal, `T` is a left ideal,
`R = L / h` and `T = g⁻¹ L`. -/
theorem decomposition {G H L : Set (List α)}
    (hL : L = cat (cat G Set.univ) H) (hne : L.Nonempty) :
    ∃ g h : List α,
      g ∈ G ∧ h ∈ H ∧
      (∀ g' ∈ G, g.length ≤ g'.length) ∧
      (∀ h' ∈ H, h.length ≤ h'.length) ∧
      g ++ h ∈ L ∧ (∀ w ∈ L, (g ++ h).length ≤ w.length) ∧
      L = cat (cat G Set.univ) (cat Set.univ H) ∧
      IsRightIdeal (cat G Set.univ) ∧
      IsLeftIdeal (cat Set.univ H) ∧
      cat G Set.univ = rightQuotient L h ∧
      cat Set.univ H = leftQuotient g L := by
  -- A shortest word of `L`, via well-ordering of lengths.
  obtain ⟨w₀, hw₀⟩ := hne
  obtain ⟨w, hwL, hwmin⟩ :
      ∃ w ∈ L, ∀ w' ∈ L, w.length ≤ w'.length := by
    classical
    set S := {n : ℕ | ∃ w ∈ L, w.length = n} with hS
    have hSne : S.Nonempty := ⟨w₀.length, w₀, hw₀, rfl⟩
    obtain ⟨w, hwL, hwl⟩ := Nat.find_spec hSne
    exact ⟨w, hwL, fun w' hw' => hwl ▸ Nat.find_min' hSne ⟨w', hw', rfl⟩⟩
  -- Split the shortest word as `w = g ++ m ++ h`.
  rw [hL] at hwL hwmin
  obtain ⟨u, ⟨g, hgG, m, -, hu⟩, h, hhH, hw⟩ := hwL
  subst hu
  subst hw
  -- The middle factor is empty and `g`, `h` are shortest in `G`, `H`:
  -- otherwise `g ++ h ∈ L` (or a shorter choice) beats `w`.
  have hgh : g ++ h ∈ cat (cat G Set.univ) H :=
    ⟨g, ⟨g, hgG, [], trivial, by simp⟩, h, hhH, rfl⟩
  have hlen := hwmin _ hgh
  simp only [List.length_append] at hlen
  have hm : m = [] := by
    by_contra hm
    have : 0 < m.length := List.length_pos_of_ne_nil hm
    omega
  subst hm
  simp only [List.append_nil] at hgh hwmin
  have hgmin : ∀ g' ∈ G, g.length ≤ g'.length := by
    intro g' hg'
    have hmem : g' ++ h ∈ cat (cat G Set.univ) H :=
      ⟨g', ⟨g', hg', [], trivial, by simp⟩, h, hhH, rfl⟩
    have := hwmin _ hmem
    simp only [List.length_append] at this
    omega
  have hhmin : ∀ h' ∈ H, h.length ≤ h'.length := by
    intro h' hh'
    have hmem : g ++ h' ∈ cat (cat G Set.univ) H :=
      ⟨g, ⟨g, hgG, [], trivial, by simp⟩, h', hh', rfl⟩
    have := hwmin _ hmem
    simp only [List.length_append] at this
    omega
  refine ⟨g, h, hgG, hhH, hgmin, hhmin, hL ▸ hgh,
    fun w' hw' => hwmin w' (hL ▸ hw'), ?_, ?_, ?_, ?_, ?_⟩
  · -- `L = R T`: `G Σ* H = (G Σ*) (Σ* H)` since `Σ* Σ* = Σ*`.
    rw [hL]
    ext w
    constructor
    · rintro ⟨u, ⟨g', hg', m, -, rfl⟩, h', hh', rfl⟩
      exact ⟨g' ++ m, ⟨g', hg', m, trivial, rfl⟩,
        h', ⟨[], trivial, h', hh', by simp⟩, by simp [List.append_assoc]⟩
    · rintro ⟨u, ⟨g', hg', m₁, -, rfl⟩, v, ⟨m₂, -, h', hh', rfl⟩, rfl⟩
      exact ⟨g' ++ (m₁ ++ m₂), ⟨g', hg', m₁ ++ m₂, trivial, rfl⟩, h', hh',
        by simp [List.append_assoc]⟩
  · -- `R = G Σ*` is a right ideal.
    rintro u ⟨g', hg', m, -, rfl⟩ x
    exact ⟨g', hg', m ++ x, trivial, by simp [List.append_assoc]⟩
  · -- `T = Σ* H` is a left ideal.
    rintro v ⟨m, -, h', hh', rfl⟩ x
    exact ⟨x ++ m, trivial, h', hh', by simp [List.append_assoc]⟩
  · -- `R = L / h`.  If `u h ∈ L`, its `G` prefix lies wholly in
    -- `u`, because the `H` suffix has length at least `|h|`.
    ext u
    constructor
    · rintro ⟨g', hg', m, -, rfl⟩
      show (g' ++ m) ++ h ∈ L
      rw [hL]
      exact ⟨g' ++ m, ⟨g', hg', m, trivial, rfl⟩, h, hhH, rfl⟩
    · intro hu
      rw [rightQuotient, hL] at hu
      obtain ⟨u', ⟨g', hg', m, -, rfl⟩, h', hh', hEq⟩ := hu
      -- `u ++ h = g' ++ (m ++ h')` with `|m ++ h'| ≥ |h|`,
      -- so `|g'| ≤ |u|` and `g'` is a prefix of `u`.
      have hlenEq : u.length + h.length
          = g'.length + (m.length + h'.length) := by
        have := congrArg List.length hEq
        simpa [List.length_append, List.append_assoc] using this
      have hle : g'.length ≤ u.length := by
        have := hhmin h' hh'
        omega
      obtain ⟨e, rfl⟩ := exists_append_of_append_eq
        (a := u) (b := h) (c := g') (d := m ++ h')
        (by rw [hEq]; simp [List.append_assoc]) hle
      exact ⟨g', hg', e, trivial, rfl⟩
  · -- `T = g⁻¹ L`, symmetric: if `g v ∈ L`, its `G` prefix has
    -- length at least `|g|`, so `g` is a prefix of it and the
    -- remainder of `v` lies in `Σ* H`.
    ext v
    constructor
    · rintro ⟨m, -, h', hh', rfl⟩
      show g ++ (m ++ h') ∈ L
      rw [hL]
      exact ⟨g ++ m, ⟨g, hgG, m, trivial, rfl⟩, h', hh',
        by simp [List.append_assoc]⟩
    · intro hv
      rw [leftQuotient, hL] at hv
      obtain ⟨u', ⟨g', hg', m, -, rfl⟩, h', hh', hEq⟩ := hv
      obtain ⟨e, hg'⟩ := exists_append_of_append_eq
        (a := g') (b := m ++ h') (c := g) (d := v)
        (by rw [← List.append_assoc]; exact hEq.symm) (hgmin g' hg')
      have hvEq : v = e ++ (m ++ h') := by
        have h1 : g ++ v = g ++ (e ++ (m ++ h')) := by
          rw [hEq, hg']
          simp [List.append_assoc]
        exact List.append_cancel_left h1
      exact ⟨e ++ m, trivial, h', hh', by rw [hvEq]; simp [List.append_assoc]⟩

end SymmetricDefinite
