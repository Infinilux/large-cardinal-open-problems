import Mitchell.Extraction

/-! # The omitted layers and the boundary range, (9)–(12)

A singleton extraction replaces the auxiliary square root for these
specific products. A whole rank layer is omitted, so in particular the
ordinal interval in the manuscript is omitted.
-/
namespace Mitchell
universe u
variable {X : Type u} [Rank X] {j : X → X}

/-- Encode finite tuples of range parameters and low parameters.
The final rule gives closure under unique first-order definitions. -/
inductive Hull (f : X → X) (m : Nat) : X → Prop
  | image (x : X) : Hull f m (f x)
  | small {x} : x ∈ᵣ L[m] → Hull f m x
  | tuple {x y} : Hull f m x → Hull f m y → Hull f m ⟪x, y⟫
  | unique {x y} (P : X → Prop) : FO P → Hull f m x →
      P ⟪x, y⟫ → (∀ z, P ⟪x, z⟫ → z = y) → Hull f m y

theorem Hull.in_range {p f : X → X} {m : Nat} (hp : Elementary p)
    (fixed : Fixed p m) (sub : ∀ x, ∃ y, p y = f x) {a} (h : Hull f m a) :
    ∃ y, p y = a := by
  induction h with
  | image x => exact sub x
  | small hx => exact ⟨_, fixed _ hx⟩
  | tuple _ _ ih₁ ih₂ =>
    obtain ⟨x,rfl⟩ := ih₁
    obtain ⟨y,rfl⟩ := ih₂
    exact ⟨_, hp.pair x y⟩
  | unique P hP _ defn unique ih =>
    obtain ⟨x,rfl⟩ := ih
    have he : FO (fun b => ∃ z, P ⟪b,z⟫) :=
      FO.ex (p := fun b z => P ⟪b,z⟫) (hP.subst (.pair (.left .var) (.right .var)))
    obtain ⟨z,hz⟩ := (hp.transfer he x).mp ⟨_,defn⟩
    exact ⟨z, unique (p z) (by rw [← hp.pair]; exact (hp.transfer hP _).mpr hz)⟩

theorem cutoff (Q : Nat → Prop) {n} (hn : Q n) :
    ∃ i, i ≤ n ∧ Q i ∧ ∀ k, k < i → ¬ Q k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ k, k < n ∧ Q k
    · obtain ⟨k,hk,hQ⟩ := h
      obtain ⟨i,hi,h₁,h₂⟩ := ih _ hk hQ
      exact ⟨i, by omega, h₁, h₂⟩
    · exact ⟨n, Nat.le_refl n, hn, fun k hk hq => h ⟨k,hk,hq⟩⟩

namespace Start
variable (hj : Start j)
include hj

theorem gap {S : Mask} {i} (hi : S i) {x : X} (h : Hull (prod j S) (mark i) x)
    (hx : x ∈ᵣ L[mark i + 1]) : x ∈ᵣ L[mark i] := by
  obtain ⟨R,_,he⟩ := hj.singleFactor hi
  obtain ⟨y,rfl⟩ := h.in_range (hj.power (mark i)).toElementary (hj.powerFix _)
    (fun z => ⟨R z, by rw [he]; rfl⟩)
  rw [← hj.powerShift (Nat.le_refl (mark i))] at hx
  have hy := (hj.power _).mem.mp hx
  rwa [hj.powerFix _ _ hy]

/-- Exactly the unmarked levels occur. At m = 0 the first slot can
already be active. No predecessor of zero is used. -/
theorem boundaries (S : Mask) (m : Nat) :
    (∃ n, prod j S L[n] = L[m]) ↔ ¬ ∃ i, S i ∧ mark i = m := by
  constructor
  · rintro ⟨n,h⟩ ⟨i,hi,rfl⟩
    have h' : Hull (prod j S) (mark i) L[mark i] := h ▸ Hull.image L[n]
    exact Rank.irr _ (hj.gap hi h' (step _))
  · intro missed
    obtain ⟨i,hi,hq,hm⟩ := cutoff (fun i => m ≤ mark i)
      (n := m) (by have := mark_lb m; omega)
    have hc := count_le S i
    let r := m - count S i
    have e : r + count S i = m := by unfold r; omega
    have ht := index_eq S i
    have hs := hj.stop S S i L[r] (by
      intro k hk ha
      apply below
      rcases Nat.eq_or_lt_of_le hk with rfl|hlt
      · have ne : mark i ≠ m := fun eq => missed ⟨i, ha, eq⟩
        omega
      · have := index_gap S hlt; omega)
    have hp := hj.partLevel S i r (by rw [e]; intro k hk; exact Nat.lt_of_not_ge (hm k hk))
    rw [e] at hp
    exact ⟨r,hs.trans hp⟩

/-- For a cut after all forward exponents ≤ n, every active slot in
the prefix shifts by one. Inactive slots do not affect the count. -/
theorem prefix_action (S : Mask) (i n : Nat) (h : ∀ k, k < i → index S k ≤ n) :
    part j S i L[n] = L[n + count S i] := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    change part j S i (factors j S S i L[n]) = _
    rw [factors,count]
    split
    · rw [hj.powerShift (h i (Nat.lt_succ_self _)), ih (n+1) (by
        intro k hk; exact Nat.le_succ_of_le (h k (Nat.lt_succ_of_lt hk)))]
      exact level_eq.mpr (by omega)
    · exact ih _ fun k hk => h k (Nat.lt_succ_of_lt hk)

theorem action (S : Mask) (n : Nat) :
    ∃ i, (∀ k, k < i ↔ index S k ≤ n) ∧ prod j S L[n] = L[n + count S i] := by
  obtain ⟨i,_,hi,hm⟩ := cutoff (fun k => n < index S k) (n := n+1)
    (by have := index_low S (n+1); omega)
  have cut (k) : k < i ↔ index S k ≤ n := by
    refine ⟨fun h => Nat.le_of_not_gt (hm k h), fun h => ?_⟩
    rcases Nat.lt_trichotomy k i with hk|rfl|hk
    · exact hk
    · omega
    · have := index_gap S hk; omega
  refine ⟨i,cut,?_⟩
  have he := hj.stop S S i L[n] (by
    intro k hk _
    exact below (Nat.lt_of_not_ge (fun h => Nat.not_lt_of_ge hk ((cut k).mpr h))))
  exact he.trans (hj.prefix_action S i n fun k => (cut k).mp)

end Start
end Mitchell
