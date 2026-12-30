import Mathlib.Tactic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# The list reaping number equals the reaping number

Formalization of §2 (and the lower-bound half of §3) of
`problems/list-reaping-number/paper/ListReapingNumber.md` in
Infinilux/xiaoti-kuangzuo, answering MathOverflow question 380336.

Definitions follow the question/paper literally: for a family `E` of
infinite subsets of `ω`, a proper coloring is nonconstant on every
edge.  `𝔯` (`reapingNumber`) is the least cardinality of a family
admitting no proper two-coloring; `𝔩` (`listReapingNumber`) is the
least cardinality of a family for which some assignment of
two-element lists `Lₙ = {aₙ, bₙ}` (colors in an arbitrary type)
admits no proper list coloring.  Both are defined as minima of
nonempty sets of cardinals, using that `Cardinal` is well-ordered.

Formalized:
* every finite family of infinite edges has a proper two-coloring
  (hence `ℵ₀ ≤ 𝔯`; the paper gets uncountability from the stronger
  splitting statement, only infinitude is needed here);
* §2: every family of fewer than `𝔯` infinite edges is
  2-list-colorable for every list assignment — collect the at most
  `4|E|` infinite sets `P_{e,c}, Q_{e,c}`, take `h : ω → {0,1}`
  nonconstant on all of them, and choose `f(n) = aₙ` or `bₙ`
  according to `h(n)`.  (Candidate constant values `c` on an edge
  `e` are restricted to the two list entries at a fixed point of
  `e`, which makes the `4|E|` count a literal surjection bound.)
* the main theorem `𝔩 = 𝔯`;
* §3 lower bound: the same for `k`-element lists, any finite
  `k ≥ 2`, by truncating each list to two entries.

Not formalized: §1 (equivalence with the usual splitting definition
of `𝔯`), the §3 upper-bound construction of a non-`k`-list-colorable
family of size `𝔯`, and §4 (fixed list assignments).

No `sorry`, no custom axioms.
-/

namespace ListReaping

open Cardinal

/-- `f` is nonconstant on `e`: two points of `e` get different
colors. -/
def NonconstantOn {γ : Type*} (f : ℕ → γ) (e : Set ℕ) : Prop :=
  ∃ x ∈ e, ∃ y ∈ e, f x ≠ f y

theorem eq_of_not_nonconstantOn {γ : Type*} {f : ℕ → γ} {e : Set ℕ}
    (h : ¬NonconstantOn f e) : ∀ x ∈ e, ∀ y ∈ e, f x = f y :=
  fun x hx y hy => by
    by_contra hne
    exact h ⟨x, hx, y, hy, hne⟩

/-- A family of infinite edges with no proper two-coloring. -/
def Bad2 (E : Set (Set ℕ)) : Prop :=
  (∀ e ∈ E, e.Infinite) ∧
    ∀ h : ℕ → Bool, ∃ e ∈ E, ¬NonconstantOn h e

/-- A family of infinite edges obstructed by some two-element list
assignment: lists `Lₙ = {aₙ, bₙ}` with `aₙ ≠ bₙ`, colors in an
arbitrary type, admitting no proper list coloring. -/
def BadList (E : Set (Set ℕ)) : Prop :=
  (∀ e ∈ E, e.Infinite) ∧
    ∃ (γ : Type) (a b : ℕ → γ), (∀ n, a n ≠ b n) ∧
      ∀ f : ℕ → γ, (∀ n, f n = a n ∨ f n = b n) →
        ∃ e ∈ E, ¬NonconstantOn f e

/-- Every finite family of infinite edges has a proper
two-coloring.  The finite set `W` of witness points is carried
along so that later modifications do not disturb earlier edges. -/
theorem exists_proper_finite (s : Finset (Set ℕ))
    (hs : ∀ e ∈ s, e.Infinite) :
    ∃ h : ℕ → Bool, ∃ W : Finset ℕ, ∀ e ∈ s,
      ∃ x ∈ e, x ∈ W ∧ ∃ y ∈ e, y ∈ W ∧ h x ≠ h y := by
  induction s using Finset.induction with
  | empty =>
    exact ⟨fun _ => false, ∅, fun e he => absurd he (Finset.notMem_empty e)⟩
  | insert e s he ih =>
    obtain ⟨h, W, ih⟩ := ih (fun e' he' => hs e' (Finset.mem_insert_of_mem he'))
    have heinf : e.Infinite := hs e (Finset.mem_insert_self e s)
    -- Two fresh points of `e`, outside the old witness set.
    obtain ⟨p, hp⟩ := (heinf.sdiff W.finite_toSet).nonempty
    obtain ⟨q, hq⟩ := (heinf.sdiff (insert p W).finite_toSet).nonempty
    simp only [Set.mem_sdiff, Finset.mem_coe] at hp hq
    obtain ⟨hpe, hpW⟩ := hp
    obtain ⟨hqe, hqW⟩ := hq
    have hpq : p ≠ q := fun h => hqW (h ▸ Finset.mem_insert_self p W)
    refine ⟨Function.update (Function.update h p true) q false,
      insert p (insert q W), ?_⟩
    intro e' he'
    rcases Finset.mem_insert.mp he' with rfl | he'
    · refine ⟨p, hpe, Finset.mem_insert_self p _, q, hqe,
        Finset.mem_insert_of_mem (Finset.mem_insert_self q W), ?_⟩
      rw [Function.update_of_ne hpq, Function.update_self,
        Function.update_self]
      decide
    · obtain ⟨x, hxe, hxW, y, hye, hyW, hxy⟩ := ih e' he'
      have hxp : x ≠ p := fun h => hpW (h ▸ hxW)
      have hxq : x ≠ q := fun h => hqW (h ▸ Finset.mem_insert_of_mem hxW)
      have hyp : y ≠ p := fun h => hpW (h ▸ hyW)
      have hyq : y ≠ q := fun h => hqW (h ▸ Finset.mem_insert_of_mem hyW)
      refine ⟨x, hxe, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxW),
        y, hye, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyW), ?_⟩
      rw [Function.update_of_ne hxq, Function.update_of_ne hxp,
        Function.update_of_ne hyq, Function.update_of_ne hyp]
      exact hxy

theorem not_bad2_of_finite {E : Set (Set ℕ)} (hE : E.Finite) :
    ¬Bad2 E := by
  intro hbad
  obtain ⟨h, W, hh⟩ := exists_proper_finite hE.toFinset
    (fun e he => hbad.1 e (hE.mem_toFinset.mp he))
  obtain ⟨e, he, hconst⟩ := hbad.2 h
  obtain ⟨x, hxe, -, y, hye, -, hxy⟩ :=
    hh e (hE.mem_toFinset.mpr he)
  exact hconst ⟨x, hxe, y, hye, hxy⟩

/-- The family of all infinite subsets of `ω` admits no proper
two-coloring: some fiber of any `h : ω → {0,1}` is infinite. -/
theorem bad2_all_infinite : Bad2 {e : Set ℕ | e.Infinite} := by
  refine ⟨fun e he => he, fun h => ?_⟩
  by_cases ht : (h ⁻¹' {true}).Infinite
  · refine ⟨h ⁻¹' {true}, ht, ?_⟩
    rintro ⟨x, hx, y, hy, hxy⟩
    exact hxy ((Set.mem_singleton_iff.mp hx).trans
      (Set.mem_singleton_iff.mp hy).symm)
  · have hf : (h ⁻¹' {false}).Infinite := by
      by_contra hf
      rw [Set.not_infinite] at ht hf
      have huniv : (Set.univ : Set ℕ).Finite := by
        apply Set.Finite.subset (ht.union hf)
        intro n _
        by_cases hn : h n <;> simp [hn]
      exact Set.infinite_univ huniv
    refine ⟨h ⁻¹' {false}, hf, ?_⟩
    rintro ⟨x, hx, y, hy, hxy⟩
    exact hxy ((Set.mem_singleton_iff.mp hx).trans
      (Set.mem_singleton_iff.mp hy).symm)

/-- The reaping number `𝔯`: least size of a family of infinite
edges with no proper two-coloring. -/
noncomputable def reapingNumber : Cardinal :=
  WellFoundedLT.min
    {κ | ∃ E, Bad2 E ∧ #E = κ}
    ⟨_, {e : Set ℕ | e.Infinite}, bad2_all_infinite, rfl⟩

theorem exists_bad2_reaping :
    ∃ E, Bad2 E ∧ #E = reapingNumber := by
  unfold reapingNumber
  exact wellFounded_lt.min_mem {κ | ∃ E, Bad2 E ∧ #E = κ} _

theorem reaping_le_of_bad2 {E : Set (Set ℕ)} (h : Bad2 E) :
    reapingNumber ≤ #E := by
  unfold reapingNumber
  exact WellFoundedLT.min_le
    (s := {κ | ∃ E, Bad2 E ∧ #E = κ}) ⟨E, h, rfl⟩

/-- `𝔯` is infinite: a bad family cannot be finite. -/
theorem aleph0_le_reaping : ℵ₀ ≤ reapingNumber := by
  obtain ⟨E, hE, hmk⟩ := exists_bad2_reaping
  have hEinf : E.Infinite := by
    by_contra hfin
    exact not_bad2_of_finite (Set.not_infinite.mp hfin) hE
  rw [← hmk]
  exact Cardinal.aleph0_le_mk_set.mpr hEinf

/-- By minimality of `𝔯`, every smaller family of infinite edges
has a proper two-coloring. -/
theorem exists_proper2_of_mk_lt {E : Set (Set ℕ)}
    (hinf : ∀ e ∈ E, e.Infinite) (hlt : #E < reapingNumber) :
    ∃ h : ℕ → Bool, ∀ e ∈ E, NonconstantOn h e := by
  by_contra hcon
  push Not at hcon
  exact absurd (reaping_le_of_bad2 ⟨hinf, hcon⟩) (not_le.mpr hlt)

/-- **§2 core.** Every family of fewer than `𝔯` infinite edges is
2-list-colorable, for every assignment of two-element lists. -/
theorem exists_proper_list_of_mk_lt {E : Set (Set ℕ)}
    (hinf : ∀ e ∈ E, e.Infinite) (hlt : #E < reapingNumber)
    {γ : Type*} {a b : ℕ → γ} (hab : ∀ n, a n ≠ b n) :
    ∃ f : ℕ → γ, (∀ n, f n = a n ∨ f n = b n) ∧
      ∀ e ∈ E, NonconstantOn f e := by
  classical
  -- A fixed point of each edge; a constant value on `e` must be one
  -- of the two list entries there.
  set n₀ : Set ℕ → ℕ := fun e => if h : e.Nonempty then h.some else 0
    with hn₀def
  have hn₀ : ∀ e ∈ E, n₀ e ∈ e := by
    intro e he
    have hne : e.Nonempty := (hinf e he).nonempty
    have h1 : n₀ e = hne.some := by simp [hn₀def, hne]
    rw [h1]
    exact hne.some_mem
  -- `pick false = a`, `pick true = b`.
  set pick : Bool → ℕ → γ := fun u => if u then b else a with hpickdef
  -- The family `ℱ` of infinite sets `P_{e,c}, Q_{e,c}` for the at
  -- most two candidate values `c` per edge: at most `4|E|` sets.
  set ℱ : Set (Set ℕ) := {s | s.Infinite ∧ ∃ e ∈ E, ∃ u v : Bool,
    s = {n ∈ e | pick u n = pick v (n₀ e)}} with hℱdef
  have hℱinf : ∀ s ∈ ℱ, s.Infinite := fun s hs => hs.1
  have hℱmk : #ℱ < reapingNumber := by
    have hbound : #ℱ ≤ #E * 4 := by
      have hsub : ℱ ⊆ Set.range
          (fun t : E × Bool × Bool =>
            {n ∈ t.1.1 | pick t.2.1 n = pick t.2.2 (n₀ t.1.1)}) := by
        rintro s ⟨-, e, he, u, v, rfl⟩
        exact ⟨⟨⟨e, he⟩, u, v⟩, rfl⟩
      calc #ℱ ≤ #(Set.range
              (fun t : E × Bool × Bool =>
                {n ∈ t.1.1 | pick t.2.1 n = pick t.2.2 (n₀ t.1.1)})) :=
            Cardinal.mk_le_mk_of_subset hsub
        _ ≤ #(E × Bool × Bool) := Cardinal.mk_range_le
        _ = #E * 4 := by simp [Cardinal.mk_prod]
    rcases le_or_gt ℵ₀ #E with hE | hE
    · -- `E` infinite: `4|E| = |E| < 𝔯`.
      have h4 : (4 : Cardinal) ≤ #E :=
        le_trans (by exact_mod_cast Cardinal.natCast_le_aleph0) hE
      have hmul : #E * 4 = #E := by
        rw [Cardinal.mul_eq_max_of_aleph0_le_left hE (by norm_num),
          max_eq_left h4]
      exact hbound.trans_lt (by rw [hmul]; exact hlt)
    · -- `E` finite: `4|E|` is finite, and `𝔯` is infinite.
      have hfin : #E * 4 < ℵ₀ :=
        Cardinal.mul_lt_aleph0 hE Cardinal.natCast_lt_aleph0
      exact hbound.trans_lt (hfin.trans_le aleph0_le_reaping)
  obtain ⟨h, hh⟩ := exists_proper2_of_mk_lt hℱinf hℱmk
  -- Choose from each list according to `h`.
  refine ⟨fun n => if h n then b n else a n, fun n => by
    by_cases hn : h n <;> simp [hn], ?_⟩
  intro e he
  by_contra hconst
  have hconst' := eq_of_not_nonconstantOn hconst
  set c := (if h (n₀ e) then b (n₀ e) else a (n₀ e)) with hcdef
  have hc : c = pick (h (n₀ e)) (n₀ e) := by
    by_cases hn : h (n₀ e) <;> simp [hcdef, hpickdef, hn]
  -- `P = {n ∈ e | a n = c}` and `Q = {n ∈ e | b n = c}` cover `e`,
  -- so one of them is infinite.
  have hcover : e ⊆ {n ∈ e | a n = c} ∪ {n ∈ e | b n = c} := by
    intro n hn
    have hfn : (if h n then b n else a n) = c :=
      hconst' n hn (n₀ e) (hn₀ e he)
    by_cases hn' : h n
    · exact Or.inr ⟨hn, by simp [hn'] at hfn; exact hfn⟩
    · exact Or.inl ⟨hn, by simp [hn'] at hfn; exact hfn⟩
  have hPQ : ({n ∈ e | a n = c}).Infinite ∨
      ({n ∈ e | b n = c}).Infinite := by
    by_contra hboth
    push Not at hboth
    exact hinf e he ((hboth.1.union hboth.2).subset hcover)
  rcases hPQ with hP | hQ
  · -- `P ∈ ℱ`, so `h` takes the value `true` somewhere on `P`;
    -- there `f` picks `b n ≠ a n = c`, contradicting constancy.
    have hPℱ : {n ∈ e | a n = c} ∈ ℱ :=
      ⟨hP, e, he, false, h (n₀ e), by rw [hc]; rfl⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hh _ hPℱ
    obtain ⟨n, hnP, hntrue⟩ : ∃ n ∈ {n ∈ e | a n = c}, h n = true := by
      by_cases hx' : h x = true
      · exact ⟨x, hx, hx'⟩
      · have hxf : h x = false := by
          cases hxx : h x with
          | false => rfl
          | true => exact absurd hxx hx'
        refine ⟨y, hy, ?_⟩
        cases hyy : h y with
        | false => exact absurd (hxf.trans hyy.symm) hxy
        | true => rfl
    have hfn : (if h n then b n else a n) = c :=
      hconst' n hnP.1 (n₀ e) (hn₀ e he)
    simp [hntrue] at hfn
    exact hab n (hnP.2.trans hfn.symm)
  · -- Symmetrically, `h` takes the value `false` somewhere on `Q`.
    have hQℱ : {n ∈ e | b n = c} ∈ ℱ :=
      ⟨hQ, e, he, true, h (n₀ e), by rw [hc]; rfl⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hh _ hQℱ
    obtain ⟨n, hnQ, hnfalse⟩ : ∃ n ∈ {n ∈ e | b n = c}, h n = false := by
      by_cases hx' : h x = false
      · exact ⟨x, hx, hx'⟩
      · have hxt : h x = true := by
          cases hxx : h x with
          | false => exact absurd hxx hx'
          | true => rfl
        refine ⟨y, hy, ?_⟩
        cases hyy : h y with
        | false => rfl
        | true => exact absurd (hxt.trans hyy.symm) hxy
    have hfn : (if h n then b n else a n) = c :=
      hconst' n hnQ.1 (n₀ e) (hn₀ e he)
    simp [hnfalse] at hfn
    exact hab n (hfn.trans hnQ.2.symm)

/-- A bad two-coloring family is obstructed by the constant lists
`{false, true}`. -/
theorem badList_of_bad2 {E : Set (Set ℕ)} (h : Bad2 E) : BadList E :=
  ⟨h.1, Bool, fun _ => false, fun _ => true, fun _ => by simp,
    fun f _ => h.2 f⟩

/-- The list reaping number `𝔩`: least size of a family of infinite
edges obstructed by some two-element list assignment. -/
noncomputable def listReapingNumber : Cardinal :=
  WellFoundedLT.min
    {κ | ∃ E, BadList E ∧ #E = κ}
    (by
      obtain ⟨E, hE, hmk⟩ := exists_bad2_reaping
      exact ⟨reapingNumber, E, badList_of_bad2 hE, hmk⟩)

theorem exists_badList_listReaping :
    ∃ E, BadList E ∧ #E = listReapingNumber := by
  unfold listReapingNumber
  exact wellFounded_lt.min_mem {κ | ∃ E, BadList E ∧ #E = κ} _

/-- **Main theorem (§2).** In ZFC, `𝔩 = 𝔯`. -/
theorem listReaping_eq_reaping :
    listReapingNumber = reapingNumber := by
  apply le_antisymm
  · -- `𝔩 ≤ 𝔯`: a non-2-colorable family of size `𝔯` with constant
    -- lists `{0,1}` is not 2-list-colorable.
    obtain ⟨E, hE, hmk⟩ := exists_bad2_reaping
    unfold listReapingNumber
    exact WellFoundedLT.min_le
      (s := {κ | ∃ E, BadList E ∧ #E = κ})
      ⟨E, badList_of_bad2 hE, hmk⟩
  · -- `𝔯 ≤ 𝔩`: every family smaller than `𝔯` is 2-list-colorable.
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨E, hE, hmk⟩ := exists_badList_listReaping
    obtain ⟨γ, a, b, hab, hbad⟩ := hE.2
    obtain ⟨f, hflist, hfproper⟩ :=
      exists_proper_list_of_mk_lt hE.1 (hmk ▸ hlt) hab
    obtain ⟨e, he, hconst⟩ := hbad f hflist
    exact hconst (hfproper e he)

/-- **§3 lower bound.** For every finite `k ≥ 2`, every family of
fewer than `𝔯` infinite edges is `k`-list-colorable: truncate each
list to its first two entries and apply §2. -/
theorem exists_proper_klist_of_mk_lt {k : ℕ} (hk : 2 ≤ k)
    {E : Set (Set ℕ)} (hinf : ∀ e ∈ E, e.Infinite)
    (hlt : #E < reapingNumber)
    {γ : Type*} {L : ℕ → Fin k → γ}
    (hL : ∀ n, Function.Injective (L n)) :
    ∃ f : ℕ → γ, (∀ n, ∃ i, f n = L n i) ∧
      ∀ e ∈ E, NonconstantOn f e := by
  obtain ⟨f, hflist, hfproper⟩ := exists_proper_list_of_mk_lt hinf hlt
    (a := fun n => L n ⟨0, by omega⟩)
    (b := fun n => L n ⟨1, by omega⟩)
    (fun n h => by
      have := hL n h
      simp at this)
  refine ⟨f, fun n => ?_, hfproper⟩
  rcases hflist n with h | h
  · exact ⟨⟨0, by omega⟩, h⟩
  · exact ⟨⟨1, by omega⟩, h⟩

end ListReaping
