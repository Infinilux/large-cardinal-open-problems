import Mathlib.Tactic

/-!
# Q-points are exactly the Rudin–Blass-minimal ultrafilters

Formalization of §2 ("Q-points and minimal elements") of
`problems/rudin-blass-directedness/paper/RudinBlassDirectedness.md`
in Infinilux/xiaoti-kuangzuo.  That note answers a MathOverflow
question (516729) about downward-directedness of the Rudin–Blass
order; §2 is the classical equivalence used there:

* a **Q-point** is a free ultrafilter `p` on `ω` such that every
  finite-to-one `f : ω → ω` is injective on some member of `p`;
* `p ≤_RB q` means `p = f_*(q)` for some finite-to-one `f`, where
  `f_*(q) = {B : f⁻¹(B) ∈ q}` is `Ultrafilter.map f q`;
* `p` is **RB-minimal** if every free `q ≤_RB p` satisfies
  `p ≤_RB q`.

Main theorem: `IsQPoint p ↔ RBMinimal p`.

Proof, following the paper.  Forward: if `q = f_*(p)` with `f`
finite-to-one, choose `A ∈ p` on which `f` is injective; the inverse
of `f` on `f[A]`, extended by the identity off `f[A]`, is
finite-to-one and undoes `f` on `A`, so `p ≤_RB q`.  Backward: if
`p` is RB-minimal and `f` is finite-to-one, minimality applied to
`f_*(p)` gives finite-to-one `g` with `(g ∘ f)_*(p) = p`; the
fixed-point lemma below then puts `{n | g (f n) = n}` in `p`, and
`f` is injective there.

The fixed-point lemma — if `h_*(p) = p` for a free ultrafilter `p`
then `{n | h n = n} ∈ p` — is proved by the paper's graph
3-coloring argument: the graph with edges `{n, h n}` (`h n ≠ n`) is
3-colorable, since every finite induced subgraph has a vertex of
degree at most 2 (each edge comes from the single outgoing arrow of
at least one endpoint, so there are at most as many edges as
vertices).  Finite colorings are extended to the whole graph by
taking an ultralimit along `p` itself (the paper uses compactness /
König's lemma; the ultralimit is the same compactness in filter
form).  Some color class `C` lies in `p`, as does `h⁻¹(C)`, and
their intersection consists of fixed points.

Not formalized: the rest of the note (§§3–6, the directedness
threshold), which depends on the published Laflamme–Zhu and Blass
theorems cited there.

No `sorry`, no custom axioms.
-/

namespace RudinBlass

open Filter

/-- A function `f : ℕ → ℕ` is finite-to-one if every fiber is
finite. -/
def FiniteToOne (f : ℕ → ℕ) : Prop :=
  ∀ y, (f ⁻¹' {y}).Finite

/-- An ultrafilter on `ℕ` is free if it contains every cofinite
set. -/
def IsFree (p : Ultrafilter ℕ) : Prop :=
  (p : Filter ℕ) ≤ cofinite

/-- A Q-point: a free ultrafilter on which every finite-to-one map
is injective on some large set. -/
def IsQPoint (p : Ultrafilter ℕ) : Prop :=
  IsFree p ∧ ∀ f : ℕ → ℕ, FiniteToOne f →
    ∃ A ∈ p, Set.InjOn f A

/-- The Rudin–Blass order: `p ≤_RB q` if `p = f_*(q)` for some
finite-to-one `f`. -/
def RBLe (p q : Ultrafilter ℕ) : Prop :=
  ∃ f : ℕ → ℕ, FiniteToOne f ∧ Ultrafilter.map f q = p

/-- `p` is RB-minimal if it is free and every free `q ≤_RB p`
satisfies `p ≤_RB q` (minimality up to RB-equivalence). -/
def RBMinimal (p : Ultrafilter ℕ) : Prop :=
  IsFree p ∧ ∀ q : Ultrafilter ℕ, IsFree q → RBLe q p → RBLe p q

/-! ## The graph of a function is 3-colorable -/

section Coloring

variable (h : ℕ → ℕ)

/-- Neighbors of `v` inside a finite set `S` in the graph with
edges `{n, h n}`. -/
private def nbrs (S : Finset ℕ) (v : ℕ) : Finset ℕ :=
  S.filter (fun u => u ≠ v ∧ (h u = v ∨ h v = u))

/-- Every nonempty finite set has a vertex of degree at most 2 in
the graph of `h`: summing degrees counts each vertex once for its
outgoing arrow and once for incoming arrows, so the total is at
most `2|S|`. -/
private lemma exists_degree_le_two {S : Finset ℕ} (hS : S.Nonempty) :
    ∃ v ∈ S, (nbrs h S v).card ≤ 2 := by
  by_contra hcon
  push Not at hcon
  -- Bound each degree by outgoing (≤ 1) plus incoming.
  have hdeg : ∀ v ∈ S, (nbrs h S v).card ≤
      1 + (S.filter (fun u => h u = v ∧ u ≠ v)).card := by
    intro v _
    have hsub : nbrs h S v ⊆
        insert (h v) (S.filter (fun u => h u = v ∧ u ≠ v)) := by
      intro u hu
      simp only [nbrs, Finset.mem_filter] at hu
      rcases hu.2.2 with hin | hout
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hu.1, hin, hu.2.1⟩)
      · exact Finset.mem_insert.mpr (Or.inl hout.symm)
    calc (nbrs h S v).card
        ≤ (insert (h v)
            (S.filter (fun u => h u = v ∧ u ≠ v))).card :=
          Finset.card_le_card hsub
      _ ≤ 1 + (S.filter (fun u => h u = v ∧ u ≠ v)).card := by
          have := Finset.card_insert_le (h v)
            (S.filter (fun u => h u = v ∧ u ≠ v))
          omega
  -- The incoming counts sum to at most `|S|`.
  have hin : ∑ v ∈ S, (S.filter (fun u => h u = v ∧ u ≠ v)).card
      ≤ S.card := by
    have hT : ∀ v ∈ S, S.filter (fun u => h u = v ∧ u ≠ v) =
        (S.filter (fun u => h u ∈ S ∧ u ≠ h u)).filter
          (fun u => h u = v) := by
      intro v hv
      ext u
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hu, rfl, hne⟩
        exact ⟨⟨hu, hv, hne⟩, rfl⟩
      · rintro ⟨⟨hu, -, hne⟩, rfl⟩
        exact ⟨hu, rfl, hne⟩
    calc ∑ v ∈ S, (S.filter (fun u => h u = v ∧ u ≠ v)).card
        = ∑ v ∈ S, ((S.filter
            (fun u => h u ∈ S ∧ u ≠ h u)).filter
            (fun u => h u = v)).card :=
          Finset.sum_congr rfl (fun v hv => congrArg Finset.card (hT v hv))
      _ = (S.filter (fun u => h u ∈ S ∧ u ≠ h u)).card :=
          (Finset.card_eq_sum_card_fiberwise
            (fun u hu => (Finset.mem_filter.mp hu).2.1)).symm
      _ ≤ S.card := Finset.card_filter_le _ _
  -- But degrees ≥ 3 would sum to more than `2|S|`.
  have hsum : ∑ v ∈ S, (nbrs h S v).card ≤ 2 * S.card := by
    calc ∑ v ∈ S, (nbrs h S v).card
        ≤ ∑ v ∈ S, (1 + (S.filter
            (fun u => h u = v ∧ u ≠ v)).card) :=
          Finset.sum_le_sum hdeg
      _ = S.card + ∑ v ∈ S,
            (S.filter (fun u => h u = v ∧ u ≠ v)).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
            mul_one]
      _ ≤ S.card + S.card := Nat.add_le_add_left hin _
      _ = 2 * S.card := (two_mul _).symm
  have hgt : 2 * S.card < ∑ v ∈ S, (nbrs h S v).card := by
    calc 2 * S.card = ∑ _v ∈ S, 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ < ∑ v ∈ S, (nbrs h S v).card :=
          Finset.sum_lt_sum (fun v hv => (hcon v hv).le)
            (let ⟨v0, hv0⟩ := hS; ⟨v0, hv0, hcon v0 hv0⟩)
  exact absurd hsum (not_le_of_gt hgt)

/-- Every finite induced subgraph of the graph of `h` is
3-colorable, by induction removing a vertex of degree at most 2. -/
private lemma finite_coloring :
    ∀ (k : ℕ) (S : Finset ℕ), S.card = k →
      ∃ c : ℕ → Fin 3, ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
        (h u = v ∨ h v = u) → c u ≠ c v := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S hcard
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨fun _ => 0, fun u hu => absurd hu (Finset.notMem_empty u)⟩
    · obtain ⟨v, hv, hdeg⟩ := exists_degree_le_two h hS
      obtain ⟨c, hc⟩ := ih (S.erase v).card
        (by rw [Finset.card_erase_of_mem hv, ← hcard]
            exact Nat.sub_lt (Finset.card_pos.mpr hS) one_pos)
        (S.erase v) rfl
      -- Choose a color for `v` avoiding its ≤ 2 neighbors' colors.
      have hforbid : ((nbrs h S v).image c).card ≤ 2 :=
        le_trans Finset.card_image_le hdeg
      obtain ⟨col, hcol⟩ : ∃ col : Fin 3,
          col ∉ (nbrs h S v).image c := by
        by_contra hcon
        push Not at hcon
        have : (Finset.univ : Finset (Fin 3)) ⊆ (nbrs h S v).image c :=
          fun x _ => hcon x
        have := Finset.card_le_card this
        simp at this
        omega
      refine ⟨Function.update c v col, ?_⟩
      intro u hu w hw huw hadj
      by_cases huv : u = v
      · have hwv : w ≠ v := fun he => huw (huv.trans he.symm)
        have hw' : w ∈ nbrs h S v := by
          simp only [nbrs, Finset.mem_filter]
          refine ⟨hw, hwv, ?_⟩
          rcases hadj with h1 | h1
          · exact Or.inr (huv ▸ h1)
          · exact Or.inl (huv ▸ h1)
        have hne : c w ≠ col := fun he =>
          hcol (he ▸ Finset.mem_image_of_mem c hw')
        rw [huv, Function.update_self, Function.update_of_ne hwv]
        exact Ne.symm hne
      · by_cases hwv : w = v
        · have hu' : u ∈ nbrs h S v := by
            simp only [nbrs, Finset.mem_filter]
            refine ⟨hu, huv, ?_⟩
            rcases hadj with h1 | h1
            · exact Or.inl (hwv ▸ h1)
            · exact Or.inr (hwv ▸ h1)
          rw [hwv, Function.update_self, Function.update_of_ne huv]
          exact fun he => hcol (he.symm ▸ Finset.mem_image_of_mem c hu')
        · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
          exact hc u (Finset.mem_erase.mpr ⟨huv, hu⟩) w
            (Finset.mem_erase.mpr ⟨hwv, hw⟩) huw hadj

/-- The whole graph of `h` is 3-colorable: color initial segments
and take an ultralimit along any free ultrafilter `p` (compactness
in filter form). -/
theorem exists_proper_coloring {p : Ultrafilter ℕ} (hp : IsFree p) :
    ∃ c : ℕ → Fin 3, ∀ n, h n ≠ n → c n ≠ c (h n) := by
  choose cN hcN using fun N =>
    finite_coloring h (Finset.range N).card (Finset.range N) rfl
  -- For each `n`, some color is taken `p`-often by `cN n`.
  have hchoice : ∀ n, ∃ i : Fin 3, {N | cN N n = i} ∈ p := by
    intro n
    by_contra hcon
    push Not at hcon
    have hcompl : ∀ i : Fin 3, {N | cN N n ≠ i} ∈ p := by
      intro i
      simpa only [Set.compl_ofPred, ne_eq] using
        Ultrafilter.compl_mem_iff_notMem.mpr (hcon i)
    have hmem := inter_mem (inter_mem (hcompl 0) (hcompl 1)) (hcompl 2)
    obtain ⟨N, hN⟩ := Filter.nonempty_of_mem hmem
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hN
    rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2)
        (cN N n) with hcase | hcase | hcase <;> simp_all
  choose c hc using hchoice
  refine ⟨c, fun n hn hEq => ?_⟩
  -- `c n = c (h n)` would force some large initial segment to color
  -- the edge `{n, h n}` monochromatically.
  have hbig : {N | max n (h n) < N} ∈ p := by
    apply hp
    rw [mem_cofinite]
    exact Set.Finite.subset (Set.finite_Iic (max n (h n)))
      (fun N hN => by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hN
        exact hN)
  have hmem := inter_mem (inter_mem (hc n) (hc (h n))) hbig
  obtain ⟨N, hN⟩ := Filter.nonempty_of_mem hmem
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hN
  obtain ⟨⟨hN1, hN2⟩, hN3⟩ := hN
  have hnN : n ∈ Finset.range N :=
    Finset.mem_range.mpr (lt_of_le_of_lt (le_max_left _ _) hN3)
  have hhN : h n ∈ Finset.range N :=
    Finset.mem_range.mpr (lt_of_le_of_lt (le_max_right _ _) hN3)
  have hproper := hcN N n hnN (h n) hhN (Ne.symm hn) (Or.inl rfl)
  rw [hN1, hN2, hEq] at hproper
  exact hproper rfl

/-- **Fixed-point lemma**: if `h_*(p) = p` for a free ultrafilter
`p`, then the fixed-point set of `h` belongs to `p`. -/
theorem fixed_mem_of_map_eq {p : Ultrafilter ℕ} (hp : IsFree p)
    (hmap : Ultrafilter.map h p = p) :
    {n | h n = n} ∈ p := by
  obtain ⟨c, hc⟩ := exists_proper_coloring h hp
  -- Some color class lies in `p`.
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, c ⁻¹' {i} ∈ p := by
    by_contra hcon
    push Not at hcon
    have hcompl : ∀ i : Fin 3, (c ⁻¹' {i})ᶜ ∈ p :=
      fun i => Ultrafilter.compl_mem_iff_notMem.mpr (hcon i)
    have hmem := inter_mem (inter_mem (hcompl 0) (hcompl 1)) (hcompl 2)
    obtain ⟨n, hn⟩ := Filter.nonempty_of_mem hmem
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage,
      Set.mem_singleton_iff] at hn
    rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2)
        (c n) with hcase | hcase | hcase <;> simp_all
  have hpre : h ⁻¹' (c ⁻¹' {i}) ∈ p := by
    have : c ⁻¹' {i} ∈ Ultrafilter.map h p := hmap.symm ▸ hi
    exact Ultrafilter.mem_map.mp this
  apply mem_of_superset (inter_mem hi hpre)
  rintro n ⟨hn1, hn2⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn1 hn2
  by_contra hne
  exact hc n hne (hn1.trans hn2.symm)

end Coloring

/-! ## The equivalence -/

/-- The pushforward of a free ultrafilter along a finite-to-one map
is free. -/
theorem isFree_map {p : Ultrafilter ℕ} (hp : IsFree p)
    {f : ℕ → ℕ} (hf : FiniteToOne f) :
    IsFree (Ultrafilter.map f p) := by
  intro B hB
  rw [Ultrafilter.coe_map, Filter.mem_map]
  apply hp
  rw [mem_cofinite] at hB ⊢
  have : (f ⁻¹' B)ᶜ = f ⁻¹' Bᶜ := by
    ext x
    simp
  rw [this]
  exact hB.preimage' (fun y _ => hf y)

/-- A Q-point is RB-minimal: the inverse of `f` on a large set
where it is injective extends to a finite-to-one map undoing `f`. -/
theorem rbMinimal_of_isQPoint {p : Ultrafilter ℕ} (hp : IsQPoint p) :
    RBMinimal p := by
  refine ⟨hp.1, fun q _ hq => ?_⟩
  obtain ⟨f, hf, hfq⟩ := hq
  obtain ⟨A, hA, hInj⟩ := hp.2 f hf
  -- `g` inverts `f` on `f[A]` and is the identity elsewhere.
  classical
  set g : ℕ → ℕ := fun y =>
    if hy : ∃ a ∈ A, f a = y then hy.choose else y with hg
  have hg_spec : ∀ y, ∀ hy : ∃ a ∈ A, f a = y,
      g y ∈ A ∧ f (g y) = y := by
    intro y hy
    rw [hg]
    simp only [hy, dite_eq_left]
    exact hy.choose_spec
  have hg_inv : ∀ a ∈ A, g (f a) = a := by
    intro a ha
    obtain ⟨hgA, hgf⟩ := hg_spec (f a) ⟨a, ha, rfl⟩
    exact hInj hgA ha hgf
  have hg_fin : FiniteToOne g := by
    intro x
    apply Set.Finite.subset ((Set.finite_singleton x).insert (f x))
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy
    by_cases hyA : ∃ a ∈ A, f a = y
    · obtain ⟨hgA, hgf⟩ := hg_spec y hyA
      rw [hy] at hgf
      exact Or.inl hgf.symm
    · have : g y = y := by simp [hg, hyA]
      exact Or.inr (by rw [← hy, this])
  refine ⟨g, hg_fin, ?_⟩
  rw [← hfq, Ultrafilter.map_map]
  -- `g ∘ f` is the identity on `A ∈ p`, so its pushforward is `p`.
  apply Ultrafilter.coe_injective
  rw [Ultrafilter.coe_map]
  have heq : (g ∘ f) =ᶠ[(p : Filter ℕ)] id := by
    filter_upwards [hA] with a ha
    exact hg_inv a ha
  rw [Filter.map_congr heq, Filter.map_id]

/-- An RB-minimal ultrafilter is a Q-point: minimality gives `g`
with `(g ∘ f)_*(p) = p`, and `f` is injective on the fixed-point
set of `g ∘ f`, which lies in `p`. -/
theorem isQPoint_of_rbMinimal {p : Ultrafilter ℕ} (hp : RBMinimal p) :
    IsQPoint p := by
  refine ⟨hp.1, fun f hf => ?_⟩
  obtain ⟨g, hg, hgp⟩ := hp.2 (Ultrafilter.map f p)
    (isFree_map hp.1 hf) ⟨f, hf, rfl⟩
  rw [Ultrafilter.map_map] at hgp
  refine ⟨{n | g (f n) = n}, fixed_mem_of_map_eq (g ∘ f) hp.1 hgp, ?_⟩
  intro x hx y hy hxy
  simp only [Set.mem_ofPred_eq] at hx hy
  rw [← hx, ← hy, hxy]

/-- **Main theorem** (§2 of the paper): a free ultrafilter on `ω`
is a Q-point if and only if it is minimal in the Rudin–Blass
order. -/
theorem isQPoint_iff_rbMinimal (p : Ultrafilter ℕ) :
    IsQPoint p ↔ RBMinimal p :=
  ⟨rbMinimal_of_isQPoint, isQPoint_of_rbMinimal⟩

end RudinBlass
