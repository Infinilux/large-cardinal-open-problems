import Mathlib.Tactic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Nat.Pairing

/-!
# The pseudointersection cardinal is at most the bounding cardinal: `𝔭 ≤ 𝔟`

Formalization of the recalled elementary inequality `𝔭 ≤ 𝔟` in §1 of
`problems/convex-bounding-cardinal/paper/ConvexBoundingCardinal.md`
in Infinilux/xiaoti-kuangzuo.  The main theorem of that note (the
Banach-space compact convex covering, `𝔭 ≤ 𝔟' ≤ 𝔟`) is **not**
formalized here; only the classical ZFC inequality `𝔭 ≤ 𝔟` that the
note recalls and uses.

Definitions, following the note: `𝔭` is the least size of a family of
infinite subsets of `ω` with the strong finite intersection property
(every finite intersection infinite) and no infinite
pseudointersection; `𝔟` is the least size of a family of functions
`ω → ω` not eventually dominated by a single function.  Both are
defined below as `sInf` of the corresponding sets of Mathlib
cardinals.  The proof is the note's: replace each `f` by its
nondecreasing envelope `f↑`, form the epigraph sets
`A_f = {(n, m) : m ≥ f↑(n)}` and tails `T_k = {(n, m) : n ≥ k}` on
`ω × ω`, take an infinite pseudointersection (possible since the
family has size `< 𝔭`, using that `𝔭` is uncountable by the diagonal
pseudointersection of a countable centered family), and read off a
dominating function along the first coordinates.

No `sorry`, no custom axioms.
-/

open Cardinal Filter

namespace ConvexBoundingCardinal

/-- Strong finite intersection property: every finite intersection of
members is infinite.  (The empty intersection is `univ`, so this also
says every member is infinite.) -/
abbrev StrongFIP {α : Type*} (F : Set (Set α)) : Prop :=
  ∀ s : Finset (Set α), ↑s ⊆ F → (⋂₀ (s : Set (Set α))).Infinite

/-- `F` has an infinite pseudointersection: an infinite set almost
contained in every member of `F`. -/
abbrev HasPseudo {α : Type*} (F : Set (Set α)) : Prop :=
  ∃ P : Set α, P.Infinite ∧ ∀ A ∈ F, (P \ A).Finite

/-- The pseudointersection cardinal `𝔭`: least size of a strong-FIP
family of subsets of `ω` without a pseudointersection. -/
noncomputable def pCard : Cardinal :=
  sInf {κ | ∃ F : Set (Set ℕ), StrongFIP F ∧ ¬ HasPseudo F ∧ #F = κ}

/-- The bounding cardinal `𝔟`: least size of a family of functions
`ω → ω` not eventually dominated by a single function. -/
noncomputable def bCard : Cardinal :=
  sInf {κ | ∃ G : Set (ℕ → ℕ), (¬ ∃ g, ∀ f ∈ G, f ≤ᶠ[atTop] g) ∧ #G = κ}

/-! ### A recursion principle for choosing sequences with growing bound -/

/-- Choose a sequence `x` with `P n (x n)` and `b ∘ x` strictly
increasing, given that at each step an element with arbitrarily large
`b`-value satisfying `P n` exists. -/
theorem exists_seq_strictMono_bound {α : Type*} (b : α → ℕ)
    {P : ℕ → α → Prop} (h : ∀ n prev, ∃ x, prev < b x ∧ P n x) :
    ∃ x : ℕ → α, StrictMono (b ∘ x) ∧ ∀ n, P n (x n) := by
  choose next hlt hP using h
  let x : ℕ → α := fun n =>
    Nat.rec (next 0 0) (fun k ih => next (k + 1) (b ih)) n
  have hx : ∀ k, x (k + 1) = next (k + 1) (b (x k)) := fun k => rfl
  refine ⟨x, strictMono_nat_of_lt_succ fun k => ?_, fun n => ?_⟩
  · show b (x k) < b (x (k + 1))
    rw [hx]
    exact hlt _ _
  · cases n with
    | zero => exact hP 0 0
    | succ k =>
      rw [hx]
      exact hP _ _

/-! ### Countable centered families have pseudointersections -/

/-- Diagonal pseudointersection of a countable strong-FIP family:
choose increasing points, the `n`-th in the intersection of the first
`n + 1` members of an enumeration. -/
theorem hasPseudo_of_countable {F : Set (Set ℕ)} (hF : StrongFIP F)
    (hc : Countable F) : HasPseudo F := by
  rcases isEmpty_or_nonempty F with hempty | hne
  · refine ⟨Set.univ, Set.infinite_univ, fun A hA => ?_⟩
    exact (IsEmpty.false (⟨A, hA⟩ : F)).elim
  · obtain ⟨φ, hφ⟩ := exists_surjective_nat F
    -- The intersection of the first `n + 1` enumerated members is infinite.
    have hB : ∀ n, (⋂ i ∈ Set.Iio (n + 1), (φ i).1).Infinite := by
      intro n
      have h := hF (Finset.image (fun i => (φ i).1) (Finset.range (n + 1))) (by
        intro A hA
        simp only [Finset.coe_image, Finset.coe_range, Set.mem_image,
          Set.mem_Iio] at hA
        obtain ⟨i, _, rfl⟩ := hA
        exact (φ i).2)
      rwa [Finset.coe_image, Finset.coe_range, Set.sInter_image] at h
    obtain ⟨x, hxmono, hxB⟩ := exists_seq_strictMono_bound id
      (P := fun n x => x ∈ ⋂ i ∈ Set.Iio (n + 1), (φ i).1) (fun n prev => by
        obtain ⟨y, hyB, hy⟩ := (hB n).exists_notMem_finite
          (Set.finite_Iic prev)
        exact ⟨y, by simpa using hy, hyB⟩)
    refine ⟨Set.range x, Set.infinite_range_of_injective hxmono.injective,
      fun A hA => ?_⟩
    obtain ⟨i, hi⟩ := hφ ⟨A, hA⟩
    have hAi : (φ i).1 = A := congrArg Subtype.val hi
    apply Set.Finite.subset (Set.Finite.image x (Finset.range i).finite_toSet)
    rintro y ⟨⟨n, rfl⟩, hyA⟩
    by_cases hn : n < i
    · exact ⟨n, by simp [hn], rfl⟩
    · exfalso
      apply hyA
      have hmem := Set.mem_iInter₂.mp (hxB n) i
        (by simp only [Set.mem_Iio]; omega)
      rwa [hAi] at hmem

/-! ### Existence of extremal families, and uncountability of `𝔭` -/

/-- The hyperfilter (an ultrafilter extending the cofinite filter) is
a strong-FIP family with no pseudointersection: an infinite `P`
splits into two infinite pieces, and the complement of one piece lies
in the ultrafilter. -/
theorem exists_strongFIP_no_pseudo :
    ∃ F : Set (Set ℕ), StrongFIP F ∧ ¬ HasPseudo F := by
  refine ⟨{A | A ∈ Filter.hyperfilter ℕ}, ?_, ?_⟩
  · intro s hs
    have hmem : ⋂₀ ↑s ∈ Filter.hyperfilter ℕ :=
      (Filter.sInter_mem (Finset.finite_toSet s)).mpr (fun A hA => hs hA)
    by_contra hfin
    rw [Set.not_infinite] at hfin
    exact hfin.notMem_hyperfilter hmem
  · rintro ⟨P, hP, hPsub⟩
    -- Split `P` into two disjoint infinite pieces.
    set e := hP.natEmbedding P with he
    set P₁ := Set.range (fun j => (e (2 * j)).1) with hP₁
    set P₂ := Set.range (fun j => (e (2 * j + 1)).1) with hP₂
    have hP₁inf : P₁.Infinite := by
      apply Set.infinite_range_of_injective
      intro a b hab
      have : e (2 * a) = e (2 * b) := Subtype.ext hab
      have := e.injective this
      omega
    have hP₂inf : P₂.Infinite := by
      apply Set.infinite_range_of_injective
      intro a b hab
      have : e (2 * a + 1) = e (2 * b + 1) := Subtype.ext hab
      have := e.injective this
      omega
    have hP₁sub : P₁ ⊆ P := by
      rintro y ⟨j, rfl⟩
      exact (e (2 * j)).2
    have hP₂sub : P₂ ⊆ P := by
      rintro y ⟨j, rfl⟩
      exact (e (2 * j + 1)).2
    have hdisj : Disjoint P₁ P₂ := by
      rw [Set.disjoint_left]
      rintro y ⟨a, rfl⟩ ⟨b, hb⟩
      have : e (2 * a) = e (2 * b + 1) := Subtype.ext hb.symm
      have := e.injective this
      omega
    rcases (Filter.hyperfilter ℕ).mem_or_compl_mem P₁ with h1 | h1
    · -- `P₁` in the ultrafilter forces `P₂` out, so `P₂ᶜ` is in it.
      have h2 : P₂ ∉ Filter.hyperfilter ℕ := by
        intro h2
        have : P₁ ∩ P₂ ∈ Filter.hyperfilter ℕ := Filter.inter_mem h1 h2
        rw [Set.disjoint_iff_inter_eq_empty.mp hdisj] at this
        exact Filter.empty_notMem _ this
      have h2c : P₂ᶜ ∈ Filter.hyperfilter ℕ :=
        Ultrafilter.compl_mem_iff_notMem.mpr h2
      have hfin := hPsub P₂ᶜ h2c
      apply hP₂inf
      apply hfin.subset
      intro y hy
      exact ⟨hP₂sub hy, by simpa using hy⟩
    · have hfin := hPsub P₁ᶜ h1
      apply hP₁inf
      apply hfin.subset
      intro y hy
      exact ⟨hP₁sub hy, by simpa using hy⟩

/-- `𝔭` is attained: some strong-FIP family without pseudointersection
has size exactly `𝔭`. -/
theorem exists_no_pseudo_card_eq :
    ∃ F : Set (Set ℕ), StrongFIP F ∧ ¬ HasPseudo F ∧ #F = pCard := by
  obtain ⟨F₀, hF₀, hno₀⟩ := exists_strongFIP_no_pseudo
  have hmem : pCard ∈ {κ | ∃ F : Set (Set ℕ),
      StrongFIP F ∧ ¬ HasPseudo F ∧ #F = κ} :=
    csInf_mem ⟨#F₀, F₀, hF₀, hno₀, rfl⟩
  obtain ⟨F, hF, hno, hmk⟩ := hmem
  exact ⟨F, hF, hno, hmk⟩

/-- Every strong-FIP family of size `< 𝔭` has a pseudointersection. -/
theorem hasPseudo_of_card_lt_pCard {F : Set (Set ℕ)} (hF : StrongFIP F)
    (hcard : #F < pCard) : HasPseudo F := by
  by_contra hno
  have hle : pCard ≤ #F := csInf_le' ⟨F, hF, hno, rfl⟩
  exact not_lt.mpr hle hcard

/-- `𝔭` is uncountable, by the diagonal pseudointersection of a
countable centered family. -/
theorem aleph0_lt_pCard : ℵ₀ < pCard := by
  obtain ⟨F, hF, hno, hmk⟩ := exists_no_pseudo_card_eq
  rw [← hmk]
  by_contra h
  push Not at h
  exact hno (hasPseudo_of_countable hF (Cardinal.mk_le_aleph0_iff.mp h))

/-- The same pseudointersection principle transported to `ω × ω`
along the pairing equivalence. -/
theorem hasPseudo_prod_of_card_lt {ℱ : Set (Set (ℕ × ℕ))}
    (hℱ : StrongFIP ℱ) (hcard : #ℱ < pCard) : HasPseudo ℱ := by
  classical
  set e := Nat.pairEquiv with he
  set ℱ' := (fun A => e '' A) '' ℱ with hℱ'
  have hℱ'FIP : StrongFIP ℱ' := by
    intro s hs
    -- Pull the finite subfamily back along `e`.
    set t := s.image (fun B => e.symm '' B) with ht
    have htℱ : ↑t ⊆ ℱ := by
      intro A hA
      simp only [ht, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hA
      obtain ⟨B, hBs, rfl⟩ := hA
      obtain ⟨A₀, hA₀, rfl⟩ := hs hBs
      have : e.symm '' (e '' A₀) = A₀ := by
        ext x
        simp
      rwa [this]
    have hinf := hℱ t htℱ
    apply Set.Infinite.mono _ (hinf.image e.injective.injOn)
    rintro y ⟨x, hx, rfl⟩
    intro B hB
    have hBt : e.symm '' B ∈ t := Finset.mem_image.mpr ⟨B, hB, rfl⟩
    have hxB : x ∈ e.symm '' B := hx _ (Finset.mem_coe.mpr hBt)
    obtain ⟨y, hyB, hy⟩ := hxB
    have : y = e x := by
      rw [← hy]
      simp
    rwa [this] at hyB
  have hcard' : #ℱ' < pCard :=
    lt_of_le_of_lt Cardinal.mk_image_le hcard
  obtain ⟨P, hPinf, hPsub⟩ := hasPseudo_of_card_lt_pCard hℱ'FIP hcard'
  refine ⟨e.symm '' P, hPinf.image e.symm.injective.injOn, fun A hA => ?_⟩
  have hfin : (P \ e '' A).Finite := hPsub (e '' A) ⟨A, hA, rfl⟩
  apply Set.Finite.of_finite_image _ e.injective.injOn
  apply hfin.subset
  rintro y ⟨q, ⟨hqP, hqA⟩, rfl⟩
  obtain ⟨p, hpP, hpq⟩ := hqP
  constructor
  · have : e q = p := by rw [← hpq]; simp
    rwa [this]
  · rintro ⟨a, haA, ha⟩
    apply hqA
    have : a = q := e.injective ha
    rwa [this] at haA

/-! ### The main argument: families of size `< 𝔭` are bounded -/

/-- The nondecreasing envelope `f↑(n) = max_{i ≤ n} f(i)`. -/
def envelope (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup f

theorem le_envelope (f : ℕ → ℕ) (n : ℕ) : f n ≤ envelope f n :=
  Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self n))

theorem envelope_mono (f : ℕ → ℕ) : Monotone (envelope f) :=
  fun _ _ hab => Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hab 1))

/-- Every family of functions of size `< 𝔭` is eventually dominated by
a single function.  This is the heart of `𝔭 ≤ 𝔟`, proved as in the
note via epigraph sets `A_f` and tails `T_k` on `ω × ω`. -/
theorem bounded_of_card_lt_pCard {G : Set (ℕ → ℕ)} (hG : #G < pCard) :
    ∃ g, ∀ f ∈ G, f ≤ᶠ[atTop] g := by
  classical
  -- The family `ℱ = {A_f : f ∈ G} ∪ {T_k : k ∈ ω}` on `ω × ω`.
  set Af : (ℕ → ℕ) → Set (ℕ × ℕ) :=
    fun f => {p | envelope f p.1 ≤ p.2} with hAf
  set Tk : ℕ → Set (ℕ × ℕ) := fun k => {p | k ≤ p.1} with hTk
  set ℱ : Set (Set (ℕ × ℕ)) := Af '' G ∪ Tk '' Set.univ with hℱdef
  -- Members of `ℱ` are upward closed in the second coordinate.
  have hup : ∀ B ∈ ℱ, ∀ n m m', m ≤ m' → (n, m) ∈ B → (n, m') ∈ B := by
    intro B hB n m m' hmm hmem
    rcases hB with ⟨f, _, rfl⟩ | ⟨k, _, rfl⟩
    · exact le_trans hmem hmm
    · exact hmem
  -- `ℱ` has the strong finite intersection property.
  have hℱFIP : StrongFIP ℱ := by
    intro s hs
    -- Induction on the finite subfamily: some shifted graph of a finite
    -- maximum of envelopes lies in the intersection.
    have key : ∀ s : Finset (Set (ℕ × ℕ)), ↑s ⊆ ℱ →
        ∃ (K : ℕ) (G₀ : Finset (ℕ → ℕ)),
          ∀ n, K ≤ n → (n, G₀.sup (fun f => envelope f n)) ∈ ⋂₀ ↑s := by
      intro s
      induction s using Finset.induction with
      | empty =>
        intro _
        exact ⟨0, ∅, fun n _ => by simp⟩
      | insert B s hBs ih =>
        intro hs
        obtain ⟨K, G₀, hG₀⟩ := ih (fun A hA =>
          hs (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_coe.mp hA))))
        have hB : B ∈ ℱ := hs (Finset.mem_coe.mpr (Finset.mem_insert_self B s))
        rw [Finset.coe_insert, Set.sInter_insert]
        rcases hB with ⟨f, hfG, rfl⟩ | ⟨k, _, rfl⟩
        · refine ⟨K, insert f G₀, fun n hn => ⟨?_, ?_⟩⟩
          · show envelope f n ≤ (insert f G₀).sup (fun f => envelope f n)
            exact Finset.le_sup (Finset.mem_insert_self f G₀)
          · -- Raising the second coordinate stays in the old intersection.
            have hold := hG₀ n hn
            intro A hA
            exact hup A (hs (Finset.mem_coe.mpr
              (Finset.mem_insert_of_mem (Finset.mem_coe.mp hA)))) n _ _
              (Finset.sup_mono (Finset.subset_insert f G₀)) (hold A hA)
        · refine ⟨max K k, G₀, fun n hn => ⟨?_, ?_⟩⟩
          · show k ≤ n
            exact le_trans (le_max_right K k) hn
          · exact hG₀ n (le_trans (le_max_left K k) hn)
    obtain ⟨K, G₀, hG₀⟩ := key s hs
    apply Set.Infinite.mono _ (Set.infinite_range_of_injective
      (f := fun n => (n + K, G₀.sup (fun f => envelope f (n + K))))
      (fun a b hab => by
        have := congrArg Prod.fst hab
        simp only at this
        omega))
    rintro p ⟨n, rfl⟩
    exact hG₀ (n + K) (Nat.le_add_left K n)
  -- `|ℱ| ≤ |G| + ℵ₀ < 𝔭`, using uncountability of `𝔭`.
  have hcard : #ℱ < pCard := by
    apply lt_of_le_of_lt _ (Cardinal.add_lt_of_lt aleph0_lt_pCard.le hG
      aleph0_lt_pCard)
    apply le_trans (Cardinal.mk_union_le _ _)
    apply add_le_add Cardinal.mk_image_le
    apply le_trans Cardinal.mk_image_le
    simp
  obtain ⟨Q, hQinf, hQsub⟩ := hasPseudo_prod_of_card_lt hℱFIP hcard
  -- Choose points of `Q` with strictly increasing first coordinates;
  -- the tails `T_k` in `ℱ` make this possible.
  obtain ⟨q, hqmono, hqQ⟩ := exists_seq_strictMono_bound Prod.fst
    (P := fun _ q => q ∈ Q) (fun _ prev => by
      have hfin : (Q \ Tk (prev + 1)).Finite :=
        hQsub _ (Or.inr ⟨prev + 1, Set.mem_univ _, rfl⟩)
      obtain ⟨p, hpQ, hp⟩ := hQinf.exists_notMem_finite hfin
      refine ⟨p, ?_, hpQ⟩
      by_contra hle
      push Not at hle
      exact hp ⟨hpQ, by simp only [hTk, Set.mem_ofPred_eq]; omega⟩)
  -- The dominating function: `g(n) = m_j` for the least `j` with
  -- `n_j ≥ n`, where `q j = (n_j, m_j)`.
  have hex : ∀ n, ∃ j, n ≤ (q j).1 := fun n =>
    ⟨n, hqmono.id_le n⟩
  refine ⟨fun n => (q (Nat.find (hex n))).2, fun f hfG => ?_⟩
  -- All but finitely many chosen points lie in `A_f`.
  have hfin : (Q \ Af f).Finite :=
    hQsub _ (Or.inl ⟨f, hfG, rfl⟩)
  have hqinj : Function.Injective q :=
    Function.Injective.of_comp hqmono.injective
  obtain ⟨J₀, hJ₀⟩ := (hfin.preimage hqinj.injOn).bddAbove
  filter_upwards [Filter.eventually_ge_atTop ((q (J₀ + 1)).1 + 1)]
    with n hn
  set j := Nat.find (hex n) with hj
  have hnj : n ≤ (q j).1 := Nat.find_spec (hex n)
  have hjJ : J₀ < j := by
    by_contra hle
    push Not at hle
    have hmono : (q j).1 ≤ (q (J₀ + 1)).1 :=
      hqmono.monotone (by omega)
    omega
  have hqjA : q j ∈ Af f := by
    by_contra hnot
    have : j ∈ q ⁻¹' (Q \ Af f) := ⟨hqQ j, hnot⟩
    have hle : j ≤ J₀ := hJ₀ this
    omega
  calc f n ≤ envelope f n := le_envelope f n
    _ ≤ envelope f (q j).1 := envelope_mono f hnj
    _ ≤ (q j).2 := hqjA

/-! ### Conclusion -/

/-- `𝔟` is attained: some unbounded family has size exactly `𝔟`. -/
theorem exists_unbounded_card_eq :
    ∃ G : Set (ℕ → ℕ), (¬ ∃ g, ∀ f ∈ G, f ≤ᶠ[atTop] g) ∧ #G = bCard := by
  have huniv : ¬ ∃ g, ∀ f ∈ (Set.univ : Set (ℕ → ℕ)),
      f ≤ᶠ[atTop] g := by
    rintro ⟨g, hg⟩
    have h := hg (fun n => g n + 1) (Set.mem_univ _)
    obtain ⟨N, hN⟩ := h.exists
    simp only at hN
    omega
  have hmem : bCard ∈ {κ | ∃ G : Set (ℕ → ℕ),
      (¬ ∃ g, ∀ f ∈ G, f ≤ᶠ[atTop] g) ∧ #G = κ} :=
    csInf_mem ⟨#Set.univ, Set.univ, huniv, rfl⟩
  obtain ⟨G, hG, hmk⟩ := hmem
  exact ⟨G, hG, hmk⟩

/-- **Theorem** (`𝔭 ≤ 𝔟`): the pseudointersection cardinal does not
exceed the bounding cardinal. -/
theorem pCard_le_bCard : pCard ≤ bCard := by
  obtain ⟨G, hG, hmk⟩ := exists_unbounded_card_eq
  rw [← hmk]
  by_contra h
  push Not at h
  exact hG (bounded_of_card_lt_pCard h)

end ConvexBoundingCardinal
