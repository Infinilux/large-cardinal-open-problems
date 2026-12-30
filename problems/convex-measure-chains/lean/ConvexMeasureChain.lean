/-
Formalization of `problems/convex-measure-chains/paper/ConvexMeasureChainCounterexample.md`
(MathOverflow 484175): a convex (exactly divisible) finitely additive probability
with no uncountable chain.

Scope: §1 (the counterexample: finite-support algebra `Alg` on
`X = {0,1}^((0,1)×ℕ)`, the independent Bernoulli product probability `μ`
restricted to it, strict positivity, finite additivity, exact divisibility)
and §2 (every inclusion chain in `Alg` is countable, via the Δ-system lemma,
proved here from scratch since Mathlib does not have it; hence no chain has
`μ`-image `[0,1]`).
§3 (countable order completeness gives the positive version) is NOT formalized.

As in the paper, `μ` is only needed on finite-support sets, where it is the
finite product sum over permitted patterns (`μOn`); independence of the chosen
support is proved by enlarging the support one coordinate at a time.
-/
import Mathlib.Order.Zorn
import Mathlib.Data.Set.Countable
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Basic.ENNReal.Real
import Mathlib.Algebra.BigOperators.Ring.Finset

open Set Classical
open scoped ENNReal

namespace ConvexMeasureChain

/-- Coordinates `I = (0,1) × ℕ`. -/
abbrev Coord := Set.Ioo (0 : ℝ) 1 × ℕ

/-- `X = {0,1}^I`. -/
abbrev X := Coord → Bool

/-- The bias of coordinate `i = (p, n)` is `p`. -/
def prob (i : Coord) : ℝ := i.1.1

lemma prob_pos (i : Coord) : 0 < prob i := i.1.2.1

lemma prob_lt_one (i : Coord) : prob i < 1 := i.1.2.2

/-- `A` is supported on the finite coordinate set `F`. -/
def SupportedOn (F : Finset Coord) (A : Set X) : Prop :=
  ∀ x y : X, (∀ i ∈ F, x i = y i) → (x ∈ A ↔ y ∈ A)

/-- `A` has finite support; these form the algebra `𝒜`. -/
abbrev Supported (A : Set X) : Prop := ∃ F : Finset Coord, SupportedOn F A

/-- The finite-support Boolean algebra. -/
def Alg : Set (Set X) := {A | Supported A}

lemma SupportedOn.mono {F G : Finset Coord} {A : Set X}
    (hFG : F ⊆ G) (h : SupportedOn F A) : SupportedOn G A :=
  fun x y hxy => h x y (fun i hi => hxy i (hFG hi))

lemma supported_empty : Supported (∅ : Set X) :=
  ⟨∅, fun x y _ => by simp⟩

lemma supported_univ : Supported (Set.univ : Set X) :=
  ⟨∅, fun x y _ => by simp⟩

lemma Supported.compl {A : Set X} (h : Supported A) : Supported Aᶜ := by
  obtain ⟨F, hF⟩ := h
  exact ⟨F, fun x y hxy => by simp [hF x y hxy]⟩

lemma Supported.union {A B : Set X} (hA : Supported A) (hB : Supported B) :
    Supported (A ∪ B) := by
  obtain ⟨F, hF⟩ := hA
  obtain ⟨G, hG⟩ := hB
  refine ⟨F ∪ G, fun x y hxy => ?_⟩
  have h1 := hF.mono Finset.subset_union_left x y hxy
  have h2 := hG.mono Finset.subset_union_right x y hxy
  simp [h1, h2]

lemma Supported.inter {A B : Set X} (hA : Supported A) (hB : Supported B) :
    Supported (A ∩ B) := by
  obtain ⟨F, hF⟩ := hA
  obtain ⟨G, hG⟩ := hB
  refine ⟨F ∪ G, fun x y hxy => ?_⟩
  have h1 := hF.mono Finset.subset_union_left x y hxy
  have h2 := hG.mono Finset.subset_union_right x y hxy
  simp [h1, h2]

/-- The coordinate cylinder `E_i = {x | x i = 1}`. -/
def E (i : Coord) : Set X := {x | x i = true}

lemma supported_E (i : Coord) : Supported (E i) := by
  refine ⟨{i}, fun x y hxy => ?_⟩
  have : x i = y i := hxy i (Finset.mem_singleton_self i)
  simp [E, this]

/-- Bernoulli weight of value `b` at coordinate `i`. -/
noncomputable def weight (i : Coord) (b : Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (if b then prob i else 1 - prob i)

lemma weight_pos (i : Coord) (b : Bool) : 0 < weight i b := by
  unfold weight
  apply ENNReal.ofReal_pos.mpr
  split
  · exact prob_pos i
  · linarith [prob_lt_one i]

lemma weight_add (i : Coord) : weight i true + weight i false = 1 := by
  unfold weight
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [← ENNReal.ofReal_add (prob_pos i).le (by linarith [prob_lt_one i])]
  simp

/-- Extend a pattern on `F` by `false` outside `F`. -/
noncomputable def extend (F : Finset Coord) (z : F → Bool) : Coord → Bool :=
  fun i => if h : i ∈ F then z ⟨i, h⟩ else false

lemma extend_apply_mem {F : Finset Coord} (z : F → Bool) {i : Coord} (hi : i ∈ F) :
    extend F z i = z ⟨i, hi⟩ := dif_pos hi

/-- Patterns on `F` permitted by `A`. -/
def Permitted (F : Finset Coord) (A : Set X) (z : F → Bool) : Prop :=
  ∃ x ∈ A, ∀ i : F, x i.1 = z i

/-- The product-probability of `A` computed from the support `F`:
sum of weights of permitted patterns. -/
noncomputable def μOn (F : Finset Coord) (A : Set X) : ℝ≥0∞ :=
  ∑ z : F → Bool,
    if Permitted F A z then ∏ i ∈ F, weight i (extend F z i) else 0

/-- Patterns on `insert a F` are a value at `a` together with a pattern on `F`. -/
noncomputable def patternInsertEquiv {a : Coord} {F : Finset Coord} (ha : a ∉ F) :
    (↥(insert a F) → Bool) ≃ Bool × (F → Bool) where
  toFun z := (z ⟨a, Finset.mem_insert_self a F⟩,
    fun i => z ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
  invFun p := fun i =>
    if h : i.1 = a then p.1
    else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
  left_inv z := by
    funext i
    by_cases h : i.1 = a
    · show (if h' : i.1 = a then z ⟨a, Finset.mem_insert_self a F⟩ else _) = z i
      rw [dif_pos h]
      congr 1
      exact Subtype.ext h.symm
    · show (if h' : i.1 = a then z ⟨a, Finset.mem_insert_self a F⟩
        else z ⟨i.1, Finset.mem_insert_of_mem
          ((Finset.mem_insert.mp i.2).resolve_left h)⟩) = z i
      rw [dif_neg h]
  right_inv p := by
    apply Prod.ext
    · show (if h : a = a then p.1 else _) = p.1
      rw [dif_pos rfl]
    · funext i
      have h : i.1 ≠ a := fun h => ha (h ▸ i.2)
      show (if h' : i.1 = a then p.1 else p.2 ⟨i.1, _⟩) = p.2 i
      rw [dif_neg h]

lemma sum_patterns_weight (F : Finset Coord) :
    ∑ z : F → Bool, ∏ i ∈ F, weight i (extend F z i) = 1 := by
  have h1 : ∀ z : F → Bool,
      (∏ i ∈ F, weight i (extend F z i)) = ∏ i : F, weight i.1 (z i) := by
    intro z
    rw [← Finset.prod_attach F (fun i => weight i (extend F z i))]
    apply Finset.prod_congr rfl
    intro i _
    rw [extend_apply_mem]
  rw [Finset.sum_congr rfl (fun z _ => h1 z), ← Fintype.prod_sum]
  apply Finset.prod_eq_one
  intro i _
  rw [Fintype.sum_bool]
  exact weight_add i.1

lemma μOn_le_one (F : Finset Coord) (A : Set X) : μOn F A ≤ 1 := by
  unfold μOn
  rw [← sum_patterns_weight F]
  apply Finset.sum_le_sum
  intro z _
  split
  · exact le_rfl
  · exact bot_le

/-- Enlarging the support by one fresh coordinate does not change `μOn`. -/
lemma μOn_insert {a : Coord} {F : Finset Coord} (ha : a ∉ F) {A : Set X}
    (hA : SupportedOn F A) : μOn (insert a F) A = μOn F A := by
  classical
  unfold μOn
  rw [← Equiv.sum_comp (patternInsertEquiv ha).symm
    (fun z : ↥(insert a F) → Bool =>
      if Permitted (insert a F) A z
      then ∏ i ∈ insert a F, weight i (extend (insert a F) z i) else 0),
    Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro z _
  -- Inner sum over the value `b` at `a`.
  have hperm : ∀ b : Bool,
      Permitted (insert a F) A ((patternInsertEquiv ha).symm (b, z)) ↔
        Permitted F A z := by
    intro b
    constructor
    · rintro ⟨x, hx, hxz⟩
      refine ⟨x, hx, fun i => ?_⟩
      have := hxz ⟨i.1, Finset.mem_insert_of_mem i.2⟩
      simpa [patternInsertEquiv, show i.1 ≠ a from fun h => ha (h ▸ i.2)] using this
    · rintro ⟨x, hx, hxz⟩
      -- Amalgamate: value `b` at `a`, pattern `z` on `F`, `x` elsewhere.
      set y : X := fun j => if j = a then b else x j with hy
      have hyA : y ∈ A := by
        apply (hA x y _).mp hx
        intro i hi
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        simp [hy, hia]
      refine ⟨y, hyA, fun i => ?_⟩
      by_cases hia : i.1 = a
      · simp [hy, hia, patternInsertEquiv]
      · have hiF : i.1 ∈ F := by
          rcases Finset.mem_insert.mp i.2 with h | h
          · exact absurd h hia
          · exact h
        have := hxz ⟨i.1, hiF⟩
        simp [hy, hia, patternInsertEquiv, this]
  have hweight : ∀ b : Bool,
      (∏ i ∈ insert a F,
          weight i (extend (insert a F) ((patternInsertEquiv ha).symm (b, z)) i)) =
        weight a b * ∏ i ∈ F, weight i (extend F z i) := by
    intro b
    rw [Finset.prod_insert ha]
    congr 1
    · congr 1
      rw [extend_apply_mem _ (Finset.mem_insert_self a F)]
      simp [patternInsertEquiv]
    · apply Finset.prod_congr rfl
      intro i hi
      congr 1
      rw [extend_apply_mem _ (Finset.mem_insert_of_mem hi), extend_apply_mem _ hi]
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      simp [patternInsertEquiv, hia]
  by_cases hz : Permitted F A z
  · calc (∑ b : Bool, if Permitted (insert a F) A
            ((patternInsertEquiv ha).symm (b, z))
          then ∏ i ∈ insert a F,
            weight i (extend (insert a F) ((patternInsertEquiv ha).symm (b, z)) i)
          else 0)
        = ∑ b : Bool, weight a b * ∏ i ∈ F, weight i (extend F z i) :=
          Finset.sum_congr rfl fun b _ => by
            rw [if_pos ((hperm b).mpr hz), hweight b]
      _ = (∑ b : Bool, weight a b) * ∏ i ∈ F, weight i (extend F z i) := by
          rw [Finset.sum_mul]
      _ = ∏ i ∈ F, weight i (extend F z i) := by
          have hsum : (∑ b : Bool, weight a b) = 1 := by
            rw [Fintype.sum_bool]
            exact weight_add a
          rw [hsum, one_mul]
      _ = if Permitted F A z then ∏ i ∈ F, weight i (extend F z i) else 0 :=
          (if_pos hz).symm
  · rw [if_neg hz]
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg (fun h => hz ((hperm b).mp h))]

/-- `μOn` is independent of the chosen support. -/
lemma μOn_eq_of_subset {F G : Finset Coord} (hFG : F ⊆ G) {A : Set X}
    (hA : SupportedOn F A) : μOn G A = μOn F A := by
  have key : ∀ H : Finset Coord, Disjoint F H → μOn (F ∪ H) A = μOn F A := by
    intro H
    induction H using Finset.induction with
    | empty => intro _; simp
    | insert a H ha ih =>
      intro hdisj
      have haF : a ∉ F := fun h =>
        Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self a H)
      have hdisj' : Disjoint F H :=
        hdisj.mono_right (Finset.subset_insert a H)
      have hunion : F ∪ insert a H = insert a (F ∪ H) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      rw [hunion,
        μOn_insert (by simp [haF, ha]) (hA.mono Finset.subset_union_left),
        ih hdisj']
  have hG : G = F ∪ (G \ F) := (Finset.union_sdiff_of_subset hFG).symm
  rw [hG]
  exact key (G \ F) Finset.disjoint_sdiff

/-- The product probability `μ`, defined on supported sets via any support
(and `0` elsewhere, which never occurs in the statements). -/
noncomputable def μ (A : Set X) : ℝ :=
  if h : Supported A then (μOn (Classical.choose h) A).toReal else 0

lemma μ_eq_μOn {F : Finset Coord} {A : Set X} (hA : SupportedOn F A) :
    μ A = (μOn F A).toReal := by
  show (if h : Supported A then (μOn (Classical.choose h) A).toReal else 0) =
    (μOn F A).toReal
  rw [dif_pos (⟨F, hA⟩ : Supported A)]
  congr 1
  have hchoose : SupportedOn (Classical.choose (⟨F, hA⟩ : Supported A)) A :=
    Classical.choose_spec (⟨F, hA⟩ : Supported A)
  calc μOn (Classical.choose (⟨F, hA⟩ : Supported A)) A
      = μOn (Classical.choose (⟨F, hA⟩ : Supported A) ∪ F) A :=
        (μOn_eq_of_subset Finset.subset_union_left hchoose).symm
    _ = μOn F A := μOn_eq_of_subset Finset.subset_union_right hA

lemma μ_empty : μ (∅ : Set X) = 0 := by
  rw [μ_eq_μOn (F := ∅) (fun x y _ => by simp)]
  simp [μOn, Permitted]

lemma μ_univ : μ (Set.univ : Set X) = 1 := by
  rw [μ_eq_μOn (F := ∅) (fun x y _ => by simp)]
  have hperm : ∀ z : (∅ : Finset Coord) → Bool, Permitted ∅ Set.univ z :=
    fun z => ⟨fun _ => false, Set.mem_univ _, fun i => (Finset.notMem_empty i.1 i.2).elim⟩
  simp [μOn, hperm]

lemma μ_nonneg (A : Set X) : 0 ≤ μ A := by
  unfold μ
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

lemma μ_le_one {A : Set X} (hA : Supported A) : μ A ≤ 1 := by
  obtain ⟨F, hF⟩ := hA
  rw [μ_eq_μOn hF]
  have h := ENNReal.toReal_mono ENNReal.one_ne_top (μOn_le_one F A)
  simpa using h

/-- Finite additivity of `μ` on the algebra. -/
lemma μ_union {A B : Set X} (hA : Supported A) (hB : Supported B)
    (hd : Disjoint A B) : μ (A ∪ B) = μ A + μ B := by
  obtain ⟨F, hF⟩ := hA
  obtain ⟨G, hG⟩ := hB
  set H := F ∪ G with hH
  have hAH : SupportedOn H A := hF.mono Finset.subset_union_left
  have hBH : SupportedOn H B := hG.mono Finset.subset_union_right
  have hABH : SupportedOn H (A ∪ B) := fun x y hxy => by
    have h1 := hAH x y hxy
    have h2 := hBH x y hxy
    simp [h1, h2]
  rw [μ_eq_μOn hABH, μ_eq_μOn hAH, μ_eq_μOn hBH,
    ← ENNReal.toReal_add
      (ne_top_of_le_ne_top ENNReal.one_ne_top (μOn_le_one H A))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (μOn_le_one H B))]
  congr 1
  unfold μOn
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  have hpermUnion : Permitted H (A ∪ B) z ↔ Permitted H A z ∨ Permitted H B z := by
    constructor
    · rintro ⟨x, hx, hxz⟩
      rcases hx with hx | hx
      · exact Or.inl ⟨x, hx, hxz⟩
      · exact Or.inr ⟨x, hx, hxz⟩
    · rintro (⟨x, hx, hxz⟩ | ⟨x, hx, hxz⟩)
      · exact ⟨x, Or.inl hx, hxz⟩
      · exact ⟨x, Or.inr hx, hxz⟩
  by_cases hAz : Permitted H A z <;> by_cases hBz : Permitted H B z
  · exfalso
    obtain ⟨x, hxA, hxz⟩ := hAz
    obtain ⟨y, hyB, hyz⟩ := hBz
    have hagree : ∀ i ∈ H, y i = x i := fun i hi => by
      rw [hyz ⟨i, hi⟩, hxz ⟨i, hi⟩]
    have hxB : x ∈ B := (hBH y x hagree).mp hyB
    exact Set.disjoint_left.mp hd hxA hxB
  · rw [if_pos (hpermUnion.mpr (Or.inl hAz)), if_pos hAz, if_neg hBz, add_zero]
  · rw [if_pos (hpermUnion.mpr (Or.inr hBz)), if_neg hAz, if_pos hBz, zero_add]
  · rw [if_neg (fun h => (hpermUnion.mp h).elim hAz hBz), if_neg hAz, if_neg hBz,
      add_zero]

/-- Strict positivity of `μ` on nonempty algebra members. -/
lemma μ_pos {A : Set X} (hA : Supported A) (hne : A.Nonempty) : 0 < μ A := by
  obtain ⟨F, hF⟩ := hA
  obtain ⟨x, hx⟩ := hne
  rw [μ_eq_μOn hF]
  apply ENNReal.toReal_pos _ (ne_top_of_le_ne_top ENNReal.one_ne_top (μOn_le_one F A))
  -- The pattern of `x` contributes a positive term.
  set z : F → Bool := fun i => x i.1 with hz
  have hperm : Permitted F A z := ⟨x, hx, fun i => rfl⟩
  have hterm : (0 : ℝ≥0∞) <
      if Permitted F A z then ∏ i ∈ F, weight i (extend F z i) else 0 := by
    rw [if_pos hperm]
    rw [pos_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr
      (fun i _ => ne_of_gt (weight_pos i (extend F z i)))
  have hle : (if Permitted F A z then ∏ i ∈ F, weight i (extend F z i) else 0) ≤
      μOn F A := by
    unfold μOn
    exact Finset.single_le_sum
      (f := fun z : F → Bool =>
        if Permitted F A z then ∏ i ∈ F, weight i (extend F z i) else 0)
      (fun z _ => by exact bot_le) (Finset.mem_univ z)
  exact ne_of_gt (lt_of_lt_of_le hterm hle)

/-- Exact divisibility: every `A ∈ 𝒜` has a subset in `𝒜` of measure `r μ A`,
for every `r ∈ [0,1]`. -/
theorem exists_subset_μ_eq {A : Set X} (hA : Supported A) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ B, Supported B ∧ B ⊆ A ∧ μ B = r * μ A := by
  rcases eq_or_lt_of_le hr0 with rfl | hr0'
  · exact ⟨∅, supported_empty, Set.empty_subset A, by simp [μ_empty]⟩
  rcases eq_or_lt_of_le hr1 with rfl | hr1'
  · exact ⟨A, hA, Set.Subset.rfl, by simp⟩
  obtain ⟨F, hF⟩ := hA
  -- Fresh coordinate `i = (r, n)` outside `F`.
  obtain ⟨n, hn⟩ := (F.image Prod.snd).exists_notMem
  set i : Coord := (⟨r, hr0', hr1'⟩, n) with hi
  have hiF : i ∉ F := fun h => hn (Finset.mem_image.mpr ⟨i, h, rfl⟩)
  refine ⟨A ∩ E i, Supported.inter ⟨F, hF⟩ (supported_E i), Set.inter_subset_left, ?_⟩
  have hBsupp : SupportedOn (insert i F) (A ∩ E i) := by
    intro x y hxy
    have h1 := (hF.mono (Finset.subset_insert i F)) x y hxy
    have h2 : x i = y i := hxy i (Finset.mem_insert_self i F)
    simp [E, h1, h2]
  rw [μ_eq_μOn hBsupp, μ_eq_μOn hF]
  have hμOn : μOn (insert i F) (A ∩ E i) = ENNReal.ofReal r * μOn F A := by
    classical
    unfold μOn
    rw [← Equiv.sum_comp (patternInsertEquiv hiF).symm
      (fun z : ↥(insert i F) → Bool =>
        if Permitted (insert i F) (A ∩ E i) z
        then ∏ j ∈ insert i F, weight j (extend (insert i F) z j) else 0),
      Fintype.sum_prod_type_right, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    have hperm : ∀ b : Bool,
        Permitted (insert i F) (A ∩ E i) ((patternInsertEquiv hiF).symm (b, z)) ↔
          Permitted F A z ∧ b = true := by
      intro b
      constructor
      · rintro ⟨x, ⟨hxA, hxE⟩, hxz⟩
        constructor
        · refine ⟨x, hxA, fun j => ?_⟩
          have := hxz ⟨j.1, Finset.mem_insert_of_mem j.2⟩
          simpa [patternInsertEquiv, show j.1 ≠ i from fun h => hiF (h ▸ j.2)] using this
        · have hxi : x i = b := by
            have := hxz ⟨i, Finset.mem_insert_self i F⟩
            simpa [patternInsertEquiv] using this
          rw [← hxi]
          exact hxE
      · rintro ⟨⟨x, hxA, hxz⟩, rfl⟩
        set y : X := fun j => if j = i then true else x j with hy
        have hyA : y ∈ A := by
          apply (hF x y _).mp hxA
          intro j hj
          have hji : j ≠ i := fun h => hiF (h ▸ hj)
          simp [hy, hji]
        refine ⟨y, ⟨hyA, by simp [E, hy]⟩, fun j => ?_⟩
        by_cases hji : j.1 = i
        · simp [hy, hji, patternInsertEquiv]
        · have hjF : j.1 ∈ F := by
            rcases Finset.mem_insert.mp j.2 with h | h
            · exact absurd h hji
            · exact h
          have := hxz ⟨j.1, hjF⟩
          simp [hy, hji, patternInsertEquiv, this]
    have hweight : ∀ b : Bool,
        (∏ j ∈ insert i F,
            weight j (extend (insert i F) ((patternInsertEquiv hiF).symm (b, z)) j)) =
          weight i b * ∏ j ∈ F, weight j (extend F z j) := by
      intro b
      rw [Finset.prod_insert hiF]
      congr 1
      · congr 1
        rw [extend_apply_mem _ (Finset.mem_insert_self i F)]
        simp [patternInsertEquiv]
      · apply Finset.prod_congr rfl
        intro j hj
        congr 1
        rw [extend_apply_mem _ (Finset.mem_insert_of_mem hj), extend_apply_mem _ hj]
        have hji : j ≠ i := fun h => hiF (h ▸ hj)
        simp [patternInsertEquiv, hji]
    by_cases hz : Permitted F A z
    · rw [if_pos hz, Fintype.sum_bool]
      have hfalse : (if Permitted (insert i F) (A ∩ E i)
            ((patternInsertEquiv hiF).symm (false, z))
          then ∏ j ∈ insert i F,
            weight j (extend (insert i F) ((patternInsertEquiv hiF).symm (false, z)) j)
          else 0) = 0 :=
        if_neg (fun h => Bool.false_ne_true ((hperm false).mp h).2)
      have htrue : (if Permitted (insert i F) (A ∩ E i)
            ((patternInsertEquiv hiF).symm (true, z))
          then ∏ j ∈ insert i F,
            weight j (extend (insert i F) ((patternInsertEquiv hiF).symm (true, z)) j)
          else 0) =
          ENNReal.ofReal r * ∏ j ∈ F, weight j (extend F z j) := by
        rw [if_pos ((hperm true).mpr ⟨hz, rfl⟩), hweight true]
        congr 1
      rw [hfalse, htrue, add_zero]
    · rw [if_neg hz, mul_zero]
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg (fun h => hz ((hperm b).mp h).1)]
  rw [hμOn, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr0]

/-! ## The Δ-system lemma -/

/-- Finite Δ-system lemma, uncountable form: an uncountable family of
`k`-element finsets has an uncountable Δ-subfamily. -/
lemma exists_uncountable_delta : ∀ (k : ℕ) (ℱ : Set (Finset Coord)),
    (∀ F ∈ ℱ, F.card = k) → ¬ ℱ.Countable →
    ∃ ℱ' ⊆ ℱ, ¬ ℱ'.Countable ∧
      ∃ R : Finset Coord, ∀ F ∈ ℱ', ∀ G ∈ ℱ', F ≠ G → F ∩ G = R := by
  intro k
  induction k with
  | zero =>
      intro ℱ hk hℱ
      refine ⟨ℱ, Set.Subset.rfl, hℱ, ∅, fun F hF G hG hne => ?_⟩
      exfalso
      apply hne
      have hF0 : F = ∅ := Finset.card_eq_zero.mp (hk F hF)
      have hG0 : G = ∅ := Finset.card_eq_zero.mp (hk G hG)
      rw [hF0, hG0]
  | succ k ih =>
      intro ℱ hk hℱ
      by_cases hcase : ∃ a : Coord, ¬ {F ∈ ℱ | a ∈ F}.Countable
      · -- Some point lies in uncountably many members: strip it and induct.
        obtain ⟨a, ha⟩ := hcase
        set ℱ₁ : Set (Finset Coord) := (· \ {a}) '' {F ∈ ℱ | a ∈ F} with hℱ₁
        have hℱ₁card : ∀ F ∈ ℱ₁, F.card = k := by
          rintro F ⟨G, ⟨hGℱ, haG⟩, rfl⟩
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr haG),
            hk G hGℱ, Finset.card_singleton]
          omega
        have hℱ₁unc : ¬ ℱ₁.Countable := by
          intro hcount
          apply ha
          apply Set.countable_of_injective_of_countable_image _ hcount
          intro F hF G hG hFG
          -- `F \ {a} = G \ {a}` and `a ∈ F ∩ G` give `F = G`.
          ext i
          by_cases hi : i = a
          · subst hi
            simp [hF.2, hG.2]
          · have := congrArg (i ∈ ·) hFG
            simp only [Finset.mem_sdiff, Finset.mem_singleton, hi, not_false_eq_true,
              and_true] at this
            exact Iff.of_eq this
        obtain ⟨ℱ₁', hℱ₁'sub, hℱ₁'unc, R', hR'⟩ := ih ℱ₁ hℱ₁card hℱ₁unc
        refine ⟨{F ∈ ℱ | a ∈ F ∧ F \ {a} ∈ ℱ₁'}, ?_, ?_, insert a R', ?_⟩
        · intro F hF
          exact hF.1
        · intro hcount
          apply hℱ₁'unc
          have himage : (· \ {a}) '' {F ∈ ℱ | a ∈ F ∧ F \ {a} ∈ ℱ₁'} = ℱ₁' := by
            apply Set.Subset.antisymm
            · rintro F ⟨G, ⟨-, -, hG⟩, rfl⟩
              exact hG
            · intro F hF
              obtain ⟨G, ⟨hGℱ, haG⟩, hGF⟩ := hℱ₁'sub hF
              exact ⟨G, ⟨hGℱ, haG, by show (fun x => x \ {a}) G ∈ ℱ₁'; rw [hGF]; exact hF⟩, hGF⟩
          rw [← himage]
          exact hcount.image _
        · intro F hF G hG hne
          have hFG : F \ {a} ≠ G \ {a} := by
            intro h
            apply hne
            ext i
            by_cases hi : i = a
            · subst hi
              simp [hF.2.1, hG.2.1]
            · have := congrArg (i ∈ ·) h
              simp only [Finset.mem_sdiff, Finset.mem_singleton, hi,
                not_false_eq_true, and_true] at this
              exact Iff.of_eq this
          have hR := hR' _ hF.2.2 _ hG.2.2 hFG
          ext i
          by_cases hi : i = a
          · subst hi
            simp [hF.2.1, hG.2.1]
          · have hmem : i ∈ (F \ {a}) ∩ (G \ {a}) ↔ i ∈ R' := by rw [hR]
            simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton,
              hi, not_false_eq_true, and_true, Finset.mem_insert, hi,
              false_or] at hmem ⊢
            exact hmem
      · -- Every point lies in only countably many members: a maximal pairwise
        -- disjoint subfamily is uncountable (root `∅`).
        push_neg at hcase
        obtain ⟨ℋ, hℋmax⟩ := zorn_subset
          {ℋ : Set (Finset Coord) | ℋ ⊆ ℱ ∧ ℋ.PairwiseDisjoint id} (by
            intro c hc hchain
            refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
            · intro F hF
              obtain ⟨s, hs, hFs⟩ := Set.mem_sUnion.mp hF
              exact (hc hs).1 hFs
            · intro F hF G hG hne
              obtain ⟨s, hs, hFs⟩ := Set.mem_sUnion.mp hF
              obtain ⟨t, ht, hGt⟩ := Set.mem_sUnion.mp hG
              rcases hchain.total hs ht with hst | hts
              · exact (hc ht).2 (hst hFs) hGt hne
              · exact (hc hs).2 hFs (hts hGt) hne)
        obtain ⟨hℋsub, hℋdisj⟩ := hℋmax.prop
        refine ⟨ℋ, hℋsub, ?_, ∅, fun F hF G hG hne => ?_⟩
        · intro hℋcount
          apply hℱ
          -- Every member of `ℱ` meets some member of `ℋ` (maximality),
          -- so `ℱ` is covered by countably many countable fibers.
          have hcover : ℱ ⊆ ⋃ a ∈ ⋃ F ∈ ℋ, (F : Set Coord), {G ∈ ℱ | a ∈ G} := by
            intro G hG
            by_cases hGℋ : G ∈ ℋ
            · have hGne : G.Nonempty := by
                rw [← Finset.card_pos, hk G hG]
                omega
              obtain ⟨a, haG⟩ := hGne
              exact Set.mem_biUnion (Set.mem_biUnion hGℋ haG) ⟨hG, haG⟩
            · -- Otherwise `insert G ℋ` would still be pairwise disjoint.
              have hnot : ¬ (insert G ℋ).PairwiseDisjoint id := by
                intro hdisj
                have hmem : insert G ℋ ∈
                    {ℋ : Set (Finset Coord) | ℋ ⊆ ℱ ∧ ℋ.PairwiseDisjoint id} :=
                  ⟨Set.insert_subset hG hℋsub, hdisj⟩
                have hle : insert G ℋ ⊆ ℋ := hℋmax.2 hmem (Set.subset_insert G ℋ)
                exact hGℋ (hle (Set.mem_insert G ℋ))
              rw [Set.pairwiseDisjoint_insert_of_notMem hGℋ] at hnot
              -- `hnot` says some `F ∈ ℋ` is not disjoint from `G`.
              obtain ⟨F, hFℋ, hFdisj⟩ : ∃ F ∈ ℋ, ¬ Disjoint G F := by
                by_contra hcon
                push_neg at hcon
                exact hnot ⟨hℋdisj, hcon⟩
              obtain ⟨a, haG, haF⟩ : ∃ a, a ∈ G ∧ a ∈ F := by
                by_contra hcon
                push_neg at hcon
                exact hFdisj (Finset.disjoint_left.mpr hcon)
              exact Set.mem_biUnion (Set.mem_biUnion hFℋ haF) ⟨hG, haG⟩
          apply Set.Countable.mono hcover
          refine Set.Countable.biUnion ?_ (fun a _ => hcase a)
          exact hℋcount.biUnion fun F _ => Finset.countable_toSet F
        · have hdisj : Disjoint F G := hℋdisj hF hG hne
          exact Finset.disjoint_iff_inter_eq_empty.mp hdisj

/-! ## Every chain is countable -/

/-- Sets supported on a fixed finite `F` form a countable family:
each is determined by its truth table on `F`. -/
lemma countable_supportedOn (F : Finset Coord) :
    {A : Set X | SupportedOn F A}.Countable := by
  apply Set.countable_of_injective_of_countable_image
    (f := fun A => {z : F → Bool | Permitted F A z})
  · intro A hA B hB hAB
    ext x
    have key : ∀ (S : Set X), SupportedOn F S →
        (x ∈ S ↔ Permitted F S (fun i : F => x i.1)) := by
      intro S hS
      constructor
      · intro hx
        exact ⟨x, hx, fun i => rfl⟩
      · rintro ⟨y, hy, hyx⟩
        exact (hS y x (fun i hi => hyx ⟨i, hi⟩)).mp hy
    rw [key A hA, key B hB]
    have : Permitted F A (fun i : F => x i.1) ↔
        Permitted F B (fun i : F => x i.1) := by
      exact Iff.of_eq (congrArg
        (fun S : Set (F → Bool) => (fun i : F => x i.1) ∈ S) hAB)
    exact this
  · exact (Set.toFinite _).countable

/-- §2: every inclusion chain in the algebra is countable. -/
theorem chain_countable {C : Set (Set X)} (hC : C ⊆ Alg)
    (hchain : IsChain (· ⊆ ·) C) : C.Countable := by
  classical
  by_contra hCunc
  -- Choose a finite support for every member of `C`.
  have hchoice : ∀ A : Set X, ∃ F : Finset Coord, A ∈ C → SupportedOn F A := by
    intro A
    by_cases hA : A ∈ C
    · obtain ⟨F, hF⟩ := hC hA
      exact ⟨F, fun _ => hF⟩
    · exact ⟨∅, fun h => absurd h hA⟩
  choose supp hsupp using hchoice
  -- Some support size `k` occurs uncountably often.
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ¬ {A ∈ C | (supp A).card = k}.Countable := by
    by_contra hcon
    push_neg at hcon
    apply hCunc
    apply Set.Countable.mono _ (Set.countable_iUnion hcon)
    intro A hA
    exact Set.mem_iUnion.mpr ⟨(supp A).card, hA, rfl⟩
  set C₁ : Set (Set X) := {A ∈ C | (supp A).card = k} with hC₁
  -- The supports occurring in `C₁` form an uncountable family
  -- (each fiber is countable, being supported on a fixed finset).
  have hsupp_unc : ¬ (supp '' C₁).Countable := by
    intro hcount
    apply hk
    apply Set.Countable.mono _ (hcount.biUnion
      (t := fun F _ => {A ∈ C₁ | supp A = F}) (fun F _ =>
      Set.Countable.mono (fun A hA => by
        have h1 : A ∈ C₁ := hA.1
        have h2 : supp A = F := hA.2
        show SupportedOn F A
        rw [← h2]
        exact hsupp A h1.1) (countable_supportedOn F)))
    intro A hA
    exact Set.mem_biUnion ⟨A, hA, rfl⟩ ⟨hA, rfl⟩
  obtain ⟨ℱ', hℱ'sub, hℱ'unc, R, hR⟩ := exists_uncountable_delta k (supp '' C₁)
    (by rintro F ⟨A, hA, rfl⟩; exact hA.2) hsupp_unc
  set C₂ : Set (Set X) := {A ∈ C₁ | supp A ∈ ℱ'} with hC₂
  have hC₂unc : ¬ C₂.Countable := by
    intro hcount
    apply hℱ'unc
    have himage : supp '' C₂ = ℱ' := by
      apply Set.Subset.antisymm
      · rintro F ⟨A, hA, rfl⟩
        exact hA.2
      · intro F hF
        obtain ⟨A, hA, hAF⟩ := hℱ'sub hF
        exact ⟨A, ⟨hA, hAF ▸ hF⟩, hAF⟩
    rw [← himage]
    exact hcount.image supp
  -- The root `R` lies in every support from `C₂`; petals have common size `m`.
  have hRsub : ∀ A ∈ C₂, R ⊆ supp A := by
    intro A hA
    obtain ⟨G, hGℱ', hGne⟩ : ∃ G ∈ ℱ', G ≠ supp A := by
      by_contra hcon
      push_neg at hcon
      apply hℱ'unc
      apply Set.Countable.mono _ (Set.countable_singleton (supp A))
      intro G hG
      rw [hcon G hG]
      exact rfl
    rw [← hR _ hA.2 _ hGℱ' (Ne.symm hGne)]
    exact Finset.inter_subset_left
  set m : ℕ := k - R.card with hm
  have hpetal : ∀ A ∈ C₂, (supp A \ R).card = m := by
    intro A hA
    rw [Finset.card_sdiff_of_subset (hRsub A hA), hA.1.2]
  -- Enumerate each petal (choice depends only on the support).
  have henum : ∀ F : Finset Coord, ∃ e : Fin m → Coord,
      F ∈ ℱ' → Function.Injective e ∧ Set.range e = ↑(F \ R) := by
    intro F
    by_cases hF : F ∈ ℱ'
    · have hcard : (F \ R).card = m := by
        obtain ⟨A, hA, hAF⟩ := hℱ'sub hF
        rw [← hAF]
        exact hpetal A ⟨hA, hAF ▸ hF⟩
      obtain ⟨e⟩ : Nonempty (Fin m ≃ ↥(F \ R)) :=
        ⟨(Finset.equivFinOfCardEq hcard).symm⟩
      refine ⟨fun j => (e j).1, fun _ => ⟨?_, ?_⟩⟩
      · exact Subtype.val_injective.comp e.injective
      · ext i
        constructor
        · rintro ⟨j, rfl⟩
          exact (e j).2
        · intro hi
          obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
          exact ⟨j, congrArg Subtype.val hj⟩
    · exact ⟨fun _ => (⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩, 0), fun h => absurd h hF⟩
  choose enum henuminj henumrange using henum
  -- Truth table of `A ∈ C₂` over root coordinates and enumerated petal.
  set table : Set X → Set ((R → Bool) × (Fin m → Bool)) := fun A =>
    {(u, v) | ∃ x ∈ A, (∀ i : R, x i.1 = u i) ∧ ∀ j, x (enum (supp A) j) = v j}
    with htable
  have hchar : ∀ A ∈ C₂, ∀ x : X,
      x ∈ A ↔ ((fun i : R => x i.1), (fun j => x (enum (supp A) j))) ∈ table A := by
    intro A hA x
    constructor
    · intro hx
      exact ⟨x, hx, fun i => rfl, fun j => rfl⟩
    · rintro ⟨y, hy, hu, hv⟩
      apply (hsupp A hA.1.1 y x _).mp hy
      intro i hi
      by_cases hiR : i ∈ R
      · exact hu ⟨i, hiR⟩
      · have hi' : i ∈ supp A \ R := Finset.mem_sdiff.mpr ⟨hi, hiR⟩
        have hi'' : i ∈ Set.range (enum (supp A)) := by
          rw [henumrange (supp A) hA.2]
          exact hi'
        obtain ⟨j, hj⟩ := hi''
        rw [← hj]
        exact hv j
  -- Two distinct members share a truth table (finite pigeonhole).
  obtain ⟨A, hA, B, hB, hAB, htableAB⟩ :=
    (Set.Infinite.exists_ne_map_eq_of_mapsTo
      (s := C₂) (t := Set.univ) (f := table)
      (fun hfin => hC₂unc hfin.countable)
      (fun A _ => Set.mem_univ _)
      (Set.toFinite _))
  -- Their supports differ (else the tables would force `A = B`),
  -- so the petals are disjoint.
  have hsuppne : supp A ≠ supp B := by
    intro h
    apply hAB
    ext x
    rw [hchar A hA x, hchar B hB x, htableAB, h]
  have hdisjpetal : ∀ i, i ∈ supp A \ R → i ∉ supp B \ R := by
    intro i hiA hiB
    have hiR : i ∈ R := by
      rw [← hR _ hA.2 _ hB.2 hsuppne]
      exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hiA).1,
        (Finset.mem_sdiff.mp hiB).1⟩
    exact (Finset.mem_sdiff.mp hiA).2 hiR
  -- The involution swapping the two petals and fixing everything else.
  classical
  have hexA : ∀ i ∈ supp A \ R, ∃ j, enum (supp A) j = i := by
    intro i hi
    have : i ∈ Set.range (enum (supp A)) := by
      rw [henumrange (supp A) hA.2]
      exact hi
    exact this
  have hexB : ∀ i ∈ supp B \ R, ∃ j, enum (supp B) j = i := by
    intro i hi
    have : i ∈ Set.range (enum (supp B)) := by
      rw [henumrange (supp B) hB.2]
      exact hi
    exact this
  choose invA hinvA using hexA
  choose invB hinvB using hexB
  set τ : Coord → Coord := fun i =>
    if h : i ∈ supp A \ R then enum (supp B) (invA i h)
    else if h : i ∈ supp B \ R then enum (supp A) (invB i h)
    else i with hτ
  have hmemA : ∀ j, enum (supp A) j ∈ supp A \ R := by
    intro j
    have : enum (supp A) j ∈ Set.range (enum (supp A)) := ⟨j, rfl⟩
    rw [henumrange (supp A) hA.2] at this
    exact this
  have hmemB : ∀ j, enum (supp B) j ∈ supp B \ R := by
    intro j
    have : enum (supp B) j ∈ Set.range (enum (supp B)) := ⟨j, rfl⟩
    rw [henumrange (supp B) hB.2] at this
    exact this
  have hτA : ∀ j, τ (enum (supp A) j) = enum (supp B) j := by
    intro j
    simp only [hτ, dif_pos (hmemA j)]
    congr 1
    exact henuminj (supp A) hA.2 (hinvA _ (hmemA j))
  have hτB : ∀ j, τ (enum (supp B) j) = enum (supp A) j := by
    intro j
    have hnot : enum (supp B) j ∉ supp A \ R :=
      fun h => hdisjpetal _ h (hmemB j)
    simp only [hτ, dif_neg hnot, dif_pos (hmemB j)]
    congr 1
    exact henuminj (supp B) hB.2 (hinvB _ (hmemB j))
  have hτR : ∀ i ∈ R, τ i = i := by
    intro i hi
    have h1 : i ∉ supp A \ R := fun h => (Finset.mem_sdiff.mp h).2 hi
    have h2 : i ∉ supp B \ R := fun h => (Finset.mem_sdiff.mp h).2 hi
    simp only [hτ, dif_neg h1, dif_neg h2]
  -- Swapping coordinates by `τ` exchanges `A` and `B`.
  have hswapB : ∀ x : X, x ∈ B ↔ x ∘ τ ∈ A := by
    intro x
    rw [hchar B hB x, hchar A hA (x ∘ τ), htableAB]
    have hpair : ((fun i : R => x i.1), (fun j => x (enum (supp B) j))) =
        ((fun i : R => (x ∘ τ) i.1), (fun j => (x ∘ τ) (enum (supp A) j))) := by
      apply Prod.ext
      · funext i
        simp [Function.comp_apply, hτR i.1 i.2]
      · funext j
        simp [Function.comp_apply, hτA j]
    rw [hpair]
  have hswapA : ∀ x : X, x ∈ A ↔ x ∘ τ ∈ B := by
    intro x
    rw [hchar A hA x, hchar B hB (x ∘ τ), ← htableAB]
    have hpair : ((fun i : R => x i.1), (fun j => x (enum (supp A) j))) =
        ((fun i : R => (x ∘ τ) i.1), (fun j => (x ∘ τ) (enum (supp B) j))) := by
      apply Prod.ext
      · funext i
        simp [Function.comp_apply, hτR i.1 i.2]
      · funext j
        simp [Function.comp_apply, hτB j]
    rw [hpair]
  -- But `A, B` lie in a chain, so they must be equal: contradiction.
  rcases hchain.total hA.1.1 hB.1.1 with hABsub | hBAsub
  · apply hAB
    apply Set.Subset.antisymm hABsub
    intro y hy
    have h1 : y ∘ τ ∈ A := (hswapB y).mp hy
    have h2 : y ∘ τ ∈ B := hABsub h1
    exact (hswapA y).mpr h2
  · apply hAB
    apply Set.Subset.antisymm _ hBAsub
    intro y hy
    have h1 : y ∘ τ ∈ B := (hswapA y).mp hy
    have h2 : y ∘ τ ∈ A := hBAsub h1
    exact (hswapB y).mpr h2

/-- In particular, no chain in `𝒜` has `μ`-image `[0,1]`. -/
theorem chain_μ_image_ne_Icc {C : Set (Set X)} (hC : C ⊆ Alg)
    (hchain : IsChain (· ⊆ ·) C) : μ '' C ≠ Set.Icc 0 1 := by
  intro h
  have hcount : (μ '' C).Countable := (chain_countable hC hchain).image μ
  rw [h] at hcount
  rw [Cardinal.Real.Icc_countable_iff] at hcount
  norm_num at hcount

/-- The counterexample packaged: a Boolean algebra of subsets of `X`
(closed under complement and union, containing `∅` and `X`) with a strictly
positive, finitely additive probability `μ` satisfying exact divisibility,
yet every inclusion chain in the algebra is countable. -/
theorem counterexample :
    (∅ : Set X) ∈ Alg ∧ (Set.univ : Set X) ∈ Alg ∧
    (∀ A ∈ Alg, Aᶜ ∈ Alg) ∧ (∀ A ∈ Alg, ∀ B ∈ Alg, A ∪ B ∈ Alg) ∧
    μ ∅ = 0 ∧ μ Set.univ = 1 ∧
    (∀ A ∈ Alg, A.Nonempty → 0 < μ A) ∧
    (∀ A ∈ Alg, ∀ B ∈ Alg, Disjoint A B → μ (A ∪ B) = μ A + μ B) ∧
    (∀ A ∈ Alg, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      ∃ B ∈ Alg, B ⊆ A ∧ μ B = r * μ A) ∧
    (∀ C : Set (Set X), C ⊆ Alg → IsChain (· ⊆ ·) C → C.Countable) ∧
    (∀ C : Set (Set X), C ⊆ Alg → IsChain (· ⊆ ·) C → μ '' C ≠ Set.Icc 0 1) := by
  refine ⟨supported_empty, supported_univ, fun A hA => hA.compl,
    fun A hA B hB => hA.union hB, μ_empty, μ_univ,
    fun A hA => μ_pos hA, fun A hA B hB hd => μ_union hA hB hd,
    fun A hA r hr0 hr1 => ?_, fun C hC hc => chain_countable hC hc,
    fun C hC hc => chain_μ_image_ne_Icc hC hc⟩
  obtain ⟨B, hB, hBA, hμ⟩ := exists_subset_μ_eq hA hr0 hr1
  exact ⟨B, hB, hBA, hμ⟩

end ConvexMeasureChain
