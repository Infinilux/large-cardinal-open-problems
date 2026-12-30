/-
Formalization of §§1–3 (the elementary parts) of
`problems/maximal-hereditary-local-compactness/paper/MaximalHereditaryLocalCompactness.md`
in Infinilux/xiaoti-kuangzuo: "A finite-obstruction tree for maximal members
of closed hereditary families".

What is formalized:
* §1, equation (1): a hereditary family `W` of finite subsets of `ℕ`
  determines a closed hereditary family `G W ⊆ (ℕ → Bool)` (Cantor space),
  and membership in `G W` is decided by finite subsets alone:
  `x ∈ G W ↔ ∀ F : Finset ℕ, (∀ n ∈ F, x n = true) → F ∈ W`, equivalently
  every initial segment `{n < m | x n = true}` lies in `W`.  The finite
  members of `G W` recover `W` exactly.  Every member extends to a maximal
  member (via Zorn; the paper uses a greedy enumeration).
* §3, Lemma 3: for a pruned tree `T` of finite sequences of naturals
  (nodes encoded as `List ℕ`, branches as `ℕ → ℕ`) and a node `p ∈ T`,
  the cylinder of branches through `p` is compact iff every node of `T`
  extending `p` has only finitely many immediate successors.

What is NOT formalized: the explicit finite-obstruction tree `T_W` and
Theorem 2 (homeomorphism `G^max ≅ [T_W]`), the local-compactness criteria
(5) and Theorem 4, and the Π¹₁-completeness of §4.
-/
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Order.Zorn

namespace MaximalHereditary

private theorem not_true_le_false : ¬ (true ≤ false) := by decide

/-! ## §1: hereditary families are determined by their finite members -/

/-- A hereditary family of finite subsets of `ℕ`: closed under subsets. -/
def IsHereditary (W : Set (Finset ℕ)) : Prop :=
  ∀ F ∈ W, ∀ E : Finset ℕ, E ⊆ F → E ∈ W

/-- The closed hereditary family determined by `W`, as a subset of Cantor
space `ℕ → Bool`: `x ∈ G W` iff every finite set of coordinates where `x`
is `true` lies in `W` (equation (1) of the paper). -/
def G (W : Set (Finset ℕ)) : Set (ℕ → Bool) :=
  {x | ∀ F : Finset ℕ, (∀ n ∈ F, x n = true) → F ∈ W}

/-- Equation (1): membership is decided by finite subsets.  This is the
definition, restated; the content is in `mem_G_iff_initial` (initial
segments suffice) and `isClosed_G` below. -/
theorem mem_G_iff {W : Set (Finset ℕ)} {x : ℕ → Bool} :
    x ∈ G W ↔ ∀ F : Finset ℕ, (∀ n ∈ F, x n = true) → F ∈ W :=
  Iff.rfl

/-- The finite initial segment of `x` below `m`, as a finset. -/
def initial (x : ℕ → Bool) (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun n => x n = true)

/-- Membership in `G W` is decided by the initial segments `x ∩ m`,
exactly as in the paper's convergence argument. -/
theorem mem_G_iff_initial {W : Set (Finset ℕ)} (hW : IsHereditary W)
    {x : ℕ → Bool} :
    x ∈ G W ↔ ∀ m : ℕ, initial x m ∈ W := by
  constructor
  · intro hx m
    exact hx _ (fun n hn => by
      simp only [initial, Finset.mem_filter] at hn
      exact hn.2)
  · intro hx F hF
    -- `F` is contained in the initial segment below some bound.
    have bound : ∀ F : Finset ℕ, ∃ m : ℕ, ∀ n ∈ F, n < m := by
      intro F
      induction F using Finset.induction with
      | empty => exact ⟨0, fun n hn => absurd hn (Finset.notMem_empty n)⟩
      | insert a F _ ih =>
        obtain ⟨m, hm⟩ := ih
        exact ⟨max (a + 1) m, fun n hn => by
          rcases Finset.mem_insert.mp hn with rfl | hn
          · omega
          · have := hm n hn; omega⟩
    obtain ⟨m, hm⟩ := bound F
    refine hW _ (hx m) F (fun n hn => ?_)
    simp only [initial, Finset.mem_filter, Finset.mem_range]
    exact ⟨hm n hn, hF n hn⟩

/-- `G W` is hereditary: shrinking a member pointwise stays inside. -/
theorem G_hereditary {W : Set (Finset ℕ)} {x y : ℕ → Bool}
    (hx : x ∈ G W) (hyx : y ≤ x) : y ∈ G W :=
  fun F hF => hx F (fun n hn => by
    have h := hyx n
    rw [hF n hn] at h
    cases hxn : x n with
    | false => rw [hxn] at h; exact absurd h not_true_le_false
    | true => rfl)

/-- `G W` is closed in Cantor space: a forbidden finite set gives a clopen
neighbourhood of every point outside, as in the paper. -/
theorem isClosed_G (W : Set (Finset ℕ)) : IsClosed (G W) := by
  have hG : G W = ⋂ F : Finset ℕ, {x : ℕ → Bool | (∀ n ∈ F, x n = true) → F ∈ W} := by
    ext x
    simp [G, Set.mem_iInter]
  rw [hG]
  refine isClosed_iInter (fun F => ?_)
  by_cases hF : F ∈ W
  · simp [hF]
  · have hset : {x : ℕ → Bool | (∀ n ∈ F, x n = true) → F ∈ W}
        = ⋃ n ∈ F, {x : ℕ → Bool | x n = false} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
      constructor
      · intro h
        by_contra hcon
        push_neg at hcon
        exact hF (h (fun n hn => by
          cases hxn : x n with
          | false => exact absurd hxn (hcon n hn)
          | true => rfl))
      · rintro ⟨n, hn, hxn⟩ hall
        rw [hall n hn] at hxn
        exact Bool.noConfusion hxn
    rw [hset]
    refine isClosed_biUnion_finset (fun n _ => ?_)
    have hcl : IsClosed ((fun x : ℕ → Bool => x n) ⁻¹' ({false} : Set Bool)) :=
      IsClosed.preimage (continuous_apply n) (isClosed_discrete _)
    convert hcl using 1
    ext x
    simp

/-- The finite members of `G W` recover `W` exactly: the indicator of `F`
lies in `G W` iff `F ∈ W`. -/
theorem indicator_mem_G_iff {W : Set (Finset ℕ)} (hW : IsHereditary W)
    (F : Finset ℕ) :
    (fun n => decide (n ∈ F)) ∈ G W ↔ F ∈ W := by
  constructor
  · intro h
    exact h F (fun n hn => by simp [hn])
  · intro hF E hE
    refine hW F hF E (fun n hn => ?_)
    have := hE n hn
    simp only [decide_eq_true_eq] at this
    exact this

/-- Every member of `G W` extends to a maximal member (§1; Zorn's lemma
in place of the paper's greedy enumeration). -/
theorem exists_maximal_extension {W : Set (Finset ℕ)} {x : ℕ → Bool}
    (hx : x ∈ G W) :
    ∃ m : ℕ → Bool, x ≤ m ∧ Maximal (· ∈ G W) m := by
  refine zorn_le_nonempty₀ (G W) (fun c hcG hchain y hy => ?_) x hx
  -- Upper bound of a chain: pointwise supremum.
  classical
  refine ⟨fun n => decide (∃ z ∈ c, z n = true), ?_, ?_⟩
  · intro F hF
    -- Finitely many coordinates, each true somewhere in the chain, are
    -- simultaneously true at one member of the chain.
    have key : ∀ E : Finset ℕ, (∀ n ∈ E, ∃ z ∈ c, z n = true) →
        ∃ z ∈ c, ∀ n ∈ E, z n = true := by
      intro E
      induction E using Finset.induction with
      | empty => exact fun _ => ⟨y, hy, fun n hn => absurd hn (Finset.notMem_empty n)⟩
      | insert a E ha ih =>
        intro hE
        obtain ⟨z₁, hz₁, hza⟩ := hE a (Finset.mem_insert_self a E)
        obtain ⟨z₂, hz₂, hzE⟩ := ih (fun n hn =>
          hE n (Finset.mem_insert_of_mem hn))
        rcases eq_or_ne z₁ z₂ with heq | hne
        · subst heq
          exact ⟨z₁, hz₁, fun n hn => by
            rcases Finset.mem_insert.mp hn with rfl | hn
            · exact hza
            · exact hzE n hn⟩
        · rcases hchain hz₁ hz₂ hne with hle | hle
          · refine ⟨z₂, hz₂, fun n hn => ?_⟩
            rcases Finset.mem_insert.mp hn with rfl | hn
            · have h := hle n
              rw [hza] at h
              cases h₂ : z₂ n with
              | false => rw [h₂] at h; exact absurd h not_true_le_false
              | true => rfl
            · exact hzE n hn
          · refine ⟨z₁, hz₁, fun n hn => ?_⟩
            rcases Finset.mem_insert.mp hn with rfl | hn
            · exact hza
            · have h := hle n
              rw [hzE n hn] at h
              cases h₁ : z₁ n with
              | false => rw [h₁] at h; exact absurd h not_true_le_false
              | true => rfl
    obtain ⟨z, hz, hzF⟩ := key F (fun n hn => by
      have h := hF n hn
      by_cases hex : ∃ z ∈ c, z n = true
      · exact hex
      · simp [hex] at h)
    exact hcG hz F hzF
  · intro z hz n
    by_cases hzn : z n = true
    · show z n ≤ decide (∃ z' ∈ c, z' n = true)
      rw [hzn, decide_eq_true_eq.mpr ⟨z, hz, hzn⟩]
    · cases h : z n with
      | false => simp
      | true => exact absurd h hzn

/-! ## §3, Lemma 3: compact cylinders in a pruned tree -/

/-- The length-`k` branchPrefix of a branch `x : ℕ → ℕ`, as a list. -/
def branchPrefix (x : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => branchPrefix x k ++ [x k]

theorem prefix_length (x : ℕ → ℕ) (k : ℕ) : (branchPrefix x k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [branchPrefix, ih]

theorem prefix_getElem (x : ℕ → ℕ) {k i : ℕ} (hi : i < k) :
    (branchPrefix x k)[i]'(by rw [prefix_length]; exact hi) = x i := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hik : i < k
    · have h := ih hik
      simp only [branchPrefix]
      rw [List.getElem_append_left (by rw [prefix_length]; exact hik)]
      exact h
    · have hi' : i = k := by omega
      subst hi'
      simp only [branchPrefix]
      rw [List.getElem_append_right (by rw [prefix_length])]
      simp [prefix_length]

/-- Prefixes of a branch are nested. -/
theorem prefix_prefix (x : ℕ → ℕ) {k m : ℕ} (h : k ≤ m) :
    branchPrefix x k <+: branchPrefix x m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have key : ∀ d : ℕ, branchPrefix x k <+: branchPrefix x (k + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      refine ih.trans ?_
      exact ⟨[x (k + d)], by simp [branchPrefix]⟩
  exact key d

theorem branchPrefix_getD (x : ℕ → ℕ) {k i : ℕ} (hi : i < k) :
    (branchPrefix x k).getD i 0 = x i := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [prefix_length]; exact hi),
    prefix_getElem x hi]
  rfl

/-- Two prefixes of one list of the same length are equal. -/
theorem prefix_eq_of_length {a b l : List ℕ} (ha : a <+: l) (hb : b <+: l)
    (h : a.length = b.length) : a = b := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨t, ht⟩ := hb
  have hlen : s.length = t.length := by
    have := congrArg List.length ht
    simp at this ⊢
    omega
  -- compare first `a.length` entries via take
  have h1 : (a ++ s).take a.length = a := by simp
  have h2 : (a ++ s).take a.length = b := by
    rw [← ht]
    simp [h]
  rw [h1] at h2
  exact h2

/-- A pruned tree on `ℕ`: downward closed, and every node lies on an
infinite branch (paper, §3: "pruned tree `T ⊆ ω^{<ω}`"). -/
structure PrunedTree where
  nodes : Set (List ℕ)
  downward : ∀ q ∈ nodes, ∀ p : List ℕ, p <+: q → p ∈ nodes
  pruned : ∀ p ∈ nodes, ∃ x : ℕ → ℕ,
    (∀ k, branchPrefix x k ∈ nodes) ∧ branchPrefix x p.length = p

/-- The cylinder of branches of `T` through the node `p`
(the paper's `[T] ∩ N_p`). -/
def cylinder (T : PrunedTree) (p : List ℕ) : Set (ℕ → ℕ) :=
  {x | (∀ k, branchPrefix x k ∈ T.nodes) ∧ branchPrefix x p.length = p}

/-- Immediate successors of a node. -/
def successors (T : PrunedTree) (q : List ℕ) : Set ℕ :=
  {j | q ++ [j] ∈ T.nodes}

/-- Each level above `p` is finite when every node above `p` has finitely
many successors (induction on the height above `p`, as in the paper). -/
theorem level_finite (T : PrunedTree) {p : List ℕ}
    (hfin : ∀ q ∈ T.nodes, p <+: q → (successors T q).Finite)
    (d : ℕ) :
    {q ∈ T.nodes | q.length = p.length + d ∧ p <+: q}.Finite := by
  induction d with
  | zero =>
    refine Set.Finite.subset (Set.finite_singleton p) (fun q hq => ?_)
    obtain ⟨-, hlen, hpq⟩ := hq
    simp only [Nat.add_zero] at hlen
    exact (prefix_eq_of_length hpq (⟨[], by simp⟩ : q <+: q) (by rw [hlen])).symm
  | succ d ih =>
    -- Every node at height `d+1` is `r ++ [j]` for a node `r` at height
    -- `d` and a successor `j` of `r`.
    have hsub : {q ∈ T.nodes | q.length = p.length + (d + 1) ∧ p <+: q}
        ⊆ ⋃ r ∈ {r ∈ T.nodes | r.length = p.length + d ∧ p <+: r},
            (fun j => r ++ [j]) '' successors T r := by
      intro q hq
      obtain ⟨hqT, hlen, hpq⟩ := hq
      have hqne : q ≠ [] := by
        intro h
        rw [h] at hlen
        simp at hlen
      set r := q.dropLast with hr
      set j := q.getLast hqne with hj
      have hq_eq : r ++ [j] = q := List.dropLast_append_getLast hqne
      have hrlen : r.length = p.length + d := by
        have h1 : r.length + 1 = q.length := by
          rw [← hq_eq]
          simp
        omega
      have hrT : r ∈ T.nodes :=
        T.downward q hqT r ⟨[j], hq_eq⟩
      have hpr : p <+: r := by
        -- `p` and `r` are both prefixes of `q`, and `p.length ≤ r.length`.
        obtain ⟨s, hs⟩ := hpq
        refine ⟨r.drop p.length, ?_⟩
        have htake_r : r.take p.length = p := by
          have h1 : q.take p.length = p := by
            rw [← hs]
            simp
          have h2 : r.take p.length = q.take p.length := by
            rw [← hq_eq]
            rw [List.take_append_of_le_length (by rw [hrlen]; omega)]
          rw [h2, h1]
        exact ((List.take_append_drop p.length r).symm.trans (by rw [htake_r])).symm
      simp only [Set.mem_iUnion, exists_prop, Set.mem_image]
      exact ⟨r, ⟨hrT, hrlen, hpr⟩, j, by
        show r ++ [j] ∈ T.nodes
        rw [hq_eq]
        exact hqT, hq_eq⟩
    refine Set.Finite.subset ?_ hsub
    refine Set.Finite.biUnion ih (fun r hr => ?_)
    exact Set.Finite.image _ (hfin r hr.1 hr.2.2)

/-- The branch set through `p` is closed: being a branch is detected by
finite prefixes, and the cylinder condition fixes finitely many
coordinates. -/
theorem isClosed_cylinder (T : PrunedTree) (p : List ℕ) :
    IsClosed (cylinder T p) := by
  have hpre : ∀ (k : ℕ) (s : Set (List ℕ)),
      IsClosed {x : ℕ → ℕ | branchPrefix x k ∈ s} := by
    intro k s
    have heq : {x : ℕ → ℕ | branchPrefix x k ∈ s}
        = (fun x : ℕ → ℕ => fun i : Fin k => x i) ⁻¹'
            {y : Fin k → ℕ | List.ofFn y ∈ s} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_preimage]
      have hlist : branchPrefix x k = List.ofFn (fun i : Fin k => x i) := by
        apply List.ext_getElem
        · simp [prefix_length]
        · intro i hi1 hi2
          rw [prefix_getElem x (by
            have : i < (branchPrefix x k).length := hi1
            rwa [prefix_length] at this)]
          simp
      rw [hlist]
    rw [heq]
    have hcont : Continuous (fun x : ℕ → ℕ => fun i : Fin k => x i) :=
      continuous_pi fun i => continuous_apply (i : ℕ)
    exact IsClosed.preimage hcont (isClosed_discrete _)
  have hcyl : cylinder T p
      = (⋂ k : ℕ, {x : ℕ → ℕ | branchPrefix x k ∈ T.nodes})
        ∩ {x : ℕ → ℕ | branchPrefix x p.length = p} := by
    ext x
    simp [cylinder, Set.mem_iInter]
  rw [hcyl]
  exact (isClosed_iInter fun k => hpre k T.nodes).inter (hpre p.length {p})

/-- **Lemma 3** (§3): for a pruned tree `T` and a node `p ∈ T`, the
cylinder of branches through `p` is compact iff every node extending `p`
has finitely many immediate successors. -/
theorem isCompact_cylinder_iff (T : PrunedTree) {p : List ℕ}
    (hp : p ∈ T.nodes) :
    IsCompact (cylinder T p) ↔
      ∀ q ∈ T.nodes, p <+: q → (successors T q).Finite := by
  constructor
  · -- Compactness: successor indices are values of one coordinate
    -- projection of the cylinder, and `ℕ` is discrete.
    intro hcomp q hqT hpq
    have hsub : successors T q
        ⊆ (fun x : ℕ → ℕ => x q.length) '' cylinder T p := by
      intro j hj
      obtain ⟨x, hxbranch, hxpref⟩ := T.pruned (q ++ [j]) hj
      refine ⟨x, ⟨hxbranch, ?_⟩, ?_⟩
      · -- The branch through `q ++ [j]` passes through `p`.
        have hlen : (q ++ [j]).length = q.length + 1 := by simp
        have h1 : branchPrefix x p.length <+: q ++ [j] := by
          rw [← hxpref]
          refine prefix_prefix x ?_
          rw [hlen]
          have := hpq.length_le
          omega
        have h2 : p <+: q ++ [j] := hpq.trans ⟨[j], rfl⟩
        exact prefix_eq_of_length h1 h2 (by rw [prefix_length])
      · -- Its `q.length`-th coordinate is `j`.
        have heq : branchPrefix x (q.length + 1) = q ++ [j] := by
          have hlen : (q ++ [j]).length = q.length + 1 := by simp
          rw [← hlen]
          exact hxpref
        have h := congrArg (fun l : List ℕ => l.getD q.length 0) heq
        rw [branchPrefix_getD x (Nat.lt_succ_self q.length)] at h
        show x q.length = j
        rw [h]
        simp [List.getD_eq_getElem?_getD]
    refine Set.Finite.subset ?_ hsub
    have himage := hcomp.image (continuous_apply q.length)
    exact isCompact_iff_finite.mp himage
  · -- Finite successors: the cylinder is a closed subset of a product
    -- of finite sets of coordinate values.
    intro hfin
    -- The set of possible values at each coordinate is finite.
    have hcoord : ∀ n : ℕ,
        {v : ℕ | ∃ x ∈ cylinder T p, x n = v}.Finite := by
      intro n
      by_cases hn : n < p.length
      · refine Set.Finite.subset (Set.finite_singleton (p[n]'hn)) (fun v hv => ?_)
        obtain ⟨x, ⟨-, hxpref⟩, rfl⟩ := hv
        have h := branchPrefix_getD x hn
        rw [hxpref] at h
        rw [← h]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
      · -- Values at `n` come from nodes at level `n + 1` above `p`.
        obtain ⟨d, hd⟩ : ∃ d, n + 1 = p.length + d :=
          ⟨n + 1 - p.length, by omega⟩
        have hsub : {v : ℕ | ∃ x ∈ cylinder T p, x n = v}
            ⊆ (fun q : List ℕ => q.getD n 0) ''
                {q ∈ T.nodes | q.length = p.length + d ∧ p <+: q} := by
          rintro v ⟨x, ⟨hxbranch, hxpref⟩, rfl⟩
          refine ⟨branchPrefix x (n + 1), ⟨hxbranch (n + 1), by rw [prefix_length, hd], ?_⟩, ?_⟩
          · rw [← hxpref]
            exact prefix_prefix x (by omega)
          · show (branchPrefix x (n + 1)).getD n 0 = x n
            exact branchPrefix_getD x (Nat.lt_succ_self n)
        exact Set.Finite.subset
          (Set.Finite.image _ (level_finite T hfin d)) hsub
    -- Hence the cylinder sits inside a compact product of finite sets.
    have hprod : IsCompact (Set.pi Set.univ
        (fun n => {v : ℕ | ∃ x ∈ cylinder T p, x n = v})) :=
      isCompact_univ_pi (fun n => (hcoord n).isCompact)
    refine hprod.of_isClosed_subset (isClosed_cylinder T p) (fun x hx => ?_)
    simp only [Set.mem_pi, Set.mem_univ, forall_const]
    exact fun n => ⟨x, hx, rfl⟩

end MaximalHereditary
