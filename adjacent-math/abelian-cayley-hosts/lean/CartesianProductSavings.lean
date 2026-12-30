import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Abelian Cayley hosts of Cartesian products: quadratic embedding

Formalization of the construction half of
`adjacent-math/abelian-cayley-hosts/paper/CartesianProductSavings.md`
in Infinilux/xiaoti-kuangzuo (source problem: Souop–Bitjoka,
arXiv:2609.01486v3, §12 Problem 3, first question).

The paper writes `η(G)` for the smallest order of an Abelian group
admitting a Cayley graph with `G` as an induced subgraph, and shows
the product bound `η(G □ H) ≤ η(G) η(H)` can overestimate the
optimum by an arbitrarily large factor.  The construction: for an
odd prime `p`, graphs `G, H` with at most `p` vertices have
injective labels in `F_p`, and

  `φ(u, v) = (u, v, u² + v²) ∈ F_p³`

induces precisely `G □ H` in a Cayley graph of `F_p³`, giving
`η(G □ H) ≤ p³`.

Formalized here: the embedding `φ`, the connection set of all
differences across actual Cartesian edges, and the key equivalence
`φ x - φ y ∈ S ↔ x, y adjacent in G □ H` for distinct `x, y`,
together with `φ` injective, `S` symmetric, `0 ∉ S`, and
`|F_p³| = p³`.  The invariant `η` itself is not defined in Mathlib,
so the bound is stated as: there is a symmetric connection set
`S ⊆ F_p³` with `0 ∉ S` whose Cayley adjacency restricts along `φ`
to exactly the Cartesian product adjacency, in a group of order
`p³`.  The counting half (existence of `G_p` with `η(G_p) > p²/4`,
Babai–Sós) is not formalized.

No `sorry`, no custom axioms.
-/

namespace AbelianCayleyHosts

variable {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
variable (lu : V → ZMod p) (lv : W → ZMod p)

/-- Cartesian product adjacency: one coordinate equal, the other
adjacent. -/
def cartAdj (x y : V × W) : Prop :=
  (x.1 = y.1 ∧ H.Adj x.2 y.2) ∨ (x.2 = y.2 ∧ G.Adj x.1 y.1)

/-- The quadratic embedding `φ(u, v) = (u, v, u² + v²)`, using the
injective labels of the vertices in `F_p`. -/
def phi (x : V × W) : ZMod p × ZMod p × ZMod p :=
  (lu x.1, lv x.2, (lu x.1) ^ 2 + (lv x.2) ^ 2)

/-- Connection set: all differences `φ x - φ y` across actual
Cartesian edges (both signs occur, since adjacency is symmetric). -/
def connSet : Set (ZMod p × ZMod p × ZMod p) :=
  {d | ∃ x y, cartAdj G H x y ∧ d = phi lu lv x - phi lu lv y}

theorem phi_injective (hlu : Function.Injective lu)
    (hlv : Function.Injective lv) :
    Function.Injective (phi lu lv) := by
  intro x y h
  have h1 : lu x.1 = lu y.1 := congrArg Prod.fst h
  have h2 : lv x.2 = lv y.2 := congrArg (fun t => t.2.1) h
  exact Prod.ext (hlu h1) (hlv h2)

theorem cartAdj_symm {x y : V × W} (h : cartAdj G H x y) :
    cartAdj G H y x := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h1.symm, h2.symm⟩

theorem cartAdj_ne {x y : V × W} (h : cartAdj G H x y) : x ≠ y := by
  rintro rfl
  rcases h with ⟨-, h2⟩ | ⟨-, h2⟩
  · exact H.ne_of_adj h2 rfl
  · exact G.ne_of_adj h2 rfl

/-- The connection set is symmetric: `d ∈ S → -d ∈ S`. -/
theorem connSet_neg {d : ZMod p × ZMod p × ZMod p}
    (hd : d ∈ connSet G H lu lv) : -d ∈ connSet G H lu lv := by
  obtain ⟨x, y, hxy, rfl⟩ := hd
  exact ⟨y, x, cartAdj_symm G H hxy, by simp [sub_eq_add_neg]⟩

/-- `0` is not in the connection set (edge endpoints have distinct
labels, so their `φ`-difference is nonzero). -/
theorem zero_not_mem_connSet (hlu : Function.Injective lu)
    (hlv : Function.Injective lv) :
    (0 : ZMod p × ZMod p × ZMod p) ∉ connSet G H lu lv := by
  rintro ⟨x, y, hxy, h0⟩
  have : phi lu lv x = phi lu lv y := by
    have := congrArg (· + phi lu lv y) h0.symm
    simpa using this
  exact cartAdj_ne G H hxy (phi_injective lu lv hlu hlv this)

/-- Key algebraic step from the paper: a difference `(a, 0, b)` with
`a ≠ 0` determines the ordered pair of labels uniquely, because
`b / a` is the sum and `a` is the difference, and `p` is odd.
Concretely, equal label-differences and equal squared-label
differences force the labels themselves to be equal. -/
theorem label_eq_of_diff_eq (hp2 : p ≠ 2) {a a' c c' : ZMod p} (ha : a ≠ a')
    (hdiff : a - a' = c - c') (hsq : a ^ 2 - a' ^ 2 = c ^ 2 - c' ^ 2) :
    a = c ∧ a' = c' := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := by
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      exact (ZMod.natCast_eq_zero_iff 2 p).mp h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime)
      (by norm_num)).mp hdvd)
  have hne : a - a' ≠ 0 := sub_ne_zero.mpr ha
  have hsum : a + a' = c + c' := by
    have hfact : (a - a') * (a + a') = (c - c') * (c + c') := by
      have e1 : a ^ 2 - a' ^ 2 = (a - a') * (a + a') := by ring
      have e2 : c ^ 2 - c' ^ 2 = (c - c') * (c + c') := by ring
      rw [← e1, ← e2]; exact hsq
    rw [hdiff] at hfact
    exact mul_left_cancel₀ (hdiff ▸ hne) hfact
  have ea : 2 * a = 2 * c := by linear_combination hdiff + hsum
  have ea' : 2 * a' = 2 * c' := by linear_combination hsum - hdiff
  exact ⟨mul_left_cancel₀ h2 ea, mul_left_cancel₀ h2 ea'⟩

/-- **Key equivalence**: for distinct product vertices, the
`φ`-difference lies in the connection set if and only if the
vertices are adjacent in `G □ H`.  A difference between vertices
with both coordinates changed has both first components nonzero and
is not an edge difference; a difference with only one coordinate
changed determines the ordered pair of labels on that coordinate
(`label_eq_of_diff_eq`), so it is an edge difference exactly when
that pair is an edge of the corresponding factor. -/
theorem mem_connSet_iff (hp2 : p ≠ 2)
    (hlu : Function.Injective lu) (hlv : Function.Injective lv)
    {x y : V × W} :
    phi lu lv x - phi lu lv y ∈ connSet G H lu lv ↔
      cartAdj G H x y := by
  constructor
  · rintro ⟨a, b, hab, hd⟩
    have h1 : lu x.1 - lu y.1 = lu a.1 - lu b.1 := by
      have := congrArg Prod.fst hd; simpa [phi] using this
    have h2 : lv x.2 - lv y.2 = lv a.2 - lv b.2 := by
      have := congrArg (fun t => t.2.1) hd; simpa [phi] using this
    have h3 : (lu x.1 ^ 2 + lv x.2 ^ 2) - (lu y.1 ^ 2 + lv y.2 ^ 2)
        = (lu a.1 ^ 2 + lv a.2 ^ 2) - (lu b.1 ^ 2 + lv b.2 ^ 2) := by
      have := congrArg (fun t => t.2.2) hd; simpa [phi] using this
    rcases hab with ⟨hab1, hab2⟩ | ⟨hab2, hab1⟩
    · -- Edge in the `H` coordinate: first labels of `a, b` agree.
      have hx1 : x.1 = y.1 := by
        apply hlu
        have : lu x.1 - lu y.1 = 0 := by rw [h1, hab1, sub_self]
        exact sub_eq_zero.mp this
      rw [hx1, hab1] at h3
      have hsq : lv x.2 ^ 2 - lv y.2 ^ 2 = lv a.2 ^ 2 - lv b.2 ^ 2 := by
        linear_combination h3
      have hne : lv x.2 ≠ lv y.2 := by
        intro he
        rw [he, sub_self] at h2
        exact (sub_ne_zero.mpr (fun h => H.ne_of_adj hab2 (hlv h))) h2.symm
      obtain ⟨e1, e2⟩ := label_eq_of_diff_eq hp2 hne h2 hsq
      exact Or.inl ⟨hx1, by rwa [hlv e1, hlv e2]⟩
    · -- Edge in the `G` coordinate: second labels of `a, b` agree.
      have hx2 : x.2 = y.2 := by
        apply hlv
        have : lv x.2 - lv y.2 = 0 := by rw [h2, hab2, sub_self]
        exact sub_eq_zero.mp this
      rw [hx2, hab2] at h3
      have hsq : lu x.1 ^ 2 - lu y.1 ^ 2 = lu a.1 ^ 2 - lu b.1 ^ 2 := by
        linear_combination h3
      have hne : lu x.1 ≠ lu y.1 := by
        intro he
        rw [he, sub_self] at h1
        exact (sub_ne_zero.mpr (fun h => G.ne_of_adj hab1 (hlu h))) h1.symm
      obtain ⟨e1, e2⟩ := label_eq_of_diff_eq hp2 hne h1 hsq
      exact Or.inr ⟨hx2, by rwa [hlu e1, hlu e2]⟩
  · intro hxy
    exact ⟨x, y, hxy, rfl⟩

/-- **Construction bound** (`η(G □ H) ≤ p³` in the paper's
notation): there is a symmetric connection set `S` in the Abelian
group `F_p³`, of order `p³`, with `0 ∉ S`, whose Cayley adjacency
restricts along the injective map `φ` to exactly the Cartesian
product adjacency. -/
theorem exists_cayley_host (hp2 : p ≠ 2)
    (hlu : Function.Injective lu) (hlv : Function.Injective lv) :
    ∃ S : Set (ZMod p × ZMod p × ZMod p),
      (∀ d ∈ S, -d ∈ S) ∧ (0 : ZMod p × ZMod p × ZMod p) ∉ S ∧
      Function.Injective (phi lu lv) ∧
      (∀ x y : V × W,
        phi lu lv x - phi lu lv y ∈ S ↔ cartAdj G H x y) ∧
      Nat.card (ZMod p × ZMod p × ZMod p) = p ^ 3 := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨connSet G H lu lv, fun d hd => connSet_neg G H lu lv hd,
    zero_not_mem_connSet G H lu lv hlu hlv,
    phi_injective lu lv hlu hlv,
    fun x y => mem_connSet_iff G H lu lv hp2 hlu hlv, ?_⟩
  simp [Nat.card_eq_fintype_card]
  ring

end AbelianCayleyHosts
