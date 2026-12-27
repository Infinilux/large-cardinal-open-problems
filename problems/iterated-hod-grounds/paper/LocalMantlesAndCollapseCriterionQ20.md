# Local mantles and the collapse absorption criterion for Question 20

**Status: conditional/structural supplement only.** This does not solve Hamkins–Yao [*The Contingent HOD Dichotomy*, Question 20](https://arxiv.org/pdf/2611.19573v1#page=24). It gives necessary conditions for a first-prong model with no V=HOD ground.

Assume ZFC and the first prong, so V=HOD_a for some set of ordinals a⊆θ by Hamkins–Yao Theorem 7. For an infinite cardinal α of V, put C_α=Coll(ω,α) (finite partial functions ω→α) and K_α=HOD^{V[g_α]} for a C_α-generic g_α. Ordinal definability and weak homogeneity of C_α imply HOD^{V[g_α]}⊆HOD^V and independence from the choice of g_α (membership of any ground set in the extension's HOD is decided by the top condition). Thus K_α is a well-defined ZFC inner model of V.

## 1. A local ground characterization

Let κ>max(ω,θ) be a strong limit cardinal of V. For every infinite V-cardinal α<κ, K_α is a <κ-ground of V.

Indeed C_α has size α; it preserves κ as a cardinal by the chain condition, and for each β<κ the number of nice names for subsets of β is at most (2^{α·|β|})^V<κ. Hence κ remains a strong limit cardinal in V[g_α]. Put δ=(α⁺)^V<κ. By the ground definability theorem (Fuchs–Hamkins–Reitz, [*Set-theoretic geology*, arXiv:1107.4776](https://arxiv.org/abs/1107.4776), Theorem 6 and Lemma 8), V is uniformly definable in V[g_α] using the ground set parameter r=({}^{<δ}2)^V of hereditary size below κ. The old parameter a, r, and g_α together can be coded by a set c⊆η for some η<κ. Every old set is ordinal definable from a in the old universe and thus from these parameters in the extension; each new set is the evaluation of an old name using g_α. Therefore V[g_α]=HOD_c.

Vopěnka's theorem (Jech, *Set Theory*, Theorem 15.46; also Hamkins–Yao Theorem 7) realizes V[g_α] as a set-forcing extension of K_α. In its standard construction the algebra is coded by ordinal-definable subsets of P(η), so its external size is at most 2^{2^{|η|}}<κ. Since κ is a cardinal in the extension, its size computed in K_α is also below κ. Passing to a complete Boolean algebra if necessary retains size <κ by the strong limit property. Now K_α⊆V⊆V[g_α], all ZFC models; the intermediate model theorem represents V as a forcing extension of K_α by a complete subalgebra of this algebra, of size <κ.

Conversely take any <κ-ground W of V, so V=W[G] for a poset P∈W of W-size <κ. Choose an infinite V-cardinal α<κ at least |P|^W; since α is a V-cardinal it is a W-cardinal, and C_α is the same poset in both models. In W, P×C_α is forcing equivalent to C_α by the standard collapse absorption theorem (Jech, Lemma 26.7; [chapter PDF](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/26-the_real_line.pdf#page=6)); for α=ω this is the uniqueness of countable atomless Boolean algebra forcing. Thus V[g_α] is a collapse extension of W. Ordinal definability and homogeneity of the collapse in W give K_α⊆HOD^W⊆W.

Writing M_κ for the intersection of all <κ ZFC grounds, these two directions give

M_κ = ⋂ {K_α : α<κ an infinite V-cardinal}.

This is an equality of inner classes; no assertion is made that the local mantle itself is a ground. If M_κ happens to be a <κ-ground, the second argument applied to W=M_κ yields M_κ⊆K_α⊆HOD^{M_κ}⊆M_κ for some α. Hence M_κ=HOD^{M_κ}; in this case V has a V=HOD ground.

## 2. A pointwise collapse absorption criterion

More generally, if K_α is a ground of V via a poset P∈K_α whose cardinality in V is ≤α, then K_α satisfies V=HOD. Let λ=max(α,|P|^{K_α}). Fix an actual ground generic for P producing V, and choose p in it forcing that the K_α-cardinal |P|^{K_α} has external size ≤α in V. The forcing (P↓p)×C_α forces λ countable and has size at most λ in K_α; if λ>ω it must have size exactly λ, since a forcing of smaller cardinality cannot collapse λ. It is therefore equivalent to Coll(ω,λ) by Lemma 26.7; for λ=ω the product is countable and atomless up to equivalence. Consequently V[g_α] is a homogeneous ordinal-definable collapse extension of K_α, so its HOD is contained in HOD^{K_α}. Its HOD is K_α by definition, giving equality.

These conditions show that any example answering Q20 affirmatively has no sufficiently large strong-limit κ for which the local mantle is a <κ-ground; and for every infinite α all ground forcings from K_α to V must have V-cardinality exceeding α. They do not provide a contradiction or a construction, so the original problem remains open. They use only established ground definability, intermediate models, Vopěnka's theorem and collapse absorption, not the desired Q20 answer.
