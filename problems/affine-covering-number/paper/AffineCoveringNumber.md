# Affine covering numbers of separable Banach spaces and connected compact abelian groups

**Source.** Taras Banakh, [*What is the smallest number of nowhere dense affine subsets covering a topological group?*](https://mathoverflow.net/questions/378850/what-is-the-smallest-number-of-nowhere-dense-affine-subsets-covering-a-topologic), MathOverflow 378850, December 2020, **Problem 3** and the compact abelian case of the edited **Problem 1′**.

**Result.** Both receive an affirmative answer in ZFC. In fact, in a nonzero separable Banach space there is a continuum-sized compact set meeting each nowhere dense affine subset in finitely many points, even if its subgroup is not linear, closed or definable. In a nontrivial connected compact metrizable abelian group there is a Cantor set meeting each nowhere dense affine subset in at most one point. These statements do not settle Problem 1′ for arbitrary connected Polish groups. The negative consistency answer to the original Problem 2 is already in the question and is not claimed here.

## 1. Reduction to closed subgroups

For a nondiscrete topological group $G$, Banakh calls the sets $xHy$, with $H\le G$, affine subsets and asks for the least cardinal $\operatorname{cov}_{\mathcal A}(G)$ of a cover by nowhere dense affine subsets. Left and right translations are homeomorphisms and the closure of a subgroup is a subgroup. Thus if $xHy$ is nowhere dense, then

$$\overline{xHy}=x\overline H y$$

is nowhere dense, and $\overline H$ is proper. In the two abelian cases considered here, we write the affine sets as ordinary cosets. Both groups are nondiscrete and have cardinality $\mathfrak c$ (in the Banach case a nonzero real line gives the lower bound; in the connected compact case a nontrivial character onto the circle gives it, as explained in §3). Separability and metrizability give the upper bound by $\mathfrak c$. Their singletons are nowhere dense affine sets, so $\operatorname{cov}_{\mathcal A}\le\mathfrak c$. We prove the reverse inequalities.

## 2. Problem 3: separable Banach spaces

**Theorem.** Let $X$ be a nonzero separable real or complex Banach space considered as an additive topological group. There exists a compact $K\subseteq X$ of cardinality $\mathfrak c$ such that $K\cap(z+H)$ is finite for each proper closed additive subgroup $H\le X$ and each $z\in X$. Consequently $\operatorname{cov}_{\mathcal A}(X)=\mathfrak c$.

**Proof.** Work over the reals, including for the underlying real space of a complex Banach space. Choose a sequence $(v_n)_{n\ge1}$ dense in the closed unit ball of the real space $X$, and set

$$\gamma(t)=\sum_{n=1}^{\infty}\frac{t^n}{n!}v_n\qquad(t\in\mathbb R).$$

The sum converges in norm uniformly on compact intervals; the same is true of every formally differentiated series by the exponential series estimate and $\|v_n\|\le1$. Hence $\gamma$ is smooth, with

$$\gamma^{(k)}(a)=\sum_{j=0}^{\infty}\frac{a^j}{j!}v_{k+j}\qquad(k\ge1), \tag{1}$$

and $\|\gamma^{(k)}(a)\|\le e^{|a|}$. In particular Taylor expansions through any finite order have the usual remainder $o(|h|^k)$ at $a$. The positive-order derivatives at every fixed $a\in\mathbb R$ recover all the original coefficients:

$$v_k=\sum_{j=0}^{\infty}\frac{(-a)^j}{j!}\gamma^{(k+j)}(a),\qquad k\ge1.\tag{2}$$

Indeed, substitution from (1) is justified by absolute norm convergence of the double series (bounded by $e^{2|a|}$). The coefficient of $v_{k+m}$ is $a^m\sum_{j=0}^m(-1)^j/(j!(m-j)!)$, which is 1 for $m=0$ and 0 for $m\ge1$ by the binomial theorem. Formula (2) proves that the closure of the real linear span of the positive-order derivatives at each $a$ is all of $X$.

Now suppose a coset $z+H$ of a closed additive subgroup contains $\gamma(t_i)$ for infinitely many distinct $t_i\in[0,1]$. Passing to a subsequence, assume $t_i\to a\in[0,1]$, with all $t_i\ne a$. Closedness of the coset and continuity give $\gamma(a)\in z+H$. We prove by induction on $k\ge1$ that

$$\mathbb R\gamma^{(k)}(a)\subseteq H.\tag{3}$$

Assume (3) for the positive orders below $k$ (no assumption is needed for $k=1$). With $h_i=t_i-a\ne0$, define

$$w_i=\gamma(a+h_i)-\gamma(a)-\sum_{j=1}^{k-1}\frac{h_i^j}{j!}\gamma^{(j)}(a)\in H.$$

Membership holds because the difference of the first two terms lies in $H$, and by induction each lower-order Taylor term lies in $H$. Taylor expansion gives

$$\frac{w_i}{h_i^k}\longrightarrow \frac{1}{k!}\gamma^{(k)}(a).$$

For any $r\in\mathbb R$ choose integers $m_i$ with $|m_i-rk!/h_i^k|\le1$. In particular $m_ih_i^k\to rk!$, even if the $h_i$ have different signs. Since an additive subgroup is closed under integer multiplication, $m_iw_i\in H$, and

$$m_iw_i=(m_ih_i^k)(w_i/h_i^k)\longrightarrow r\gamma^{(k)}(a).$$

Closedness of $H$ proves (3). This argument never supposes $H$ is a real vector space: it constructs each complete real derivative direction using only integers and limits.

By (3), $H$ contains the finite real linear combinations of the positive-order derivatives, and by their density and closedness, $H=X$. Therefore, for every proper closed $H$, the set of $t\in[0,1]$ with $\gamma(t)\in z+H$ is finite.

Set $K=\gamma([0,1])$, which is compact. Applying the preceding assertion to $H=\{0\}$ (proper since $X\ne\{0\}$) shows that the map $[0,1]\to K$ is finite-to-one. Thus $|K|=\mathfrak c$: a finite-to-one surjection onto an infinite set $K$ gives $|[0,1]|\le |K|\aleph_0=|K|$, and the other inequality follows from surjectivity. More generally every proper closed coset, and thus every nowhere dense affine subset by §1, meets $K$ in finitely many points. A union of $\kappa<\mathfrak c$ finite sets has cardinality less than $\mathfrak c$ (if $\kappa$ is infinite its cardinality is at most $\kappa$), so no cover of $X$ by fewer than continuum many such cosets is possible. The upper bound from §1 completes the proof. $\square$

## 3. Problem 1′, compact abelian version

**Theorem.** Let $G$ be a nontrivial connected compact metrizable abelian group. There is a subset $P\subseteq G$ homeomorphic to $2^{\mathbb N}$ such that every proper closed subgroup coset meets $P$ in at most one point. Consequently $\operatorname{cov}_{\mathcal A}(G)=\mathfrak c$.

**Proof.** We use the usual character-separation part of Pontryagin duality for compact abelian groups: a nontrivial compact abelian group has a nontrivial continuous character into $\mathbb T$; more generally for a proper closed subgroup $H\le G$ there is a nontrivial continuous character $\chi:G\to\mathbb T$ that is trivial on $H$. The latter follows by character separation on the nontrivial compact Hausdorff abelian quotient $G/H$ and composition with its quotient homomorphism. A precise reference is S. A. Morris, *Pontryagin Duality and the Structure of Locally Compact Abelian Groups* (1977), [Chapter 7](https://doi.org/10.1017/CBO9780511600722.008), Proposition 38.

Because $G$ is connected, each nontrivial continuous character is surjective: its image is a nontrivial connected compact subgroup of the circle, whose only possibility is $\mathbb T$. In particular the existence of a character proves $|G|\ge\mathfrak c$. A nontrivial character has kernel with empty interior; any subgroup with nonempty interior is open, and a proper open subgroup of a connected group is impossible since all its cosets are open.

The character group $\widehat G$ is countable. For example, by the standard orthogonality of distinct characters with respect to normalized Haar measure, they form an orthonormal set in the separable Hilbert space $L^2(G)$, hence a countable one. For this argument $L^2(G)$ is separable because finite rational linear combinations of a countable base's indicator functions and their finite Boolean combinations are dense in $L^2$ for the finite regular Borel Haar measure on compact metric $G$; alternatively one can use separability of $C(G)$ and its density in $L^2(G)$. Enumerate all nontrivial characters as $\chi_1,\chi_2,\ldots$ (allow repetitions if finite). For each $i$ let

$$R_i=\{(x,y)\in G\times G:\chi_i(x)\ne\chi_i(y)\}.$$

This set is open and dense in $G^2$. Indeed, the complement is closed, and any nonempty open rectangle $U\times V$ contains a pair with distinct character values, because for fixed $y\in V$ the fiber $\chi_i^{-1}(\{\chi_i(y)\})$ is a closed coset of $\ker\chi_i$ with empty interior.

We explicitly construct the required Cantor set. Fix a compatible metric on $G$. Each nonempty open set is infinite: an isolated point in a topological group would make it discrete, contrary to nontrivial connectedness. Inductively construct nonempty open sets $U_s$, indexed by finite binary strings $s$, with the following properties at depth $n=|s|$:

1. $\overline{U_{s0}},\overline{U_{s1}}\subseteq U_s$.
2. At depth $n$, the closures are pairwise disjoint and have diameter at most $2^{-n}$ (start from an arbitrary small nonempty set at depth 0).
3. For each pair of distinct strings $s,t$ of length $n$, the rectangle $\overline{U_s}\times\overline{U_t}$ is contained in each $R_i$ with $1\le i\le n$.

At the next depth, choose one point for each of the finitely many child strings inside its designated parent open set. They can be chosen sequentially so as to be distinct and to have distinct values for every $\chi_i$, $i\le n+1$, from each previously chosen point at this depth: the finitely many forbidden singleton points and character fibers are closed nowhere dense, and their union cannot contain a nonempty open parent set. Openness of the parent sets and of all the finitely many required $R_i$ permits shrinking around each chosen point to small open neighborhoods with closures contained in their parents, pairwise disjoint closures, the diameter bound, and all rectangle requirements. This proves the induction.

For each $b\in2^{\mathbb N}$ the nested compact closures $\overline{U_{b\upharpoonright n}}$ have a unique common point $p(b)$, by compactness and the diameter bound. The map $p$ is continuous by the same bound and injective by disjoint closures at the first differing depth. Hence $P=p[2^{\mathbb N}]$ is homeomorphic to Cantor space. If $p(b)\ne p(c)$ and $i\ge1$, choose $n\ge i$ sufficiently large that $b\upharpoonright n\ne c\upharpoonright n$. Property 3 then gives $\chi_i(p(b))\ne\chi_i(p(c))$. In other words every nontrivial character is injective on $P$.

For any proper closed subgroup $H$, character separation supplies some $\chi_i$ trivial on $H$. This character is constant on every coset of $H$, and is injective on $P$. Thus such a coset meets $P$ in at most one point. By §1 this also holds for every nowhere dense affine subset. The set $P$ has cardinality $\mathfrak c$, so the covering number is at least $\mathfrak c$. Together with the singleton upper bound this concludes the proof. $\square$

## 4. Scope and priority check

The source's first edit already gave a consistent negative answer to Problems 1 and 2 without connectedness and left Problem 1′ for connected Polish groups, explicitly including the compact abelian case. The answers established here are Problem 3 in full, and the compact abelian restriction of Problem 1′. No assumption of local compactness was imposed in Problem 3; in particular it includes infinite-dimensional separable Banach spaces and arbitrary, potentially nonmeasurable additive subgroups. The proofs above need no forcing hypotheses beyond ZFC. We do not claim a result for all (possibly nonabelian or nonlocally compact) connected Polish groups.

Priority check on 2026-12-27: the MathOverflow source and its comments were retrieved and checked (no answers). In particular, YCor's comment already observes the reduction to closed cosets and the comments strengthen the known upper bound in the disconnected case from $\mathfrak u$ to $\mathfrak r$; these are not new contributions. Banakh distinguishes the earlier known closed-linear-hyperplane result from the question about arbitrary additive subgroups. The WRS problem and answer catalogues have no match for this source or these particular covering statements. Targeted searches of the source title, problem number, key mathematical wording, Hexagon, Aixiv, ProbXiv and the broader literature found no earlier solutions to these two subquestions. The [Left to Solve entry](https://lefttosolve.com/p/mo-378850) explicitly marks its prior Lean submission as a proof of a mis-stated version: that formal statement only proves the Baire category theorem, and not the affine covering problem. The present argument is a paper proof, not a Lean formalization. While the proofs exploit standard tools, an exhaustive priority claim would require additional expert literature review.

## Independent AI audit (2026-12-27)

Candidate paper proof, not Lean-verified or peer-reviewed. The exact Problem 3 and edited Problem 1′ were checked against the original MathOverflow statement and comments. The integer rescaling in §2 works for either sign of the increments, and the absolutely convergent double series recovers a dense set of coefficient vectors from the positive derivatives at any accumulation point. Thus no real-vector-subspace assumption on a proper closed subgroup is needed. The compact abelian case uses the standard countable character family and finite-stage separation repeatedly, not a category assumption about unions of fewer than continuum many meager sets. The direct Hexagon catalog search for `378850`, `nowhere dense cosets`, `affine covering`, `Banakh`, and `separable Banach space` found no matching work; this does not certify priority.
