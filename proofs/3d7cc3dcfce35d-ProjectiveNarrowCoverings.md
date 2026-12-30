# Projective determinacy rules out projective narrow covers of Baire space

## Exact question

Randall Dougherty, *Narrow coverings of ω-ary product spaces*, [arXiv:math/9602204v1](https://arxiv.org/abs/math/9602204), July 1, 1996 (published in Annals of Pure and Applied Logic 88 (1997), 47–91, [DOI 10.1016/S0168-0072(97)00013-4](https://doi.org/10.1016/S0168-0072(97)00013-4)), §8, Question 7, pp. 41–42 of the [paper](https://arxiv.org/pdf/math/9602204), contains two questions. We answer the second, concerning whether Projective Determinacy (PD) implies

$$\operatorname{NNC}(\aleph_0,<\aleph_0,\mathrm{projective}).$$

The answer is affirmative. We do not answer the first, stronger and differently formulated question about `U`-measurability of all projective sets for nonprincipal ultrafilters.

In the source's Definition 2.6 and the crucial variant Definition 2.9, p. 5, a counterexample would be a sequence of projective subsets $A_n\subseteq{}^\omega\omega$ and finite cardinals $k_n<\aleph_0$ such that

$$\bigcup_{n<\omega}A_n={}^\omega\omega,$$

while $A_n$ is $k_n$-narrow in coordinate $n$: keeping every other coordinate fixed, fewer than $k_n$ possible values at coordinate $n$ yield a member of $A_n$. The finite bounds may depend on $n$, and there is no requirement that the projective complexities be uniformly bounded.

## Theorem

In ZFC, if every projective subset of Cantor space is measurable for fair-coin product measure, then $\operatorname{NNC}(\aleph_0,<\aleph_0,\mathrm{projective})$ holds. In particular, it holds under PD.

### Proof

Suppose there are sets $A_n$ and bounds as in the question. Harmlessly increase the finite bounds if necessary so $k_n\ge 1$ and
for every assignment $y$ of all coordinates other than $n$ there are **at most** $k_n$ values of coordinate $n$ leading to a member of $A_n$.

For each $n$ choose a positive integer $r_n$ so large that

$$m_n=2^{r_n},\qquad k_n/m_n<2^{-n-2}.$$

Let $F_n=\{0,1,\ldots,m_n-1\}$, and consider the compact subspace

$$K=\prod_{n<\omega}F_n\subseteq{}^\omega\omega.$$

Write $\mu$ for the product probability measure having independent, uniform coordinates on the finite sets $F_n$.

Partition the binary coordinates of $2^\omega$ into consecutive blocks of lengths $r_0,r_1,\ldots$. Reading each binary block as an integer produces a homeomorphism $2^\omega\to K$, sending fair-coin measure to $\mu$. Composing this map with the inclusion $K\hookrightarrow{}^\omega\omega$ is continuous. Thus $A_n\cap K$ is measurable in the **completion** of the Borel measure $\mu$: its preimage is projective and so measurable by hypothesis.

Fix $n$ and set $K_{-n}=\prod_{i\ne n}F_i$, with its coordinate product measure $\mu_{-n}$. For $j\in F_n$ define

$$B_{n,j}=\{y\in K_{-n}:y\text{ extended with coordinate }n\text{ equal to }j\text{ belongs to }A_n\}.$$

The extension map is continuous, and $K_{-n}$ is again homeomorphic to $2^\omega$ by the binary-block construction, omitting block $n$. Hence every $B_{n,j}$ is $\mu_{-n}$-measurable in the completed measure. Under $K\cong F_n\times K_{-n}$ the set $A_n\cap K$ is the disjoint union of $\{j\}\times B_{n,j}$ for $j\in F_n$. Consequently

$$\mu(A_n\cap K)=\frac1{m_n}\sum_{j\in F_n}\mu_{-n}(B_{n,j})
=\frac1{m_n}\int_{K_{-n}}\sum_{j\in F_n}\mathbf1_{B_{n,j}}(y)\,d\mu_{-n}(y).$$

The product identity for completed-measurable $B_{n,j}$ follows by replacing it with a Borel representative modulo a null set; the cylinder over that null set is product-null. This is a finite sum, so no subtle measurability of arbitrary fibers is needed.

For every $y\in K_{-n}$, the line obtained by varying coordinate $n$ is a subset of one of the original coordinate lines in $\omega^\omega$. Narrowness in the original problem therefore bounds the sum of indicators by $k_n$. We conclude

$$\mu(A_n\cap K)\le k_n/m_n<2^{-n-2}.$$

By countable subadditivity,

$$\mu\Bigl(\bigcup_{n<\omega}(A_n\cap K)\Bigr)\le\sum_{n<\omega}2^{-n-2}=1/2.$$

But the assumed cover implies that the union on the left is $K$, of measure $1$. This contradiction proves the theorem.

Finally, PD implies the required measurability of every projective subset of Cantor space, since PD implies universal measurability for projective sets (see Alexander S. Kechris, *Classical Descriptive Set Theory*, Springer, 1995, Theorem 38.17(ii), p. 326, attributing the regularity conclusion to Mycielski–Świerczkowski and Banach–Mazur). Applying the preceding theorem answers the indicated second question affirmatively. No assumption about the existence or measurability properties of a nonprincipal ultrafilter was needed. ∎

## Scope and provenance

The argument is a finite-coordinate probability estimate on a carefully chosen compact product. It deals with the varying finite bounds of Definition 2.9 directly, not just the weaker problem with a common finite bound. The projective regularity theorem is classical and explicitly cited; the contribution here is its short application to Dougherty's exact second question. The original paper proves the analogous analytic/Borel conclusions using ultrafilters (Theorem 6.7, Corollary 6.8 and the discussion thereafter, pp. 25–26), but the open question in §8 is stated for projective sets. No claim is made about arbitrary coordinate fibers that are finite but have no uniform finite bound for that coordinate, or about the first, ultrafilter-measurability question.

The question numbering and page references above are to the accessible arXiv text; the publisher PDF did not load during this check. Searches by title, arXiv ID, DOI, mathematical notation and keyword, including the currently accessible WRS indexes, returned no identified prior answer to this exact implication. This is not a guarantee of priority.


Independent audit: the original question numbered 7 on pp. 41–42 expressly separates the U-measurability question from this implication; Definition 2.9 allows varying finite bounds. The product of finite blocks inherits the original linewise bounds, each section is independently projective via a continuous map, and the finite cylinder sum remains valid in the completion of fair-coin product measure. The measure estimate has sum at most 1/2, whereas a cover has measure 1. Direct Hexagon catalogue searches for `narrow coverings`, `Dougherty`, `math/9602204`, and `projective narrow cover` returned no matching works. The PD regularity theorem is classical, only its precise application is a candidate answer; no claim regarding novelty, first clause, or human peer review.
