# Two normal measures with different generating-set Tukey types

## Questions and strength

Tom Benhamou, James Cummings, Gabriel Goldberg, Yair Hayut, and Alejandro Poveda, *Isomorphism Classes of Generating Sets*, [arXiv:2504.18381v2](https://arxiv.org/abs/2504.18381v2), revised 1 April 2026, §6, p. 25 of the [v2 PDF](https://arxiv.org/pdf/2504.18381v2), asks:

- **Question 6.5:** Can two $\kappa$-complete simple $P_{D_0}$- and $P_{D_1}$-point ultrafilters over one measurable $\kappa$ have non-equivalent Tukey types $D_0,D_1$?
- **Question 6.6(2):** Must $\mathfrak d_\kappa=d(D)$ if a $\kappa$-complete simple $P_D$-point ultrafilter exists?
- **Question 6.6(3):** Must $Sp_T(D)=Sp_T(\mathrm{Cub}_\kappa)$ under the same hypothesis?

Here $d(D)$ denotes the least cardinality of a cofinal subset of $D$. The exact meaning of “simple” is from Definition 1.2, p. 2: a filter $U$ over $\kappa$ is a simple $P_D$-point if some $\subseteq^*$-generating set $\mathcal B\subseteq U$ satisfies $(\mathcal B,\supseteq^*)\cong D$. Almost inclusion is inclusion modulo bounded subsets of $\kappa$. Definition 5.3, p. 20, specifies $Sp_T(D)=\{\lambda:\lambda\text{ regular and }\lambda\le_T D\}$, where a Tukey reduction sends every unbounded subset to an unbounded subset.

Question 6.5 has an affirmative relative-consistency answer, and Question 6.6(2)–(3) have negative relative-consistency answers, all relative to a supercompact cardinal. In fact the ultrafilters in these three answers can both be **normal**, with well-founded $\kappa^+$-directed generating orders. This avoids relying on any ambiguity in the general definition. We do not prescribe in advance the second order's isomorphism type.

The corresponding numbers in [arXiv v1](https://arxiv.org/pdf/2504.18381v1) are Questions 6.7 and 6.8(2)–(3); we use the latest numbering throughout. A separate last section records the elementary counterexample to the literal, $\kappa$-complete-only hypothesis of Question 6.6(1); it does not resolve that part for normal measures.

## 1. The source's model, and preservation of its small character

Invoke the source's consistency theorem, not a new construction of its Mathias iteration. Choose regular cardinals

$$\kappa<\lambda_0<\lambda_1<\lambda_2=\lambda_1^+.$$

By the model of v2 Proposition 5.17 and Theorem 5.19, pp. 23–24, there is (relative to a supercompact cardinal) a model $W$ in which $\kappa$ remains supercompact,

$$\mathfrak b_\kappa=\lambda_0<\mathfrak d_\kappa=\lambda_1<2^\kappa=\lambda_2,$$

and a normal ultrafilter $U_0$ over $\kappa$ has a $\subseteq^*$-generating set of order type $\lambda_0\times\lambda_1$. The same model with the prescribed regular cardinals is explicit in the earlier version, v1 Proposition 5.14 and Theorem 5.16, pp. 22–23. This small ultrafilter is the restriction of a normal measure to the appropriate intermediate Mathias extension; the restriction is normal there because any $\kappa$-length sequence of its members in that intermediate model has its diagonal intersection both in the intermediate model and in the original measure.

We will use one more forcing which is harmless for sets and sequences of length $\kappa$. For preservation of supercompactness, note the exact preparation: v2 Theorem 1.5 and §4.1, proof of Theorem 4.6 (pp. 14–15), first perform the Laver preparation and then a diamond preparation which is $\mu^+$-directed closed for $\mu\ge\kappa$, followed by a $<\kappa$-support Mathias iteration. The Mathias iteration is $\kappa$-directed closed (meaning every directed set of conditions of size $<\kappa$ has a lower bound), by v2 Lemma 3.3(2). In Proposition 5.17 the desired model is obtained by restriction to the downward-closed initial domain $s^*\times D$; Lemma 3.3 applies to that restricted iteration as well. The earlier v1 construction similarly uses a Laver preparation and a $\kappa$-directed closed restricted iteration, §4 and Proposition 5.14. Thus $W$ is an extension of a Laver-prepared model by $<\kappa$-directed closed forcing. Such indestructibility persists after that forcing: if the next forcing is forced to be $<\kappa$-directed closed, their two-step iteration is $<\kappa$-directed closed over the prepared model. We are using closure of the same class of forcing, not claiming that every model with a supercompact cardinal already has this indestructibility property.

It is not in general valid to infer $2^{\lambda_1}<2^{\lambda_2}$ just from $\lambda_1<\lambda_2$. Let $\nu=(2^{\lambda_1})^W$. In $W$, force with the Levy collapse whose conditions are partial functions $p:\lambda_2\rightharpoonup\nu$ with $|\operatorname{dom}(p)|<\lambda_2$, ordered by reverse inclusion. Since $\lambda_2$ is regular, unions of directed sets of fewer than $\lambda_2$ conditions give conditions. This forcing is $<\lambda_2$-directed closed, hence $<\kappa$-directed closed, and adds no sequences of ordinals of length $<\lambda_2$: successively decide their entries and use closure at all limit steps, including the final step.

Let $W'$ be the resulting extension. The generic union is a total surjection $\lambda_2\to\nu$, since extending the domain to include a given input, and extending the range to include a given output, are both dense requirements. No new sequence of ordinals of length $<\lambda_2$ is added, so $\kappa,\lambda_0,\lambda_1,\lambda_2$ remain cardinals, with $\lambda_2$ regular and still $\lambda_1^+$. No new subset of $\lambda_1$ or of $\kappa$ is added. Combining the unchanged set of subsets of $\lambda_1$ with the generic surjection and Cantor's theorem gives

$$2^{\lambda_1}=\lambda_2=2^\kappa<2^{\lambda_2}\qquad (W').$$

The middle equality holds because $\mathcal P(\kappa)$ remains the old set of cardinality $\lambda_2$. We need not preserve any cardinal above $\lambda_2$ of $W$.

There are also no new sequences of length at most $\lambda_1$ of members of $\mathcal P(\kappa)$ or $\kappa^\kappa$, since they can be coded by sequences of ordinals using old well-orders of those unchanged sets. Thus $\mathfrak b_\kappa=\lambda_0$ and $\mathfrak d_\kappa=\lambda_1$ remain as before: their old witnessing families still witness the upper bounds, and any smaller putative witness would already belong to $W$ and have the same boundedness/domination properties. The old $U_0$ is still an ultrafilter since $\mathcal P(\kappa)$ is unchanged, and still normal and $\kappa$-complete because there are no new $\kappa$-length sequences of its members. Its old generating set with order $\lambda_0\times\lambda_1$ still generates it with the original order. Finally $\kappa$ remains supercompact by the preceding Laver-indestructibility argument.

All further assertions will be in $W'$.

## 2. Maximally many normal measures: the standard Laver projection argument

**Lemma.** If $\kappa$ is supercompact, there are $2^{2^\kappa}$ distinct normal ultrafilters on $\kappa$.

We give the classical Laver-function proof to specify exactly which measures are counted. Laver's theorem provides a function $\ell:\kappa\to V_\kappa$ such that for every set $x$ one can take a supercompactness embedding $j:V\to M$ with critical point $\kappa$ and $j(\ell)(\kappa)=x$. One takes a supercompactness measure at a sufficiently large cardinal to cover the hereditary cardinality of $x$. This is the theorem underlying Laver's preparation (R. Laver, *Making the supercompactness of κ indestructible under κ-directed closed forcing*, Israel J. Math. 29 (1978), 385–388, [DOI 10.1007/BF02761175](https://doi.org/10.1007/BF02761175); see also J. D. Hamkins, *A class of strong diamond principles*, [Theorem 1](https://users.math.cas.cz/~jech/library/hamkins/LaverDiamond.pdf)).

Fix an arbitrary $x\subseteq\mathcal P(\kappa)$ and choose such an embedding anticipating $x$. Derive the normal measure $U$ on $\kappa$ by

$$A\in U\quad\Longleftrightarrow\quad\kappa\in j(A),\qquad A\subseteq\kappa.$$

It is a set, since $j$ is the ultrapower by a set supercompactness measure. Let $i:V\to N=\operatorname{Ult}(V,U)$ be the transitive normal ultrapower and $k:N\to M$ the elementary factor, given by $k([f]_U)=j(f)(\kappa)$. Then $ki=j$ and $k(\kappa)=\kappa$: the identity seed $[\mathrm{id}]_U$ of a normal measure is $\kappa$, and its image under $k$ is $\kappa$.

Both $N$ and $M$ contain every subset $A\subseteq\kappa$ of $V$, as witnessed by $A=i(A)\cap\kappa=j(A)\cap\kappa$. They therefore compute the powerset of $\kappa$ correctly, and $k$ fixes that powerset as a set as well as each of its members. Indeed, for $A\subseteq\kappa$, $k(A)\subseteq k(\kappa)=\kappa$ and $\alpha\in k(A)$ iff $\alpha\in A$ for every $\alpha<\kappa$. Likewise if $y\in N$ and $y\subseteq\mathcal P(\kappa)$, then $k(y)=y$ by testing membership of every $A\subseteq\kappa$, all of which are in $N$ and fixed by $k$.

Now $y=i(\ell)(\kappa)$ satisfies $k(y)=x$. Elementarity gives $y\subseteq\mathcal P(\kappa)^N=\mathcal P(\kappa)^V$, so the observation just made shows $i(\ell)(\kappa)=y=x$. Thus **every** member $x$ of $\mathcal P(\mathcal P(\kappa))$ is the single specified value $i_U(\ell)(\kappa)$ for some normal measure $U$ on $\kappa$. Different $x$ require different measures. Since there are at most $2^{2^\kappa}$ subsets of $\mathcal P(\kappa)$, this proves the lemma. The conclusion concerns measures on $\kappa$ itself, not only fine measures on a larger $P_\kappa(\theta)$. ∎

## 3. At least one normal measure has maximal character

Let $\chi^*(U)$ be the smallest size of a $\subseteq^*$-generating set for a uniform ultrafilter $U$ over $\kappa$. Such a set $\mathcal B$ uniquely determines $U$, since

$$A\in U\quad\Longleftrightarrow\quad(\exists B\in\mathcal B)\ B\subseteq^* A.$$

The forward implication is generation; conversely, $U$ contains every tail, so deleting a bounded initial segment of $B$ yields an element of $U$ actually contained in $A$.

In $W'$, the set of subsets of $\kappa$ has size $\lambda_2$. The number of families of these sets of size at most $\lambda_1$ is at most

$$\lambda_2^{\lambda_1}=(2^{\lambda_1})^{\lambda_1}=2^{\lambda_1}=\lambda_2,$$

using §1 (counting the empty family separately if necessary). The number of normal measures with $\chi^*(U)\le\lambda_1$ is thus at most $\lambda_2$. But §2 yields $2^{2^\kappa}=2^{\lambda_2}>\lambda_2$ normal measures. At least one, say $U_1$, has $\chi^*(U_1)>\lambda_1$. Since $\lambda_2=\lambda_1^+$ and there are only $\lambda_2$ subsets of $\kappa$, it follows that

$$\chi^*(U_1)=\lambda_2.$$

On the other hand $U_0$ has a generating order $D_0=\lambda_0\times\lambda_1$, of cofinality $\lambda_1$, so $\chi^*(U_0)=\lambda_1$. The product has cofinality $\lambda_1$ since its second projection is cofinal in the regular cardinal $\lambda_1$ and its whole cardinality is $\lambda_1$.

## 4. Genuine well-founded generating orders and their spectra

For a uniform ultrafilter $U$, define the directed partial order $P_U=(U/={}^{*},\supseteq^*)$, identifying two sets if their symmetric difference is bounded. This is an actual partial order after taking the quotient. Its cofinality equals $\chi^*(U)$, because choosing a representative of every element of a cofinal subset yields a generating set, and each generating set projects onto a cofinal subset.

If $U$ is normal, $P_U$ is $\kappa^+$-directed. Indeed, an arbitrary at-most-$\kappa$-sized family of members of $U$ can be indexed by $\kappa$ with repetitions or padding by the full set. Its diagonal intersection belongs to $U$ by normality and is almost included in each member of the family, hence supplies an upper bound.

Every directed partial order $P$ has a well-founded cofinal subset: scan a fixed well-order of $P$, inserting a point only if it is not below any earlier inserted point. Every omitted point is below an inserted point, giving cofinality. If two inserted points satisfy $p<q$, then $p$ must have been inserted before $q$ (otherwise it would have been omitted). A strict descending chain of inserted points would therefore give a strict descending sequence of the ordinal indices of their insertions, impossible. If $P$ is $\kappa^+$-directed, a cofinal subset is likewise $\kappa^+$-directed: bound the given family in $P$, then take a cofinal element above that bound.

Apply this to $P_{U_1}$ and let $D_1$ be the resulting well-founded cofinal suborder, of cofinality $\lambda_2$. Choosing one representative from each class in $D_1$ gives a set $\mathcal B_1\subseteq U_1$ with $(\mathcal B_1,\supseteq^*)\cong D_1$. Cofinality means $\mathcal B_1$ generates $U_1$. Thus $U_1$ is literally a simple $P_{D_1}$-point in the source's definition, with $D_1$ well-founded and $\kappa^+$-directed. This is not merely a statement about a non-antisymmetric preorder.

The needed spectrum facts for exactly the source's Tukey convention are elementary:

1. If $D$ has regular cofinality $\lambda$, then $\lambda\in Sp_T(D)$. Enumerate a cofinal set $(c_\alpha:\alpha<\lambda)$. For every $\alpha<\lambda$ choose $x_\alpha\in D$ not below any $c_\beta$ with $\beta<\alpha$, possible since the initial family is not cofinal. If $d\in D$ bounds a family of the $x_\alpha$'s, choose $\beta<\lambda$ with $d\le c_\beta$. All the corresponding indices are at most $\beta$. Hence no $\lambda$-sized set of indices yields a bounded family, exactly Definition 5.3.
2. If $d(D)<\lambda$ and $\lambda$ is regular, then $\lambda\notin Sp_T(D)$. Otherwise for a proposed Tukey reduction $f:\lambda\to D$ and a cofinal family $(c_i:i<d(D))$, every set $\{\alpha:f(\alpha)\le c_i\}$ is bounded in $\lambda$. These fewer than $\lambda$ bounded sets cover $\lambda$, contradicting regularity.

Thus $\lambda_2\in Sp_T(D_1)$ and $\lambda_2\notin Sp_T(D_0)$. The source's club-filter characterization (v2 Proposition 5.18, p. 24) gives $d(\mathrm{Cub}_\kappa,\supseteq^*)=\mathfrak d_\kappa=\lambda_1$, so $\lambda_2\notin Sp_T(\mathrm{Cub}_\kappa)$.

We have proved these conclusions in a single model relative to a supercompact cardinal:

- **Question 6.5:** yes. The two *normal* simple points have $D_0\not\equiv_T D_1$, since their Tukey spectra differ at $\lambda_2$.
- **Question 6.6(2):** no. For the normal simple $P_{D_1}$-point, $d(D_1)=\lambda_2>\lambda_1=\mathfrak d_\kappa$.
- **Question 6.6(3):** no. For that same normal simple point, $\lambda_2\in Sp_T(D_1)\setminus Sp_T(\mathrm{Cub}_\kappa)$.

This does not assert that $D_1$ is isomorphic to a specified finite product of regular cardinals.

## 5. Scope of the remaining first equality

Read literally, Question 6.6(1) asks whether $\mathfrak b_\kappa=\min Sp_T(D)$ follows from existence of a $\kappa$-complete simple $P_D$-point, without normality or a $P$-point hypothesis.

For that exact weaker hypothesis there is an elementary counterexample at any measurable $\kappa$. Let $U$ be a normal measure there. Form its Fubini square $H=U\cdot U$ on $\kappa\times\kappa$, where $B\in H$ iff $\{i:B_i\in U\}\in U$, with $B_i=\{j:(i,j)\in B\}$. This is a uniform $\kappa$-complete ultrafilter: for fewer than $\kappa$ sets in $H$ first intersect their $U$-large sets of row indices and then in each of those rows intersect the corresponding sets from $U$. The ultrafilter property follows from complementing the rows. Transport it by any bijection $\kappa\times\kappa\to\kappa$. Since $\kappa$ is regular, the ideal of sets of cardinality less than $\kappa$ transports exactly to the bounded ideal.

For $\alpha<\kappa$, the set $A_\alpha=\{(i,j):i\ge\alpha\}$ belongs to $H$. For any $B\in H$, some row $B_i$ is in $U$, hence has size $\kappa$. Whenever $\alpha>i$, $B\setminus A_\alpha$ contains this entire row of size $\kappa$. Therefore the $A_\alpha$ give a $\kappa$-long increasing sequence in the reverse-almost-inclusion order such that no $\kappa$-sized subfamily has an upper bound. Conversely $\kappa$-completeness ensures that fewer than $\kappa$ members always have an upper bound. Choose a well-founded cofinal subset $D$ of the almost-inclusion quotient, by the scan of §4, and representatives to realize the simple $P_D$-point property. The source's Remark 5.11 identifies the Tukey types of cofinal suborders, so $\min Sp_T(D)=\kappa$. But any sequence $(f_\alpha:\alpha<\kappa)$ of functions in $\kappa^\kappa$ has the eventual upper bound $\xi\mapsto\sup\{f_\alpha(\xi):\alpha\le\xi\}+1$, whose values are below $\kappa$ by regularity. Thus $\mathfrak b_\kappa>\kappa$ and the literal equality fails.

This last example is **not** a normal measure or a $\kappa^+$-directed simple point; it uses $\kappa\in Sp_T(D)$. If the intended version of Question 6.6(1) is restricted to normal measures or $P$-points (as the original paper's own constructed ultrafilters are), that stronger problem is not addressed here. In contrast, §§1–4 answer Question 6.5 and the other two equalities even with normal measures and well-founded $\kappa^+$-directed generating orders.

## Provenance

The proof uses the existing small-character model and classical Laver function theorem, followed by a closed collapse and counting argument. It does not rely on extending the source's Mathias construction to include a second specially prescribed order. Public searches by source ID, title, authors and question numbers, and the accessible WRS indexes, disclosed no identified prior answer to the normal-measure version of these exact questions; this is not a claim of guaranteed novelty.


Independent mathematical audit: the revised source v2 explicitly asks Q6.5 and Q6.6(1)–(3), has the small character model in 5.17/5.19, the arbitrary regular sizes in the earlier 5.14, normal generation in Corollary 4.10, Laver preparation at pp. 14–15 and closure in Lemma 3.3(2). The extra collapse is <λ₂-directed closed, adds no shorter ordinal sequences, preserves λ₂ and the original normal measure, and ensures 2^{λ₁}=λ₂<2^{λ₂}. The classical Laver projection counting argument is checked: the factor fixes κ, each subset of κ, and every set of such subsets in its domain because both models contain all subsets of κ. The generating order is an antisymmetric well-founded cofinal suborder of the quotient, not a presupposed product. The spectrum separation is at the regular λ₂. The Fubini square is explicitly limited to the literal κ-complete hypothesis; no normal solution to part (1) asserted. Direct Hexagon catalogue checks for `2504.18381`, the article title, `normal measures Tukey`, `Benhamou Cummings Goldberg`, and `simple P point` returned no matching works; no guarantee of priority, external peer review, or Lean verification.


**Follow-up:** [NormalMeasureSmallSpectrum.md](NormalMeasureSmallSpectrum.md) now supplies a countermodel to Question 6.6(1) even for normal measures, using a separate forcing extension. The original manuscript above retains its exact scope; the two papers together address all three subquestions of Q6.6.
