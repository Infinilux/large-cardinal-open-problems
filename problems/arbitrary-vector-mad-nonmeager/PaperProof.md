# A nonmeagerness lower bound for arbitrary MAD families of vector subspaces

## 1. Question and result

Clement Yung, *Full mad families of vector spaces and two local Ramsey theories*,
Fundamenta Mathematicae **274** (2026), 237–285,
[DOI 10.4064/fm250607-18-3](https://doi.org/10.4064/fm250607-18-3),
[arXiv:2503.24207v5](https://arxiv.org/pdf/2503.24207v5), asks in **Problem 8.2**
(p. 48 of the preprint) whether ZFC proves
\[
 \operatorname{non}(\mathcal M)\leq\mathfrak a^*_{\mathrm{vec},F}.
\]
Here \(E\) is an \(F\)-vector space of dimension \(\aleph_0\), \(F\) is
countable (possibly finite), and \(\mathfrak a^*_{\mathrm{vec},F}\) is the
least cardinality of an **infinite** maximal almost disjoint family of
arbitrary infinite-dimensional subspaces of \(E\). Two such subspaces
are almost disjoint when their intersection is finite-dimensional.
The previously established lower bound concerned
\(\mathfrak a_{\mathrm{vec},F}\), in which the members must be block
subspaces; see I. B. Smythe, *Madness in vector spaces*, J. Symbolic
Logic **84** (2019), 1590–1611,
[arXiv:1712.00057](https://arxiv.org/pdf/1712.00057), Corollary 2.11.

**Answer (affirmative, in ZFC).** In fact, suppose that \(\mathcal A\) is a
pairwise almost disjoint family of infinite-dimensional subspaces with
\[
2\leq|\mathcal A|<\operatorname{non}(\mathcal M).
\]
For *any* two distinct prescribed members \(A_0,A_1\in\mathcal A\),
there is an infinite-dimensional block subspace \(X\subseteq A_0+A_1\)
almost disjoint from every member of \(\mathcal A\).
In particular, \(\mathcal A\cup\{X\}\) is a proper almost disjoint
extension of \(\mathcal A\).

No block assumption is made on the input subspaces. The two-member
restriction is essential for the strengthened formulation: the
singleton family \(\{E\}\) is maximal, but does not contribute to the
infinite MAD cardinal. The argument below works for any field if
\(\dim E=\aleph_0\); the source's countable-field case is immediate.

## 2. The category-theoretic combinatorial input (meager ideal)

We use the following classical characterization of the uniformity of
the meager ideal by finite-set-valued predictors. For
\(h:\omega^{<\omega}\to\omega\), an \(h\)-slalom predictor is a map
\(\pi:\omega^{<\omega}\to[\omega]^{<\omega}\) such that
\(|\pi(s)|\leq h(s)\) at every node \(s\).

**Predictor avoidance theorem (Brendle–Spinas–Zhang).**
If \(\mathcal P\) is a family of \(h\)-slalom predictors with
\(|\mathcal P|<\operatorname{non}(\mathcal M)\), then there is
\(g\in\omega^\omega\) such that for every \(\pi\in\mathcal P\),
\[
 \exists N\ \forall n\geq N\quad
 g(n)\notin\pi(g\restriction n).
 \tag{1}
\]
This is Theorem 2.1, (i) implies (v), of J. Brendle, O. Spinas and
Y. Zhang, *Uniformity of the meager ideal and maximal cofinitary
groups*, J. Algebra **232** (2000), 209–225, p. 212,
[DOI 10.1006/jabr.2000.8396](https://doi.org/10.1006/jabr.2000.8396)
([author paper repository, theorem page](https://openaccess.bilgi.edu.tr/bitstreams/f09c451d-197a-4f5e-917b-9379721e05dc/download#page=4)).
The same implication in the increasing-function formulation is stated
as Theorem 39 in O. Guzmán, *Katětov order on MAD families*,
[DOI 10.1017/jsl.2023.25](https://doi.org/10.1017/jsl.2023.25).
In the finite-family case one can also choose a value outside the
finitely many predictions at each successive step.

It matters that the *same width function* \(h\) bounds all predictors.
We do not assume \(|\mathcal A|<\mathfrak b\), nor use an unjustified
avoidance statement for arbitrarily wide slaloms.

## 3. A rank bound on affine bad choices

For subspaces \(P,V,S\leq E\) with \(S\) finite-dimensional and
\(d=\dim(V\cap P)<\infty\), the map
\[
 V\cap(P+S)\longrightarrow (P+S)/P,\qquad v\longmapsto v+P
\]
has kernel \(V\cap P\), while the image of \(S\) spans the target.
Consequently
\[
 \dim(V\cap(P+S))\leq d+\dim S.
 \tag{2}
\]
This elementary inequality is valid without any block property.

Suppose \(v_i\in V\) (\(i<\omega\)) are linearly independent and
\(u\in E\) is fixed. Let
\[
 B=\{i<\omega:u+v_i\in P+S\}.
\]
If \(B\ne\varnothing\), fix \(i_0\in B\). Then
\[
 v_i-v_{i_0}\in V\cap(P+S)\qquad(i\in B\setminus\{i_0\}).
\]
The displayed difference vectors are linearly independent, since
the \(v_i\)'s are linearly independent. By (2),
\[
 |B|\leq d+\dim S+1.
 \tag{3}
\]
The same bound is trivial if \(B=\varnothing\). The summand \(d\) will
be a finite constant for each original subspace, rather than a
function varying with the construction stage.

## 4. Constructing all possible finite choices

Fix a basis \((e_k)_{k<\omega}\) of \(E\). For a nonzero vector \(x\)
write \(\operatorname{supp}(x)\) for its finite nonempty support in
this basis; \(x<y\) means
\(\max\operatorname{supp}(x)<\min\operatorname{supp}(y)\).

Every infinite-dimensional subspace \(W\leq E\) has infinite-dimensional
intersection with each coordinate tail
\(\operatorname{span}\{e_k:k>m\}\): projection onto the first \(m+1\)
coordinates has finite-dimensional image. In particular, inside any
such tail of \(W\), an infinite block sequence can be chosen by
recursion.

Take the two prescribed distinct members \(A_0,A_1\) of \(\mathcal A\).
Since \(\dim(A_0\cap A_1)<\infty\), choose an infinite-dimensional
block subspace \(U\leq A_0\) for which
\[
 U\cap A_1=\{0\}.
 \tag{4}
\]
For example, first take a linear complement of \(A_0\cap A_1\) in
\(A_0\), then choose an infinite block sequence in that complement.
Set \(V=A_1\). Crucially, we shall always take the variable part of
each candidate from this *one fixed* \(V\), rather than from a
different original member at each stage.

Associate with each finite sequence \(s\in\omega^{<\omega}\) a
finite block sequence \(\mathbf x_s=(x_{s,0},\ldots,x_{s,n-1})\),
where \(n=|s|\), coherently under extension of \(s\). Begin with
\(\mathbf x_{\varnothing}\) empty. Given \(\mathbf x_s\), let
\[
 L_s=\operatorname{span}\mathbf x_s .
\]
Choose a nonzero \(u_s\in U\) whose support is strictly after all
supports in \(\mathbf x_s\) (with no restriction when \(s\) is
empty). Choose an infinite block sequence \((v_{s,i})_{i<\omega}\)
in \(V\) supported entirely after \(u_s\). For each \(i\), put
\[
 \mathbf x_{s^\frown i}
 =\mathbf x_s^\frown(u_s+v_{s,i}).
 \tag{5}
\]
All these choices are made before any predictors are selected.
They exist by the tail observation, at every node, and the tree of
finite sequences is countable. The supports of \(u_s\) and \(v_{s,i}\)
are disjoint, so the sum is nonzero and follows all previous
vectors. Thus (5) maintains the required block sequence and
coherence. Also \(\dim L_s=|s|\).

For every \(\alpha\in\mathcal A\setminus\{V\}\), let
\[
 d_\alpha=\dim(\alpha\cap V)<\infty .
\]
The exact forbidden indices at a node are
\[
 B_\alpha(s)=\{i<\omega:u_s+v_{s,i}\in\alpha+L_s\}.
\]
Because the \(v_{s,i}\)'s are linearly independent, (3) gives
\[
 |B_\alpha(s)|\leq d_\alpha+|s|+1.
 \tag{6}
\]
This bound does not require \(\alpha\) to be a block subspace.
Choose the common width \(h(s)=2|s|+2\) and define
\(\pi_\alpha(s)\) to be the first \(\min(h(s),|B_\alpha(s)|)\)
elements of \(B_\alpha(s)\) in the natural order. Each is an
\(h\)-slalom predictor. For all nodes with \(|s|\geq d_\alpha\),
(6) ensures
\[
 \pi_\alpha(s)=B_\alpha(s).
 \tag{7}
\]
In particular, truncation happens only at finitely many *levels*
for each fixed \(\alpha\), independently of the branch.

## 5. Choosing a successful branch and obtaining disjointness

Apply (1) to the predictors
\(\{\pi_\alpha:\alpha\in\mathcal A\setminus\{V\}\}\).
Their cardinality is no greater than \(|\mathcal A|\), so we obtain
\(g\in\omega^\omega\) eventually avoiding each predictor. Along the
branch \(g\), set
\[
 u_n=u_{g\restriction n},\qquad
 v_n=v_{g\restriction n,g(n)},\qquad
 x_n=u_n+v_n,\qquad
 X=\operatorname{span}\{x_n:n<\omega\}.
 \tag{8}
\]
By (5), \((x_n)\) is a block sequence, so \(X\) is
infinite-dimensional, and \(X\leq U+V\leq A_0+A_1\).

**The exceptional member \(V=A_1\).**
Modulo \(V\), the vector \(x_n\) equals \(u_n+V\).
By construction the \(u_n\)'s have pairwise disjoint supports, hence
are linearly independent in \(U\). By (4) their images in \(E/V\)
remain linearly independent. Every nonzero finite combination of
the \(x_n\)'s therefore has nonzero image in \(E/V\), proving
\(X\cap V=\{0\}\).

**All other members.**
Fix \(\alpha\in\mathcal A\setminus\{V\}\).
Choose \(N_\alpha\geq d_\alpha\) so that (1) holds from stage
\(N_\alpha\) onward for \(\pi_\alpha\). Combining (7) and (8), for
all \(n\geq N_\alpha\) we have
\[
 x_n\notin\alpha+\operatorname{span}\{x_j:j<n\}.
 \tag{9}
\]
If a nonzero vector \(w\in X\cap\alpha\) had a representation
\(w=\sum_{j\leq n}c_jx_j\) with \(c_n\ne0\) and
\(n\geq N_\alpha\), solving for \(x_n\) would put it in the
right-hand subspace in (9), a contradiction.
Thus
\[
 X\cap\alpha\ \subseteq\
 \operatorname{span}\{x_j:j<N_\alpha\},
\]
so the intersection has finite dimension. This argument includes
the original member \(A_0\), whose intersection with \(V\) is
finite-dimensional.

We have exhibited the required new block subspace \(X\).
Since its intersection with every old member is finite-dimensional,
\(X\notin\mathcal A\). This proves the theorem and hence
\[
 \boxed{\operatorname{non}(\mathcal M)
             \leq\mathfrak a^*_{\mathrm{vec},F}}
 \qquad\text{in ZFC}.
\]

## 6. Scope, prior work, and checks

The key step is the fixed-two-members construction: when \(V\) is
held fixed, each \(\dim(V\cap\alpha)\) is a finite *constant*. The
affine choice \(u_s+v_{s,i}\) protects \(V\) itself via (4), while
the differences of forbidden candidates give the common eventual
slalom-width bound. This bypasses the failure for arbitrary
subspaces of Smythe's block-specific Lemma 2.3(b).

The finite-dimensional intersection argument is closely related to
Jeffery Mensah's [February 2025 MathOverflow answer to Yung](https://mathoverflow.net/questions/487611/almost-disjoint-family-of-vector-subspaces/487733), which establishes that countably infinite
almost disjoint families of general subspaces are never maximal.
This is also used in Yung's paper. We do not claim that countable
case or the Brendle–Spinas–Zhang predictor theorem as new.
The proof above treats all families of size below
\(\operatorname{non}(\mathcal M)\), including models where
\(\mathfrak b<\operatorname{non}(\mathcal M)\), and answers the
explicit stronger Problem 8.2.

We checked the March 2026 arXiv v5 original question and definition,
the 2026 publication metadata and author's
[publication list](https://clementyung.github.io/research-talks/),
public searchable literature and the WRS answer/paper indexes.
No exact answer to Problem 8.2 was found there; the published final
full text is subscription-restricted and was not independently
read. The public MathOverflow answer cited above is an important
prior result but addresses only countable families. This is a
candidate paper proof, using a cited classical ZFC theorem, not a
claim of human peer review or Lean verification.

The separate open questions of equality
\(\mathfrak a^*_{\mathrm{vec},F}=\mathfrak a_{\mathrm{vec},F}\),
existence of non-full MAD families (Problem 8.1), and Solovay-model
MAD families (Problem 8.3) are not settled by this result.
