# A tall Borel ideal with singular cofinality separates the two cofinality invariants

**Source and claimed answer.** Aleksander Cieślak, Takehiko Gappo, Arturo Martínez-Celis, and Miha E. H. Yamazoe (author names as in the source), *Cardinal invariants of idealized Miller null sets*, [arXiv:2601.07428, Question 3.22](https://arxiv.org/pdf/2601.07428#page=17): can a tall Borel ideal \(I\) on \(\omega\) consistently have \(\operatorname{cof}^*(I)<\operatorname{cof}^*_\omega(I)\)? **Yes, relative to ZFC**, via a finite-exception sum of the fragmented ideals in the Hrušák–Rojas-Rebolledo–Zapletal model. In that model the example has \(\operatorname{cof}^*(I)=\aleph_\omega<\operatorname{cof}^*_\omega(I)\). Internally independently checked paper proof; external peer review pending.

We use the exact notation of Definition 3.1: \(A\subseteq^*B\) means that \(A\setminus B\) is finite. The cardinal \(\operatorname{cof}^*(I)\) is the size of a smallest family cofinal in \(I\) under \(\subseteq^*\). The cardinal \(\operatorname{cof}^*_\omega(I)\) is the size of a smallest family \(\mathcal U\subseteq[I]^\omega\) such that for every countable infinite \(\mathcal D\subseteq I\), there is \(U\in\mathcal U\) with the property that for each \(D\in\mathcal D\) there is \(B\in U\) with \(D\subseteq^* B\). We work in ZFC; a tall ideal contains an infinite subset of every infinite subset of the underlying countable set and contains all finite sets.

## 1. A ZFC construction from countably many ideals

Suppose that \(I_n\) (\(n<\omega\)) are tall Borel ideals on \(\omega\) such that
\[
 \mathfrak d\le\kappa_0<\kappa_1<\cdots,\qquad
 \kappa_n=\operatorname{cof}^*(I_n).
\]
Put \(\lambda=\sup_n\kappa_n\). On \(\omega\times\omega\), for \(A\subseteq\omega\times\omega\) let \(A_n=\{m:(n,m)\in A\}\), and define
\[
 J=\{A:(\forall n\ A_n\in I_n)\land
             (\exists N\ \forall n\ge N\ A_n\text{ is finite})\}.
\]
This is a proper ideal containing all finite sets, by closure of each \(I_n\) under subsets and finite unions. It is Borel: the first condition is a countable intersection of inverse images of Borel ideals under continuous section maps, and the second is a countable union of countable intersections of inverse images of \(\mathrm{Fin}\). It is tall: if some vertical section of an infinite set is infinite, use tallness of \(I_n\) in that section; otherwise take one element from each of infinitely many nonempty sections to obtain an infinite member of \(J\). A bijection \(\omega\to\omega\times\omega\) transports \(J\) to a tall Borel ideal on \(\omega\) and preserves the invariants.

**Claim 1.** \(\operatorname{cof}^*(J)=\lambda\).

For the lower bound, fix \(n\). Every \(C\in I_n\), supported on row \(n\), gives a member of \(J\). If \(\mathcal B\subseteq J\) is cofinal mod finite, its projections \(\{B_n:B\in\mathcal B\}\) must be cofinal mod finite in \(I_n\). Thus \(|\mathcal B|\ge\kappa_n\) for every \(n\), hence \(|\mathcal B|\ge\lambda\).

For the upper bound let \(\mathcal B_n\subseteq I_n\) be cofinal mod finite with \(|\mathcal B_n|=\kappa_n\), and choose a dominating family \(F\subseteq\omega^\omega\) of size \(\mathfrak d\). Consider all sets \(B(E,(b_n)_{n\in E},h)\) given by:
* \(E\subseteq\omega\) finite;
* \(b_n\in\mathcal B_n\) for \(n\in E\);
* \(h\in F\);
* its row \(n\) is \(b_n\) for \(n\in E\), and \([0,h(n)]\) for \(n\notin E\).

These sets belong to \(J\). Their total number is at most \(\lambda\), because only finitely many \(\kappa_n\)-sized choices and one \(\mathfrak d\)-sized choice are made at a time. Given any \(A\in J\), take \(E\) to contain its finitely many infinite rows. Choose \(b_n\) with \(A_n\subseteq^*b_n\) for each \(n\in E\), and an \(h\) dominating the function \(n\mapsto\max(A_n\cup\{0\})\) outside \(E\) (extend by zero on \(E\)). All but finitely many of the remaining finite rows are contained in \([0,h(n)]\); the discrepancies in the finitely many exceptions, including the finitely many mod-finite differences on \(E\), form a finite subset of \(\omega\times\omega\). Thus \(A\subseteq^*B(E,(b_n),h)\). The claim follows.

**Claim 2.** \(\operatorname{cof}^*_\omega(J)>\lambda\).

This follows from Claim 1, \(\operatorname{cf}(\lambda)=\omega\), and the original authors' Remark 3.23 that \(\operatorname{cof}^*_\omega(J)\) has uncountable cofinality. For completeness, here is a direct diagonal proof not requiring that fact.

Suppose that \(\mathcal U=\{U_\alpha:\alpha<\lambda\}\) is a purported witnessing family of countable subfamilies of \(J\), padding with repetitions if it has fewer than \(\lambda\) members. Set \(\mu_0=\aleph_0\) and \(\mu_n=\kappa_{n-1}\) for \(n\ge1\) (one may use any increasing sequence with \(\mu_n<\kappa_n\) and supremum \(\lambda\)). For each \(n\), the row projections
\[
 \{B_n:\alpha<\mu_n,\ B\in U_\alpha\}
\]
have cardinality at most \(\mu_n\cdot\aleph_0<\kappa_n\). They are not cofinal mod finite in \(I_n\). Select \(C_n\in I_n\) not almost contained in any of these projections. We may take \(C_n\) infinite; a finite set is almost contained in every set, and tallness gives infinite members if the collection of projections is empty. Let \(D_n=\{n\}\times C_n\in J\). For any \(\alpha<\lambda\), choose \(n\) so large that \(\alpha<\mu_n\). Then \(D_n\not\subseteq^*B\) for every \(B\in U_\alpha\), by the construction of \(C_n\). So no \(U_\alpha\) covers \(\{D_n:n<\omega\}\) in the required sense, a contradiction. \(\square\)

## 2. The required forcing model already exists

Use Hrušák, Rojas-Rebolledo and Zapletal, [*Cofinalities of Borel ideals*, Math. Log. Quart. (2014), DOI 10.1002/malq.201200079, Definition 3.1 and Theorem 3.4](https://people.clas.ufl.edu/zapletal/files/malq201200079.pdf), with the more detailed [author preprint, Lemmas 3.5, 3.10–3.11 and the proof of Theorem 3.4](https://www.matmor.unam.mx/~michael/preprints_files/HrusakRojasZapletal.pdf#page=12). Start with a GCH model (CH suffices for the framework of their theorem). They construct a family of ideals \(I_{u_\alpha}\) indexed by \(\alpha<\omega_1\), and a cardinal-preserving countable-support product extension simultaneously satisfying
\[
 \operatorname{cof}(I_{u_\alpha})=\aleph_{\alpha+1}.
\]
Here \(I_u\) is defined on \(\bigcup_{i\in u}a_i\) for infinite \(u\subseteq\omega\), using finite blocks \(a_i\) and the condition that \(\sup_{i\in u}\log_{g(i)}|A\cap a_i|\) be finite (with zero norm on the empty set). It is \(F_\sigma\) by the uniform integer bound on finite-block norms. It is tall: every infinite set has points in infinitely many finite blocks, and choosing at most one point in each such block gives norm zero and an infinite set in \(I_u\). These properties continue to hold in the extension. Transport each \(I_u\) to \(\omega\) by an enumeration of its domain.

For any ideal on a countable set, a \(\subseteq^*\)-cofinal family is promoted to a \(\subseteq\)-cofinal family by including all finite modifications by addition of finite sets. Since the displayed ordinary cofinalities are uncountable, \(\operatorname{cof}^*(I_{u_\alpha})=\operatorname{cof}(I_{u_\alpha})\).

We also need that the chosen product extension has small \(\mathfrak d\). This is true because the actual tree product used by HRZ is \(\omega^\omega\)-bounding, not simply because individual factors are bounding. Here is a verification. In the preprint, Lemma 3.5 presents a dense suborder of each factor as finitely branching large trees: every node of a condition has a descendant split with arbitrarily high finite-block norm. The proof of Lemma 3.11 uses the usual countable-support product fusion on these trees.

Explicitly, let \(p\) be a product condition forcing that \(\dot h\in\omega^\omega\). Construct decreasing conditions with finite increasing sets of active coordinates and a finite protected front in each active tree. Choose the active coordinates by dovetailing enumerations of all countable supports introduced so far, so every coordinate that ever appears eventually becomes active and stays active. At stage \(k\), below each leaf of each active front choose a split of norm at least \(k\) (and at least enough to split nontrivially), and preserve the finitely many immediate successors of that split as the new front. The possible tuples of front nodes in the finitely many active coordinates form a finite product. For each tuple in turn, restrict the condition to its designated cones, refine to decide \(\dot h(k)\), and paste the refinements into those cones while leaving the other active front cones intact; outside active coordinates refine globally and retain any new coordinates. Pasting gives large trees, since every front cone is itself a condition and all retained branches extend such a cone. Later pastings only shrink trees or add support, so they do not invalidate decisions already forced on earlier tuples. At the end of the stage any further condition below some tuple forces \(\dot h(k)\) to be one of the finitely many decided values. Use the same routine at every stage, expanding each protected front without deleting any earlier protected branching. The coordinatewise fusion on the countable union of supports is a product condition: for each coordinate added, the retained protected splits eventually have arbitrarily large norm below every surviving node. This uses finite branching and the large-tree definition, and works equally for different \(u_\alpha\)'s. The fusion forces \(\dot h(k)\) bounded by the maximum of the finite list recorded at each stage \(k\), a ground-model function. Thus the mixed countable-support product is bounding. This is also the compact continuous-reading principle invoked in HRZ's proofs; we do not rely on an invalid general principle that arbitrary countable-support products of bounding posets are bounding.

The ground-model family of all ground-model functions, of size \(\aleph_1\), remains dominating, since the product is bounding and preserves cardinals. Thus \(\mathfrak d=\aleph_1\) in the extension.

Choose \(I_n=I_{u_{n+1}}\), giving
\[
 \kappa_n=\operatorname{cof}^*(I_n)=\aleph_{n+2},
 \qquad \mathfrak d=\aleph_1.
\]
All hypotheses of §1 hold and \(\lambda=\aleph_\omega\). Consequently the resulting tall Borel ideal \(J\), transported to \(\omega\), satisfies
\[
 \operatorname{cof}^*(J)=\aleph_\omega
 <\operatorname{cof}^*_\omega(J).
\]
This is the requested relative consistency statement.

## Attribution and provisional source audit

The forcing model and fragmented ideals are entirely due to HRZ; the contribution here is the finite-exception sum and its two cofinality computations. The original authors' Remark 3.23 gives a non-Borel example and the cofinality observation, not the Borel construction above. No additional beyond-ZFC consistency hypothesis is introduced.

The arXiv source's definitions and question, the HRZ original preprint and journal version were checked independently. The WRS paper and answer JSON indices (13,537 papers / 19,716 answers on 27 Dec 2026 UTC) had no match for arXiv:2601.07428 or the source title/authors and tall Borel ideal cofinality terms. Author/title/question-number searches and the available author page did not locate a matching earlier answer; in particular the preprint is currently v1. This bounded investigation is not a guarantee of priority or independent publication.
