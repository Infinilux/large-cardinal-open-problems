# Both well-orderable poset dichotomies in the Feferman–Lévy model

**Original question.** A. Banerjee, *Partition models, Permutations of infinite sets without fixed points, and weak forms of AC*, [arXiv:2109.05914v4](https://arxiv.org/pdf/2109.05914v4), 15 June 2023, §7, p. 14, Question 7.3. In [version 3](https://arxiv.org/pdf/2109.05914v3), p. 11, it is Question 7.4; that version is also in the [Hungarian Academy repository](https://real.mtak.hu/166379/). We use the most recent arXiv numbering.

The question concerns two assertions restricted to well-orderable partial orders:

- (*) Finite antichains and at most countable chains imply that the whole partial order is at most countable.
- (**) At most countable antichains and finite chains imply the same conclusion.

Are either of them valid in the Feferman–Lévy symmetric model, where the first uncountable ordinal is singular?

**Answer:** both are valid. In fact, the Erdős–Dushnik–Miller partition relation holds for every infinite well-orderable cardinal in that model. The proof is a short application of the standard finite-stage localization property; we prove the needed property explicitly and explain why the witnesses obtained using choice in a finite stage are also present in the symmetric model.

## 1. The symmetric model and its finite stages

Let \(V\models\mathrm{ZFC}\) be the ground model; one may start with GCH as in the usual construction. Work with the finite-support product
\[
\mathbb P=\prod_{n<\omega}^{\mathrm{FS}}\operatorname{Fn}(\omega,\aleph_n^V,{<}\omega),
\]
where each factor consists of finite partial functions from \(\omega\) into the displayed ground ordinal, ordered by reverse inclusion. Equivalently, a condition is a finite array of triples \((n,i,\beta)\) with \(\beta<\aleph_n^V\) and at most one value at each pair \((n,i)\).

The group \(\mathscr G=\prod_{n<\omega}\operatorname{Sym}(\omega)\) acts independently on the columns in each row: for \(\pi=(\pi_n)_{n<\omega}\),
\[
 \pi p=\{(n,\pi_n(i),\beta):(n,i,\beta)\in p\}.
\]
Put \(H_m=\{\pi\in\mathscr G:\forall n<m\;\pi_n=\mathrm{id}\}\). These are decreasing normal subgroups, so they generate a normal filter of subgroups. Take a \(V\)-generic filter \(G\subseteq\mathbb P\), and let \(M\) be the class given by evaluating the hereditarily symmetric names for this system in \(G\). By the symmetric extension theorem, \(M\models\mathrm{ZF}\).

For \(m<\omega\), let \(\mathbb P_m\) be the product restricted to the rows \(n<m\), and let \(G_m\) be the projected generic. Write \(V_m=V[G_m]\). Every \(V_m\) is a ZFC set-forcing extension of \(V\), and
\[
        V\subseteq V_m\subseteq M\subseteq V[G].
\]
Indeed, embed a \(\mathbb P_m\)-name into the full forcing by keeping its conditions empty on all later rows and recursively embedding its constituent names. Every such embedded name is fixed by \(H_m\), as are all its hereditary constituents. Its evaluation in \(G\) is exactly the original evaluation in \(G_m\).

This is the standard Feferman–Lévy construction given in Jech, *The Axiom of Choice* (1973), Theorem 10.6, p. 143, equations (10.3)–(10.5) and the specification of \(H_m\). To avoid a notational ambiguity in the source question, we use precisely this row-wise group and finite-initial-segment filter. Under a strictly literal reading of Banerjee's printed equation (3) and the group definition immediately preceding it, the same single permutation acts in every row and fixing every singleton condition in even one row forces that permutation to be the identity. That reading would give the full choice-preserving generic extension, not the intended Feferman–Lévy model. Both principles are of course true there by the usual ZFC combinatorial theorem. The argument below is for the genuine choiceless model.

## 2. Localization of ordinal subsets

**Lemma.** For every set of ordinals \(A\in M\), there is an \(m<\omega\) with \(A\in V_m\).

**Proof.** Choose a hereditarily symmetric name \(\dot A\) for \(A\) and an \(m\) such that \(H_m\) fixes \(\dot A\). All models have the same ordinals; choose an ordinal \(\theta\) with \(A\subseteq\theta\). We use the ordinary forcing relation for the full forcing \(\mathbb P\).

For any \(\xi<\theta\), we first prove
\[
 p\Vdash_{\mathbb P}\check{\xi}\in\dot A
 \quad\Longrightarrow\quad
 p\restriction m\Vdash_{\mathbb P}\check{\xi}\in\dot A.                   \tag{1}
\]
The condition on the right is viewed as a full condition with empty later rows.

Otherwise there is a \(q\le p\restriction m\) forcing \(\check{\xi}\notin\dot A\). On each of the finitely many rows \(n\ge m\) used by \(p\), choose a permutation of \(\omega\) sending the finite set of columns used by \(p\) to a set disjoint from the finite set of columns used by \(q\) in that row. Such permutations exist by extending finite partial bijections of \(\omega\). Use the identity on the first \(m\) rows and on all remaining rows not used by \(p\). The resulting \(\pi\) is in \(H_m\). The old part of \(\pi p\) agrees with \(p\restriction m\), which is extended by \(q\); the tail domains of \(\pi p\) and \(q\) are disjoint. Thus \(\pi p\) and \(q\) are compatible. However, forcing equivariance, \(\pi\dot A=\dot A\), and \(\pi\check{\xi}=\check{\xi}\) imply that \(\pi p\) forces membership. This contradicts the decision made by \(q\) and proves (1).

Using the full forcing relation in \(V\), form the \(\mathbb P_m\)-name
\[
 \dot B=\{(\check{\xi},p\restriction m):
                   \xi<\theta,\ p\in\mathbb P,\
                   p\Vdash_{\mathbb P}\check{\xi}\in\dot A\}.
\]
The truth lemma in \(V[G]\) shows that \(A\subseteq\dot B^{G_m}\): each true membership is forced by some \(p\in G\), whose restriction is in \(G_m\). For the opposite inclusion, if a projected condition \(p\restriction m\) in \(G_m\) appears in this name, the full condition with that same initial part and empty tail belongs to \(G\). By (1), it forces membership in \(\dot A\), so the corresponding ordinal belongs to \(A\). Therefore \(A=\dot B^{G_m}\in V_m\). \(\square\)

This is the special case of Dimitriou's approximation lemma (2011 thesis, Lemma 1.29, p. 32) for our collapse product. The proof also works for the usual larger group of coordinate-respecting automorphisms: the finite row-wise permutations used in (1) belong to each corresponding tail-fixing subgroup, and the finite-stage names are still fixed by that subgroup.

As a check that the model really is choiceless, the generic function in row \(n\) is a surjection from \(\omega\) onto \(\aleph_n^V\), and belongs to \(V_{n+1}\subseteq M\). Each ordinal below \(\delta=\aleph_\omega^V\) is consequently countable in \(M\). On the other hand, a surjection from \(\omega\) onto \(\delta\) in \(M\) would have a graph encoded by a set of ordinals, for example using the pair code \((i,\xi)\mapsto\delta\cdot i+\xi\). By the lemma, the graph and its decoded function would belong to a finite-stage extension \(V_m\). But \(\mathbb P_m\) has ground cardinality less than \(\delta\). In particular a name for a function on \(\omega\) with values below \(\delta\) can have at most \(|\mathbb P_m|\) possible values per argument; the union of all its possible values has ground size at most \(\max(\aleph_0,|\mathbb P_m|)<\delta\). No such surjection exists in \(V_m\). We obtain \(\omega_1^M=\delta\), singular of cofinality \(\omega\) by the ground sequence of cardinals.

## 3. A stronger partition theorem

**Theorem.** If \(X\in M\) is infinite and well-orderable in \(M\), then every coloring \(c:[X]^2\to\{0,1\}\) in \(M\) has in \(M\) either a color-0 homogeneous set equipotent to \(X\) or a countably infinite color-1 homogeneous set.

**Proof.** Work first in \(M\). Choose an ordinal \(\alpha\) and a single bijection \(e:\alpha\to X\). Choosing one object from a given nonempty collection is not an application of any choice axiom. Pull the coloring back to \([\alpha]^2\). Encode it by the set
\[
 A=\{\alpha\cdot\xi+\eta:\xi<\eta<\alpha,\ c(\{e(\xi),e(\eta)\})=1\}.
\]
The ordinal expression is injective in the indicated pairs because the intervals \([\alpha\cdot\xi,\alpha\cdot(\xi+1))\) are disjoint and \(\eta<\alpha\). Ordinal multiplication and addition are absolute between the transitive models here. The set \(A\) is in \(M\) by Separation and Replacement. By the lemma \(A\in V_m\) for some \(m\), and \(V_m\), which contains \(\alpha\), decodes the exact pulled-back coloring \(d:[\alpha]^2\to 2\).

Within \(V_m\models\mathrm{ZFC}\), apply the Erdős–Dushnik–Miller theorem \(\kappa\to(\kappa,\omega)^2\) to \(\kappa=|\alpha|^{V_m}\), transported along a bijection between \(\kappa\) and \(\alpha\). Either there is a \(d\)-homogeneous \(C\subseteq\alpha\) of color 0 and a bijection \(b:\alpha\to C\), or there is a \(d\)-homogeneous \(D\subseteq\alpha\) of color 1 and a bijection \(a:\omega\to D\). In each case both the subset and its displayed bijection are elements of \(V_m\), hence of \(M\), and its homogeneity for the decoded coloring is absolute.

In the first case \(e[C]\) is \(c\)-homogeneous and \(e\circ b\circ e^{-1}\) is a bijection from \(X\) onto \(e[C]\) in \(M\). In the second case \(e\circ a:\omega\to e[D]\) is a bijection in \(M\), and \(e[D]\) is color-1 homogeneous. This proves the assertion. \(\square\)

Notice that it is not necessary for \(e\) itself to belong to \(V_m\), and it is not necessary for \(V_m\) and \(M\) to agree on cardinal numbers. We brought back actual sets and bijections, rather than making a claim about agreement of their cardinal computations.

## 4. The two original assertions

Let \((X,\preceq)\) be any well-orderable poset in \(M\). If \(X\) is finite, both conclusions hold. Otherwise apply the theorem to the coloring of pairs by comparability: color 0 for comparable distinct elements and color 1 for incomparable elements. If every antichain is finite, the countably infinite color-1 homogeneous set is impossible. Consequently there is a chain of cardinality \(|X|\) in \(M\). If every chain is countable, this makes \(X\) countable. This proves (*).

Now reverse the colors. If every chain is finite, the countably infinite color-1 homogeneous set is impossible. The theorem yields an antichain equipotent to \(X\); if every antichain is countable, so is \(X\). This proves (**).

Thus both original assertions hold in the genuine Feferman–Lévy symmetric model, despite failure of the regularity of \(\omega_1\). In particular the regularity premise used for these assertions in the cited ZF results is not necessary in that model. No statement about arbitrary non-well-orderable posets, or partition relations for arbitrary non-well-orderable cardinals, has been assumed or proved here.

## Sources and priority check

- Banerjee's original question: [arXiv:2109.05914v4](https://arxiv.org/pdf/2109.05914v4), §7, p. 14, Q7.3, and the earlier [v3](https://arxiv.org/pdf/2109.05914v3), p. 11, Q7.4.
- T. Jech, *The Axiom of Choice*, North-Holland (1973), pp. 142–144, Theorem 10.6 and Lemma 10.7; [scan](https://gwern.net/doc/math/1973-jech-theaxiomofchoice.pdf#page=148). The row-wise system and the key initial-stage compatibility lemma are classical. We do not claim them as new. Dimitriou, [*Symmetric Models, Singular Cardinal Patterns, and Indiscernibles*](https://d-nb.info/1020630655/34), Ph.D. thesis (2011), Ch. 1, Lemma 1.29, records the general approximation principle for sets of ordinals. V. Gitman's [lecture slides](https://victoriagitman.github.io/files/JafACnotDC.pdf#page=16) explicitly give the initial-stage localization property for the Feferman–Lévy model.
- The only combinatorial theorem used is the ZFC Erdős–Dushnik–Miller relation for infinite cardinals, including singular cardinals; see B. Dushnik and E. W. Miller, *Partially ordered sets*, American Journal of Mathematics 63 (1941), 600–610, Theorem 5.22, as cited in Banerjee–Gopaulsingh, [*On the Erdős–Dushnik–Miller theorem without AC*](https://doi.org/10.4064/ba221221-6-6), Bulletin of the Polish Academy of Sciences – Mathematics 71 (2023), 1–21.
- Checked the latter published article: its discussion of the partition theorem and the two poset consequences does not identify the Feferman–Lévy model or give the present answer. Exact searches for the original question, its two formulations, and the model-specific partition statement in public web indexes (including site-restricted Hexagon and aiXiv searches) and the WRS answer/paper indexes revealed no exact published answer. Searches do not establish priority; this is a short paper solution by application of already-established tools, not a claim that the forcing or localization lemma is novel.

Status: complete mathematical paper proof of both parts of the model-specific Question 7.3 (v3 Question 7.4); not Lean-formalized or human-peer-reviewed.

**Independent AI review (2026-12-27 UTC).** Confirmed the actual latest arXiv v4 p.14 Q7.3 and older v3 numbering Q7.4. The finite-stage localization proof was checked using independent row permutations to make tail conditions compatible, with the full forcing truth lemma and finite-stage inclusion. The ordinal encoding and transport of the actual homogeneous set and bijection avoid any assumption of cardinal-computation absoluteness. Both choices of comparability coloring establish the stated implications, in the standard choiceless FL model with singular ω₁. Actual Hexagon catalog searches on the arXiv ID, Feferman Levy, Erdos Dushnik Miller, Banerjee poset, well-orderable antichains and partition models returned no matching works. The proof uses classical localization and partition tools, so no claim of priority for those tools; candidate written answer only, not Lean or human-reviewed.
