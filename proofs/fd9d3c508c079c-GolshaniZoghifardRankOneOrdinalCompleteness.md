# Strong completeness of provability logic at rank one: an exact obstruction below or at the continuum

**Status:** Complete paper proof, pending independent review.
**Results.** Let \(\mathcal I_j\) denote the \(j\)-th Icard topology on an ordinal, for \(j=1,2,3\), so \(\mathcal I_1\) is the interval topology. For an arbitrary infinite cardinal \(\kappa\):

1. Every \(\mathsf{GL}\)-consistent theory in \(\kappa\) variables containing \(\Diamond\top\land\Box\Box\bot\) is satisfiable on an interval ordinal if and only if every Boolean algebra of size at most \(\kappa\) embeds into \(\mathcal P(\omega)/\mathrm{Fin}\). When this holds, all those theories are satisfiable on \(\omega+1\).
2. In a Cohen extension of a ground model of CH adding at least \(\aleph_2\) Cohen reals, there is a \(\mathsf{GL}\)-consistent theory in \(\aleph_2\) variables of modal depth two with no model on any ordinal with \(\mathcal I_1\), and none with \(\mathcal I_2\). Thus, in these models, \(\aleph_1\) is the exact maximum language cardinal for full strong completeness over interval ordinals. This can happen with arbitrarily large regular continuum. In contrast ZFC plus appropriate Martin's Axiom is consistent with full strong completeness in \(\aleph_2\) variables (with continuum \(>\aleph_2\)).
3. For \(\mathcal I_3\), in ZFC every such rank-one theory is satisfiable on one ordinal depending only on \(\kappa\), with no cardinal bound on \(\kappa\). This is a statement **only about theories containing the rank-one formula**, not full strong completeness for \(\mathcal I_3\).

The source is the lower-cardinality counterexample question following Question 5.1 in Mohammad Golshani, Grigorii Stepanov and Reihane Zoghifard, [*Strong Completeness of Provability Logic for Uncountable Languages*, arXiv:2602.09470v2, §5](https://arxiv.org/html/2602.09470v2#S5). Their ZFC obstruction for fixed finite Icard index uses \(\mathfrak c^+\) variables. The later paper of Mohammad Golshani and Reihane Zoghifard, [*Strong Completeness of Provability Logic for Languages of size at most continuum*, arXiv:2611.16753v1](https://arxiv.org/html/2611.16753v1), Theorem 5.4, already answered the explicit \(\aleph_1\) case positively for interval ordinals. It also gives full strong completeness for languages of size \(<\mathfrak p\) in §4. We use, rather than reprove or count, these positive full-language results. The present obstruction is to all interval ordinals, not just a specified small ordinal, and works at the very first uncountable cardinal above the unconditional positive result.

## 1. Boolean algebras of germs

Use the usual derivative interpretation of \(\Diamond\) and write \(R=\Diamond\top\land\Box\Box\bot\). In any scattered space \(X\), \(R\) says that a point lies in \(dX\setminus d^2X\): it is nonisolated and has an open neighborhood punctured at that point consisting only of points isolated in \(X\). Call it a rank-one point. Let \(U\) be such a neighborhood of \(x\), put \(D=U\setminus\{x\}\), and let
\[
 I_x=\{A\subseteq D:\text{there is a neighborhood of }x\text{ disjoint from }A\}.
\]
This is a proper ideal on \(D\). A Boolean formula in the propositional variables has a germ, namely the class in \(\mathcal P(D)/I_x\) of its truth set restricted to \(D\). Boolean operations act on germs pointwise. For any formula, \(\Diamond\varphi\) holds at \(x\) iff its truth germ is nonzero; \(\Box\varphi\) holds iff its germ is one.

Given any nontrivial Boolean algebra \(B\), use variables \(p_b\) indexed by \(b\in B\) and impose at a single point the simultaneous theory
\[
 R,\qquad \Box p_1,\qquad
 \Box(p_{\neg b}\leftrightarrow\neg p_b),\qquad
 \Box(p_{b\wedge c}\leftrightarrow(p_b\wedge p_c)),\qquad
 \Diamond p_b\quad(0\ne b\in B).
 \tag{1}
\]
All operation schemes range over all indicated arguments in \(B\). It is \(\mathsf{GL}\)-consistent: for every finite subtheory choose a finite nonempty list of ultrafilters of \(B\) meeting the listed positive elements, and use them as propositional labels on the terminal successors of a root in a finite irreflexive Kripke star. Each Boolean equation holds on each successor, and the required diamonds and \(R\) hold at the root. Soundness and the finitary proof system give consistency. At any rank-one point in any scattered space, (1) is satisfiable exactly when \(B\) embeds into the germ algebra there. Necessity is obtained by taking germs of the \(p_b\)'s; preservation of the unit, complement and meet is forced, and zero kernel gives injectivity. Conversely choose set representatives on \(D\) of the images of the \(p_b\)'s. They satisfy precisely the stipulated germ equations and nonzero requirements.

Conversely, **all** consistent theories containing \(R\), not just the diagrams in (1), can be realized by this method. Take a maximally \(\mathsf{GL}\)-consistent extension \(\Delta\), and let \(F(P)\) be the free Boolean algebra of purely propositional formulas in its set of variables \(P\). Let
\[
 I=\{[b]\in F(P):\Box\neg b\in\Delta\}.
\]
Normal modal reasoning makes this a Boolean ideal (boxed negations are downward closed in \(b\) and closed under finite joins of \(b\)'s). It is proper because \(\Diamond\top\in\Delta\). Suppose \(F(P)/I\) embeds into the germ algebra of a rank-one point \(x\). Assign, on \(D\), a representative of the image of each generator; assign truth values at \(x\) according to which variables belong to \(\Delta\).

For any modal formula \(\varphi\), let \(\varphi^0\) be its propositional reduction at an isolated point, obtained by replacing each outermost subformula of the form \(\Box\psi\) by \(\top\) (write diamonds in terms of boxes). Direct induction gives
\[
 \mathsf{GL}\vdash
 \Box\bot\to(\varphi\leftrightarrow\varphi^0).
\]
At a boxed step this uses \(\Box\bot\to\Box\psi\), an instance of normality and necessitation of a tautology. Necessitating the displayed implication gives
\(\mathsf{GL}\vdash\Box\Box\bot\to(\Box\varphi\leftrightarrow\Box\varphi^0)\).
The box \(\Box\varphi\) thus belongs to \(\Delta\) iff the class of \(\varphi^0\) is one in \(F(P)/I\), which is equivalent to its germ being one under the chosen embedding. All points in \(D\) are isolated, so at these points \(\varphi\) and \(\varphi^0\) have the same truth value. This proves agreement for every boxed subformula at \(x\), and induction on Boolean operations now proves that \(x\) satisfies \(\Delta\). Values outside \(U\) can be assigned arbitrarily.

For the interval topology, any rank-one ordinal \(\alpha\) has the form \(\beta+\omega\) on a tail neighborhood. Indeed it is a nonzero limit, and some interval \((\beta,\alpha)\) consists entirely of isolated points, so the first limit ordinal above \(\beta\), namely \(\beta+\omega\), must equal \(\alpha\). Its punctured neighborhood is countable, with all neighborhoods containing a cofinite tail. Its germ algebra is \(\mathcal P(\omega)/\mathrm{Fin}\), as at the point \(\omega\) of \(\omega+1\). Combining the two directions above proves result 1.

## 2. Cohen obstruction and the sharp interval threshold

**Cohen symmetry lemma.** Let \(\mathbb C_\mu=\operatorname{Fn}(\mu\times\omega,2,{<}\omega)\) over a ground model of CH. In the extension no asymmetric binary relation on reals defined from one real parameter by a fixed set-theoretic formula admits a strictly increasing \(\omega_2\)-sequence. For this assertion, strictly increasing means that the relation holds on *every* earlier/later pair. Fixed ordinal parameters can also be allowed.

To prove it, suppose \(p\) forces such a sequence \(\langle\dot x_\xi:\xi<\omega_2\rangle\) for a fixed real parameter name \(\dot z\). By c.c.c. use nice real names with countable support, and include the countable support of \(\dot z\) and finite support of \(p\) in each support \(S_\xi\). The countable supports have a \(\Delta\)-system of size \(\aleph_2\) under CH. Here is a direct verification: the union of the supports has size at most \(\aleph_2\); identify it with a subset of \(\omega_2\). There is a club of \(\delta<\omega_2\) for which \(S_\xi\subseteq\delta\) whenever \(\xi<\delta\). At club points \(\delta\) of cofinality \(\omega_1\), \(S_\delta\cap\delta\) is bounded in \(\delta\). Fodor's lemma bounds it below one fixed ordinal on a stationary set. By CH there are at most \(\aleph_1\) possible countable intersections with that bounded ordinal. Thin to a set of size \(\aleph_2\) where this intersection is constant, say \(S_*\). For two remaining indices \(\xi<\eta\), \(S_\xi\subseteq\eta\) and \(S_\eta\cap\eta=S_*\), giving the required system.

Enumerate the petals using fixed finite or countably infinite slots, and give each member of the fixed root fixed slots throughout. Under CH there are only \(\aleph_1\) possible real-name patterns in that countable coordinate template. Thin so that two names \(\dot x_\xi,\dot x_\eta\), \(\xi<\eta\), have exactly the same pattern. Swap the petals by the slot bijection, fixing the root and every other coordinate. The induced forcing automorphism swaps the two names, fixes \(p\), \(\dot z\), and any ground ordinal parameters, and hence forces also the reverse comparison below \(p\). Asymmetry gives the contradiction. For \(\mathrm{Fin}\) this is Kunen's classical no-\(\omega_2\)-chain result; a primary discussion and attribution are in Dow–Hart, [*Applications of another characterization of \(\beta\mathbb N\setminus\mathbb N\)*, §2](https://fa.ewi.tudelft.nl/~hart/37/publications/the_papers/published/cohen-model.pdf). The argument with the parameter will be useful for other countably based germs.

In the extension take the depth-two theory
\[
 R,\qquad
 \Box(p_\xi\to p_\eta),\quad
 \Diamond(p_\eta\wedge\neg p_\xi)
 \quad(\xi<\eta<\omega_2).
 \tag{2}
\]
Every finite subtheory has a finite Kripke star model: on terminal points give the finitely many displayed variables truth sets forming a strictly increasing chain, and put them at a root with at least one terminal successor. Thus (2) is consistent. A model at any interval ordinal would produce a strictly increasing \(\omega_2\)-chain modulo finite sets by the germ calculation. The Cohen symmetry lemma prohibits it. The same obstruction is available in all larger languages.

Theorem 5.4 of the November Golshani–Zoghifard paper supplies the ZFC positive bound \(\aleph_1\) over the interval space \(\omega^\omega+1\). The upper and lower bounds are therefore exact in these Cohen models. Starting from GCH, adding \(\mu\) Cohen reals for any regular \(\mu\ge\aleph_2\) gives \(\mathfrak c=\mu\), since \(\mu^{\aleph_0}=\mu\) in the ground model and real names have countable support. In the other direction, under \(\mathrm{MA}(\sigma\text{-centered})\) and \(\mathfrak c>\aleph_2\), the positive result in §4 of that paper gives full strong completeness at \(\aleph_2\) even on \(\omega^\omega+1\). In particular the two outcomes for the full logic at \(\aleph_2\) can be compared at the same continuum, e.g. \(\aleph_3\). We do not infer the positive full-language result at \(\mathfrak c>\aleph_1\) from this.

The rank-one statement itself **can** hold at \(\kappa=\mathfrak c>\aleph_1\). Grzech's [*On automorphisms of Boolean algebras embedded in \(P(\omega)/\mathrm{fin}\)*, Theorem 1](https://matwbn.icm.edu.pl/ksiazki/fm/fm150/fm15023.pdf) gives a forcing model with arbitrarily large regular continuum in which every Boolean algebra of size at most the continuum embeds into \(\mathcal P(\omega)/\mathrm{Fin}\). Result 1 applies in those models. This concerns the rank-one restriction, not all theories.

## 3. The second and third Icard topologies differ at rank one

Use the standard conventions of [Aguilera–Fernández-Duque](https://doi.org/10.1017/jsl.2017.3) and §2.3 of the February source: write \(\ell\) for the last exponent of a nonzero ordinal in Cantor normal form, with \(\ell(0)=0\). For finite \(j>0\), the rank of \(\alpha\) in \(\mathcal I_j\) is \(\ell^j(\alpha)\), and neighborhoods can be described using intervals in the coordinates \(\alpha,\ell\alpha,\ldots,\ell^{j-1}\alpha\), with upper cuts at the coordinates of the point. We use these facts only for \(j=2,3\).

For \(\mathcal I_2\), a rank-one point has \(\ell(\alpha)=\beta+\omega\), so \(\alpha=\gamma+\omega^{\beta+\omega}\) for some \(\gamma\). Take the neighborhood
\[
 U=\{x:\gamma<x\le\alpha,\quad \beta<\ell x\le\beta+\omega\}.
\]
It is countable. For \(x<\alpha\) in \(U\), write \(x=\gamma+\delta\) with \(0<\delta<\omega^{\beta+\omega}\); this tail is unique because ordinal sum by a fixed left argument is continuous and strictly increasing in the right argument. Then \(\ell(\delta)=\ell(x)>\beta\), and every exponent in the finite Cantor normal form of \(\delta\) lies strictly between \(\beta\) and \(\beta+\omega\), a countable interval. Such \(x\) is isolated in \(\mathcal I_2\), because \(\ell(x)\) is a successor. Both relevant coordinate cuts have countable cofinality: \(\ell(\alpha)=\beta+\omega\), and \(\gamma+\omega^{\beta+n}\) tends cofinally to \(\alpha\). This gives a decreasing countable neighborhood base at \(\alpha\) inside \(U\). Transport its punctured neighborhoods to a countable underlying set coded on \(\omega\); the ideal of sets avoiding some one of these neighborhoods is defined arithmetically from a real code for the neighborhood sequence. The Cohen symmetry lemma applied with that code rules out an \(\omega_2\)-chain in this germ algebra. Hence the same (2) has no \(\mathcal I_2\) ordinal model.

For \(\mathcal I_3\), choose an infinite initial ordinal \(\chi\ge 2^\kappa\) and put
\[
 \alpha_2=\chi+\omega,\quad \alpha_1=\omega^{\alpha_2},\quad
 \alpha=\omega^{\alpha_1}.
\]
Then \(\ell(\alpha)=\alpha_1,\ \ell^2(\alpha)=\alpha_2,\ \ell^3(\alpha)=1\). Work on \(\alpha+1\). For \(n\ge1\) set \(a_n=\chi+n,\ b_n=\omega^{a_n},\ c_n=\omega^{b_n}\) and
\[
 U_n=\{x:\ c_n<x\le\alpha,\quad b_n<\ell x\le\alpha_1,\quad
                  a_n<\ell^2x\le\alpha_2\}.
\]
The three lower cuts are respectively cofinal in \(\alpha,\alpha_1,\alpha_2\), so this is a decreasing local base. Points other than \(\alpha\) in these neighborhoods are isolated: if \(\ell^2 x=\alpha_2\), then \(\ell x\ge\omega^{\alpha_2}=\alpha_1\) forces equality by the upper cut, and the same argument forces \(x=\alpha\); otherwise \(\ell^2x\in(\chi+n,\chi+\omega)\) is a successor.

Every annulus \(U_n\setminus U_{n+1}\) contains at least \(\chi\) isolated points, for example
\[
 x=\omega^\eta+\omega^{b_{n+1}},
 \qquad b_{n+1}<\eta<\alpha_1.
\]
Their \(\ell\)-coordinate is \(b_{n+1}\), putting them outside \(U_{n+1}\); their \(\ell^2\)-coordinate is \(a_{n+1}\), as required for \(U_n\). There are at least \(\chi\) possible exponents, since already every \(\eta=b_{n+1}+\xi+1\) for \(\xi<\chi\) lies in the specified interval: \(\chi\le b_{n+1}\) and \(b_{n+1}\cdot2<\omega^{\chi+n+2}<\alpha_1\).

Given any Boolean algebra \(B\) of size at most \(\kappa\), place a copy of its Stone set of ultrafilters in each annulus using distinct selected points. Assign all remaining points of \(U_1\setminus\{\alpha\}\) one fixed ultrafilter of \(B\). A Boolean element now denotes the set of punctured points whose assigned ultrafilter contains it. The Boolean operations hold on the entire punctured neighborhood, not just on the selected points; every nonzero element holds on some selected point in each annulus and thus has nonzero germ. This is an embedding \(B\to \mathcal P(U_1\setminus\{\alpha\})/I_\alpha\). By §1 it realizes every rank-one theory in \(\kappa\) variables at \(\alpha\). The contrast with \(\mathcal I_1,\mathcal I_2\) in Cohen models therefore already appears at rank one. It does not imply full strong completeness for \(\mathcal I_3\).

**Scope.** The Cohen model obstruction concerns \(\mathcal I_1,\mathcal I_2\) only. The two cited 2026 papers and searches for their titles, author combinations, and Boolean-diagram descriptions gave the known positive \(\aleph_1\) theorem and the known ZFC obstruction at \(\mathfrak c^+\); no earlier matching modal application of the rank-one germ obstruction was identified. The Boolean universality results and Kunen's original Cohen-chain obstruction are explicitly prior art.
