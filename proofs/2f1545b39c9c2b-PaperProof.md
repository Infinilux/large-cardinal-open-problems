# Weak remarkability and Erdős partition relations for low-parameter ordinal-definable colorings

**Status:** complete scoped strengthening of Wilson's Theorem 1.5; not an unconditional solution of Question 1.7. Papers: T. M. Wilson, *Weakly remarkable cardinals, Erdős cardinals, and the generic Vopěnka principle*, JSL **84** (2019), 1711–1721, [arXiv:1807.02207v1](https://arxiv.org/pdf/1807.02207v1#page=3), Question 1.7, Lemmas 2.6 and 2.8. The equivalent Dimopoulos–Gitman–Nielsen virtual-hierarchy question 6.3 likewise remains open in full generality. This argument follows Wilson's fixed-point method, replacing the least constructible coloring by a locally witnessed ordinal definition and allowing an arbitrary fixed small-rank set parameter.

## Theorem

Assume ZFC, and let \(\kappa\) be weakly remarkable but not \(\Sigma_2\)-reflecting. There exists an ordinal \(\beta>\kappa\) such that for every \(x\in V_\kappa\), every coloring

\[
 f:[\beta]^{<\omega}\longrightarrow\kappa
\]

ordinal-definable in \(V\) from \(x\) and finitely many ordinal parameters has an infinite subset of \(\beta\), of order type \(\omega\), homogeneous by arity.

In particular:

* Writing \(\mathrm{HOD}_x\) for the inner model of sets hereditarily ordinal-definable with the fixed parameter \(x\), the same \(\beta\) satisfies \(\beta\to(\omega)^{<\omega}_\kappa\) in every \(\mathrm{HOD}_x\) for \(x\in V_\kappa\). Thus every such inner model contains an \(\omega\)-Erdős cardinal greater than \(\kappa\), uniformly bounded by \(\beta\).
* If all colorings \([\beta]^{<\omega}\to\kappa\) are ordinal-definable from some parameter in \(V_\kappa\), then \(V\) itself has an \(\omega\)-Erdős cardinal greater than \(\kappa\). For example this holds under \(V=\mathrm{HOD}\), or more generally when every set of ordinals is ordinal-definable from ordinals and a single parameter in \(V_\kappa\). (Finitely many small-rank set parameters can be packed into one, since \(\kappa\) is inaccessible.)

The second assertion is a positive answer to the question under an additional definability hypothesis, which is not assumed in the question. No claim is made about the remaining nondefinable colorings.

## Proof

**1. The ordinal fixed point.** We use Wilson's Lemma 2.6 ([arXiv PDF page 6](https://arxiv.org/pdf/1807.02207v1#page=6)), with ample rank room for every satisfaction computation. Call an ordinal \(\rho\) sufficiently rank-closed if \(d+\omega^2<\rho\) for every \(d<\rho\). Every uncountable cardinal is so closed. Moreover, if \(j:V_{\bar\lambda}\to V_\lambda\) is elementary and \(\lambda\) is an uncountable cardinal, then \(\bar\lambda\) is sufficiently rank-closed: the target satisfies the first-order sentence saying that above each ordinal \(d\) there is a strictly increasing sequence of length \(\omega\) of limit ordinals. By elementarity, the source satisfies it as well. The supremum of such a sequence is at least \(d+\omega^2\), and its function-graph rank is at least that supremum. Its membership in the source gives the asserted strict bound. This argument does not assume that the source height is itself a cardinal. In either rank-closed level, set satisfaction for any smaller rank segment and the associated ordinal computations are absolute (as detailed in Step 2).

For completeness, take the fixed formula \(\varphi\) witnessing failure of reflection in Wilson's proof, and choose \(\beta\) least such that some \(z\in V_\kappa\) satisfies \(V_\beta\models\varphi[z]\) but no \(V_d\) for \(d<\kappa\) does; then \(\beta>\kappa\). Choose \(\xi<\kappa\) least rank of such a witness \(z\) at that least \(\beta\). Minimality of \(\beta\) says that for this \(z\), no \(V_d\) with \(d<\beta\) satisfies the formula either. For any uncountable cardinal \(\lambda>\beta\), and any witness \(j:V_{\bar\lambda}\to V_\lambda\) with \(j(\gamma)=\kappa\), \(\gamma=\operatorname{crit}j\), these definitions of \(\beta,\xi\) are computed correctly in the target rank. Their internal source preimages exist by elementarity. Because \(\xi<\kappa\), its preimage lies below \(\gamma\) and is fixed, so \(\xi<\gamma\). The chosen witness \(z\) of rank \(\xi\) is fixed, and the formula “least rank satisfying \(\varphi[z]\)” transfers to the source preimage of \(\beta\). Absoluteness of the set satisfaction computations makes both least ranks the actual least rank for the same \(z\). Thus \(j(\beta)=\beta\) and \(\bar\lambda>\beta\). This proves the property of Wilson's fixed point for **every** weak-remarkability witness at the sufficiently high target cardinals used here, not merely the existence of one special witness.

The parameter-capture variant of weak remarkability, expressly noted in §1 of Wilson ([arXiv PDF page 2](https://arxiv.org/pdf/1807.02207v1#page=2)), allows any designated \(x\in V_\lambda\) in the range of the witness. For \(x\in V_\kappa\) this gives \(j(x)=x\), since the preimage has rank below \(\operatorname{crit}j\). We will use both fixed points concurrently.

**2. Locally witnessed ordinal definability.** Fix \(x\in V_\kappa\). Call a coloring into an ordinal \(a\) bad if it has no homogeneous set of order type \(\omega\). Write \(B(a,\theta)\) for the following first-order property with parameters \(\beta,x\):

There are a first-order formula code \(n\), a finite tuple \(u\) of ordinals below \(\theta\), and \(f\in V_\theta\) with \(x\in V_\theta\), such that \(f\) is the unique solution of the formula with parameters \(x,u\) in the set structure \((V_\theta,\in)\), and, as computed in the ambient universe, \(f:[\beta]^{<\omega}\to a\) is bad.

Here a fixed recursive coding of formulas includes the arity of the tuple, and satisfaction is ordinary set satisfaction, not a truth predicate for \(V\).

An \(x\)-ordinal-definable bad coloring into \(a\) exists iff \(B(a,\theta)\) holds for some \(\theta\). In the forward direction, finite-formula reflection gives a rank segment large enough containing the original uniquely defined set and parameters and witnessing its uniqueness. Conversely its local definition, with the additional ordinal \(\theta\), is a definition in \(V\).

When \(\rho\) is sufficiently rank-closed as in Step 1 and \(a,\theta,\beta<\rho\), \(x\in V_\rho\), the above property \(B(a,\theta)\) is absolute between \(V_\rho\) and \(V\). Indeed, the rank hierarchy through \(\theta\), the finite formula/assignment codes, and the complete set satisfaction relation for \(V_\theta\) have rank below \(\theta+\omega^2\) (or a larger finite starting rank if necessary); the satisfaction relation is identified by its unique Tarski recursion on finite formulas. The ordinals, finite tuples, and candidate colorings in this test are exactly the actual ones. The assertion of badness is absolute because every possible increasing sequence of length \(\omega\) in \(\beta\), with its function graph and finite subsets, has rank below \(\beta+\omega^2\). Thus the truncation does not inadvertently omit a homogeneous sequence. The same reasoning gives absoluteness of the individual tests with specified formula, tuple, and candidate.

For such levels the canonical minimum of the witnesses for fixed \(a,\theta\), if any, is also absolute: take the least natural-number formula code, and for this fixed code and arity the lexicographically least eligible tuple of ordinals below \(\theta\). Finite lexicographic products of well-orders are well-ordered; all the eligible codes and tuples are present. The corresponding unique solution \(f\) is then unambiguous.

**3. Fixing the least obstruction.** Suppose for a contradiction that some \(x\)-ordinal-definable bad coloring into \(\kappa\) exists. Let \(a\) be the least ordinal for which \(\exists\theta B(a,\theta)\). Thus \(a\leq\kappa\). Let \(\theta\) be the least ordinal with \(B(a,\theta)\), and let \(f\) be the canonical witness specified in Step 2. Choose an uncountable cardinal \(\lambda>\max(\beta,\theta)+\omega^2\). It is sufficiently rank-closed. Its internal definition of the triple \((a,\theta,f)\) (first least \(a\) admitting a local witness, then least \(\theta\), then the least witness code) therefore agrees with the actual triple.

Use Step 1 to choose a generic elementary embedding

\[
 j:V_{\bar\lambda}\longrightarrow V_\lambda,\qquad
 \gamma=\operatorname{crit}j,\qquad j(\gamma)=\kappa,
 \qquad j(\beta)=\beta,\qquad j(x)=x.
\]

The source rank \(\bar\lambda\) is also sufficiently rank-closed by Step 1.

Let \((\bar a,\bar\theta,\bar f)\) be the source model's internally defined triple. These exist by elementarity since \(\beta,x\) are fixed, and \(j(\bar a,\bar\theta,\bar f)=(a,\theta,f)\). By Step 2, \(B(\bar a,\bar\theta)\) is true in \(V\); hence minimality of \(a\) gives \(a\leq\bar a\). Elementary embeddings are nondecreasing on ordinals, so \(\bar a\leq j(\bar a)=a\). Thus \(\bar a=a\) and \(j(a)=a\).

Since \(a\leq\kappa=j(\gamma)\) and \(a=j(a)\), monotonicity now gives \(a\leq\gamma\); equality contradicts \(j(\gamma)=\kappa>\gamma\). Consequently \(a<\gamma\). The same minimality argument for \(\theta\) gives \(\theta\leq\bar\theta\leq j(\bar\theta)=\theta\), so \(\bar\theta=\theta\). At this fixed \(\theta\), the least formula/tuple and its solution agree by the rank absoluteness from Step 2. Therefore \(\bar f=f\) and \(j(f)=f\).

Notice that no claim that \(\bar\lambda=\lambda\), and no global definable well-order of \(V\), was needed. In particular this avoids assuming that a sufficiently high rank has computed every global ordinal definition.

**4. Contradiction from the critical sequence.** Work temporarily in the forcing extension containing \(j\). Put \(\gamma_m=j^m(\gamma)\) for \(m<\omega\); these are all defined because the increasing ordinals remain below the fixed point \(\beta\). Every color below \(a<\gamma\) is fixed by \(j\).

We spell out the critical-sequence argument, since invariance under a uniform shift alone would not suffice. Let \(t\) be any nonempty finite increasing subsequence of \((\gamma_m:m<\omega)\). For a prescribed finite size \(k\), elementarity, \(j(f)=f\), and the fact that all finite \(s\subset\gamma\) and all colors are fixed give

\[
 \forall s\in[\gamma]^k\quad f(s\cup t)=f(s\cup j``t).
\]

This is a true statement of the source with parameters \(f,\gamma,t\); it involves only rank-bounded finite tuples and natural numbers. Applying \(j\) repeatedly transfers it to

\[
 \forall s\in[\gamma_m]^k\quad
 f(s\cup j^m``t)=f(s\cup j^{m+1}``t)
 \qquad(m<\omega).
\]

At each iteration all parameters remain in both ranks, and these finite-quantifier computations agree. Thus a tail of an increasing tuple of critical-sequence points can be shifted forward by one, leaving any earlier points unchanged: if the tail begins at \(\gamma_m\), take its pre-shifted indices as the indices of \(t\), and let \(s\) be its earlier points, below \(\gamma_m\). Starting with the consecutive tuple \((\gamma_0,\ldots,\gamma_{n-1})\), shift its whole tuple first to the desired first index, then its remaining tail to the desired second index, and so on. Each operation preserves color, and any prescribed increasing \(n\)-tuple of indices is obtained in finitely many such operations. Hence \(H=\{\gamma_m:m<\omega\}\) is homogeneous for every arity.

Finally \(f\) belongs to \(V\). The tree in \(V\) of finite increasing homogeneous sequences for \(f\) has an infinite branch in this extension, namely the increasing enumeration of \(H\). If it were well-founded in \(V\), its well-founded rank function in \(V\) would remain a rank function in any forcing extension. Therefore it is ill-founded in \(V\), and ZFC supplies an increasing homogeneous sequence of length \(\omega\) in \(V\). This contradicts badness of \(f\) and proves the theorem.

**5. Consequences.** Write \(\mathrm{OD}_x\) for ordinal definability using the fixed parameter \(x\). The relative HOD class \(M=\mathrm{HOD}_x\) consists of those sets whose transitive closures, including the sets themselves, consist of members of \(\mathrm{OD}_x\). We recall why this is an inner model of ZFC even if \(x\) is not itself in \(M\). It is transitive, contains all ordinals, and is definable in \(V\) from \(x\) by the local definition test in Step 2. Separation and Replacement over \(M\) can thus be computed by relativizing to this definition in \(V\). The resulting sets are again in \(\mathrm{OD}_x\), since each original parameter in \(M\) is definable from \(x\) and finitely many ordinals; their members are hereditarily so. The same closure argument gives Pairing, Union, and the internal power set \(\mathcal P^V(b)\cap M\) for \(b\in M\). Infinity, Extensionality and Foundation follow from transitivity and containment of the ordinals. For Choice, well-order \(\mathrm{OD}_x\) by the least local definition code: first the least witnessing rank, then the least formula number, then the lexicographically least eligible ordinal tuple. This ordering is definable in \(V\) from \(x\); its restriction to any set in \(M\) is in \(M\) by the same closure argument (its ordered pairs are hereditarily \(x\)-ordinal-definable). Every set in \(M\) is therefore well-orderable there.

Every coloring of \(M\) into \(\kappa\) is \(x\)-ordinal-definable. The tree of finite homogeneous increasing sequences for this coloring is identical in \(M\) and \(V\), because finite ordinal tuples and finite coloring tests are absolute between these transitive ZFC models. If there is no infinite homogeneous sequence in \(M\), that tree has a well-founded rank function in \(M\), which remains a rank function in \(V\). This contradicts the actual homogeneous sequence proved above. Thus the asserted partition relation holds in \(M\). Since \(\kappa\) remains a cardinal in any inner model, the least cardinal satisfying this partition relation there is \(\omega\)-Erdős and exceeds \(\kappa\), by the standard Schmerl partition fact recalled at the start of Wilson's paper. It is at most \(\beta\).

Under the stated local definability coverage premise every coloring of the indicated type belongs to the class covered by the theorem, so the partition relation also holds in \(V\) and the same Schmerl fact yields the actual \(\omega\)-Erdős cardinal. If every set of ordinals has such a definition, coding a function on finite subsets of \(\beta\) with ordinal values as a set of ordinals via the canonical ordinal pairing (definable using the ordinal parameters) gives the premise. This is weaker than requiring an ordinal-definable well-order of the whole universe.

## Scope and provenance check

Wilson already proves an \(\omega\)-Erdős cardinal above \(\kappa\) in \(L\), and consequently the result under \(V=L\). This manuscript establishes the stronger conclusion in each of the relative HOD inner models and for the actual ordinal-definable colorings in \(V\) with arbitrary varying small-rank parameters. The elementary-embedding and partition steps are adaptations of his fixed-point and critical-sequence argument; the extra step is that minimal local definition witnesses are fixed even without a preassigned absolute constructible well-order or equality of the two rank heights. The unconditional Question 1.7, or the equivalent Dimopoulos–Gitman–Nielsen Question 6.3, is not claimed solved.

Bounded prior checks: the latest available Wilson arXiv version is v1 and the journal version is cited above. Searches for weakly remarkable + HOD, ordinal definability, and Erdős partition relations found Wilson's original theorem, Bagaria's *Large cardinals as principles of Structural Reflection* (which cites the conclusion in L), and the distinct result about downward absoluteness for an already existing ω-Erdős cardinal in the paper *Large cardinals need not be large in HOD* (credited there to Philip Welch). Dimopoulos–Gitman–Nielsen, *The Virtual Large Cardinal Hierarchy*, [arXiv:2109.06079](https://arxiv.org/pdf/2109.06079#page=26), Question 6.3 explicitly reformulates Wilson's question; Corollary 6.4 gives a different partial positive result under an all-class predicate hypothesis. No matching stated low-parameter strengthening was located in those searches; three direct Hexagon searches (`weakly remarkable HOD`, `Wilson Question 1.7`, `Erdos ordinal definable coloring`) each returned HTTP 200 and zero matches. This is not proof of global priority. Given the direct relation to Wilson's method, classify this as a scoped supplementary theorem and do not count it as a new full numbered answer.
