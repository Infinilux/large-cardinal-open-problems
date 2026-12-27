# A model in which the recognizable closure is exactly \(L\), properly below HOD

**Status:** paper proof, a candidate positive answer to a question in the literature; no Lean claim.

**Problem.** M. Carl, P. Schlicht and P. Welch, *Recognizable sets and Woodin cardinals: computation beyond the constructible universe*, Annals of Pure and Applied Logic **169** (2018), 312–332 ([DOI:10.1016/j.apal.2017.12.007](https://doi.org/10.1016/j.apal.2017.12.007)), ask whether it is consistent that \(\mathcal C=L\) and \(\mathcal C\subsetneq\mathrm{HOD}\). This is Question 3.31 in [arXiv:1512.06101v1, p.14](https://arxiv.org/pdf/1512.06101v1#page=14); the question remains explicitly stated in §3.4 just after Lemma 3.17 in the [December 2017 accepted manuscript, p.13](https://research-information.bris.ac.uk/ws/portalfiles/portal/139035019/Recognizable_sets_and_Woodin_cardinals_20171203_.pdf#page=14). As in the problem, equality and inclusion for \(\mathcal C\) refer to sets of ordinals, or equivalently to the corresponding constructible hull.

We prove a stronger statement with an explicit two-step set forcing over \(L\).

## 1. Statement

**Theorem.** There is a set forcing over \(L\) giving a model \(M\) of ZFC in which, for a Cohen real \(c\) over \(L\),

\[
\mathcal C^M=L\cap\mathcal P(\mathrm{Ord}),
\qquad
\mathrm{HOD}^M=L[c].
\]

Here \(L\cap\mathcal P(\mathrm{Ord})\) denotes the class of all constructible sets of ordinals. In particular \(c\) is hereditarily ordinal definable but not in the recognizable closure. In fact, no nonconstructible subset of an ordinal in \(M\) is definable both positively and negatively on that ordinal by \(\Sigma_1\) formulas with constructible set parameters and ordinal parameters.

The construction is inspired by the optional-coordinate forcing of the authors' Lemma 3.17. The extra argument is a common extension for any *two* conditions below a fixed condition, instead of a comparison of just a particular positive and negative definition of the coding real. This excludes all new recognizable sets, including arbitrarily large ordinal inputs.

## 2. The forcing and the coding

Start with \(V=L\). Let \(\mathbb P=\operatorname{Add}(\omega,1)\), viewed as finite partial functions \(\omega\to 2\). For \(n<\omega\), fix the \(L\)-cardinals

\[
\kappa_n=\aleph_{3n+2}^L,\qquad \lambda_n=(\kappa_n^{++})^L,
\]

so that \(\omega<\kappa_0\) and \(\lambda_n<\kappa_{n+1}\). For any \(\mathbb P\)-generic real \(w\subseteq\omega\), let \(W_w=L[w]\) and define in \(W_w\)

\[
\mathbb Q^w=\prod_{n\in w}^{\mathrm{full}}\operatorname{Add}(\kappa_n,\lambda_n).
\]

The factors mean partial maps \(\lambda_n\times\kappa_n\to2\) of domain of cardinality less than \(\kappa_n\), with reverse inclusion as order. All such posets, and all products, are computed in \(W_w\). Let \(\dot{\mathbb Q}\) be the \(\mathbb P\)-name given by this definition and let

\[
\mathbb S=\mathbb P*\dot{\mathbb Q}.
\]

This is a set forcing. Take an \(\mathbb S\)-generic pair \((c,G)\) over \(L\) and set \(M=L[c][G]\).

**Coding claim.** In \(M\), for each \(n<\omega\),

\[
n\in c\quad\Longleftrightarrow\quad
\exists\text{ an injection }\lambda_n\longrightarrow\mathcal P(\kappa_n).
\tag{1}
\]

Indeed, Cohen forcing preserves the \(L\)-cardinals and GCH in \(W_c\): it is countable ccc, and the usual nice-name count for subsets of any infinite cardinal \(\eta\) in \(L\) is at most \((2^\omega)^{|\eta|}=2^\eta\) in \(L\).

Fix \(n\). Factor the full-support product as the product of the high tail on \(i>n\), the \(n\)-th coordinate if present, and the finite lower product on \(i<n\). Force in that order, using the very same three ground-model posets (not reinterpreted products at later stages). All three rearrangements are equivalent by the product factorization.

* The high tail, computed in \(W_c\), is \(<\kappa_{n+1}\)-closed: coordinatewise unions supply bounds for sequences of length less than the regular \(\kappa_{n+1}\), and full support permits putting all these bounds together. It adds no sequences of ordinals of length less than \(\kappa_{n+1}\), and so preserves the cardinals and GCH values through \(\kappa_n\), as well as \(\kappa_n^+\) and \(\lambda_n\). In particular its extension still has exactly the old \(n\)-th and lower posets and their old subsets of size at most \(\kappa_n^+\); the \(n\)-th poset has the old closure and chain condition.
* If \(n\in c\), the \(n\)-th Cohen factor is \(<\kappa_n\)-closed and \(\kappa_n^+\)-cc (the standard generalized Cohen argument from \(\kappa_n^{<\kappa_n}=\kappa_n\) and the \(\Delta\)-system lemma). Hence it preserves \(\kappa_n,\kappa_n^+,\lambda_n\), and adds \(\lambda_n\) pairwise distinct subsets of \(\kappa_n\). Distinctness follows by extending a condition to disagree at a new coordinate between any two specified columns.
* The finite lower product has cardinality strictly less than \(\kappa_n\) in \(W_c\): each of its factors has size \(\lambda_i^{<\kappa_i}=\lambda_i\) by GCH and the bound \(\lambda_i<\kappa_n\). The product remains of that size in the extension built so far. A forcing of size less than the regular \(\kappa_n\) preserves the cardinals from \(\kappa_n\) upwards. Consequently, if \(n\in c\), the displayed injection from the \(n\)-th forcing remains an injection into \(\mathcal P(\kappa_n)\) in \(M\). If \(n\notin c\), prior to the lower forcing there are exactly \(\kappa_n^+\) subsets of \(\kappa_n\). The lower forcing has at most \(2^{\kappa_n}\) nice names for such subsets (a nice name is coded by a subset of \(\kappa_n\times\mathbb R\), where \(\mathbb R\) is this finite lower product). Thus the final power set still has size \(\kappa_n^+\), strictly below the preserved cardinal \(\lambda_n\).

This proves (1), including the empty lower product case. Since \(L\), its sequence \((\kappa_n,\lambda_n)_{n<\omega}\), and the relation in (1) are first-order definable without any arbitrary generic parameter, the real \(c\) is ordinal definable in \(M\). It is nonconstructible because it is Cohen over \(L\).

**HOD claim.** \(\mathrm{HOD}^{M}=L[c]\).

For fixed \(w\), each factor of \(\mathbb Q^w\) is weakly homogeneous: given two conditions, a bit flip on their common domain can make them agree there. The full-support product is weakly homogeneous in \(W_w\), since the coordinatewise automorphisms can be assembled into a product automorphism by choice in \(W_w\). In particular forcing with \(\mathbb Q^c\) adds no newly ordinal-definable sets of ordinals over \(W_c\). To see this directly, for any formula defining such a set \(a\subseteq\gamma\) from ordinal parameters, no two conditions can force opposite values of that formula at any \(\xi<\gamma\): an automorphism in the ground makes the two conditions compatible, and fixes all ordinal parameters. Thus all bits of \(a\) are decided by the top condition, and \(a\in W_c\) by the forcing theorem. For any member of HOD, its transitive closure together with a marked root has an ordinal-definable well-order (restrict the canonical definable HOD well-order). The corresponding well-founded extensional membership code on an ordinal and the index of the root are ordinal definable; they therefore belong to the ground. The Mostowski collapse in the ground recovers the original set. This gives \(\mathrm{HOD}^M\subseteq W_c\). Conversely (1) makes \(c\) ordinal definable, and every element of \(L[c]\) is definable from \(c\) and finitely many ordinals by its canonical constructible well-order. Transitivity of \(L[c]\) gives \(L[c]\subseteq\mathrm{HOD}^M\).

## 3. A common extension for two prescribed conditions

We establish the precise property of \(\mathbb S\) needed for recognizability. Let

\[
p=(s,\dot a),\quad q_0=(s_0,\dot a_0),\quad q_1=(s_1,\dot a_1)
\]

be \(\mathbb S\)-conditions with \(q_0,q_1\le p\). Thus \(s_i\) extends the common finite Cohen stem \(s\), and \(\dot a,\dot a_i\) are names for legal respective second-stage conditions whenever their first-stage stems are present.

There are \(\mathbb S\)-generic pairs over \(L\) yielding three models \(M_0,M_1,M_*\) such that:

1. the generic pair for \(M_i\) contains \(q_i\);
2. the generic pair for \(M_*\) contains \(p\);
3. \(M_0,M_1\) are transitive submodels of \(M_*\), with all the same ordinals.

This assertion is in the usual forcing sense: such pairs can be obtained in a further generic extension of the ground. No compatibility of \(q_0,q_1\) in \(\mathbb S\) is required.

To construct them, take an arbitrary Cohen real \(r\) over \(L\). Modify its finitely many coordinates in the domain of \(s_i\) so that the resulting \(u_i\) extends \(s_i\). Let

\[
z=u_0\cup u_1.
\]

All three reals differ from \(r\) on only finitely many coordinates, hence are Cohen over \(L\) and satisfy \(L[u_0]=L[u_1]=L[z]=L[r]=W\). Because both \(s_i\) extend \(s\), the union \(z\) extends \(s\) as well: any bit fixed to zero by \(s\) is zero in both \(u_i\).

In this one model \(W\), take \(H\) generic for \(\mathbb Q^z\). For \(i=0,1\) write \(H_i\) for its generic projection to \(\mathbb Q^{u_i}\), possible because \(u_i\subseteq z\) and

\[
\mathbb Q^z
\cong \mathbb Q^{u_i}\times
       \prod_{n\in z\setminus u_i}^{\mathrm{full}}\operatorname{Add}(\kappa_n,\lambda_n)
\]

is the ordinary product decomposition in \(W\). In particular \(W[H_i]\subseteq W[H]\). The factors are computed in the *same* \(W\) for each of the two restrictions and for the larger product.

We must make the generics contain the specified second-stage conditions, not merely have compatible generic models. We use this elementary consequence of weak homogeneity. If \(\mathbb R\in W\) is weakly homogeneous, \(K\) is \(W\)-generic, and \(d\in\mathbb R\), then there is an automorphism \(\pi\in W\) with \(d\in\pi[K]\). In fact the set of conditions \(t\) for which there is such \(\pi\) with \(\pi(t)\le d\) is dense. Given any \(b\), take \(\pi\) with \(\pi(b)\) compatible with \(d\), and pull a common extension back by \(\pi^{-1}\). Genericity meets this dense set. Also \(W[\pi[K]]=W[K]\).

The interpreted names \(\dot a_i^{u_i}\in\mathbb Q^{u_i}\) and \(\dot a^z\in\mathbb Q^z\) belong to \(W\). Use the consequence just proved separately for \(H_i\) and \(H\), obtaining automorphic generics \(\widehat H_i,\widehat H\) through these conditions. Then

\[
M_i=L[u_i][\widehat H_i]=W[H_i]\subseteq W[H]=L[z][\widehat H]=M_*.
\]

Each of the three pairs is generic for the original two-step forcing \(\mathbb S\) over \(L\), and contains its specified condition. The automorphisms for the three models need *not* agree across the shared coordinates: they change the generic filters within the same extensions, which is precisely what is needed. This proves the common-extension property for any \(p,q_0,q_1\).

## 4. No new recognizable sets of ordinals

Suppose that \(b\in L\) is a set of ordinals and \(d\subseteq\delta\) is OTM-recognizable from \(b\) and ordinal parameters in \(M\), where \(\delta\) is any ordinal. By Definition 2.2 and Lemma 2.3 of the published source, for some formula \(\varphi\) of complexity \(\Sigma_1\) and some finite tuple of ordinal parameters \(\vec\eta\), the set \(d\) is the unique subset \(e\subseteq\delta\) such that

\[
L[b,e]\models\varphi(b,e,\vec\eta).
\tag{2}
\]

Only the forward implication of their Lemma 2.3 is needed: acceptance by a fixed recognizing ordinal machine is a \(\Sigma_1\) assertion in the corresponding relativized constructible universe. All our models have the same ordinals. For common parameters \(b,e\), the model \(L[b,e]\) and the truth of its fixed relativized formula (2) are absolute between them. Equivalently, one can work directly with the upward absolute accepting computations.

Take an \(\mathbb S\)-name \(\dot d\) for \(d\). By the truth lemma choose \(p\) in the actual generic filter forcing that \(\dot d\subseteq\check\delta\) is the unique solution of (2), with the exact same ground \(b,\vec\eta\). We show that \(p\) decides every bit of \(\dot d\). Otherwise let \(\xi<\delta\) and take \(q_0,q_1\le p\) respectively forcing \(\xi\in\dot d\) and \(\xi\notin\dot d\). The preceding common-extension construction gives models \(M_0,M_1\subseteq M_*\), with the generic pairs of \(M_i\) containing \(q_i\), and the pair of \(M_*\) containing \(p\). In \(M_i\) let \(d_i\) be the evaluation of \(\dot d\).

We have \(d_0\ne d_1\), since their \(\xi\)-bits differ. Both \(d_i\subseteq\delta\) belong to \(M_*\); and both satisfy (2) there, because the relativized constructible models \(L[b,d_i]\) are the same in \(M_i\) and \(M_*\). This contradicts the uniqueness that \(p\) forces in \(M_*\).

Consequently each statement \(\xi\in\dot d\) is decided by \(p\). Its value is given by the set

\[
d^*=\{\xi<\delta:p\Vdash_{\mathbb S}\check\xi\in\dot d\}\in L,
\]

using Separation with the set forcing relation in \(L\). The generic pair defining \(M\) contains \(p\), so \(d=d^*\in L\).

We have proved that every set of ordinals recognizable from a constructible oracle remains constructible. Every element of the recognizable closure arises by finitely many successive recognitions starting with the empty oracle (Definition 2.6 in the published source). Induction on the length gives \(\mathcal C^M\subseteq L\cap\mathcal P(\mathrm{Ord})\). Conversely, each constructible set of ordinals is OTM-computable with an ordinal parameter, by the standard constructive enumeration of \(L\) (see the source Lemma 2.1(2)), hence recognizable. This proves the claimed equality.

## 5. The stronger \(\Delta_1\) conclusion

The common-extension argument also handles definitions by a pair of arbitrary \(\Sigma_1\) formulas. Suppose \(d\subseteq\delta\) in \(M\), and for some constructible set parameter \(b\) and ordinal parameters \(\vec\eta\), membership and nonmembership in \(d\) (on \(\delta\)) are given respectively by fixed \(\Sigma_1\) formulas \(\psi_+(\xi,b,\vec\eta)\) and \(\psi_-(\xi,b,\vec\eta)\) in \(M\). Choose \(p\) forcing this statement and that the two formulas are complementary for all \(\xi<\delta\). If any bit is not decided by \(p\), the two models \(M_i\) from §3 satisfy the respective opposite \(\Sigma_1\) statements for the same \(\xi\). Upward absoluteness to \(M_*\) makes both true there. But its generic pair includes \(p\), forcing them complementary, a contradiction. Again every bit is decided in the ground and \(d\in L\).

Thus the exclusion of new recognizable sets is not tied to any finite upper bound on their size or computation time.

## 6. Scope and priority

The forcing is over \(L\), with no large-cardinal hypothesis, so yields the stated relative consistency from ZFC. It answers the consistency question in §3.4 and strengthens it to the explicit pair of classes \(\mathcal C=L\cap\mathcal P(\mathrm{Ord})\) and \(\mathrm{HOD}=L[c]\). This is a claim about the *ordinary* recognizable closure with finitely many ordinal parameters as in the source. No analogous statement about extra classes of parameters is being claimed.

The earlier optional-coordinate construction and separability of \(\mathcal C\) from HOD belong to Carl–Schlicht–Welch, Lemma 3.17 (Lemma 3.29 in the early numbering). The present argument replaces that coding with the separated full-support product and proves a common-extension lemma that excludes all new recognizable sets. The published-source question was checked against the authors' accepted manuscript; bibliographic and public searches by paper ID, title, problem and relevant terminology, including the WRS indexes and publicly indexed Hexagon/aiXiv results, did not locate an exact answer. Philipp Schlicht's [current publication list](https://philippschlicht.github.io/publications) was also checked for a later treatment. This is a paper-proof candidate, not a certification of bibliographic priority or peer review.
