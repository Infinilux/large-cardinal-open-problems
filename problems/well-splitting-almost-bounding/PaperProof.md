# Well-splitting forcing preserves every unbounded family

**Source problem.** Dušan Repovš and Lyubomyr Zdomskyy, *On well-splitting posets*, Archive for Mathematical Logic 61 (2022), 995–1005, DOI [10.1007/s00153-022-00818-6](https://doi.org/10.1007/s00153-022-00818-6), Question 1.2 ([arXiv:2204.08257v1, p. 2](https://arxiv.org/pdf/2204.08257#page=2)). They ask whether a filter \(F\) on omega whose Mathias forcing \(M_F\) is well-splitting must be Hurewicz.

**Answer (ZFC).** Yes. More generally, *every well-splitting poset preserves the unboundedness of every ground-model unbounded subset of \((\omega^\omega,\leq^*)\)*, and consequently is almost \(\omega^\omega\)-bounding. For Mathias forcing this gives exactly the characterization sought: well-splitting, almost \(\omega^\omega\)-bounding, and the Hurewicz property of the filter are equivalent.

**Status.** Candidate paper proof, not formally checked or peer reviewed. The equivalence of almost bounding with preservation of all unbounded families, and its filter characterization, were already established by Chodounský–Repovš–Zdomskyy, *Mathias forcing and combinatorial covering properties of filters*, J. Symbolic Logic 80 (2015), 1398–1410, [arXiv:1401.2283v2, Lemma 1.3 and Theorem 1.4](https://arxiv.org/pdf/1401.2283#page=2). The reverse implication for well-splitting Mathias forcings was already established in the source article, Lemma 2.5 in the arXiv version. The new implication proved in §2 is the general preservation theorem, rather than either previously established equivalence. §4 also gives a direct proof from open covers. Searches of the authors' subsequent publications, public arXiv and journal indexes, WRS, and publicly indexed Hexagon, aiXiv and Transoperability material through 28 December 2026 located the original question and these preceding results, but not the general preservation implication below. Full direct Hexagon search was unavailable; priority is not certified. Question 1.1 concerning MAD families is not resolved by this result.

## 1. Definitions

Let \(V\models\mathrm{ZFC}\) be a ground model. For functions \(a,b:\omega\to\omega\), \(a\leq^* b\) means \(a(n)\le b(n)\) for all sufficiently large n. A family \(\mathcal H\subseteq\omega^\omega\) is unbounded if it has no common \(\leq^*\)-upper bound.

Write \(E_0\) and \(E_1\) for the even and odd natural numbers, respectively. Following the source's Section 2, a strictly increasing \(f:\omega\to\omega\) **well-splits** a set M if for every \(Y\in M\cap[\omega]^\omega\) and \(i<2\),

\[
\{n\in E_i:|[f(n),f(n+1))\cap Y|\ge 2\}
\]

is infinite. A poset P is **well-splitting** if, for each sufficiently large regular \(\theta\), each countable \(M\prec H(\theta)\) with \(P\in M\), each \(p\in P\cap M\), and each f in the ground model well-splitting M, there is an \((M,P)\)-generic \(q\le p\) forcing f to well-split \(M[\dot G]\). The elementary submodel M and the function f are chosen in the ground model; f need not belong to M. Here \(\dot G\) is the generic-filter name. Only this definition of well-splitting is used below.

## 2. General theorem

**Theorem.** If P is well-splitting, then P forces every ground-model unbounded family \(\mathcal H\subseteq\omega^\omega\) to remain unbounded.

*Proof.* Suppose otherwise. There are a ground-model unbounded family \(\mathcal H\), a condition \(p\in P\), and a name \(\dot h\) such that

\[
p\Vdash \dot h\in\omega^\omega
\ \wedge\ 
(\forall a\in\check{\mathcal H})\ \check a\leq^*\dot h.
\tag{1}
\]

By the mixing lemma extend the name for a real below p to a name for a real defined on the whole forcing (give it any fixed value on a maximal antichain incompatible with p). Then replace it by the name for

\[
n\longmapsto \max\bigl(\{n+1\}\cup\{h(j):j\le n\}\bigr).
\]

We may thus assume that the poset forces \(\dot h\) everywhere to be nondecreasing and \(\dot h(n)>n\) for all n, and (1) still holds. Let \(\dot Y\) be the name for the infinite subset of omega obtained from this function by iteration:

\[
y_0=0,\qquad y_{k+1}=\dot h(y_k),\qquad
\dot Y=\{y_k:k<\omega\}.
\tag{2}
\]

Take a large enough regular \(\theta\) and a countable elementary submodel \(M\prec H(\theta)\) containing \(P,p,\dot h,\dot Y\) (and, if desired, \(\mathcal H\)). Enumerate \(M\cap[\omega]^\omega\) as \(\langle Z_i:i<\omega\rangle\). This enumeration need not belong to M.

Choose in V a function \(g:\omega\to\omega\) so that for every \(n\),

\[
g(n)>n,\qquad
|[n,g(n))\cap Z_i|\ge2\quad\text{for every }i\le n.
\tag{3}
\]

The choice is possible since only finitely many infinite subsets of omega have been specified for each n. Unboundedness of \(\mathcal H\) gives \(a\in\mathcal H\) such that

\[
I=\{n:a(n)>g(n)\}
\]

is infinite. Recursively choose \(n_j\in I\) strictly increasing, with \(n_j\ge j\), and at every step choose \(n_{j+1}\) large enough that

\[
n_{j+1}>g(n_j),\qquad
|[g(n_j),n_{j+1})\cap Z_i|\ge2
\quad (i\le j).
\tag{4}
\]

This is possible because I is unbounded in omega and each of the finitely many listed \(Z_i\) is infinite. Define

\[
f(2j)=n_j,\qquad f(2j+1)=g(n_j).
\tag{5}
\]

This is a strictly increasing ground-model function, and (3) and (4) prove that f well-splits M. Indeed for each fixed \(Z_i\), every sufficiently late even interval contains at least two of its points by (3) and \(n_j\ge j\), and every sufficiently late odd interval does so by (4).

We claim that p, on the other hand, forces that f does not well-split \(M[\dot G]\). In any generic extension containing p, equation (1) applied to a gives, for all sufficiently late j,

\[
h(n_j)\ge a(n_j)>g(n_j).
\tag{6}
\]

Suppose there are two points \(y_k<y_l\) of \(Y\) in \([n_j,g(n_j))\) for one of these j. Since (2) is a strictly increasing iteration, \(l\ge k+1\) and, by monotonicity of h,

\[
y_l\ \ge\ y_{k+1}=h(y_k)
\ \ge\ h(n_j)>g(n_j),
\]

contrary to \(y_l<g(n_j)\). Thus

\[
|Y\cap[f(2j),f(2j+1))|\le1
\]

for all sufficiently large j. The infinite set \(Y\) belongs to \(M[G]\) because \(\dot Y\in M\). The even-parity requirement for f to well-split \(M[G]\) fails. This reasoning holds in every generic extension containing p; hence no \(q\le p\), generic over M or otherwise, can force f to well-split \(M[\dot G]\).

It contradicts the definition of well-splitting applied to M, p and f. ∎

The iterated-function construction (2) is the mechanism already used by Repovš–Zdomskyy in their Lemma 2.1 to preserve the full ground-model family of functions. The strengthening here is the additional choice of the even intervals from one member of an arbitrary given unbounded family, while still well-splitting M on both parities.

The key point is the use of *one member* a of the ground-model unbounded family to place all the even intervals of f, not an attempt to choose a bound for the entire family. The odd gaps simultaneously ensure that f really satisfies both requirements in the well-splitting definition.

## 3. Consequences and the answer to Question 1.2

For completeness recall the definition of almost \(\omega^\omega\)-bounding: for every P-name \(\dot d\) for an element of \(\omega^\omega\) and every \(p\in P\), there exists \(g\in\omega^\omega\cap V\) such that for every \(A\in[\omega]^\omega\cap V\) some \(q_A\le p\) forces \(\dot d(n)\le g(n)\) for infinitely many \(n\in A\).

**Previously known equivalence.** A forcing is almost \(\omega^\omega\)-bounding exactly when it preserves every ground-model unbounded family. This is Lemma 1.3 in Chodounský–Repovš–Zdomskyy 2015, cited above. Here is a short verification, to clarify the exact quantifiers.

If P is almost bounding and \(\mathcal H\) is a ground-model unbounded family, fix p and a candidate name for a real \(\dot d\). Obtain g as in the definition. Choose \(a\in\mathcal H\) with \(A=\{n:a(n)>g(n)\}\) infinite. The corresponding \(q_A\le p\) forces infinitely often \(\dot d(n)\le g(n)<a(n)\), so a is not eventually dominated by \(\dot d\). Hence no condition can force an upper bound for the whole family.

Conversely, if P is not almost bounding, there are a name \(\dot d\) forced to be a real and p such that for every \(g\in\omega^\omega\cap V\) there exists an infinite \(A_g\in V\) with no \(q\le p\) forcing infinitely many \(n\in A_g\) satisfy \(\dot d(n)\le g(n)\). Equivalently p forces \(\dot d(n)>g(n)\) for all but finitely many \(n\in A_g\). By Choice form in V the family of functions \(g'(n)=g(n)\) for \(n\in A_g\), and \(g'(n)=0\) otherwise. It is unbounded, since against any candidate b the choice \(g=b+1\) yields \(g'>b\) on an infinite set. Yet p forces \(\dot d\) to dominate each \(g'\). This proves the converse.

Combining this known equivalence with the theorem of §2 gives a further formulation of the theorem:

\[
\boxed{\text{Every well-splitting poset is almost }\omega^\omega\text{-bounding}.}
\]

In particular, let F be a free filter on omega. By Theorem 1.4 of Chodounský–Repovš–Zdomskyy, \(M_F\) is almost \(\omega^\omega\)-bounding exactly when F is Hurewicz as a subspace of \(2^\omega\). Therefore if \(M_F\) is well-splitting, F must be Hurewicz. Conversely, the source itself proves in Lemma 2.5 (arXiv version) that \(M_F\) is well-splitting whenever F is Hurewicz. All three conditions in Question 1.2 are accordingly equivalent.

This implication is not a general equivalence for arbitrary posets: the source observes that almost bounding forcings need not preserve splitting families, whereas well-splitting forcings do preserve the full ground-model splitting family. Only for Mathias forcing with a filter does the implication reverse by the Hurewicz characterization.

## 4. Direct open-cover proof for filters

We give an additional self-contained reduction from non-Hurewicz filters to the contradiction in §2. This also spells out how the generic function in that proof can be chosen directly from the cover witnesses.

Suppose F is a free filter on omega (containing the cofinite sets) and is not Hurewicz. Fix a sequence \((\mathcal U_n:n<\omega)\) of relative open covers of F such that no sequence of finite \(\mathcal V_n\subseteq\mathcal U_n\) covers each point of F for all but finitely many n.

For \(a\subseteq\omega\), write

\[
\uparrow a=\{B\subseteq\omega:a\subseteq B\}.
\]

For a finite a this is a clopen subset of \(2^\omega\); for arbitrary a it is compact. Because F is upward closed, \(\uparrow A\subseteq F\) whenever \(A\in F\). Given \(n\) and \(A\in F\), cover the compact set \(\uparrow A\) by finitely many members of \(\mathcal U_n\). These are relatively open subsets of F. Choose ambient open representatives in \(2^\omega\) for them and let O be their finite union. Then \(\uparrow A\subseteq O\). The decreasing compact sets \(\uparrow(A\cap k)\), \(k<\omega\), have intersection \(\uparrow A\). If none were contained in O, the decreasing nonempty compact intersections with the closed complement of O would have a common point, impossible. Therefore for some k,

\[
\uparrow(A\cap k)\subseteq O.
\]

In particular \(\uparrow(A\cap k)\cap F\) is covered by the chosen finite subfamily of the original relative \(\mathcal U_n\). Enlarge the finite set \(A\cap k\) by one member of A if it is empty; this only shrinks the upward cone.

Let \(S_n\) be the family of all nonempty finite \(u\subseteq\omega\) such that \(\uparrow u\cap F\) is covered by a finite subfamily \(W_{n,u}\subseteq\mathcal U_n\); fix one such witness family for each u. The compactness argument proves that for every \(A\in F\) there is \(u\in S_n\) contained in A.

To obtain a decreasing family with explicit tail support, put

\[
X_n=\{t\in[\omega]^{<\omega}\setminus\{\varnothing\}:
       \min t\ge n,\
       (\forall i\le n)(\exists u\in S_i)\ u\subseteq t\}.
\]

Clearly \(X_{n+1}\subseteq X_n\). Each \(X_n\) is positive for the induced filter on nonempty finite subsets of omega: for \(A\in F\), use the filter member \(A\setminus n\), select one \(u_i\in S_i\) contained in it for each \(i\le n\), and take their finite union. Consequently, for each \(A\in F\) the function

\[
h_A(n)=\min\{k:(\exists t\in X_n)\ t\subseteq A\cap k\}
\tag{7}
\]

is well defined, nondecreasing, and satisfies \(h_A(n)>n\). Here \(A\cap k\) means \(A\cap\{0,\ldots,k-1\}\).

The family \(\{h_A:A\in F\}\) is unbounded in V. In fact, suppose g eventually bounded every \(h_A\). For each n take the finite subfamily of the original cover

\[
\mathcal V_n=\bigcup\{W_{n,u}:u\in S_n,\ u\subseteq g(n)\}.
\]

There are only finitely many subsets of the finite ordinal \(g(n)\), so this union is finite. For any \(A\in F\), all sufficiently large n satisfy \(h_A(n)\le g(n)\). Then (7) gives \(t\in X_n\) contained in \(A\cap g(n)\); by definition of \(X_n\) some \(u\in S_n\) is contained in t. Since \(A\in\uparrow u\cap F\), one of the open sets in \(W_{n,u}\subseteq\mathcal V_n\) covers A. This would be a Hurewicz finite selection for the original failing sequence, a contradiction.

Now let Z be the \(M_F\)-generic real. A Mathias condition is \((s,A)\) with \(s\) finite, \(A\in F\) above \(\max(s)\), and extensions extend the stem using points of the old filter member and shrink the reservoir. For every n the set of conditions whose stem contains some \(t\in X_n\) is dense: below an arbitrary condition use positivity of \(X_n\) on the original reservoir to find such t, append it, and truncate the reservoir beyond its maximum. Thus

\[
h_Z(n)=\min\{k:(\exists t\in X_n)\ t\subseteq Z\cap k\}
\]

is forced to be total, nondecreasing, and \(h_Z(n)>n\). The Mathias real Z is an almost subset of every ground-model \(A\in F\), since conditions whose reservoir is contained in A are dense. Choose k such that \(Z\setminus k\subseteq A\). For all \(n\ge k\), every \(t\in X_n\) contained in Z is contained in A, by the condition on \(\min t\). Consequently

\[
h_Z(n)\ge h_A(n)\qquad(n\ge k).
\]

The generic \(h_Z\) is therefore forced to dominate every member of the ground-model unbounded family \(\{h_A:A\in F\}\). By the theorem of §2, \(M_F\) cannot be well-splitting. This recovers the required implication directly, without appeal to the earlier Hurewicz characterization. The upward-open-cover reduction is Claim 2.1 of Chodounský–Repovš–Zdomskyy 2015, and their proof of Theorem 1.4/Claim 4.1 already uses a related generic pseudointersection to obtain domination of an unbounded family. The argument here includes all the relative-open, decreasing-family and tail-support details needed for (7). Its purpose is to give a direct route into the new theorem of §2, rather than to claim a new proof of the previously established filter characterization.

## 5. References and scope

* Repovš and Zdomskyy, [On well-splitting posets](https://arxiv.org/abs/2204.08257), 2022, Question 1.2, §2 definitions, and Lemmas 2.1 and 2.5. Theorem 2.8 in that paper records preservation of the full ground-model unbounded and splitting families; the preservation theorem here concerns **all** unbounded families as unbounded families.
* Chodounský, Repovš and Zdomskyy, [Mathias forcing and combinatorial covering properties of filters](https://arxiv.org/abs/1401.2283), 2015, Lemma 1.3 and Theorem 1.4 (both explicitly cited and one reverified in §3).

The general theorem uses no hypothesis of properness beyond the definition of well-splitting and no hypothesis on the form of the poset. It does not assert that such posets preserve all splitting families, nor that arbitrary almost-bounding forcing is well-splitting. The equivalence with the Hurewicz property in the original question concerns exactly Mathias forcing with a filter.
