# Countable hitting families as Kakeya subsets of a Borel set

**Status.** Candidate complete paper proof in ZFC; not externally refereed or formalized.  
**Problem answered.** Liang Yu, Problem 4.2 of [*Open Problems in Mathematical Logic*, arXiv:2608.26628v2, §4](https://arxiv.org/html/2608.26628v2#S4): must every Borel Kakeya set contain an inclusion-minimal Kakeya subset? The answer is **no**, even for a conull, comeager \(\Delta^0_3\) subset of the plane. The construction proves more: arbitrary countable nonempty hitting requirements can be realized, and no regularity is assumed for the potential minimal subset.

The source defines a Kakeya set using entire lines of each real slope, rather than unit segments. We work with that exact definition. Section 5 also treats the convention requiring the vertical direction.

## 1. A realization theorem

For \(a,b\in\mathbb R\), write \(L(a,b)=\{(x,y):y=ax+b\}\), and \(R(a)=L(a,0)\). Write \(p_n=(0,n+1)\), for \(n\in\mathbb N=\{0,1,\ldots\}\).

**Theorem.** Given any sequence \((I_k)_{k\in\mathbb N}\) of nonempty subsets of \(\mathbb N\), with \(\bigcup_k I_k=\mathbb N\), there are \(\Delta^0_3\) sets \(B_0\subset A\subseteq\mathbb R^2\) such that
\[
 A=B_0\ \dot\cup\ \{p_n:n\in\mathbb N\}.
\]
The Kakeya subsets of \(A\) are precisely
\[
 B_0\ \cup\ \{p_n:n\in J\},\qquad
 J\subseteq\mathbb N,\quad J\cap I_k\ne\varnothing\quad\text{for every }k.
\]
In particular, the inclusion poset of Kakeya subsets is exactly the inclusion poset of hitting sets of the countable family \((I_k)\).

The assumption on the union merely removes unused indices. Both \(A\) and \(B_0\) may moreover be taken conull and comeager.

For \(I_k=\{n:n\ge k\}\), the hitting sets are precisely the unbounded subsets of \(\mathbb N\), none of which is minimal under inclusion. This proves the negative answer to Problem 4.2, including for arbitrary subsets of \(A\) with no definability restriction.

## 2. Permitted lines and the countable construction

Declare in advance the countable family of **optional lines**
\[
 \mathcal O=\{L(k,n+1):k\in\mathbb N,\ n\in I_k\}.
\]
Their slopes are the set \(K=\mathbb N\), and their nonzero intercepts are positive integers.

We will select countably many additional distinct slopes \(S\subseteq\mathbb R\setminus K\), and one **forced line** \(L(s,c_s)\) for each \(s\in S\), with \(c_s\notin\mathbb Q\). All other slopes will have the permitted line through the origin. Specifically the final sets are
\[
 \begin{split}
 D&=\{(0,0)\}\cup\{(x,y):x\ne0,\ y/x\notin K\cup S\},\\
 B_0&=D\cup\bigcup_{s\in S} L(s,c_s),\\
 A&=B_0\cup\bigcup_{L\in\mathcal O}L .
 \end{split}
\]
Here an excluded origin line \(R(s)\) is the **entire** line through the origin of slope \(s\); we never rely on a one-sided ray.

The two objectives are:

1. Every nonvertical-axis point of every optional line belongs to \(B_0\).
2. The only entire nonvertical lines in \(A\) are the specified optional lines, the forced lines, and the lines \(R(a)\) with \(a\notin K\cup S\).

As auxiliary data at each finite stage, keep a countable real subfield \(F\), initially \(\mathbb Q\), containing all coefficients of selected forced lines and the coordinates of all selected **missing witnesses**. A missing witness is a nonzero point on one of the excluded origin lines that will not belong to any permitted nonzero-intercept line. The construction maintains this property at every subsequent stage. Since coefficients of all optional lines are rational, these lines are permanently available in the argument.

A fresh real transcendental over the current \(F\) always exists: the set of algebraic-over-\(F\) reals is countable. After choices, enlarge \(F\) by the chosen parameters. There are two operations.

### Operation A: fill an optional line off the vertical axis

Let \(L(k,n+1)\in\mathcal O\) and \(t\in K\cup S\) with \(t\ne k\). Their intersection with the excluded origin line \(R(t)\) is
\[
 P=(x,y),\qquad x=\frac{n+1}{t-k}\ne0,\quad y=t x.
\]
Both coordinates are in the current field \(F\).

If some selected forced line already contains \(P\), no action is needed. Otherwise take a fresh \(s\) transcendental over \(F\), exclude \(R(s)\) by adding \(s\) to \(S\), and declare the forced line
\[
 L(s,c_s),\qquad c_s=y-sx.
\]
Since \(x\in F\setminus\{0\}\), we have \(c_s\notin F\), in particular \(c_s\) is irrational and nonzero. This new line contains \(P\).

It contains **no** old missing witness \(W=(u,v)\). Indeed \(P\ne W\), because \(P\) is on an optional line and every witness is outside all optional lines. If \(u=x\) then the distinct points do not lie on a common nonvertical line. If \(u\ne x\) then a line through both would have slope \((v-y)/(u-x)\in F\), unlike \(s\). Enlarge the field to \(F(s)\), which includes \(c_s\).

### Operation B: forbid an unlisted nonzero-intercept line

Let \(a,b\in F\) with \(b\ne0\), and suppose \(L(a,b)\) is neither optional nor among the already selected forced lines. Take \(r\) transcendental over \(F\), and set
\[
 P=(x,y),\qquad x=\frac{b}{r-a},\quad y=r x .
\]
The point is nonzero and lies on \(R(r)\) and \(L(a,b)\). It is on **no** optional line and **no** previously selected forced line. To check this, suppose it lies also on \(L(a',b')\) where \(a',b'\in F\). Then
\[
 r(b-b')=ba'-b'a .
\]
If \(b\ne b'\), this puts \(r\) in \(F\), a contradiction. If \(b=b'\), then \(b\ne0\) gives \(a=a'\). The latter would identify the other line with the very unlisted line being forbidden, contrary to the premise.

Add \(r\) to \(S\). Choose \(c_r\) transcendental over \(F(r)\); the new forced line \(L(r,c_r)\) neither contains \(P\) (which belongs to \(R(r)\)) nor any older witness \((u,v)\) (whose required intercept \(v-r u\) would belong to \(F(r)\)). Declare \(P\) a missing witness, and enlarge the field to \(F(r,c_r)\). This field includes the coordinates of \(P\).

A subsequent filling line avoids this witness by Operation A, and a subsequent forbidding operation avoids it by its fresh-intercept argument. It remains outside the default set \(D\), since it is nonzero on an excluded origin line. It therefore remains outside the eventual \(A\), as required.

### Fair schedule

Both operations concern countably many possible requirements at each stage. For explicit fairness take snapshots after finite stages. At snapshot \(j\), enumerate:

- all pairs consisting of an optional line and a slope in \(K\cup S_j\) different from its slope;
- all pairs \((a,b)\in F_j^2\) with \(b\ne0\).

At stage \(m+1\) consider, for each snapshot \(j\le m\), its first \(m+1\) entries in both lists, carrying out the operations sequentially using the current enlarged field. There are finitely many operations each stage. Already fulfilled tasks may be skipped. In Operation B skip a line if it is optional or currently a selected forced line; such a line is already authorized. Previously forbidden lines may also be skipped, or separated again without harm.

This schedules every requirement from any snapshot at some finite stage. The union field \(F_\infty=\bigcup_j F_j\) and the set \(S\) of new slopes are countable. Every pair of coefficients in \(F_\infty\) already occurs together in a finite snapshot. If a pair is ultimately not an authorized line, it always satisfies the premise of Operation B once its coefficients have entered the field. Thus it acquires a permanent missing witness.

A fresh slope in either operation is outside the current subfield, which contains all old slopes and all natural numbers; consequently no forced slope appears twice or belongs to \(K\). Likewise all forced intercepts are genuinely nonzero and irrational. No appeal to an uncountable construction or any regularity assumption on a subsequent Kakeya subset is necessary.

## 3. Complete description of the lines in \(A\)

Off the vertical axis, a point \(P=(x,y)\) on an optional line has \(x\ne0\), so it belongs to the origin line of slope \(t=y/x\). If \(t\notin K\cup S\), it belongs to \(D\subset B_0\). Otherwise \(t\) enters one of the snapshots used by the schedule. It is different from the slope \(k\) of the optional line, since that line has nonzero intercept. Operation A therefore places \(P\) on a forced line. Thus every optional line minus its vertical-axis point \(p_n\) lies in \(B_0\). The points \(p_n\) themselves lie outside \(B_0\): \(D\) contains only \((0,0)\) on the vertical axis and forced intercepts are irrational. Since \(\bigcup_k I_k=\mathbb N\), every \(p_n\) lies on an optional line. This gives the asserted disjoint-union equality \(A=B_0\dot\cup\{p_n:n\in\mathbb N\}\).

We next exclude all undesired nonvertical lines \(L(a,b)\).

**Zero intercept.** If \(a\notin K\cup S\), the line \(R(a)\) is in \(D\). If \(a\in K\cup S\), it meets \(D\) only at the origin, and meets the countably many optional and forced lines in at most one point each, since all their intercepts are nonzero. Thus only countably many of its points are in \(A\), and it is not a full line there.

**Nonzero intercept.** Suppose \(L(a,b)\subset A\), \(b\ne0\). Then \((0,b)\in A\), so \(b\) is the intercept of some optional or forced line. In particular \(b\in F_\infty\).

Choose \(k\in K\) with \(k\ne a\). The intersection of \(L(a,b)\) with \(R(k)\) is
\[
 (x,kx),\qquad x=\frac b{k-a}\ne0 .
\]
This point is not in \(D\), and therefore belongs to an optional or forced line \(L(a',b')\) where \(a',b'\in F_\infty\) and \(b'\ne0\). Necessarily \(a'\ne k\), and \(x=b'/(k-a')\in F_\infty\). Hence \(a=k-b/x\in F_\infty\). If \(L(a,b)\) were unlisted, Operation B would have supplied a missing witness on it. This contradicts its containment in \(A\).

This proves objective 2. In particular, for each slope outside \(K\cup S\) exactly one entire line in \(A\) has that slope (the default line); for \(s\in S\) exactly one entire line does (the forced line). For slope \(k\in K\) the entire lines contained in \(A\) are precisely \(L(k,n+1)\) with \(n\in I_k\).

## 4. Kakeya subsets, definability, and nonminimality

A Kakeya subset \(B\subseteq A\) must contain the unique full line of every slope outside \(K\), hence contains \(B_0\). Thus \(B=B_0\cup\{p_n:n\in J\}\) for some \(J\subseteq\mathbb N\). All the non-axis points of every optional line belong to \(B_0\), so for each \(k\) the slope \(k\) is represented in \(B\) exactly when \(J\cap I_k\ne\varnothing\). This proves the precise hitting-family equivalence in Theorem 1.

The complement of \(D\) is contained in the union of the vertical axis and the countably many origin lines of slopes in \(K\cup S\). In particular \(D\) is conull and comeager. Its definition is the union of a singleton with the inverse image of the \(G_\delta\) set \(\mathbb R\setminus(K\cup S)\) under \((x,y)\mapsto y/x\) on the open set \(\{x\ne0\}\). Therefore \(D\) is \(G_\delta\) in the plane. The unions of forced or optional lines are countable unions of closed sets, hence \(F_\sigma\). It follows that both \(B_0\) and \(A\) are \(\Delta^0_3\) and are both conull and comeager. (Every \(F_\sigma\) or \(G_\delta\) set is \(\Delta^0_3\), which is closed under finite unions.)

Now take \(I_k=\{n:n\ge k\}\). The hitting-family condition says \(J\) is unbounded in \(\mathbb N\). If \(B\subseteq A\) is any Kakeya subset, its corresponding \(J\) is unbounded. Deleting **any** point \(p_n\) with \(n\in J\) leaves \(J\setminus\{n\}\) unbounded, so leaves a proper Kakeya subset of \(B\). This excludes every inclusion-minimal Kakeya subset of \(A\), not just Borel ones. ∎

## 5. Including the vertical direction

The paper's precise definition quantifies over real slopes. The stronger conclusion holds also if a Kakeya set must contain a full vertical line.

Include \(V=\{(1,y):y\in\mathbb R\}\) in \(B_0\) and \(A\), using exactly the same default and optional families. Do not change the filling operation. In the general nonvertical forbidding operation, the new missing witness has \(x=b/(r-a)\notin F\) by transcendence, so in particular \(x\ne1\), and is not on \(V\).

Add a third type of requirement to each snapshot: for every \(u\in F\setminus\{0,1\}\), forbid the vertical line \(x=u\). To do so take \(r\) transcendental over the current \(F\), and use \(W=(u,ru)\) as missing witness. It is on \(R(r)\), is not on \(V\), and does not lie on any optional or previously selected forced line: otherwise \(r=a'+b'/u\in F\). Exclude \(R(r)\) and create \(L(r,c_r)\) with \(c_r\) transcendental over \(F(r)\), exactly as in Operation B. These choices avoid all old witnesses and the new one. The same scheduling and future-avoidance proofs apply to this third list.

The nonvertical line classification is unchanged: for its nonzero-intercept argument choose a natural \(k\ne a\) also satisfying \(b/(k-a)\ne1\), excluding at most one additional natural number. A forbidden zero-intercept line can acquire only one additional point from \(V\).

The vertical line \(x=0\) meets \(A\) only in countably many intercept points (and the origin). If \(x=u\) with \(u\in F_\infty\setminus\{0,1\}\), it has a permanent missing witness by the new requirements. If \(u\notin F_\infty\), the point \((u,ku)\) for any \(k\in K\) is not in \(D\), not on \(V\), and cannot lie on any optional or forced nonzero-intercept line with coefficients in \(F_\infty\): that would give \(u=b'/(k-a')\in F_\infty\). Thus it too is outside \(A\). Hence \(V\) is the unique full vertical line in \(A\), so every Kakeya subset under this convention contains it. It is disjoint from all \(p_n\), and adding the closed set \(V\) preserves the descriptive complexity. The proof in Section 4 is otherwise identical.

## Scope, prior art, and status

The source explicitly credits Yinghe Peng with a Kakeya set without a minimal Kakeya subset, but asks the additional Borel question. We claim only the above Borel counterexample and the exact countable hitting-family realization. No claim is made about bounded Kakeya sets of unit segments, their dimensions, null Kakeya sets, the separate Turing-cone question (Problem 4.1), or the complexity of arbitrary coanalytic sets of line parameters.

Searches for Problem 4.2, the authors, Borel full-line Kakeya minimality, the precise arXiv identifier, and indexed Hexagon/WRS material did not locate another Borel proof. No matching repository proof appeared in the corresponding searches. This search is incomplete for unindexed work. The uploaded argument is available for independent mathematical checking; neither publication nor Lean verification is claimed.