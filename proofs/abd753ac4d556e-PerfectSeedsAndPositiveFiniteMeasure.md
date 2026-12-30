# Coanalytic bases containing perfect sets and bases of positive finite Hausdorff measure

Assume \(V=L\).

**Repository status:** Independent rederivation and cross-check of the previously recorded solutions [Q7.5](../../coanalytic-hamel-measure/paper/PerfectSubsetsInBases.md) and [Q7.8](../../coanalytic-hamel-measure/paper/PositiveFiniteMeasure.md). The main constructions already appear in those files. This combined exposition is retained for verification, not counted as two additional solutions.

**Source.** Yi Wang, [Coanalytic Closures and Bases of Prescribed Hausdorff Dimension, arXiv:2610.09707v3](https://arxiv.org/html/2610.09707v3#S7). We give complete affirmative answers to the basis part (first sentence) of Question 7.5 and to Question 7.8. The first asks for coanalytic Hamel and transcendence bases containing a nonempty perfect set at every allowed Hausdorff dimension. The second asks for a coanalytic Hamel basis of \(\mathbb R^n\) over any countable subfield \(K\subseteq\mathbb R\) with finite positive \(s\)-dimensional Hausdorff measure for \(0<s<n\). The separate subfield part of Q7.5 is not solved here.

## 1. Two seed and selection observations

We use the notation \(U_n(s)\), the coded sets \(K_n(d,z,c)\), and the dimension-demand tests of the source (Propositions 3.7, 4.2, Corollary 4.3 and Section 6). In particular \(U_n(0)\) has Hausdorff dimension zero; for \(0\le d<n\), the coded compact set supplies points \(x,y-x\) in \(U_n(d)\) computing a prescribed real \(c\), with dimension \(d\) for the set itself. For lower dimension demands \(q\) with \(r_q^n<s\), the source supplies a set \(N_n(q)\) satisfying \(\mathcal H^t(N_n(q))=0\) for \(\theta_q^n<t<r_q^n\). Meeting all these demands ensures dimension at least \(s\).

Fix an independent compact seed \(P\) in a linear or algebraic pregeometry. Write \(C_P(J)=\operatorname{cl}(P\cup J)\). This is the contraction of the original pregeometry by \(P\): extensivity, monotonicity, idempotence, finite character and exchange follow from the respective properties of the original closure. If \(J\) is independent for this contraction, \(P\cup J\) is independent in the original pregeometry. This remains valid for infinite \(P\): any alleged dependence uses finitely many of its points and finite character reduces to the ordinary exchange property.

For the linear closure over any fixed countable field, membership in \(C_P(\{z_1,\ldots,z_m\})\) is a countable union of closed relations jointly in the finite tuple and the test point. Indeed enumerate the field coefficients and the number of additional arguments from \(P\). Membership for fixed data is the projection over the compact product \(P^\ell\) of a closed linear-equation relation; compactness makes this projection closed. For the algebraic closure over \(\mathbb Q\), enumerate rational polynomials in \(z_1,\ldots,z_m\), finitely many seed arguments, and the tested variable. Stratify the requirements that the resulting polynomial in the tested variable be nonzero by exact degree and a positive rational lower bound on the absolute value of its leading coefficient. For each stratum the relevant projection over a compact \(P^\ell\) is again closed. A real parameter \(\delta\) may encode the seed, field and these Borel relations, so uniformly testing finite-tuple closure is \(\Delta^1_1(\delta)\). By finite character, tests of countable histories reduce to number quantification over finite tuples and retain this complexity.

We will use the source's Section 6 record-selection construction with \(\operatorname{cl}\) replaced by \(C_P\). For clarity, it needs the following facts at each countable independent history \(J\):
* for an unfulfilled spanning demand \(y\notin C_P(J)\) and arbitrary target real \(u\), find a finite independent extension, usually a pair \(x,x'=y-x\), with \(y\in C_P(J\cup\{x,x'\})\), both points computing \(u\), and \(x\equiv_h x'\);
* for already fulfilled spanning demands, find one independent new point computing \(u\);
* if prescribing dimension via the source's lower-dimension demands, find one independent new point in \(U_n(s)\) outside the indicated \(N_n(q)\) whenever \(r_q^n<s\).

In all cases the newly selected points will lie in \(U_n(s)\) (or \(U_n(0)\) when no dimension demands are used). The seed need not itself lie in \(U_n(s)\).

Here are the definability details of that reuse. Encode a finite nonempty batch by the canonical ordered list of its cuts, and encode independent histories and the spanning/dimension demands as in Section 6. The finite closure tests above imply that independence, coherence of histories, and satisfaction of demands are \(\Delta^1_1(\delta)\); the additional hyperdegree comparisons are coanalytic, just as in the source. Include the fixed parameters in the target real \(u\). For incoherent histories permit any record; for invalid demands permit a null record coding \(u\), as in the paper. Thus the resulting relation is \(\Pi^1_1(\delta)\) with every section cofinal in the hyperdegrees. Apply the source's Theorem 2.5 (Vidnyánszky selection) relative to \(\delta\).

This yields a coanalytic set of records with coherent independent histories by the ordinary finite-character induction. Its union \(D\) of selected batches is itself coanalytic: for a point \(x\) in any batch, the entire finite batch and canonical record are hyperarithmetic in \(\delta\oplus \operatorname{Cut}(x)\), since all other batch points have the same hyperdegree, with fixed parameters available. Membership is consequently a hyperarithmetic-bounded existential quantification over a coanalytic predicate; the source's Lemma 2.3(b) and its equation (6.1) apply. Every spanning demand is met. Thus \(B=P\cup D\) is a coanalytic basis, since \(P\) is closed and the complete set of selected batches is independent over \(P\). This argument is relative (boldface coanalyticity), as asked in both questions.

## 2. A compact algebraically independent seed of upper box dimension zero

Enumerate all nonzero multivariable rational polynomials. At level \(j\) of a nested Cantor construction, choose two distinct new centers in the interior of every preceding interval. In the product of their open interiors, avoid the finitely many zero sets obtained by evaluating the first \(j\) polynomials on all ordered tuples of distinct centers of the required arity. Each substituted polynomial is nonzero because the coordinates in its tuple are distinct; its zero set is nowhere dense. Also avoid equalities of distinct centers. Shrink to disjoint rational closed intervals around the centers, of length at most \(2^{-j^2}\), retaining the nonvanishing requirements and containment in the parents.

The intersection \(P_0\) of the successive unions is nonempty compact and perfect. Every finite tuple of distinct points eventually lies in distinct intervals, and all later levels enforce any given polynomial from the enumeration, so \(P_0\) is algebraically independent over \(\mathbb Q\).

For \(2^{-(j+1)^2}<r\le2^{-j^2}\), the level-\((j+1)\) intervals cover \(P_0\) by at most \(2^{j+1}\) intervals of length at most \(r\). Hence the upper box dimension is zero, not merely the lower box dimension along selected scales. For a Hamel basis in \(\mathbb R^n\) use \(P=P_0\times\{0\}^{n-1}\), which is \(\mathbb Q\)-linearly independent. For a transcendence basis of \(\mathbb C\) use \(P=P_0\subseteq\mathbb C\).

### Lemma 1: the closure of this seed and a countable set is box-small in pieces

For linear closure, \(C_P(J)\), for countable \(J\), is a countable union of compact sets of upper box dimension zero: for each fixed finite list of parameters from \(J\) and fixed coefficients, the set of possible linear combinations is a Lipschitz image of a finite power of \(P\), and these powers have upper box dimension zero.

For algebraic closure, fix finitely many parameters from \(J\) and a polynomial \(F(u,Y)\), with \(u\in P^\ell\). Restrict to the compact set \(S\subseteq P^\ell\) on which the degree in \(Y\) is exactly \(d\ge1\) and the leading coefficient has absolute value at least \(1/m\). The coefficients of the normalized monic polynomial vary Lipschitz-continuously on \(S\). Its roots have a common finite Cauchy bound. The union of the roots as \(u\) varies in \(S\) is compact. If \(u,v\in S\) are within distance \(\eta\) and \(w\) is a root at \(v\), evaluation at \(w\) of the monic polynomial at \(u\) is \(O(\eta)\). Its product over the \(d\) complex roots implies that \(w\) lies within \(O(\eta^{1/d})\) of at least one root at \(u\). For every \(\epsilon>0\), a sufficiently fine \(\eta\)-net of \(S\) uses \(O_\epsilon(\eta^{-\epsilon})\) points because \(S\) has upper box dimension zero. Root sets over these centers cover all possible roots with \(d\,O_\epsilon(\eta^{-\epsilon})\) balls of radius \(O(\eta^{1/d})\). Since \(\epsilon\) is arbitrary, the compact root union has upper box dimension zero. All nonzero polynomial root requirements are exhausted by countably many choices of the finite list from \(J\), polynomial, degree and coefficient bound. Nonzero constant polynomials contribute no roots. Clearing denominators shows these requirements exhaust algebraicity over \(\mathbb Q(P\cup J)\). This proves the lemma for algebraic closure as well.

In both cases \(C_P(J)\) is a countable union of such compact sets, and in particular has Hausdorff dimension zero.

### Lemma 2: every relative open portion of the source's coded compact set has full upper box dimension

For \(K=K_n(d,z,c)\) in the construction of Proposition 3.7, each parent at level \(j-1\) has \(\kappa_j^n\) children at level \(j\), mutually separated by at least \(h_j/2\). The source's definitions and inequalities (3.8), (3.10) give, for \(N_j=2^{j^2}\) and \(h_j=2^{j-N_j}\),
\[
 \log_2\kappa_j\ \ge\ N_j-(j-1)N_{j-1}-j-6,\qquad -\log_2 h_j=N_j-j .
\]
The ratio of the first bound to the second tends to one. A nonempty relatively open subset of \(K\) contains the intersection of \(K\) with some sufficiently deep parent cube, because the diameters tend to zero. For arbitrarily large \(j\), choose any level-\((j-1)\) descendant parent of that cube. All its children have descendants in \(K\); selecting a point from each gives \(\kappa_j^n\) points separated by at least \(h_j/2\). Covering with balls of radius \(h_j/8\) requires at least that many balls. The upper box dimension of the relative open subset is therefore at least \(n\) and hence exactly \(n\). The scale calculation also holds for \(d=0\).

Every compact set of upper box dimension zero meets \(K\) in a closed, relatively nowhere dense subset; containing a relative open subset would contradict the lemma. Baire's theorem and Lemma 1 show that \(K\setminus C_P(J)\) is nonempty for every countable \(J\), even if \(K\) itself has Hausdorff dimension zero.

## 3. Answer to the basis part of Q7.5

Fix any allowed dimension \(s\in[0,n]\) for the indicated basis (use \(n=2\) for transcendence bases of \(\mathbb C\)). Use the seed from Section 2 and the contracted selection of Section 1.

For a spanning demand \(y\notin C_P(J)\), choose a code \(c\) computing \(y,u\) and the fixed parameters. Take \(K_n(0,y,c)\). By the preceding lemmas choose \(x\notin C_P(J\cup\{y\})\) in this compact set and put \(x'=y-x\). Both points belong to \(U_n(0)\) and compute \(c\). Since \(C_P\) has exchange and contains sums, if \(x'\in C_P(J\cup\{x\})\), then \(y\in C_P(J\cup\{x\})\); by exchange and the unsatisfied demand this implies \(x\in C_P(J\cup\{y\})\), contradiction. Thus the two points form the required independent extension, they span the demand, and they have the same hyperdegree because each computes \(y\) and subtraction is arithmetic on cuts. For an already fulfilled demand, choose a single point from a coded \(d=0\) compact set outside \(C_P(J)\).

For a dimension demand with \(r_q^n\ge s\) the same single-point construction suffices. When \(r_q^n<s\), take \(d=r_q^n\) and the source's compact coded set of dimension \(d\). The source has \(\theta_q^n<d\); choose \(0<t<d\) with \(t>\theta_q^n\). By the source's Proposition 4.2 and Lemma 1,
\[
 \mathcal H^t(N_n(q)\cup C_P(J))=0,\qquad \mathcal H^t(K_n(d,0,c))>0.
\]
Choose the point outside the union; it lies in \(U_n(d)\subseteq U_n(s)\), computes the required target, and meets the lower-dimension test. This covers \(s=n\) as well, because the relevant construction always uses \(d<s\). For \(s=0\) no nontrivial lower-dimension demands are needed.

The coanalytic record construction yields \(B=P\cup D\). It is independent and spans all of \(\mathbb R^n\) (or is an algebraic-closure basis of \(\mathbb C\)); it contains the nonempty perfect set \(P\). All selected points lie in \(U_n(s)\) and \(\dim_H P=0\), so \(\dim_H B\le s\). The lower-dimension demands and the source's Corollary 4.3 give \(\dim_H D\ge s\) when \(s>0\); the bound is automatic at zero. Therefore \(\dim_H B=s\). This gives both kinds of bases for their entire dimension ranges. \(\square\)

## 4. Answer to Q7.8: finite positive Hausdorff measure

Here fix a countable subfield \(K\subseteq\mathbb R\), \(n\ge1\), and \(0<s<n\). The seed differs from Section 2.

### Lemma 3: a positive finite-measure independent compact seed

Use Alexia Yavicoli, [Large sets avoiding linear patterns, Theorem A](https://arxiv.org/pdf/1706.08118v5#page=3), with dimension function \(h(r)=r^s\) and ambient dimension \(n\). Apply it to the countable family, over all \(m\ge2\) and all tuples of nonzero \(a_1,\ldots,a_m\in K\), of nonzero real linear functions
\[
 (x_1,\ldots,x_m)\longmapsto \sum_{j=1}^m a_j (x_j)_1 .
\]
Its hypotheses allow arbitrary real coefficients and distinct input vectors. Avoiding these zeros implies linear independence over \(K\) for any tuple of distinct vectors with at least two nonzero coefficients: an alleged vector relation would in particular vanish in the first coordinate. Remove any zero vector by taking a compact portion away from zero with positive measure (the single point has zero \(\mathcal H^s\) measure). We obtain a \(K\)-linearly independent compact set of positive \(s\)-measure. By J. D. Howroyd, [On Dimension and on the Existence of Sets of Finite Positive Hausdorff Measure, Corollary 7](https://doi.org/10.1112/plms/s3-70.3.581) (1995), a compact subset of it has finite positive \(\mathcal H^s\) measure. Denote this compact independent set by \(P\). Thus
\[
 0<\mathcal H^s(P)<\infty,\quad \dim_H P=s .
\]
The choice may be coded by a real.

### Lemma 4: a proper subgroup at every countable independent history

If \(J\) is countable and independent over \(P\), the additive group \(C_P(J)=\operatorname{span}_K(P\cup J)\) is proper in \(\mathbb R^n\). For if \(P\cup J\) spanned all of \(\mathbb R^n\), choose \(p\in P\) and put
\[
 H=\operatorname{span}_K((P\setminus\{p\})\cup J).
\]
The set \(P\setminus\{p\}\) is \(\sigma\)-compact, and the field and \(J\) are countable, so \(H\) is a \(\sigma\)-compact additive subgroup. By independence \(p\notin H\), while \(\mathbb R^n=\bigcup_{k\in K}(kp+H)\). The Baire category theorem implies \(H\) is nonmeager. A Borel nonmeager subgroup of a Polish group is open by the Pettis theorem. The connected group \(\mathbb R^n\) has no proper open subgroups, contradiction. If one adjoins a single demand \(y\) to \(J\), the closure is unchanged when it is already spanned, and otherwise the enlarged set is independent over \(P\). Thus \(C_P(J\cup\{y\})\) is always proper as well.

### Lemma 5: a four-reflection coded set generates additively the entire space

For fixed \(y\in\mathbb R^n\) and real code \(c\), let
\[
 D_{y,c}=\{x:x,y-x\in U_n(0),\ c\le_T x,\ c\le_T y-x\}.
\]
Then \(D_{y,c}+D_{y,c}=\mathbb R^n\).

Given \(z\in\mathbb R^n\), adapt the window construction of the source's Proposition 3.7 at \(d=0\). Keep its \(N_j,h_j,a_j,w_j\), and its lattice translates carrying the first \(j\) bits of \(c\). Instead of alternating the two isometries of that proposition, cycle through
\[
 x\mapsto x,\quad x\mapsto y-x,\quad x\mapsto z-x,\quad x\mapsto y-z+x .
\]
Every isometry is a translation or translated reflection, so sends a parent cube to one of the same side length and orientation. At each stage the inequalities (3.9) and (3.10) of the source ensure a lattice window inside the transformed parent; pull back one such window to a child cube. Nested compactness gives a point \(x\) in all chosen parents. For each of the four maps, its image of \(x\) lies in a coded lattice window at every stage of its fixed residue class modulo four. Because \(d=0\), the same approximation bounds as in the source along that subsequence give membership of every image point in \(U_n(0)\). Indeed the effective target exponent \(d_j=n/j\) still tends to zero on each infinite subsequence. The lattice-cell reading of the first \(j\) bits of \(c\) also works on each residue class separately by choosing arbitrarily large \(j\), so each of the four image points computes \(c\). In particular \(x\in D_{y,c}\) and \(z-x\in D_{y,c}\). Since \(z\) was arbitrary, the lemma follows. \(\square\)

Consequently \(D_{y,c}\) cannot be a subset of any proper additive subgroup of \(\mathbb R^n\), as such a subgroup is closed under addition.

### Completion

Use the compact seed \(P\) of Lemma 3 and the same contracted record-selection mechanism of Section 1, now for span over \(K\), only spanning demands, and all added points required to lie in \(U_n(0)\).

For a demand \(y\notin C_P(J)\), let \(c\) compute \(y,u\) and the fixed parameters. Lemma 4 gives a proper subgroup \(C_P(J\cup\{y\})\); Lemma 5 gives \(x\in D_{y,c}\setminus C_P(J\cup\{y\})\). Set \(x'=y-x\). The exchange argument of Section 3 proves independence over \(P\) and earlier batches. Both points compute \(c\), are hyperdegree-equivalent, and have the required zero-dimensional membership. For an already fulfilled demand, use a single point in \(D_{0,c}\setminus C_P(J)\), again available by the two lemmas. The closure relation is Borel relative to the compact seed and a real enumerating the countable field, as in Section 1, so the coanalytic construction applies without changes in its definability argument.

It produces a coanalytic Hamel basis \(B=P\cup D\) over \(K\), where \(\dim_H D=0\) because \(D\subseteq U_n(0)\). As \(s>0\), \(\mathcal H^s(D)=0\). By monotonicity and countable subadditivity,
\[
 \boxed{0<\mathcal H^s(B)=\mathcal H^s(P)<\infty,\qquad \dim_H B=s.}
\]
This proves Q7.8 in its full stated range. \(\square\)

## Scope and attribution

Proposition 3.7's coded scales and Section 6's hyperdegree records, including their use of Vidnyánszky selection, are from Wang's paper and are expressly credited. The independently rederived additions relative to the source paper are the compact seed contraction with a local box-dimension argument, and the four-isometry construction that allows avoidance of a proper closure subgroup even when the seed has positive measure. Yavicoli and Howroyd provide the latter seed. The proofs require \(V=L\) as in the original questions. They do not claim a coanalytic subfield containing a prescribed perfect subset: the closure-record recovery for an uncountable seed in the distinct field question is not established here. Questions 7.6 and 7.9 likewise remain outside this proof. Actual public WRS and TruReTuring indices and source-specific searches did not identify a direct earlier answer to these two explicitly stated questions in a bounded priority search. The proofs are candidates pending external review.
