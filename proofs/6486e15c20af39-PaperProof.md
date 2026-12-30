# A Cantor family of independent Hausdorff gauge profiles

**Priority update (2026-12-30):** After the initial upload, we located Harrington–Slaman, [*Gauge profiles and the Borel hierarchy*, §4.2 Lemma 4.3](https://math.berkeley.edu/~slaman/papers/gauge-profiles.html), an already available author manuscript. Its closed family of fibres and private gauges gives exactly the same arbitrary-subset trace argument for Problem 1(1), by taking the union of selected fibres; Lemma 4.3 and the transfer to the real line suffice. Hence the affirmative answer is a consequence of their prior work. The independent alternative block schedule and strictly increasing gauges below are retained as a supplementary proof, **not counted as a new open-problem solution or an original private-gauge theorem**. The authors' global Borel hierarchy question is still open in that manuscript.

**Candidate written proof (ZFC), for independent review.** We give an affirmative answer to Theodore Slaman's Problem 1(1) in [Barmpalias et al., *Open Problems in Computability Theory and Descriptive Set Theory*, arXiv:2507.03972v1, §1, p. 2](https://arxiv.org/pdf/2507.03972v1#page=2). No cardinal-arithmetic hypothesis is required. In fact the conclusion holds on subsets of a single compact Lebesgue-null set, with continuous and doubling gauges. This is not a solution of the other three subquestions.

For a gauge \(h\) (continuous, increasing, positive on positive arguments, \(h(0)=0\)) let \(\mathcal H^h\) denote Hausdorff outer measure with the cost of a covering set \(U\) equal to \(h(\operatorname{diam} U)\). Different fixed normalizations do not affect positivity. Write
\[
I(A)=\{h:\mathcal H^h(A)>0\}.
\]
The question asks whether the range of \(I\) on all subsets of the reals has cardinality \(2^{\mathfrak c}\).

**Theorem.** There are a compact null set \(K\subseteq[0,1]\), a homeomorphism \(F:2^\omega\times2^\omega\to K\), and a continuous injection \(x\mapsto h_x\) from \(2^\omega\) into the gauge functions on \([0,1]\) (uniform topology), such that, with \(K_x=F[\{x\}\times2^\omega]\),
\[
0<\mathcal H^{h_x}(K_x)<\infty,\qquad
\mathcal H^{h_x}(K\setminus K_x)=0.
\tag{1}
\]
The gauges may all be strictly increasing, doubling near zero with a common constant, and satisfy \(h_x(r)/r\to\infty\) as \(r\downarrow0\).
Consequently for every \(S\subseteq2^\omega\),
\[
I\!\left(\bigcup_{x\in S}K_x\right)\cap\{h_x:x\in2^\omega\}
 =\{h_x:x\in S\}.
\tag{2}
\]
Thus the same family of gauges realizes every membership pattern, including the empty pattern, and \(|\operatorname{ran} I|=2^{\mathfrak c}\).

## 1. A schedule of binary coordinates

Use the usual Cantor coding \(c:2^\omega\to[0,1]\), \(c(z)=\sum_{i\ge0}2z(i)3^{-i-1}\). A cylinder of length \(k\) is contained in a closed interval of length \(3^{-k}\); distinct such intervals are separated by gaps of length at least \(3^{-k}\). Code an element \((x,y)\) of \(2^\omega\times2^\omega\) by the following deterministic coordinate schedule.

Stage \(m=1,2,\ldots\) first allocates one marker coordinate containing \(x(m-1)\), then allocates one block \(B_s\) for each \(s\in 2^m\) in lexicographic order. At the start of block \(B_s\), let \(L_s\) be the total number of coordinates allocated so far (including the marker). Set its length to
\[
\ell_s=L_s+m+1.
\]
For the branch \(x\), every coordinate of \(B_s\) is free if \(s=x\upharpoonright m\), and otherwise is fixed to zero. Fill the free coordinates, in their natural order, with the successive bits of \(y\). There are infinitely many free coordinates for every \(x\), no overlaps between blocks, and the marker positions are fixed independently of \(x\).

Let \(z(x,y)\) be the resulting binary sequence, and set \(F(x,y)=c(z(x,y))\). Each initial output segment depends on finitely many input bits, so \(F\) is continuous. The markers recover \(x\), after which the free coordinates recover \(y\). The Cantor coding is injective, hence \(F\) is injective. Its compact domain and Hausdorff codomain imply it is a homeomorphism onto the compact set \(K\) given by its image. As \(K\) lies in the ordinary ternary Cantor set, it is Lebesgue-null. The fibres \(K_x\) are compact and pairwise disjoint.

For \(k\ge0\), let \(b_x(k)\) be the number of free positions among the first \(k\) allocated coordinates for branch \(x\). There are precisely \(2^{b_x(k)}\) length-\(k\) cylinders meeting \(K_x\). The increments of \(b_x(k)\) are zero or one, \(b_x(0)=0\), and \(b_x(k)\to\infty\). Moreover the last convergence is uniform in \(x\): when the first \(m\) stages finish, every branch has received at least \(m\) free bits.

## 2. The gauges and their positive fibres

Define \(g_x(0)=0\), set \(g_x(3^{-k})=2^{-b_x(k)}\), and interpolate linearly on each interval \([3^{-(k+1)},3^{-k}]\), for \(k\ge0\). This gives a continuous positive nondecreasing function on \((0,1]\) and by the uniform divergence above it extends continuously to zero. Set \(h_x(r)=(1+r)g_x(r)\) on \([0,1]\) and \(h_x(r)=2+(r-1)\) for \(r\ge1\). Thus each \(h_x\) is continuous, positive, and strictly increasing. On \([0,1]\) we have \(g_x\le h_x\le2g_x\).

For sufficiently small \(r\), \(g_x(2r)\le4g_x(r)\): doubling the argument crosses at most two adjacent ternary-scale intervals, and the values at successive grid points differ by at most a factor of two. It follows, for example, that \(h_x(2r)\le8h_x(r)\) for \(r\le1/2\). Also \(b_x(k)\le k\); if \(3^{-(k+1)}<r\le3^{-k}\), then
\[
h_x(r)/r\ge2^{-b_x(k+1)}3^k\ge\tfrac12(3/2)^k.
\]
These gauges therefore satisfy the stated regularity and asymptotic requirements.

Equip \(K_x\) with the probability measure \(\mu_x\) obtained by pushing forward fair-coin product measure on the free bits \(y\). Each cylinder of length \(k\) meeting \(K_x\) has measure exactly \(2^{-b_x(k)}\). If \(U\subseteq\mathbb R\) has diameter \(r\in(0,1]\), choose \(k\) so that \(3^{-(k+1)}<r\le3^{-k}\) (at exact endpoints use the corresponding \(k\)). The gap estimate implies \(U\) meets at most two distinct level-\(k\) Cantor intervals. Hence
\[
\mu_x^*(U)\le 2\cdot 2^{-b_x(k)}
\le 4g_x(r)\le4h_x(r).
\]
Singletons have zero \(\mu_x\)-measure because \(b_x(k)\to\infty\). By countable subadditivity, every countable sufficiently fine cover of \(K_x\) has total \(h_x\)-cost at least \(1/4\). Conversely its \(2^{b_x(k)}\) level-\(k\) intervals have total cost
\[
2^{b_x(k)}h_x(3^{-k})=1+3^{-k}.
\]
Passing to the mesh-zero limit gives \(1/4\le\mathcal H^{h_x}(K_x)\le1\).

## 3. Vanishing on the entire complement fibre

This requires a bound for the union of many fibres, not just pairwise gauge-nullness.

Fix \(x\in2^\omega\) and \(j\ge1\). Let
\[
E_{x,j}=F[\{u\in2^\omega:u\upharpoonright j\ne x\upharpoonright j\}\times2^\omega].
\]
For each \(m\ge j\), take the block \(B_s\) with \(s=x\upharpoonright m\), and write \(L=L_s\), \(\ell=\ell_s\), \(N=L+\ell\). For every parameter \(u\) in the definition of \(E_{x,j}\) the entire block \(B_s\) is zero, because \(u\upharpoonright m\ne s\). Hence \(E_{x,j}\) meets at most \(2^L\) length-\(N\) cylinders: every earlier output prefix has at most one continuation through that block. Crucially this estimate counts all such parameters together. On the \(x\)-fibre the entire block is free, so \(b_x(N)\ge\ell\). Cover \(E_{x,j}\) by the corresponding ternary intervals. The total \(h_x\)-cost is at most
\[
2^L h_x(3^{-N})\le2^{L+1-\ell}=2^{-m}.
\]
As \(m\to\infty\), the mesh \(3^{-N}\) tends to zero and the cost tends to zero. Therefore \(\mathcal H^{h_x}(E_{x,j})=0\). Finally,
\[
K\setminus K_x=\bigcup_{j\ge1} E_{x,j}.
\]
Countable subadditivity proves the second assertion of (1).

## 4. Universality and exact cardinality

Each \(h_x\) depends continuously on \(x\) in the uniform topology on \([0,1]\). Indeed, on every finite set of grid levels, the values \(b_x(k)\) are locally constant in \(x\); below a grid point at the completion of \(m\) stages all the \(g_x\) are uniformly at most \(2^{-m}\). Linear interpolation and the common multiplier preserve this continuity. Distinct parameters have distinct gauges: if \(h_x=h_u\) for \(u\ne x\), then the positive measure of \(K_u\) for \(h_u\) contradicts the zero measure of \(K\setminus K_x\) for \(h_x\).

For arbitrary \(S\subseteq2^\omega\), put \(A_S=\bigcup_{x\in S}K_x\). If \(x\in S\), monotonicity gives positive \(h_x\)-measure of \(A_S\). If \(x\notin S\), then \(A_S\subseteq K\setminus K_x\), of zero \(h_x\)-measure. This proves (2). Therefore \(S\mapsto I(A_S)\) is injective; indeed \(I(A_S)\subseteq I(A_T)\) iff \(S\subseteq T\). The reverse implication uses outer-measure monotonicity and the forward one uses (2). There are \(2^{\mathfrak c}\) choices of \(S\), and there are at most \(2^{\mathfrak c}\) inputs \(A\subseteq\mathbb R\), giving the requested equality. Notice that no measurability or definability of \(S\), and no uncountable subadditivity of Hausdorff outer measure, was assumed.

For Borel \(S\) even the witnessing input \(A_S=F[S\times2^\omega]\) is Borel, by the homeomorphism and closedness of \(K\). This is a uniform realization of Borel trace patterns, not by itself a proof that the entire Borel hierarchy of gauge profiles is proper (the separate Problem 1(3)).

## Provenance and limitations

The binary block construction and mass distribution calculation above supply the complete ZFC argument for Problem 1(1), rather than a cardinal-arithmetic comparison under GCH. The standard ternary Cantor coding, product probability and elementary Hausdorff-measure estimates are used explicitly. The related Borel-hierarchy and capacitability results announced by the problem's author (e.g. [Slaman's September 2025 seminar](https://www.diism.unisi.it/it/eventi/seminar-gauge-dimension-and-borel-hierarchy)) are not asserted here as novel or solved.

Checked the exact original arXiv problem and the workshop copy, the repository's Slaman/Hausdorff gauge search, and targeted public searches for the problem, title, and gauge-profile cardinality. Targeted indexed WRS/Hexagon searches returned no matching solution, but direct live search of those archives could not be completed; no priority certification is claimed. No Lean verification or peer review has been performed.
