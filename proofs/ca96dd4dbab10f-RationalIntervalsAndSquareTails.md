# Exact maximal subfactor spectra for periodic rational intervals and tails of squares

**Status.** Candidate complete paper proofs of Problems 3.2 and 3.22 of M. H. Hooshmand, [*Subindices and subfactors of infinite groups and numbers*](https://arxiv.org/abs/2604.08724v1) (v1, 9 April 2026). We determine not only the two requested subindices but every attainable cardinality of a maximal subfactor. The answer to Problem 3.2 corrects the \(k=6\) case of the printed Lemma 3.1. For Problem 3.22 the first difference set and the particular cases \(r=0,1\) of the subindices already appear in Lemma 3.21; the general spectrum and all iterates are proved here. We make no priority claim to the elementary difference-of-squares formula.

## 1. Definitions

Use additive notation in an abelian group \(G\). For nonempty \(A\subseteq G\), call \(B\subseteq G\) **direct** relative to \(A\) if the sum map \(A\times B\to G\) is injective. Write \(D=A-A\), including \(0\). The directness criterion is

\[
b,b'\in B,\ b\ne b' \quad\Longrightarrow\quad b-b'\notin D.
\tag{1}
\]

Indeed, \(a+b=a'+b'\) is equivalent to \(b-b'=a'-a\). A subfactor is an inclusion-maximal such \(B\), not merely a direct set of large size. In particular it is nonempty. The lower and upper subindices are respectively the infimum and supremum of the cardinalities of subfactors. Since \(G\) is abelian, the left and right numbers agree. The **spectrum** below means the set of attained cardinalities of subfactors.

A direct set \(B\) is maximal precisely when \(D+B=G\): a point \(x\) outside \(D+B\) can be adjoined by (1), while \(x\in D+B\) either already belongs to \(B\) or cannot be adjoined. We use this same notion throughout; explicit maximal sets are supplied.

## 2. Problem 3.2: all maximal subfactors of a rational periodic interval union

The original problem follows Lemma 3.1. For each positive integer \(k\), its subset of \(\mathbb Q\) is

\[
A_k=\bigcup_{j\in\mathbb Z}\bigl([j-1/k,j+1/k]\cap\mathbb Q\bigr).
\]

**Theorem 1.** For \(1\le k\le4\) its subfactor spectrum is \(\{1\}\). For every \(k\ge5\) the spectrum is exactly

\[
\left\{m\in\mathbb Z_{\ge 2}:\
       \left\lceil k/4\right\rceil\le m\le
       \left\lfloor (k-1)/2\right\rfloor\right\}.
\tag{2}
\]

Consequently

\[
(|\mathbb Q:A_k|^{-},|\mathbb Q:A_k|^{+})=
\begin{cases}
(1,1),&1\le k\le4,\\[1mm]
(\lceil k/4\rceil,\lfloor(k-1)/2\rfloor),& k\ge5.
\end{cases}
\tag{3}
\]

The set \(A_k\) is index-stable if and only if \(k\le6\).

**Proof.** Put \(a=2/k\). Direct subtraction gives

\[
D_k=A_k-A_k
 =\bigcup_{j\in\mathbb Z}([j-a,j+a]\cap\mathbb Q).
\tag{4}
\]

For the reverse inclusion in (4), if \(t\in\mathbb Q\) has \(|t|\le a\), the two rationals \(t/2\) and \(-t/2\) lie in the interval about zero, and \(j+t/2\) lies in the interval about \(j\); their difference is \(j+t\).

If \(k\le4\), then \(a\ge1/2\), so (4) covers every rational, including possible endpoints. By (1) each subfactor is a singleton. This specifically uses *closed* intervals and includes \(k=4\).

Now assume \(k\ge5\), i.e. \(0<a<1/2\). On the rational circle \(\mathbb Q/\mathbb Z\), define the circular distance between two residues to be the least absolute difference of real representatives up to an integer. By (4), the projection of any direct set is injective (integer differences are forbidden), and the projected points have pairwise circular distance strictly greater than \(a\). Conversely, any such set of rational-circle points has direct lifts to \(\mathbb Q\), with arbitrary single rational representatives. A further rational point can be adjoined to a direct set if and only if a new residue can be adjoined to the projection with these strict separations. Thus maximality can be checked on the circle.

Any direct set has finite cardinality. In fact, given any finite subset of \(m\ge2\) distinct residues, take its rational representatives ordered in \([0,1)\), and let \(g_1,\ldots,g_m\) be their successive clockwise gaps, including the wrap-around gap. Pairwise separation implies \(g_i>a\) for each \(i\), and \(\sum_i g_i=1\). Therefore \(ma<1\). An infinite direct set would contain finite subsets violating this inequality. Conversely, if all gaps exceed \(a\), the clockwise and counterclockwise arcs between any two distinct points each contain at least one whole gap, so their circular distance exceeds \(a\). The criterion by gaps is exact for \(m\ge2\). A singleton is not maximal, since its antipodal rational residue can be adjoined.

For such a finite direct set, maximality holds precisely when

\[
a<g_i\le2a\qquad(1\le i\le m).
\tag{5}
\]

If a gap exceeds \(2a\), its rational midpoint can be inserted; all new circular distances exceed \(a\), by the same gap criterion. If no gap exceeds \(2a\), an insertion would split some gap into two subgaps both greater than \(a\), which is impossible. This includes equality \(g_i=2a\): splitting exactly into two length-\(a\) gaps would be forbidden because (4) is closed.

Summing (5) yields \(ma<1\le2ma\), equivalently \(k/4\le m<k/2\). Conversely, for any integer \(m\ge2\) satisfying this condition choose the rational residues \(0,1/m,\ldots,(m-1)/m\). Their gaps all equal \(1/m\), so (5) holds. This provides a genuine maximal subfactor for every integer in (2). The endpoint formulas (3) follow.

For \(k=5,6\) the two endpoints in (3) are both \(2\). For \(k\ge7\), write \(k=4q+s\) where \(0\le s<4\). The differences of the upper and lower endpoints for \(s=0,1,2,3\) are respectively \(q-1,q-1,q-1,q\). When \(k\ge7\), these are positive in the corresponding cases. Together with \(k\le4\), this proves the stated stability classification. \(\square\)

### Correction of the \(k=6\) part of Lemma 3.1

The printed Lemma 3.1 correctly obtains the lower subindex \(2\) for \(k=5,6,7,8\), but its assertion of non-stability for \(k=6\) is false. For \(k=6\), \(a=1/3\), and three strict gaps greater than \(1/3\) cannot fit around the circle. Moreover every admissible pair has both gaps strictly greater than \(1/3\), hence both strictly less than \(2/3\); it is already maximal. In particular the proof's proposed pair \(B=\{0,5/14\}\) is direct and maximal: the two gaps are \(5/14\) and \(9/14\), both in \((1/3,2/3)\). Its translates of \(D_6\) cover \(\mathbb Q\), contrary to the union assertion in the original calculation. Equations (2)-(3) give a correction and also settle the entire remaining range of Problem 3.2.

## 3. Problem 3.22: all tails of integer squares

The original Problem 3.22 asks for all iterated differences, the infinite-difference length, and the two subindices of

\[
S_r=\{m^2:m\in\mathbb Z,\ m\ge r\}\subseteq\mathbb Z,\qquad r\in\mathbb Z_{\ge0}.
\]

For a subset \(A\) of an additive group, set \(\operatorname{Dif}^0(A)=A\), \(\operatorname{Dif}^{j+1}(A)=\operatorname{Dif}^j(A)-\operatorname{Dif}^j(A)\). The infinite-difference length is the least nonnegative stabilization index \(j\) at which the \(j\)-th and \((j+1)\)-st iterates agree, or infinity if none exists, as defined in §1 of the source.

**Theorem 2.** For all \(r\ge0\), the iterates are

\[
\begin{aligned}
\operatorname{Dif}^0(S_r)&=S_r,\\
\operatorname{Dif}^1(S_r)&=\{0\}\\
&\qquad\cup\{d\in\mathbb Z:\ d\text{ odd},\ |d|\ge2r+1\}\\
&\qquad\cup\{d\in4\mathbb Z:\ |d|\ge4r+4\},\\
\operatorname{Dif}^j(S_r)&=\mathbb Z \qquad(j\ge2).
\end{aligned}
\tag{6}
\]

In particular the infinite-difference length is \(2\). The complete subfactor spectrum is \(\{2\}\) for \(r=0\), and is \(\{2r+1,2r+2\}\) for every \(r\ge1\). Thus

\[
(|\mathbb Z:S_r|^{-},|\mathbb Z:S_r|^{+})=
\begin{cases}
(2,2),&r=0,\\
(2r+1,2r+2),&r\ge1.
\end{cases}
\tag{7}
\]

In particular \(S_r\) is index-stable exactly for \(r=0\).

### 3.1. Iterated differences

Let \(D_r=S_r-S_r\). We reproduce the formula (6) for \(D_r\) from Lemma 3.21 with a short direct proof.

For \(u>v\ge r\) we have \(u^2-v^2=(u-v)(u+v)>0\). If the difference is odd, then it is at least \(2r+1\), and every odd number \(d\ge2r+1\) occurs by choosing \(u=(d+1)/2\), \(v=(d-1)/2\). If the positive difference is even, the two squares have the same parity. The difference is a multiple of \(4\), and since \(u-v\ge2\) and \(u+v\ge2r+2\) it is at least \(4r+4\). Conversely for \(d=4w\ge4r+4\), choose \(u=w+1\), \(v=w-1\), so \(v\ge r\) and \(u^2-v^2=d\). These are all positive possibilities; symmetry and the zero difference complete the formula.

The set \(D_r\) is symmetric. For every even \(z\in\mathbb Z\), choose a sufficiently large positive odd integer \(t\) with \(t\ge2r+1\) and \(t-z\ge2r+1\). Then \(t,z-t\) are both in \(D_r\). For every odd \(z\), instead choose a sufficiently large positive multiple of \(4\) with \(t\ge4r+4\), \(t-z\ge2r+1\); again \(t,z-t\in D_r\). Hence \(D_r-D_r=D_r+D_r=\mathbb Z\). The first two iterates do not already coincide with each other or their respective successor: \(S_r\) contains no negatives but \(D_r\) does, and \(2\notin D_r\). This proves the exact length and all iterates in (6).

### 3.2. Classification of maximal subfactors

From (6), distinct \(b,b'\) in a direct set \(B\) must satisfy exactly these pairwise restrictions:
- if their difference is congruent to \(2\pmod4\), it is always allowed;
- if they have the same residue modulo \(4\), their absolute difference must be at most \(4r\);
- if their parities differ, their absolute difference must be at most \(2r-1\).

For \(r=0\), the final restriction forbids distinct parity entirely. For all \(r\), we treat a maximal set by whether it uses one or both parities.

**One parity.** There are two possible residue classes modulo \(4\) of that parity. In each class the above diameter bound permits at most \(r+1\) points. If a class is missing, one can adjoin any point in it, since differences to the other class are \(2\pmod4\). In a nonempty class with minimum \(b_0\), every member has the form \(b_0+4j\) for some \(0\le j\le r\). All missing points among \(b_0,b_0+4,\ldots,b_0+4r\) may be added without violating directness in either class. Thus maximality forces exactly a full progression of \(r+1\) points in each class and gives size \(2r+2\). Conversely any union of two such progressions of a single parity and distinct residues is maximal: an extra point of the same parity would violate one of the filled class's diameter bounds. If \(r\ge1\), an opposite-parity point within distance \(2r-1\) of all existing points would require the existing diameter to be at most \(4r-2\); already one filled residue class has diameter \(4r\). For \(r=0\) opposite parity is forbidden outright. For example,
\[
\{4j:0\le j\le r\}\cup\{4j+2:0\le j\le r\}
\]
is a maximal subfactor of size \(2r+2\) for every \(r\ge0\).

**Both parities.** This is possible only for \(r\ge1\). Put \(a=2r-1\), and write \(E\) for the nonempty even part of \(B\) and \(O\) for its nonempty odd part. Every \(e\in E,o\in O\) must satisfy \(|e-o|\le a\). In particular, both sets are finite and have extrema \(e_-,e_+,o_-,o_+\). Their diameters are individually at most \(2a=4r-2<4r\). Thus the same-residue restrictions cannot add any constraint to a set whose two nonempty parities satisfy the cross-parity distance condition.

In fact every even \(e\) that one could add lies in the integer interval
\[
[o_+-a,\ o_-+a].
\]
Every existing even point lies in that interval. The interval has diameter at most \(2a<4r\), so adding any even point there automatically preserves the same-parity restrictions; the cross restrictions hold by the interval's definition. Maximality is therefore equivalent to filling the entire set of even points of this interval and, symmetrically, filling all odd points of \([e_+-a,e_-+a]\). Both endpoints of the first interval are even (and both endpoints of the second are odd). These intervals are nonempty because \(E,O\) were nonempty. It follows that at maximality
\[
e_-=o_+-a,\qquad e_+=o_-+a,\qquad
o_-=e_+-a,\qquad o_+=e_-+a.
\]
In particular
\[
(e_+-e_-)+(o_+-o_-)=2a.
\]
Since each parity is a full step-two progression,
\[
|B|=\frac{e_+-e_-}{2}+1+\frac{o_+-o_-}{2}+1
=a+2=2r+1.
\]
A concrete maximal subfactor of this size is \(E=\{0\}\), \(O=\{-a,-a+2,\ldots,a\}\). All of its cross-parity distances are at most \(a\), its same-parity diameter satisfies the required bound, and the two displayed intervals already contain exactly the chosen respective parities. This proves both directness and maximality.

The two cases exhaust all maximal sets, yield the required cardinalities and attain both endpoints. Formula (7) follows, including the two cases \(r=0,1\) already calculated in the source. \(\square\)

## 4. Scope and precedents

- Original source: Mohammad Hadi Hooshmand, arXiv:2604.08724v1, §3 Lemma 3.1 and Problem 3.2; §3.1 Lemma 3.21 and Problem 3.22. The source's difference-set definitions are in §1. The work above solves exactly these two numbered problems, with known special cases acknowledged.
- The untruncated squares case of the second iterate was also noted by Thomas Bloom in a comment on Hooshmand's [MathOverflow question 422228](https://mathoverflow.net/questions/422228/difference-sequences-of-sets-of-integers) (May 2022). This case is therefore not claimed as new.
- Nearby later papers checked: Hooshmand [arXiv:2607.08805v2](https://arxiv.org/abs/2607.08805v2), and Hooshmand–Kabenyuk [arXiv:2610.39463v1](https://arxiv.org/abs/2610.39463v1). Their displayed results concern finite groups and two-element subsets, not these two rational and square-tail families.
- Exact identifier, author, problem-number and formula-oriented searches in the public web, repository, and available WRS problem/answer index found no earlier exact solution of these two full problems in this search. We did find public Trureturing settlements of several *other* questions in the same source, including Problem 2.14 and Question 3.32; those are not claimed or reproduced here. Searches included the indexed Hexagon, Transoperability, aixiv, WRS, Trureturing and Left to Solve results. These bounded searches are not an exhaustive literature review or a guarantee of priority.
- All arguments above are finite or elementary arithmetic and are given as written proofs; no unperformed computational experiment or new Lean verification is claimed.
