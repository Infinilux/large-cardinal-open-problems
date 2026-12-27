# A sequentially compact sequential space with a nonsequential product in ZF

## Original problem

K. Keremedis and E. Wajch, *On Loeb and sequential spaces in ZF*, [arXiv:1904.06774](https://arxiv.org/pdf/1904.06774), §3, Problem 3.20; [published article](https://doi.org/10.1016/j.topol.2020.107279), *Topology and its Applications* 280 (2020), 107279, also listed as the first item in §5.

The problem asks whether a model of ZF can have a locally sequentially compact sequential space \(X\) and a sequential space \(Y\) for which \(X\times Y\) is not sequential.

**Answer: yes**, relative just to the consistency of ZF. More strongly, \(X\) can be sequentially compact as a whole and both factors can be Hausdorff, zero-dimensional and Fréchet–Urysohn. This answers Problem 3.20; it does not assert that the two factors are metrizable, which is the additional requirement in the separately numbered Problem 3.21.

The argument is a ZF theorem from the existence of a Russell-set, and only that previously known consistency result is used.

## 1. One choice-free hypothesis

Work throughout in ZF and suppose that \((B_n)_{n<\omega}\) is a sequence of pairwise disjoint two-element sets with no choice function on any infinite subfamily. Put
\[
B=\bigcup_{n<\omega}B_n,\qquad \nu(b)=n\ \Longleftrightarrow\ b\in B_n.
\]
Such a \(B\) is called a Russell-set. It is relatively consistent with ZF that one exists: the second Cohen symmetric model, traditionally denoted by \(\mathcal M_7\), has such a family of pairs of sets of reals. See Jech, *The Axiom of Choice* (1973), §5.4, and Tachtsis, [*On the Existence of Free Ultrafilters on \(\omega\) and on Russell-sets in ZF*](https://www.impan.pl/shop/en/publication/transaction/download/product/91097), Definition 1(a), p. 2. In particular we use a model of ZF itself, not one with atoms.

Every sequence in \(B\) has finite range. In fact, suppose \(b:\omega\to B\) had infinite range. Then \(I=\{\nu(b(k)):k<\omega\}\) would be infinite, because the union of finitely many two-element sets is finite. For \(n\in I\) define
\[
 c(n)=b\bigl(\min\{k<\omega:\nu(b(k))=n\}\bigr).
\]
This is an infinite partial choice function, contrary to the hypothesis. Notice that the construction uses least natural numbers and no choice axiom.

More generally the image in \(B\) of any subset of \(\omega\) under any function is finite: the same least-index argument applies.

## 2. The sequential fan over an arbitrary set

For any nonempty set \(I\), define \(F(I)=\{\infty_I\}\sqcup(I\times\omega)\), with the new point and the ordered-pair part taken disjointly. Every point \((i,k)\) is isolated. A set containing \(\infty_I\) is open precisely if for each \(i\in I\) it contains a tail of the \(i\)-th spine:
\[
 \forall i\in I\ \exists m<\omega\ \forall k\ge m\ ((i,k)\in U).
\]
This is a topology: finite intersections preserve tails by taking maxima, and an arbitrary union containing the distinguished point contains one such open neighborhood. Every neighborhood of the distinguished point contains a **canonically available** basic neighborhood
\[
 U_t=\{\infty_I\}\cup\{(i,k): k\ge t(i)\},\qquad t:I\to\omega.
\]
Indeed define \(t(i)\) to be the least threshold for the tail within the given neighborhood. This yields a function by Replacement without choosing from any family of arbitrary sets.

The space is Hausdorff and has a clopen base. Each isolated singleton is open, and its complement contains an entire tail of every spine, so it is also closed. Every open neighborhood of \(\infty_I\) is closed, since its complement is a union of isolated singletons.

The space \(F(I)\) is Fréchet–Urysohn, hence sequential, in ZF. To see this, let \(C\subseteq F(I)\) and \(x\in\overline C\). For \(x\in C\) a constant sequence suffices. Otherwise \(x\) must be the distinguished point. If the set \(\{k:(i,k)\in C\}\) were finite for every \(i\), the function
\[
 t(i)=
 \begin{cases}
 0,&\{k:(i,k)\in C\}=\varnothing,\\
 1+\max\{k:(i,k)\in C\},&\text{otherwise}
 \end{cases}
\]
would yield an open neighborhood \(U_t\) disjoint from \(C\). Therefore for some \(i\) that set of natural numbers is infinite. Its increasing enumeration gives a sequence of points of \(C\) converging to \(\infty_I\). Only one existing spine is selected; there is no countable or arbitrary choice step.

We shall take
\[
        X=F(B),\qquad Y=F(\omega^\omega).
\]
In particular both are Hausdorff, regular and sequential.

## 3. \(X\) is sequentially compact, including locally

For any sequence \(z:\omega\to X\), if infinitely many terms equal \(\infty_B\), take the corresponding constant subsequence. Otherwise remove those terms and consider the projection of its remaining terms to \(B\). The projection, defined on a subset of \(\omega\), has finite image by §1. Consequently there is one spine \(b\in B\) in which infinitely many terms of the sequence lie. Passing to those indices, we have terms \((b,k_j)\), \(j<\omega\).

If some value \(k\) repeats infinitely often, a constant subsequence converges. Otherwise each value occurs only finitely often. Then for each natural number \(m\), all but finitely many \(k_j\)'s exceed \(m\). The spine sequence converges to \(\infty_B\) by the definition of its neighborhoods. In either case we have an actual convergent subsequence in ZF; increasing enumeration of an infinite set of indices is canonical, and passing to one member of a nonempty finite family is just an existential instantiation, not an appeal to a choice axiom.

Every closed subspace of a sequentially compact space is sequentially compact by restricting the same subsequence argument. Every neighborhood of the distinguished point in \(X\) contains an open-and-closed neighborhood, and every isolated point has a clopen singleton neighborhood. Thus for every open \(V\subseteq X\) and every \(x\in V\), there is open \(U\) with \(x\in U\subseteq\overline U\subseteq V\) and \(\overline U\) sequentially compact (indeed \(\overline U=U\)). This verifies the source's local hypothesis, which additionally requires \(T_0\) and is satisfied here since \(X\) is Hausdorff.

## 4. A sequentially closed nonclosed subset of the product

Let the distinguished points of the factors be \(\infty_B,\infty_{\omega^\omega}\). Define the following subset of \(X\times Y\):
\[
 A=\bigl\{((b,h(n)),(h,n)):
                    n<\omega,\ b\in B_n,\ h\in\omega^\omega\bigr\}.
\]
This is a set in the very same ZF model, specified by a formula using the sequence \((B_n)\).

**The set is not closed.** Clearly the pair of distinguished points does not belong to \(A\). Given any product neighborhood of that pair, it contains \(U_t\times U_s\), for some functions \(t:B\to\omega\) and \(s:\omega^\omega\to\omega\) of the kind described in §2. Define
\[
 h(n)=\max\{t(b):b\in B_n\}.
\]
Each \(B_n\) is nonempty and finite, so the maximum exists and is unique. This produces \(h\in\omega^\omega\) without making a choice from the \(B_n\)'s. Take \(n=s(h)\) and any single \(b\in B_n\). Then \(h(n)\ge t(b)\), and \(n\ge s(h)\) by equality. Hence
\[
 ((b,h(n)),(h,n))\in A\cap(U_t\times U_s).
\]
Every neighborhood of the distinguished pair meets \(A\); that pair is in \(\overline A\setminus A\).

**The set is sequentially closed.** Suppose an arbitrary sequence \(a_j\in A\), \(j<\omega\), converges in \(X\times Y\) to \((x,y)\). The unique coordinates allow us to write
\[
 a_j=((b_j,h_j(n_j)),(h_j,n_j)),
 \qquad b_j\in B_{n_j}.
\]
All of these component sequences are extracted by projection and Replacement. By §1 the sequence \((b_j)\) has finite range, and therefore \(L=\{n_j:j<\omega\}\) is finite. Consider the neighborhood of \(\infty_{\omega^\omega}\) in \(Y\) that contains the points at levels \(k> \max L\) on every spine. None of the \(Y\)-components of the sequence belong to that neighborhood. Since coordinate projections of a convergent sequence converge, \(y\ne\infty_{\omega^\omega}\).

It follows that \(y=(h,n)\) for some \(h\in\omega^\omega\), \(n<\omega\). This point is isolated, so \((h_j,n_j)=(h,n)\) for all sufficiently large \(j\). On those indices the \(X\)-components belong to the finite closed set
\[
       K=\{(b,h(n)):b\in B_n\}.
\]
The limit \(x\) belongs to \(K\), since a sequence eventually in a closed set cannot converge to a point outside it. Thus \(x=(b,h(n))\) for one \(b\in B_n\), and the limit \((x,y)\) belongs to \(A\).

All sequences from \(A\) which converge in the product therefore have their limits in \(A\). Since \(A\) is not closed, \(X\times Y\) is nonsequential.

This finishes Problem 3.20. Both factors are explicit, individually Fréchet–Urysohn, and the first is sequentially compact, not merely locally sequentially compact.

## 5. Scope and references

The example is consistent in the known ZF Russell-set model. There is no inconsistency with the ZF-product theorem in Keremedis–Wajch, since a sequentially compact space need not be countably compact, even if it is sequential. For example, in the \(X\) constructed above the nonempty closed sets
\[
 C_m=\{(b,0):\nu(b)\ge m\},\quad m<\omega,
\]
are decreasing and have empty intersection. They are closed because their complements contain the neighborhood whose threshold is 1 on every spine. Their complements form a countable open cover with no finite subcover. Hence \(X\) is not countably compact. Also no claim that \(X\) and \(Y\) are metrizable is needed for Problem 3.20, and Problem 3.21 is not addressed here.

References:

1. K. Keremedis and E. Wajch, [*On Loeb and sequential spaces in ZF*](https://doi.org/10.1016/j.topol.2020.107279), *Topology and its Applications* 280 (2020), 107279. [Preprint](https://arxiv.org/pdf/1904.06774), Definition 3.7 and Problems 3.20–3.21. The published final version retains these question numbers and repeats both in §5.
2. E. Tachtsis, [*On the Existence of Free Ultrafilters on \(\omega\) and on Russell-sets in ZF*](https://www.impan.pl/shop/en/publication/transaction/download/product/91097) (2015), Definition 1(a), p. 2. This explicitly records the consistency of a Russell-set with ZF in the second Cohen model.
3. T. Jech, *The Axiom of Choice*, North-Holland (1973), §5.4, the second Cohen model.

Priority check: public searches for the exact problem number, the paper's identifier and the product question, including the phrases “locally sequentially compact”, “sequential fan” and “Russell-set”, and site-restricted Hexagon/aiXiv searches did not find this solution. The WRS answer and publication indexes gave no exact match. Follow-up work on sequentiality of powers of the real line is not an answer to this particular problem. No universal claim of novelty is made.

Status: complete paper proof answering Problem 3.20; no solution to Problem 3.21 is claimed. Not Lean-formalized or human-peer-reviewed.

**Independent AI review (2026-12-27 UTC).** Verified Problem 3.20 and the separate metrizable Problem 3.21 in the preprint, the published article's local sequential compactness definition, and Tachtsis 2015 Definition 1(a) for the exact pure-ZF Russell-set consistency. The max-threshold witness is choice-free, all sequences in the first factor have finite spine range, and the second coordinate of every converging sequence in the witness set must eventually be an isolated point. Thus the displayed set is sequentially closed but not closed. Direct Hexagon catalog searches for the arXiv ID, sequential fan, Keremedis Wajch, locally sequentially compact and Russell set returned no matching works. This is a complete candidate paper proof, not a Lean or human-reviewed result.
