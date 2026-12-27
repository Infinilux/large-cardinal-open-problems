# A non-Ramsey groupoid with Ramsey proper subalgebras

**Source.** Zu Yao Teoh, *Structural Considerations of Ramsey Algebras*, J. Symbolic Logic 87 (2022), 1677–1692, [DOI:10.1017/jsl.2021.92](https://doi.org/10.1017/jsl.2021.92), [arXiv:1910.09724v3](https://arxiv.org/pdf/1910.09724v3), §5 (PDF p.13) and the final question of §6 (PDF pp.17–18). The question asks whether a nontrivial algebra with many proper subalgebras must itself be Ramsey if every proper subalgebra is Ramsey. The source explicitly leaves the meaning of abundance open.

**Answer.** No, even for a single binary operation, with the proper subalgebras forming an increasing exhaustion by finite Ramsey subalgebras. Indeed every finite subset of the universe is contained in a proper subalgebra and every proper subalgebra is Ramsey. A variant below has continuum many infinite proper subalgebras, with an exhaustive increasing chain of infinite proper subalgebras.

## Proof

Use the universe \(\omega=\{0,1,2,\ldots\}\) and the binary function
\[
 f(a,b)=
 \begin{cases}
 a & a=b,\\
 b-1 & a<b,\\
 0 & a>b.
 \end{cases}
\]
The value \(b-1\) is defined in the second case since \(b>0\).

This is a small but important noncommutative modification of the operation in Teoh's Theorem 5.8. We retain its action on increasing and diagonal inputs but change the decreasing-input case. The direct-limit example in the source is not itself a counterexample to the question, since its infinite proper tail subalgebras fail to be Ramsey.

### 1. All proper subalgebras are Ramsey.

Every singleton is a subalgebra because \(f(a,a)=a\). If \(B\subseteq\omega\) is a subalgebra with at least two elements, take \(a>b\) in \(B\). Then \(f(a,b)=0\) gives \(0\in B\). For every positive \(m\in B\), repeatedly applying \(f(0,m)=m-1\) proves \(\{0,1,\ldots,m\}\subseteq B\). It follows that any infinite subalgebra is all of \(\omega\). A finite non-singleton subalgebra is precisely an initial segment \(\{0,\ldots,m\}\), and every such segment is indeed closed under \(f\). Thus the nonempty proper subalgebras are exactly the singletons and the finite non-singleton initial segments.

Each finite subalgebra is Ramsey directly from the definition. For any infinite sequence in it, choose a constant infinite subsequence with value \(c\). Every orderly term in \(f\) evaluates to \(c\) on a constant input tuple because \(f(c,c)=c\). Therefore the finite reductions of this subsequence form the singleton \(\{c\}\), which is homogeneous for every coloring. The constant subsequence is a reduction, since identity terms are allowed.

The universe is covered by the strictly increasing sequence of proper subalgebras
\[
 \{0,1\}\subsetneq\{0,1,2\}\subsetneq\cdots.
\]
In particular, each finite subset belongs to one of them. The example therefore avoids the vacuity of having no nontrivial proper subalgebras.

### 2. The whole algebra is not Ramsey.

Recall that by source Definitions 2.1–2.2, an orderly term in \(f\) and the unary identity is a composition in which the variables occur once each, in their original order. A reduction of an infinite sequence applies such terms to disjoint successive nonempty finite subsequences. The finite reductions of a sequence include the value of every orderly term on every nonempty finite subsequence.

Consider the increasing sequence \(\vec a=(0,1,2,\ldots)\). We claim that for every orderly term \(t\) of arity \(k\ge1\) and every strictly increasing input tuple \(u_1<\cdots<u_k\),
\[
 u_1\le t(u_1,\ldots,u_k)\le u_k.
 \tag{1}
\]
The identity term satisfies this. For a composite \(t=f(t_1,t_2)\), the two terms use successive disjoint nonempty groups of input variables. By induction their values \(x,y\) lie in the respective intervals of inputs, hence \(x<y\). The value \(f(x,y)=y-1\) obeys \(x\le y-1\le y\) and therefore lies in \([u_1,u_k]\). This proves (1) for all terms.

Let \(\vec b\) be any reduction of \(\vec a\). Applying (1) to the successive finite groups witnessing the reduction shows that \(\vec b\) is strictly increasing: each value belongs to its own block's interval and those intervals are strictly ordered and disjoint. In particular \(b_0<b_1\), so \(b_1\) and
\[
 f(b_0,b_1)=b_1-1
\]
are both finite reductions of \(\vec b\). They have opposite parity.

For the two-coloring of \(\omega\) by even and odd integers, consequently no reduction of \(\vec a\) is homogeneous. The algebra \((\omega,f)\) is not Ramsey. \(\square\)

## Stronger variant: continuum many infinite proper subalgebras

We can meet a considerably stronger reading of the source's unspecified abundance condition. Keep a bad part \(D=\{d_n:n\in\omega\}\) and add a disjoint infinite good part \(C=\{u_n:1\le n<\omega\}\). On \(A=D\sqcup C\) define a single binary function \(\star\) by
\[
 \begin{aligned}
 d_n\star d_m&=
 \begin{cases}
 d_n & n=m,\\
 d_{m-1} & n<m,\\
 u_n & n>m;
 \end{cases}\\
 u_i\star u_j&=u_i,\qquad
 u_i\star d_m=d_0,\qquad
 d_m\star u_i=d_m.
 \end{aligned}
\]
In the decreasing bad-bad case \(n>m\) implies \(n\ge1\), so \(u_n\) is defined. All elements are idempotent.

**Theorem.** This algebra is not Ramsey, every proper subalgebra is Ramsey, there are \(2^{\aleph_0}\) infinite proper subalgebras, and every finite subset belongs to a proper *infinite* subalgebra.

**Proof.** If a subalgebra \(B\subseteq A\) contains bad elements with unbounded indices, take \(d_n,d_m\in B\) with \(n>m\) to obtain \(u_n\in B\). Their mixed product gives \(d_0\in B\). Using \(d_0\star d_k=d_{k-1}\) for each positive bad index \(k\in B\), unboundedness of the bad indices implies \(D\subseteq B\). Then \(d_n\star d_0=u_n\) for every \(n\ge1\), whence \(C\subseteq B\) and \(B=A\). Thus every proper subalgebra has only finitely many bad elements.

For any infinite sequence in a proper subalgebra and any finite coloring, there are two cases. If infinitely many terms belong to \(C\), take an infinite monochromatic subsequence consisting of good elements. Every orderly term evaluated on such elements is one of its entries (indeed its first entry), since the good-good operation is left projection. Thus all its finite reductions have the same color. Otherwise infinitely many terms lie among the finitely many bad elements, and we take a constant infinite subsequence, all of whose finite reductions are the same element by idempotence. In each case the desired homogeneous reduction remains in the subalgebra. Therefore every proper subalgebra is Ramsey.

On the other hand, starting from \((d_0,d_1,\ldots)\), orderly terms on strictly increasing bad inputs remain bad and satisfy exactly the index-interval estimate (1). Indeed the two subterms always have strictly increasing indices, so the decreasing branch of the operation is never encountered. Therefore any reduction has the form \((d_{k_0},d_{k_1},\ldots)\) with strictly increasing indices; its finite reductions contain \(d_{k_1}\) and \(d_{k_1-1}\). Color bad elements by parity and good elements arbitrarily, yielding no homogeneous reduction. The algebra is not Ramsey.

Every nonempty subset of \(C\) alone is a proper subalgebra, since the operation on \(C\) is left projection. There are continuum many infinite subsets of the countably infinite \(C\). Moreover for every \(N\in\omega\) the set
\[
 C\cup\{d_0,\ldots,d_N\}
\]
is a proper infinite subalgebra: the displayed operation never increases the index of a bad output beyond \(N\) on inputs from this set. These subalgebras form a strictly increasing exhaustion of \(A\), so every finite subset belongs to one of them. \(\square\)

## Scope and priority

This resolves the source's converse question under its explicit allowance that the abundance of proper subalgebras may be interpreted flexibly. The first construction has an exhaustive chain of finite proper subalgebras, and the variant has a continuum-sized family of infinite proper subalgebras, including an exhaustive increasing chain of such subalgebras. Both results are ZF proofs (the only infinite pigeonhole argument is for a finite alphabet).

The increasing-input and parity idea is credited to Teoh's Theorem 5.8; the essential difference is the treatment of decreasing inputs: in the first construction these force all infinite subalgebras to be the ambient algebra, and in the stronger variant they force the ambient algebra exactly when a subalgebra has an infinite bad part. The paper's own example did not have Ramsey proper subalgebras. Searches of the exact title, DOI, arXiv ID, question wording and later literature, plus publicly indexed Hexagon/aiXiv and both available WRS answer/paper indexes, did not locate the above answer. This is not an exhaustive priority guarantee.
