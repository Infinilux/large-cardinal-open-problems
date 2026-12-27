# A non-Ramsey groupoid with Ramsey proper subalgebras

**Source.** Zu Yao Teoh, *Structural Considerations of Ramsey Algebras*, J. Symbolic Logic 87 (2022), 1677–1692, [DOI:10.1017/jsl.2021.92](https://doi.org/10.1017/jsl.2021.92), [arXiv:1910.09724v3](https://arxiv.org/pdf/1910.09724v3), §5 (PDF p.13) and the final question of §6 (PDF pp.17–18). The question asks whether a nontrivial algebra with many proper subalgebras must itself be Ramsey if every proper subalgebra is Ramsey. The source explicitly leaves the meaning of abundance open.

**Answer.** No, even for a single binary operation, with the proper subalgebras forming an increasing exhaustion by finite Ramsey subalgebras. Indeed every finite subset of the universe is contained in a proper subalgebra and every proper subalgebra is Ramsey.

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

## Scope and priority

This resolves the source's converse question under its explicit allowance that the abundance of proper subalgebras may be interpreted flexibly: a nested exhaustive family of finite proper subalgebras, every finite subset covered, and arbitrarily large finite proper subalgebras. It does not claim a counterexample meeting a stronger, separately imposed requirement of infinitely many *infinite* proper subalgebras. The result is a ZF proof (the only infinite pigeonhole argument is for a finite alphabet).

The increasing-input and parity idea is credited to Teoh's Theorem 5.8; the essential difference is the treatment of decreasing inputs, which forces all infinite subalgebras to be the ambient algebra. The paper's own example did not have Ramsey proper subalgebras. Searches of the exact title, DOI, arXiv ID, question wording and later literature, plus publicly indexed Hexagon/aiXiv and both available WRS answer/paper indexes, did not locate the above answer. This is not an exhaustive priority guarantee.
