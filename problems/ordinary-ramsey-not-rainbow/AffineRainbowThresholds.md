# Global rainbow thresholds with ordinary Ramsey still true

**Written proof for review.** We vary the field in the [two-sort pair construction](PaperProof.md) and analyze finite color classes on an affine subspace. All positive Ramsey assertions below quantify over **every** infinite set in the model.

Palumbo [JSL 78 (2013), §2](https://doi.org/10.2178/jsl.7803130) ([arXiv:1203.1126v2, pp. 3–5](https://arxiv.org/pdf/1203.1126v2#page=3)) asks about ordinary Ramsey for pairs together with failure of its two-bounded rainbow counterpart. Banerjee, Gopaulsingh and Molnár [arXiv:2401.02215v2, §2 and Question 8.1](https://arxiv.org/html/2401.02215v2#S8) ask for fixed \(m,n\ge2\) about \(\mathsf{RT}^m_n+\neg\mathsf{RRT}^m_n\) in ZF. The first assertion uses a palette of size \(n\) on \(m\)-sets. The second principle \(\mathsf{RRT}^m_n\) asks for an infinite subset with injective restriction whenever every fiber has size at most \(n\), with arbitrary color set. A finite range is impossible for such a coloring on an infinite set, by taking finite unions.

## Results

Relative to the consistency of ZF the following hold, with separate models allowed.

1. **Pairs.** For any prescribed prime \(\ell\), there is a model of ZF satisfying all finite-palette \(\mathsf{RT}^2\) in which, for \(n\ge2\),
   \[
   \mathsf{RRT}^2_n\quad\Longleftrightarrow\quad n<\ell.
   \]
   The case \(\ell=2\) recovers the pair separation. Larger primes give separations between consecutive bounds while preserving ordinary pair Ramsey.
2. **Triples.** There is a model of ZF satisfying all finite-palette \(\mathsf{RT}^3\), all \(\mathsf{RRT}^2_n\) with finite \(n\ge2\), and
   \[
   \mathsf{RRT}^3_n\quad\Longleftrightarrow\quad n<4
   \qquad(n\ge2).
   \]
   Thus the same model answers Question 8.1 affirmatively for \(m=3\) and every \(n\ge4\). In it \(\mathsf{RT}^4_2\) and \(\mathsf{RRT}^4_2\) both fail.

No answer for \(m=3,\ n=2,3\) or for the general higher-arity question is inferred from these models. The local failure classes studied in [Venkataramani, §7](https://arxiv.org/html/2607.22196v1#S7) and the [earlier local hierarchy construction on main](https://github.com/Infinilux/xiaoti-kuangzuo/blob/355e8d3ac7c85b4cb3c67860f4c31c321374ff3e/problems/rainbow-block-arity-thresholds/paper/RainbowBoundHierarchyGadgets.md) distinguish bounds on particular carriers. The universal positive side here needs an additional argument.

## 1. The affine action on arbitrary infinite sets

In an ambient universe of ZFA with choice use two disjoint sorts of atoms \(U,V\), each a copy of the space of finitely supported sequences over a finite field \(F\), paired by the dot product. Take the permutation group of pairs of linear automorphisms preserving the pairing and use finite point supports in both sorts. Write \(G[B,C]\) for the pointwise stabilizer of finite-dimensional spaces \(B\le U,C\le V\). These give a support basis. All arguments about choosing bases or extending partial maps are in the ambient universe.

An isomorphism on finite subspaces on both sides respecting the pairing extends to a group element. Indeed when adding a new independent vector on one side its required values on a basis of the finite opposite space can all be prescribed. The independent linear functionals give a surjection onto the finite coordinate space and the kernel is infinite-dimensional. The image can thus avoid the previous finite span. Alternating domains and ranges gives the extension by countable back-and-forth.

Fix any infinite internal \(X\) and a finite support for it and the relation or coloring under consideration. We may work with equivalence relations on \([X]^m\) for the rainbow assertions. A finite ordinary palette may be coded by a finite ordinal. If the stabilizer of the support fixes every point of \(X\), an external well-order of \(X\) has the same support and is hereditarily symmetric. On an internal copy of \(\omega\) use ordinary Ramsey. For rainbow with bound \(n\), enumerate the \(m\)-sets on that copy and color each by the number of earlier members of its equivalence class. This uses only \(n\) colors and any homogeneous set is rainbow.

Otherwise choose a moved \(x\in X\). Add a finite list of atoms supporting it and minimize that list by inclusion relative to the given support. Remove one added atom \(b\), say in \(U\) by symmetry. Let \(B,C\) be the spans of the remaining and original parameters, and \(K=G[B,C]\). The map
\[
 f:Kb\longrightarrow X,\qquad f(gb)=gx
\]
is well-defined, equivariant and nonconstant by minimality. The orbit consists of the vectors outside \(B\) taking the same values as \(b\) on \(C\). Some \(u,v\) there are independent modulo \(B\) with \(f(u)\ne f(v)\). Otherwise comparing any two vectors with a third outside their span together with \(B\) would force constancy.

Enlarge \(C\) to \(C'\) by adjoining forms dual to a basis of \(B\) and zero on \(u,v\), and one form zero on \(B\) taking value \(1\) at \(u,v\). Put
\[
 T=\{t\in U:t|_{C'}=u|_{C'}\},
\]
where restrictions denote evaluations. This is an infinite-dimensional affine space in \(Kb\) containing \(u,v\).

**Extension property.** Every affine isomorphism between finite-dimensional affine subspaces of \(T\) extends to an element of \(K'=G[B,C']\). Indeed if \(\sum a_j t_j\in B\) with \(t_j\in T\), the new forms imply \(\sum a_j=0\) and \(\sum a_j t_j=0\). Hence an affine basis is linearly independent modulo \(B\). Send it to the matching basis and fix \(B,C'\) pointwise. All evaluations are respected and the preceding back-and-forth applies. In particular \(K'\) acts doubly transitively on \(T\), so the invariant kernel of \(f|T\) is equality because \(f(u)\ne f(v)\). The graph and image of this restriction have support \(B,C'\) and hereditarily symmetric members.

We can therefore work on \(T\) by pulling back the coloring or relation on \(f[T]\). If \(e\in[T]^m\) and its class is finite, every \(e'\) in its class lies in the affine span of \(e\). Indeed the pointwise stabilizer of \(e\) preserves the finite union of its class, and each point outside the span has infinite orbit under that stabilizer by the extension property. This argument uses invariance of equality of colors and imposes no support condition on individual color names.

For the negative assertions use \(U\) itself. Every infinite internally supported \(Y\subseteq U\) contains affine subspaces of every finite dimension. Given support \(B,C\), choose \(y\in Y\setminus B\), possible because the field is finite. The orbit of \(y\) over \(B,C\) is contained in \(Y\). Adjoin a form zero on \(B\) and \(1\) on \(y\) and take the corresponding evaluation fiber through \(y\). This whole affine space of finite codimension lies in the orbit. Finite subspaces chosen inside it are internal.

## 2. A prime threshold on pairs

Take \(F=\mathbb F_q\) with \(q\) an odd prime for which the smallest prime factor of \(\binom q2\) is \(\ell\), with \(2\ell\mid q-1\). For \(\ell=2\) take \(q=5\). For odd \(\ell\), impose
\[
 q\equiv3\pmod4,\qquad q\equiv1\pmod\ell,\qquad
 q\equiv-1\pmod p\quad(3\le p<\ell,\ p\text{ prime}).
\]
The Chinese remainder theorem gives a reduced residue class, and [Dirichlet's theorem](https://arxiv.org/abs/0808.1408) gives a prime \(q>\ell\) in it. Then \((q-1)/2\) is odd, divisible by \(\ell\) and divisible by no smaller odd prime, as required.

Ordinary finite-palette pair Ramsey follows from double transitivity in §1. For an equivalence relation with class sizes at most \(n<\ell\) on pairs of \(T\), each class stays inside the pairs of one affine line. The full affine group of the line acts by restrictions of elements of \(K'\), transitively on its pairs. All classes there have equal size, dividing \(\binom q2\). The size bound forces singletons. Thus \(f[T]\) is rainbow.

For failure at \(\ell\), take a subgroup \(D\le F^\times\) of order \(2\ell\), using cyclicity. Write each pair uniquely as \(\{z-d,z+d\}\) with \(z\) the midpoint and \(d\ne0\) determined up to sign. Give it color \((z,Dd)\). Since \(-1\in D\), this is well-defined, equivariant and has exactly \(\ell\) pairs per color. Every infinite supported subset of \(U\) contains a full line, hence a full class. This proves the first threshold.

## 3. The binary field

Take \(F=\mathbb F_2\). Three distinct points are affinely independent, so \(K'\) acts triply transitively on \(T\), giving ordinary triple Ramsey. Each line has just two points, giving every finite rainbow bound on pairs by §1.

Each triple spans a four-point affine plane. Its class is confined to that plane. The affine permutations of the plane realize every permutation of its four points, since one can prescribe the images of any ordered triple of distinct points. They thus act doubly transitively on its four triples. If two distinct triples are equivalent, all four must be equivalent. Therefore for \(n<4\) we get an infinite rainbow on \(f[T]\). Conversely color each triple of \(U\) by its affine plane. Fibers have size four, and every infinite supported subset contains a plane. This proves the second threshold.

For four-sets of \(U\), let \(s(e)=\sum_{a\in e}a\). The test \(s(e)=0\) is a bad binary ordinary coloring, since a plane and an affinely independent four-set both occur in each infinite supported subset. Also \(e\mapsto e+s(e)\) is an equivariant involution, as translating all four points leaves their sum unchanged in characteristic two. Color by its orbits. Each infinite supported subset contains an affine three-space. With origin chosen there, the points \(0,a,b,c\) for a basis \(a,b,c\) of the direction space are sent as a set to the other four points, giving a collision for this two-bounded coloring.

## 4. Simultaneous transfer

Use [Pincus's transfer theorem](https://doi.org/10.2307/2272420) for finite conjunctions of injectively boundable assertions. See also [Theorem 7 and Definition 16 of *Several results on compact metrizable spaces in ZF*](https://doi.org/10.1007/s00605-021-01582-0) and the [parallel restricted universal quantifier argument on p. 13](https://people.math.ethz.ch/~halorenz/publications/pdf/RCC.pdf#page=13).

Use one bounded predicate of \(X\) for the positive properties in each model, coding a rainbow coloring by an equivalence relation on \([X]^m\) and conversely coloring by equivalence classes. The universal quantifier over finite bounds for the positive pair properties in §3 ranges over \(\omega\) inside this predicate. Subsets of \(X\), tuples of bounded length, their relations, maps to finite ordinals, and finite lists witnessing bounds on classes or finiteness of a subset all have codes in a fixed power-set ascent over \(X\cup\omega\) (for example \(\omega+30\) stages). One may restrict the universal \(X\) to those with injective cardinality at most \(\aleph_0\), since any other \(X\) contains a copy of \(\omega\) and the enumeration argument in §1 works in ZF. This gives an injectively boundable sentence. For the failures use a single existentially quantified carrier with the specified bad relations and ordinary coloring, as applicable, using the same rank bound for the predicate. Failure at the threshold implies failure at all larger bounds. Consequently a finite conjunction transfers for each model, with no parameters for the atoms, vector space or automorphism group in the target statements.
