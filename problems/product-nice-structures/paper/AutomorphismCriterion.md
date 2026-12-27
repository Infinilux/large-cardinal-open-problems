# Direct powers and products of parameter-free definable sets

**Source.** Noah Schweber, [When are products of definable sets definable?](https://mathoverflow.net/questions/512289/when-are-products-of-definable-sets-definable), MathOverflow 512289 (13 June 2026).

**Status.** Candidate answers to the explicit variety question and to the singleton-generator question for finite and countable \(\omega\)-categorical structures. The group-theoretic automorphism result used in the finite-group example is classical (Bidwell, with related work by Farah, Gannon and Touchard, cited below). Its proof is included for completeness; we do not claim a new group-automorphism classification. The criteria below do not settle arbitrary classes or arbitrary infinite generators.

We use exactly the parameter-free interpretation in the question. A class \(\mathcal K\) of structures in a common first-order language is **product-nice** if, whenever \(n\ge1\), \(M_1,\ldots,M_n\in\mathcal K\), and \(\varphi(\bar x)\) is a formula without parameters, the relation on the direct product obtained by testing \(\varphi\) in every coordinate is definable without parameters in the direct product. The defining formula in the product may depend on all the factors. Equivalently, let \(R_i=\varphi(M_i)\subseteq M_i^m\). Under the natural identification of \(\prod_i M_i^m\) with \((\prod_i M_i)^m\), the set \(\prod_i R_i\) must be definable.

## 1. Varieties

**Theorem 1.** If \(\mathcal K\) contains a structure isomorphic to \(M^2\) for a structure \(M\) with at least two elements, then \(\mathcal K\) is not product-nice. In particular, the only product-nice varieties of algebras (with the usual nonempty-universe convention) are trivial varieties.

**Proof.** Write \(N=M^2\) and pick distinct \(a,b\in M\). In \(N^2=M^4\) the product of the relation \(x\ne y\) on \(N\) with itself would be
\[
 R=\{(x,y): (x_1,x_2)\ne(y_1,y_2)
                    \ \land\ (x_3,x_4)\ne(y_3,y_4)\}.
\]
The pairs \(x=(a,a,a,a)\), \(y=(b,a,b,a)\) belong to \(R\). Simultaneously permuting coordinates 2 and 3 sends \(x\) to itself and \(y\) to \((b,b,a,a)\), so that the new pair is not in \(R\). Coordinate permutations are automorphisms of \(M^4\) in the original language. A relation definable without parameters is invariant under every automorphism, contradiction.

A variety containing any nontrivial algebra \(M\) contains \(M^2\), so it fails the condition. Conversely, every nonempty finite product of one-element algebras has one element, and every relation of a fixed arity is either empty or full. Both are definable without parameters. \(\square\)

This obstruction is independent of the operation symbols, equational axioms or choice of generator of the variety. It makes no assertion about classes not containing a nontrivial square.

## 2. Singleton classes and automorphism groups

**Theorem 2.** Let \(M\) be a nontrivial finite structure or a countably infinite \(\omega\)-categorical structure, in a countable first-order language. The singleton class \(\{M\}\) is product-nice if and only if, for every \(n\ge1\), every automorphism of \(M^n\) acts in the form
\[
 \alpha(u)_j=h_j(u_{\pi(j)}),\qquad
 h_j\in\operatorname{Aut}(M),\quad \pi\in S_n.
\]
Thus its automorphism group is the natural permutation image of the wreath product \(\operatorname{Aut}(M)\wr S_n\). For a one-element structure the product-nice property is automatic, and the automorphism action is trivial.

**Preliminary fact.** In either finite or countable \(\omega\)-categorical \(M\), every invariant relation of finite arity is parameter-free definable. Indeed, for a finite structure one can define each orbit by a finite diagram enumerating the structure. For a countable signature on a finite universe, there are only finitely many candidate permutations, so a finite sublanguage suffices to exclude all of the nonautomorphisms. In the countably infinite case, the Ryll-Nardzewski theorem gives finiteness and definability of the orbits in each arity. The same assertion holds in \(M^n\): if \(M\) is finite this is immediate; in the other case \(\operatorname{Aut}(M)^n\) is an oligomorphic subgroup of \(\operatorname{Aut}(M^n)\), hence the latter is oligomorphic and \(M^n\) is \(\omega\)-categorical.

**Proof of necessity.** Assume product-niceness. Fix \(n\), an automorphism \(\alpha\) of \(M^n\), and an output coordinate \(j\). Put \(f=\pi_j\alpha:M^n\to M\), where \(\pi_j\) is the ordinary projection. Given finitely many \(u^1,\ldots,u^k\in M^n\), let
\[
 v_i=(u_i^1,\ldots,u_i^k)\in M^k,\qquad i=1,\ldots,n.
\]
Define \(R\subseteq M^k\) to be the union of their \(\operatorname{Aut}(M)\)-orbits. By the preliminary fact \(R\) has a parameter-free definition. The tuple \((u^1,\ldots,u^k)\) belongs to the coordinatewise product \(R^n\). Product-niceness makes this product definable, hence invariant under \(\alpha\). In particular
\[
 (f(u^1),\ldots,f(u^k))\in R.
\]
Consequently for some \(i\le n\) and some \(h\in\operatorname{Aut}(M)\), the identities \(f(u^\ell)=h(u_i^\ell)\) hold simultaneously for every \(\ell\le k\).

There is a single input coordinate \(i\) with this property on every finite set of input points. Otherwise for each of the finitely many \(i\) choose a finite set witnessing failure, then take their union and apply the preceding argument. For this fixed \(i\), if \(u_i=w_i\) then \(f(u)=f(w)\), by testing the two-point set. Thus \(f=h_*\circ\pi_i\) for some function \(h_*:M\to M\). For any finite tuple in \(M\), choose input points with exactly these values in the \(i\)-th coordinate. The finite-set property then gives an automorphism of \(M\) agreeing with \(h_*\) on that tuple.

It follows that \(h_*\) is injective (test two distinct elements), preserves and reflects each relation (test its arguments), commutes with each function (test the arguments and its value), and fixes every named constant. Since \(\alpha\) is surjective, so is \(f\), and therefore \(h_*\) is surjective. Hence it belongs to \(\operatorname{Aut}(M)\).

Apply this to every output coordinate. Each is one input coordinate followed by an automorphism. If an input coordinate were unused, two distinct points differing only in that coordinate would have the same image under \(\alpha\), impossible because \(|M|>1\). Since the number of input and output coordinates is the same finite \(n\), the chosen coordinates are a permutation. This proves necessity.

**Proof of sufficiency.** Let \(R\subseteq M^m\) be any parameter-free definable relation. Componentwise automorphisms and permutations of coordinates preserve \(R^n\). If these are all automorphisms of \(M^n\), the preliminary fact shows \(R^n\) is parameter-free definable in \(M^n\), as required. \(\square\)

## 3. Example: a complete criterion for finite group generators

Here groups are viewed in the pure language of groups. The following application of Theorem 2 can also be obtained from the known automorphism matrix classification (see Bidwell below).

**Corollary.** For a nontrivial finite group \(G\), the class \(\{G\}\) is product-nice exactly when:

1. \(G\) is directly indecomposable, i.e. is not a direct product of two nontrivial groups;
2. every homomorphism \(G\longrightarrow Z(G)\) is trivial.

The second condition holds, for example, if \(G\) is centerless or perfect. The trivial group is product-nice.

**Proof that the conditions are necessary.** If \(G=H\times K\) with both factors nontrivial, exchange the two \(H\)-coordinates in
\[
 G^2=(H\times K)\times(H\times K).
\]
The element \(((h,1),(1,k))\), for \(h\ne1\), \(k\ne1\), has both \(G\)-coordinates nonidentity, but its image has first \(G\)-coordinate identity. Hence the product of the relation \(x\ne1\) is not invariant.

If \(t:G\to Z(G)\) is a nontrivial homomorphism, the shear
\[
 (x,y)\mapsto(xt(y),y)
\]
is an automorphism of \(G^2\), with inverse \((x,y)\mapsto(xt(y)^{-1},y)\). For \(t(y)\ne1\), it maps \((t(y)^{-1},y)\) to \((1,y)\), again violating the same product relation.

**Sufficiency (self-contained proof of the relevant automorphism fact).** Suppose both conditions hold and let \(\Phi\in\operatorname{Aut}(G^n)\), with inverse \(\Psi\). Write \(\phi_{ji}:G\to G\) for the homomorphism from the \(i\)-th input coordinate to the \(j\)-th output coordinate of \(\Phi\), and \(\psi_{ij}\) similarly for \(\Psi\). Each output row gives the product of these homomorphisms, with images of distinct factors commuting.

Fix an input coordinate \(i\). The \(i\)-th component of \(\Psi\Phi\) on that input gives
\[
 g=\prod_{j=1}^n a_j(g),\qquad a_j=\psi_{ij}\circ\phi_{ji}.
\]
The images of distinct \(a_j\) commute, because they are contained in the commuting images of the respective \(\psi_{ij}\). Every \(a_j\) commutes with inner automorphisms: for \(x,y\in G\), all factors \(a_k(x)\) for \(k\ne j\) commute with \(a_j(y)\), so
\[
 a_j(xyx^{-1})=a_j(x)a_j(y)a_j(x)^{-1}
              =xa_j(y)x^{-1}.
\]
For the convention \([u,v]=u^{-1}v^{-1}uv\), an endomorphism \(a\) with this inner-equivariance satisfies
\[
 a([u,v])=[a(u),v]=[u,a(v)].
\]
For \(j\ne k\), therefore
\[
 [a_j(a_k(x)),y]=[a_k(x),a_j(y)]=1.
\]
Thus \(a_j a_k:G\to Z(G)\) is a homomorphism and is trivial by condition 2. Applying \(a_j\) to the identity product of the \(a_k(g)\) yields \(a_j^2=a_j\).

An inner-equivariant idempotent endomorphism \(a\) splits its group as \(G=\ker a\times\operatorname{im}a\). Indeed, the intersection is trivial by idempotence, every \(g\) equals \((g a(g)^{-1})a(g)\) with first factor in the kernel, and for \(k\in\ker a\) inner-equivariance gives \(k a(g)k^{-1}=a(kgk^{-1})=a(g)\). Direct indecomposability implies each \(a_j\) is either the identity or trivial. At least one is the identity because their pointwise product is the identity map on a nontrivial group.

For such a \(j\), \(\psi_{ij}\phi_{ji}=\mathrm{id}\). In the finite group \(G\), \(\phi_{ji}\) is injective and hence an automorphism. All other coordinate homomorphisms \(\phi_{ji'}\) in row \(j\) have images commuting with the whole image of \(\phi_{ji}\), so their images lie in the center and condition 2 forces them to be trivial. Each input \(i\) thus has a row with its automorphism as the only nontrivial entry. Two different inputs cannot choose the same row; with \(n\) rows all rows have been accounted for. Hence \(\Phi\) is a coordinate permutation followed by coordinate automorphisms. Theorem 2 now gives product-niceness. \(\square\)

Bidwell's finite direct-product automorphism matrix theory already gives the group-theoretic statement needed here:

- J. N. S. Bidwell, [Automorphisms of direct products of finite groups II](https://doi.org/10.1007/s00013-008-2653-5), *Archiv der Mathematik* 91 (2008), 111–121.
- I. Farah, K. Gannon and P. Touchard, [Coordinate recognition: general theory, groups, and other surprises](https://arxiv.org/abs/2506.13673), [published version](https://doi.org/10.1017/S1474748026102023), Remark 8.4. They explicitly discuss the preceding finite-group result under direct indecomposability and the absence of nontrivial center-valued cross homomorphisms, as part of their more general coordinate-recognition theory. Their property quantifies over isomorphisms of reduced products and is not the definition of product-niceness in the source question. For a fixed finite group the relevant finite-power automorphism conclusion agrees with the criterion used here.

The contribution of Section 3 to the posted question is the direct passage from this established group theory to definability of products.

## Scope and literature check

The source asks for sufficient criteria and specifically for product-nice varieties and for criteria on generators. Sections 1–2 answer the variety question and give a necessary-and-sufficient automorphism criterion for finite/countably infinite \(\omega\)-categorical singleton generators, respectively. Section 3 gives the finite group specialization using established group theory. The posted replies include a criterion involving transfer under complete theories and examples; we do not claim those observations as new.

Checks as of 27 December 2026 included exact source ID and title, the repository, public search for subsequent answers/preprints, the WRS index, LeftToSolve and public indexed Hexagon/Aixiv pages. No prior identical answer to Sections 1–2 was located. Bidwell and the recent coordinate-recognition work identified above are relevant prior art; an exhaustive priority claim is not made. No assertion is made that these proofs settle the full arbitrary-class question.
