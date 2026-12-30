# Exchange alone does not imply the two cut-map properties of weakly o-minimal fields

**Source.** J. P. Acosta, Y. Halevi, A. Hasson, W. Johnson and Y. Peterzil, [On differentiability in weakly o-minimal expansions of fields, arXiv:2610.03628v1](https://arxiv.org/html/2610.03628v1#S4). Question 4.5 asks whether exchange, without the assumption of an underlying field, forces every definable locally constant map into nonvaluational cuts to have finite image. Question 4.16 asks whether exchange forces every definable map into a valuational sort to be locally constant. We give a single weakly o-minimal expansion of an ordered divisible abelian group with exchange, answering both questions negatively. The construction does not contradict the paper's results for fields.

We use the source's convention: a cut is a nonempty proper definable initial segment with no maximum, identified by its lower part; a valuational cut has a nonzero additive stabilizer, and a nonvaluational cut has trivial stabilizer. A definable family of such cuts determines an interpretable sort of cuts by quotienting its parameter set by equality of lower parts.

## 1. A three-sorted auxiliary structure

Use three sorts \(M,U,V\), each an ordered \(\mathbb Q\)-vector space. Add a surjective linear map \(\pi:M\to U\) and an injective linear map \(i:V\to M\) with \(i(V)=\ker\pi\) convex in \(M\). Require that the order on \(M\) is the quotient order when projections differ, and the order inherited from \(V\) when the difference is in the kernel. Add the function
\[
 \kappa(m)=
 \begin{cases}
 i^{-1}(m),&\pi(m)=0,\\
 0,&\pi(m)\ne0 .
 \end{cases}
\]
Finally include a mixed-order predicate on \(U\times V\) specifying whether a pair \((u,v)\) is negative in a compatible ordered-vector-space order on the formal direct sum
\[
 D=U\oplus V .
\]
The two coordinate subspaces are required to inherit their given orders and to be individually dense and unbounded in the order of \(D\). This is a three-sorted first-order theory: the order between pairs in \(D\) is expressed using the mixed predicate on the difference pair, and its ordered vector-space axioms and the density of each coordinate subspace are first-order statements about pairs. There is no function choosing lifts from \(U\) to \(M\).

The theory is consistent. In a base example take
\[
 M=\mathbb Q\oplus_{\mathrm{lex}}\mathbb Q,\quad
 U=V=\mathbb Q,\quad \pi(u,v)=u,\quad i(v)=(0,v).
\]
Choose a positive irrational \(\alpha\) and order \(D\) via the injective map \((u,v)\mapsto \alpha u+v\) into the real line. Both coordinate copies are dense and unbounded in the induced order, and \(M\) has precisely the required lexicographic order and convex kernel. Work, if desired, in sufficiently saturated models of the auxiliary first-order theory.

## 2. Quantifier elimination by back-and-forth

We show quantifier elimination for the auxiliary language. A finitely generated substructure \(A\) consists of finite-dimensional \(\mathbb Q\)-subspaces \(M_A,U_A,V_A\), closed under the indicated maps, with an induced order on \(D_A=U_A\oplus V_A\). Finite dimensionality follows because \(\pi\) and \(i\) are linear and \(\kappa\) takes a vector either to its already determined coordinate in the kernel or to zero. More explicitly, the span in \(M\) of the finitely many original \(M\)-generators and images of the \(V\)-generators is finite dimensional; adjoining its kernel preimages to \(V\) and its projections to \(U\) obtains the closure, with no infinite iteration enlarging \(M\).

Take an isomorphism of such substructures in two sufficiently saturated models. The following extensions preserve the entire auxiliary structure.

**Adjoining a \(U\)-element.** For \(u\notin U_A\), there is no nontrivial equality \(q(u,0)+d=0\) with \(q\in\mathbb Q\setminus\{0\}\) and \(d\in D_A\), by the direct-sum decomposition. The order of the enlarged direct sum is therefore specified by the strict inequalities of this form, equivalently the position of \((u,0)\) relative to all elements of \(D_A\). Every finite piece is an open interval or half-line condition, or an unrestricted condition, in \(D\); its consistency is preserved by the isomorphism of endpoints. The target \(U\)-subspace is dense and unbounded, so realizes each finite piece. Saturation realizes the full order type and exclusions. The enlarged \(U\)-subspace is matched and no enlargement of \(M\) or \(V\) is required.

**Adjoining a \(V\)-element.** For \(v\notin V_A\) the same argument uses density of the \(V\)-subspace. Enlarge \(M_A\) by \(i(\mathbb Qv)\). All the resulting \(M\)-comparisons with nonzero projected difference are determined by the quotient order. When the projected difference is zero, the difference belongs to the kernel and its order is fully determined by the preserved \(V\)-order; \(\kappa\) is also determined. The new \(M\)-vectors give no other relations, since an equality with an old vector in the kernel would imply \(v\in V_A\). Thus the extended map is an isomorphism.

**Adjoining an \(M\)-element \(x\).** If \(\pi(x)\in\pi(M_A)\), choose \(a\in M_A\) with that projection and write \(x=a+i(v)\), reducing to the preceding case. Otherwise first adjoin \(\pi(x)\) to the \(U\)-substructure if necessary, and in the target choose an arbitrary lift of its matched projection. For every nonzero rational \(q\) and \(a\in M_A\), the projection of \(qx+a\) is nonzero, so all order and equality tests are determined by the enlarged \(U\)-structure, and \(\kappa(qx+a)=0\). The extension is again an isomorphism.

The arguments work in either direction, giving the usual back-and-forth criterion for quantifier elimination in saturated models. They also show completeness: the zero-generated substructure is the same in all models, and the back-and-forth starts with it.

## 3. Weak o-minimality on the home sort and exchange

For every finite list of parameters from any sort, a unary formula on \(M\) has a quantifier-free equivalent. We check explicitly the shape of its definable set.

Write \(u=\pi(x)\), where \(x\) is the varying \(M\)-element. Examine its finitely many terms in increasing syntactic complexity. Off finitely many exceptional values of \(u\), each \(M\)-term has the form \(qx+a\), each \(U\)-term has the form \(r\pi(x)+b\), and each \(V\)-term is constant, where the coefficients and constant terms may depend on the parameters. Indeed all linear combinations and applications of \(\pi,i\) respect these forms, and a term \(\kappa(qx+a)\) with \(q\ne0\) is zero away from the single exceptional projection \(u=-\pi(a)/q\); when \(q=0\) it is constant. Comparing two \(M\)-terms introduces at most one more exceptional projection when their nonconstant difference has projection zero. On the remaining quotient fibers each atomic truth value only tests finitely many linear-order comparisons in \(U\) or in the mixed ordered direct sum, with constant \(V\)-coordinate. Each such test gives a convex subset of \(U\), or an equality point. Their finite Boolean combinations are finite unions of convex subsets, and their preimages along \(\pi\) have the same property in \(M\).

On an exceptional fiber choose one element \(a_0\) of it and write \(x=a_0+i(v)\). Every \(U\)-term is now constant. By induction on terms, \(V\)-terms are affine in \(v\), and \(M\)-terms have fixed quotient and affine kernel variation; each application of \(\kappa\) is determined by whether that fixed projection is zero. Every atomic comparison reduces to an affine equality or inequality in \(V\) or in \(D\) with fixed \(U\)-coordinate. Again each is convex or a singleton and finite Boolean combinations are finite unions of convex sets. Each fiber is convex in \(M\). Combining the finitely many pieces proves weak o-minimality on \(M\) in every model of the auxiliary theory.

Next take finitely many parameters \(A\subseteq M\). The three-sorted substructure they generate has
\[
 M_A=\operatorname{span}_{\mathbb Q}(A),\qquad
 U_A=\pi(M_A),\qquad
 V_A=i^{-1}(M_A\cap\ker\pi).
\]
These equalities hold because the closure maps return only projections or kernel-coordinate vectors whose images are elements of \(M_A\).

If \(\pi(x)\notin U_A\), the extension argument above gives the same type over \(A\) to every element with the same projection as \(x\), infinitely many because \(V\) is nontrivial. If \(\pi(x)\in U_A\), write \(x=a+i(v)\) with \(a\in M_A\). When \(v\notin V_A\), its mixed order type over \(D_A\) has no nontrivial equality, and every finite fragment is an open interval or half-line in which the dense \(V\)-subspace contains infinitely many points. Hence no finite conjunction of this type isolates a finite set; quantifier elimination shows \(x\) is not algebraic over \(A\). Equivalently, saturation realizes arbitrarily many distinct matches of the type. Thus
\[
 \operatorname{acl}(A)\cap M=\operatorname{span}_{\mathbb Q}(A).
\]
The inclusion of the right side is definability of rational multiples in an ordered divisible group. Finite character extends this to any set of \(M\)-parameters.

We now retain only the single sort \(M\), with group operations, order, \(H=i(V)\) as a unary predicate, and the binary predicate
\[
 R(x,y)\quad\Longleftrightarrow\quad
 \pi(y)<0\ \vee\
 \bigl(\pi(y)=0\ \wedge\ (0,\kappa(y))<(\pi(x),0)\text{ in }D\bigr).
\]
All of these are definable in the auxiliary structure. Any model of this reduct's complete theory can be treated in a sufficiently saturated elementary extension of the auxiliary structure, or via the uniform first-order consequences of the preceding elimination argument. In particular the reduct is weakly o-minimal: each unary reduct formula, viewed in the auxiliary language, has a uniform finite convex-component bound by the same analysis. Its algebraic closure satisfies \(\operatorname{acl}(A)=\operatorname{span}_{\mathbb Q}(A)\), since the auxiliary structure gives the upper bound and the reduct's divisible group gives the lower bound. Thus it satisfies exchange, both for algebraic and definable closure, in any sufficiently saturated model.

## 4. The locally constant map into nonvaluational cuts

In the reduct let \(L_x=\{y\in M:R(x,y)\}\), and let \(f(x)\) be the cut with lower part \(L_x\).

For each \(x\), the set contains the negative quotient fibers and, within the kernel fiber, exactly the elements \(i(v)\) whose \(V\)-coordinates are strictly below \((\pi(x),0)\) in \(D\). It is a nonempty proper initial segment with no maximum, since \(V\) is dense in \(D\). Thus it is a definable family of cuts in the exact sense of the source.

Each cut is nonvaluational. Given any \(\delta>0\) in \(M\), choose \(y_1\in L_x\) and \(y_2\notin L_x\) both in the kernel, with
\[
 0<y_2-y_1<\delta .
\]
If \(\delta\notin H\) any such pair in \(H\) suffices by convexity. If \(\delta=i(v_\delta)\in H\), use density of the \(V\)-subspace to choose one \(V\)-point in each of the intervals of \(D\) of width \((0,v_\delta/3)\) immediately below and above \((\pi(x),0)\). The resulting difference is less than \(\delta\). Consequently \(y_1+\delta>y_2\) and is outside the lower segment, so translation by \(\delta\) does not stabilize it. This excludes every nonzero translation.

The map \(f\) depends only on \(\pi(x)\). Every fiber \(x+H\) is open in \(M\), since the nontrivial convex ordered subgroup \(H\) contains an open neighborhood of zero. Thus \(f\) is locally constant. Distinct projections give distinct cuts because the dense \(V\)-subspace separates any two distinct points of the \(U\)-subspace in \(D\). Since \(U\) is infinite, the image of \(f\) is infinite.

This is the required negative answer to Question 4.5, in a weakly o-minimal structure with exchange.

## 5. A non-locally-constant map into valuational cuts

For \(y\in H\) define the lower part
\[
 K_y=\{x\in M:\exists w<y,\ \neg R(x,w)\}.
\]
The defining formula is in the single-sorted reduct language. Density of \(V\) identifies it with
\[
 \{x\in M:(\pi(x),0)<(0,\kappa(y))\text{ in }D\}.
\]
Indeed \(w<y\) and \(\neg R(x,w)\) force \(w\) to lie in \(H\); its coordinate is on or above the cut point and strictly below the coordinate of \(y\). Such a \(w\) exists whenever the displayed strict inequality holds by density of \(V\). Thus \(K_y\) is a nonempty proper initial segment, a union of entire \(H\)-cosets, with no maximum. Its cut is valuational since it is stabilized by the nonzero subgroup \(H\).

For any \(y_1<y_2\) in \(H\), density of the \(U\)-subspace between their \(V\)-coordinates makes \(K_{y_1}\) strictly contained in \(K_{y_2}\). The family \(y\mapsto K_y\) therefore gives a strictly increasing definable map on the nonempty open set \(H\) into an interpretable sort of valuational cuts, and it is nowhere locally constant on \(H\). If a total function on \(M\) is desired, extend it by the constant valuational cut \(\sup H\) outside \(H\), whose lower part is \(\{x:\exists h\in H,\ x<h\}\). The map still fails local constancy on \(H\).

Hence Question 4.16 also has a negative answer. \(\square\)

## Status

Both questions concern whether exchange by itself is enough once the field hypothesis is dropped. The example is deliberately an ordered group rather than a field, and retains all the weak o-minimality, saturation and exchange requirements. The sorts of cuts are given by uniformly definable lower parts, not by inaccessible external values. The exact source questions, actual WRS paper and answer indices, the full TruReTuring catalog, and current repository ledgers were checked; no direct priority match was identified in a bounded search. These are candidate paper proofs awaiting outside peer review.
