# Downward absoluteness for abelian \(L^1\) group algebras

**Status:** Complete paper proof, pending independent review.
**Question.** In *Canonical reconstruction and forcing absoluteness of standard structures*, [Tomasz Kania, *Archive for Mathematical Logic*, published 27 July 2026, Question 6.2](https://doi.org/10.1007/s00153-026-01026-2) ([arXiv text, §6](https://arxiv.org/html/2606.02898#S6)), the specific example asks whether being isometrically isomorphic to \(L^1(G)\) for some locally compact abelian group \(G\) is downward absolute under forcing preserving the reals. The answer is yes. We do not classify all Banach algebras asked about in the first, open-ended sentence of Question 6.2.

**Theorem.** Suppose \(M\subseteq N\) are transitive models of ZFC with the same reals, and \(A\) is a complex Banach algebra in \(M\). Use the same underlying algebra, vector space, and norm in \(N\). If \(N\) sees that \(A\) is isometrically algebra-isomorphic to the Haar convolution algebra \(L^1(G)\) of a locally compact abelian group, then \(M\) sees that \(A\) is isometrically algebra-isomorphic to \(L^1(H)\) for a locally compact abelian group \(H\). No relationship by forcing between \(M\) and \(N\) is necessary.

The proof descends the hypotheses of [Marc A. Rieffel, *A characterization of commutative group algebras and measure algebras*, Trans. Amer. Math. Soc. 116 (1965), 32–65, Theorem 6.1 (Theorem A, p. 56)](https://doi.org/10.1090/S0002-9947-1965-0198141-3). No reconstruction of the extension group or its Haar measure is assumed.

## 1. Spectra and the ground-model density lemma

Work in either model and write \(\Delta(A)\) for the space of nonzero continuous complex characters of \(A\), in the topology of pointwise convergence on \(A\). The compact Hausdorff space
\[
 K(A)=\Delta(A)\cup\{0\}
\]
can be described as the solution set, inside \(\prod_{a\in A}\{z\in\mathbb C: |z|\leq \|a\|\}\), of all complex linearity and multiplicativity equations on \(A\). Indeed every nonzero character is contractive, and conversely each nonzero solution is a continuous character. The equations are closed conditions in the product. Hence compactness holds internally in each model by Tychonoff. For a unital algebra the added zero can be isolated; it is still included. The ground algebra, its scalars and all its finite tuples are the same in the two models.

We claim that the ground-model points \(K(A)^M\) are dense in \(K(A)^N\), for the outer weak-* topology. To prove this, fix \(\psi\in K(A)^N\) and a basic open neighborhood of \(\psi\) determined by its values on a finite set \(F\subseteq A\). In each specified open coordinate set take a closed disk containing the indicated value in its interior and lying within the open set; rational centers and rational radii suffice. Add these finitely many closed constraints to the closed equations defining \(K(A)\) in the product in \(M\).

Every finite subfamily of the resulting family of closed sets has nonempty intersection in \(M\). It only uses finitely many coordinates. The restriction of \(\psi\) to them is in \(M\): each of its finitely many complex values belongs to the common scalar field, and finite tuples of ground objects belong to \(M\). Pad that restriction by zero on the other coordinates. This gives an actual point of the ground product satisfying the finite subfamily. Ground-model compactness now gives a solution to all equations and added constraints there. It belongs to the original neighborhood in \(N\). This proves the density claim. There is no assumption that the ground spectrum itself is compact in \(N\).

In particular, every nonempty open slice in \(K(A)^N\) of the form \(\{\psi:\psi(a)\neq 0\}\) meets \(\Delta(A)^M\). Commutativity of \(A\) descends immediately. Semisimplicity descends too: in \(N\) characters separate the points of the group algebra by Fourier uniqueness, and the density claim gives a ground character nonzero on each given \(a\neq 0\) in \(A\). In a commutative Banach algebra this separation is precisely semisimplicity.

## 2. Rieffel’s \(L'\)-inducing condition for a ground character

We check the exact order/norm requirement in Rieffel's §1, §2 Definition 2.2 and §3 Definition 3.5. For a nonzero character \(\chi\), let
\[
 P_\chi=\{a:\chi(a)=\|\chi\|\|a\|\},\qquad
 a\leq_\chi b\quad\Longleftrightarrow\quad b-a\in P_\chi.
\]
The induced real part is \(R_\chi=P_\chi-P_\chi\). In the \(L'\)-inducing condition \(\|\chi\|=1\), so the displayed equality defining \(P_\chi\) may use \(\|a\|\) alone.

In the abelian group algebra each nonzero character comes from a continuous unitary group character. Multiplication of functions by that group character is an isometric algebra map identifying the induced order with the ordinary \(L^1\) order. In particular, these characters are \(L'\)-inducing (Rieffel, §3, Propositions 3.1–3.2 and Definition 3.5). Hence this is true in \(N\) of every \(\chi\in\Delta(A)^M\), viewed as the same functional in \(N\).

For such a \(\chi\), the norm condition is absolute: it is the supremum over the same unit ball of the same complex moduli, or equivalently the corresponding inequalities and rational lower approximations. Both the cone and its difference real space are literally the same sets in \(M\) and \(N\). The cone is closed by continuity. Norm additivity on positive elements, the lattice condition on the cone (and the resulting lattice on its difference space), and the norm rule on disjoint real elements are statements about the same order and vectors. A supremum or infimum of two specified elements is an element of this same carrier and is tested against all elements of that carrier. Existence and uniqueness of real and imaginary parts \(a=b+ic\), with \(b,c\in R_\chi\), likewise use only vectors already in \(A\). Rieffel's complex lattice modulus is the least upper bound in \(R_\chi\) of \(\operatorname{Re}(e^{it}a)\) as \(t\) runs through the common real interval \([0,2\pi]\). Its existence, value and least-upper-bound property therefore transfer for every \(a\). Finally, the complex norm rule \(\|\,|a|_\chi\,\|=\|a\|\) and the additional product bound
\[
 |ab|_\chi\leq_\chi |a|_\chi |b|_\chi
\]
in Definition 3.5 are absolute for this modulus. These are the defining properties of an abstract complex \(L\)-space with the additional \(L'\) conditions. Banach completeness in \(M\) is part of the given ground Banach algebra; we did not transfer completeness of an arbitrary set by absoluteness. Thus \(M\) sees that every \(\chi\in\Delta(A)^M\) is \(L'\)-inducing.

## 3. Compact Gelfand support and the Tauberian property

For \(a\in A\), write \(\widehat a(\psi)=\psi(a)\) on the spectrum. In either model, compactness of the support of \(\widehat a\) on \(\Delta(A)\) is equivalent to the existence of a neighborhood of zero in \(K(A)\) on which \(\widehat a\) vanishes. Indeed the support is the closure of its nonzero set in \(\Delta(A)\); it is compact there iff the closure of that nonzero set in the compact Hausdorff space \(K(A)\) avoids zero.

A witnessing neighborhood in \(N\) can be taken to have the form
\[
 U=\{\psi\in K(A)^N:|\psi(a_i)|<\varepsilon_i\quad(1\leq i\leq m)\},
 \qquad a_i\in A,\quad \varepsilon_i\in\mathbb Q_{>0}.
\]
Its finite data lie in \(M\). The same neighborhood in the ground space consists of exactly the ground characters satisfying those inequalities, so the vanishing condition descends. In fact it is absolute in both directions: if all ground points of such a neighborhood vanish on \(a\), then all outer points of the neighborhood do, by the density lemma and continuity of evaluation. Mere downward transfer suffices.

A Haar group algebra is Tauberian, meaning its elements with compactly supported Gelfand transforms are norm dense (Rieffel, §5, end, and §6). Given \(a\in A\) and rational \(\varepsilon>0\), choose a witness \(b\in A\) to this density in \(N\). That vector already belongs to \(M\); its norm comparison with \(a\) is unchanged, and compact support for \(\widehat b\) descends as just proved. This shows that \(A\) is Tauberian in \(M\).

## 4. Conclusion and limits

Inside \(M\), \(A\) is a commutative semisimple complex Banach algebra, all nonzero characters are \(L'\)-inducing, and \(A\) is Tauberian. These are exactly the hypotheses of Rieffel’s Theorem A. No separate local compactness hypothesis is needed in that theorem: the \(L'\)-inducing character space is the whole nonzero spectrum and already an open subspace of the compact Hausdorff space \(K(A)\). The broader intermediate Theorem B uses a local compactness hypothesis on a possibly proper space of \(L'\)-inducing characters. Applying Theorem A in \(M\) gives the claimed locally compact abelian \(H\) and isometric algebra isomorphism. The zero algebra cannot satisfy the hypothesis: \(L^1(G)\) for a locally compact group with nonzero Haar measure is nonzero.

This proves the precise \(L^1(G)\) example in Kania’s published Question 6.2. The proof uses the classical intrinsic recognition theorem, not a claim that the group, the dual group, or the Banach dual computed in the extension is unchanged. In particular, no hypothesis that no new uncountable families of scalars or new characters are added is imposed.
