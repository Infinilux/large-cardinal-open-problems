# Maximal numbers of ultrafilter lifts through a discrete Magidor product

**Candidate theorem.** This gives a negative answer to the countability question in Benhamou–Goldberg, Question 7.1, with the largest possible number of lifts, and proves their following conjecture in its stated cofinal-discrete-product setting. It does not classify all lifts.

## Source and scope

T. Benhamou and G. Goldberg, *Applications of the Magidor iteration to ultrafilter theory*, Forum of Mathematics, Sigma (2026), DOI [10.1017/fms.2026.10211](https://doi.org/10.1017/fms.2026.10211), [arXiv:2412.09683v2](https://arxiv.org/abs/2412.09683), §7, Question 7.1, final PDF p. 34. [Journal text](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/applications-of-the-magidor-iteration-to-ultrafilter-theory/767FF701575B0092D2DEFC38AEEB7813). The authors ask whether the countably complete extensions of a ground countably complete ultrafilter after a discrete Magidor product can be described; specifically, they ask if there are always only countably many such extensions. Their following conjecture predicts examples of uncountably many lifts given strong compactness.

We show that, for any strongly compact \(\kappa\) and any cofinal discrete set of measurable coordinates below it, the associated Magidor product makes the number of countably complete extensions of a *single* ground \(\kappa\)-complete ultrafilter on \(\kappa\) the maximum \(2^{2^\kappa}\), and all the extensions we construct are \(\kappa\)-complete. This proves the conjectured existence of uncountably many lifts in the cofinal-product context used in their paper. A cofinal discrete set of measurable cardinals requires \(\kappa\) to be a limit of measurable cardinals, not a limit of strongly compact cardinals. We state this explicit forcing precondition rather than suggesting that a strongly compact cardinal must have measurable cardinals below it. For example, if \(\kappa\) is the first measurable, there is no such cofinal product below \(\kappa\). The classification part of Question 7.1 remains open.

## 1. The theorem

**Theorem.** Suppose \(V\models\mathrm{ZFC}\), \(\kappa\) is strongly compact, and \(\Delta\subseteq\kappa\) is a given cofinal discrete set of measurable cardinals equipped with normal measures \(\vec U=\langle U_\delta:\delta\in\Delta\rangle\) as in Benhamou–Goldberg's discrete Magidor product (in particular, one may take order-zero normal measures). There is a \(\kappa\)-complete uniform ultrafilter \(W\) on \(\kappa\) in \(V\) such that for every \(V\)-generic filter \(G\) for that product, the following hold in \(V[G]\):

1. \(\kappa\) remains strongly compact.
2. Both \(2^\kappa\) and \(2^{2^\kappa}\) agree with their values in \(V\).
3. \(W\) has \(2^{2^\kappa}\) distinct \(\kappa\)-complete ultrafilter extensions on \(\kappa\).

In particular, (3) is the largest possible number of countably complete extensions as well. Neither the product nor the ground cardinal \(2^\kappa\) is assumed to have additional cardinal-arithmetic properties.

The proof uses the canonical lift theorem for the very same discrete Magidor product developed in §3.1 of Benhamou–Goldberg. The new ingredient is a family of signed Boolean combinations of subsets of the ground index set which remain positive relative to the ground ultrafilter. This family will permit independent decisions at \(2^\kappa\) different parameters.

## 2. The product, preservation, and the covering lemma

We recall the exact source forcing. For each \(\delta\in\Delta\), \(\operatorname{Pr}(U_\delta)\) has conditions \((t_\delta,A_\delta)\) consisting of a finite increasing sequence (the stem) and a measure-one set of possible later points above the stem. The Magidor support product \(\mathbb P=\prod_{\delta\in\Delta}^{\mathrm{Mag}}\operatorname{Pr}(U_\delta)\) has one such condition at every coordinate, with only finitely many nonempty stems; measure-one sets are specified at *all* coordinates. The order is coordinatewise Prikry extension.

The condition set just described is Definition 2.9 of the arXiv v2 paper. Proposition 2.8 and Corollary 2.10 identify it as forcing equivalent to their discrete Magidor support iteration; their Proposition 2.7(1) gives the \(\kappa^+\)-chain condition. Their Notation 2.5 chooses Mitchell-order-zero normal measures, which can always be chosen by well-foundedness of the Mitchell order. In particular, the theorem applies with the order-zero convention in that source. We use this product, not a finite-support product.

**Lemma 2.1 (preservation).** If \(\kappa\) is strongly compact in the ground and \(\Delta\subseteq\kappa\) is cofinal and discrete, then \(\kappa\) remains regular and strongly compact after this product.

**Proof.** By the source's Theorem 1.1 (Kaplan), every ground normal measure on \(\kappa\) generates a normal ultrafilter on \(\kappa\) in the extension. In particular, \(\kappa\) remains measurable and hence remains a regular cardinal. Equivalently, one may use the lifted embedding from the source's §3.1 at a normal ground measure: its critical point is \(\kappa\), so the derived uniform measure verifies the same preservation fact.

More generally, the source's §3.1, Definition 3.6, and the construction immediately preceding it, apply to a ground \(\kappa\)-complete ultrafilter on an arbitrary ground set \(Z\), not just a normal ultrafilter on \(\kappa\). They give a \(\kappa\)-complete \(V[G]\)-ultrafilter on \(Z\) extending it. The construction takes its ground ultrapower \(j:V\to M\), the complete iteration \(i:M\to N\) of the measures \(j(\vec U)\) at the coordinates strictly between \(\kappa\) and \(j(\kappa)\), and the \(N\)-generic filter \(H\) on the tail product furnished by the sequence of indiscernibles in Lemma 3.4. The lower product is \(\mathbb P\); the image of any ground \(p\in G\) has unchanged lower part and a pure tail (all its nonempty stems have old coordinates below \(\kappa\)). Lemma 3.4(2) puts the iterated image of each pure tail in \(H\). Thus the Silver lifting criterion yields a lift \(j^*:V[G]\to N[G\times H]\) of \(i\circ j\), with critical point at least \(\kappa\); the measure derived from \(j^*\) and \(i([\mathrm{id}]_U)\) is Definition 3.6. This is the cited ground-ultrafilter-extension theorem and requires no extra forcing over \(V[G]\).

For every ordinal \(\lambda\ge\kappa\), strong compactness in \(V\) provides a fine \(\kappa\)-complete ultrafilter \(F\) on \(Z=(P_\kappa(\lambda))^V\). By Definition 3.6 it has a \(\kappa\)-complete extension \(F^*\) on this *old set* \(Z\) in \(V[G]\). All the old fineness sets
\[
\{x\in Z:\alpha\in x\},\qquad \alpha<\lambda,
\]
remain members. Since \(\kappa\) is preserved as a cardinal, \(Z\) is a subset of \((P_\kappa(\lambda))^{V[G]}\). Push \(F^*\) forward under this inclusion to obtain a fine \(\kappa\)-complete ultrafilter on the full extension \(P_\kappa(\lambda)\). This applies to every \(\lambda\).

For completeness, such fine ultrafilters imply the ordinary filter-extension formulation of strong compactness. If \(\mathcal F\) is any proper \(\kappa\)-complete filter on \(I\), use a bijection from an ordinal onto \(\mathcal F\) to transfer a fine \(\kappa\)-complete ultrafilter to \(P_\kappa(\mathcal F)\). For each \(s\in P_\kappa(\mathcal F)\), choose \(x_s\in\bigcap s\), possible by properness and completeness, with \(x_\varnothing\in I\). The image ultrafilter under \(s\mapsto x_s\) is \(\kappa\)-complete and contains every member of \(\mathcal F\) by fineness. Therefore \(\kappa\) is strongly compact in \(V[G]\). \(\square\)

**Lemma 2.2 (\(\kappa\)-cover for old sets).** If \(A\in V\) and \(S\in V[G]\) is a subset of \(A\) of cardinality less than \(\kappa\) in \(V[G]\), there is \(B\in V\) with \(S\subseteq B\subseteq A\) and \(|B|^V<\kappa\).

**Proof.** We emphasize that the full-support-tail product is not assumed to be \(\kappa\)-cc; the \(\kappa^+\)-cc is what we use. Let \(f:\eta\to A\) enumerate \(S\) in \(V[G]\), where the ordinal \(\eta<\kappa\) is an old ordinal. Choose a name for \(f\) and a condition in \(G\) forcing that it is such a function. In \(V\), for each \(i<\eta\), choose a maximal antichain below that condition deciding the value \(f(i)\). The \(\kappa^+\)-cc bounds every antichain's size by \(\kappa\). Thus there is a ground set \(B_0\subseteq A\) of cardinality at most \(\kappa\) containing every possible value of \(f\) below the chosen condition. If \(B_0\) is already of size less than \(\kappa\), it suffices. Otherwise fix in \(V\) a bijection \(b:\kappa\to B_0\). In the extension fewer than \(\kappa\) indices \(b^{-1}(f(i))\) are used. Since \(\kappa\) is regular there by Lemma 2.1, those indices are contained in some ordinal \(\gamma<\kappa\). The old set \(B=b[\gamma]\) covers \(S\) and has old cardinality less than \(\kappa\). \(\square\)

## 3. Block decomposition and the global rectangle ultrafilter

This section uses strong compactness only at \(\kappa\). There is no need for the measurable coordinates below \(\kappa\) to be strongly compact.

Put \(R={}^{\kappa}2\) as computed in \(V\), and for each \(\xi<\kappa\) put
\[
R_\xi={}^{\xi}2,\qquad C_\xi={}^{R_\xi}2.
\]
Thus \(C_\xi\) is the ground set of all \(\{0,1\}\)-valued functions on the ground binary sequences of length \(\xi\). Choose in \(V\) a well-order \(<_\xi\) of \(C_\xi\) of order type its initial cardinal \(\theta_\xi=|C_\xi|\). Since \(\kappa\) is strongly inaccessible in \(V\), each \(1\le\theta_\xi=(2^{2^{|\xi|}})^V<\kappa\).

The cofinal set \(\Delta\subseteq\kappa\) has increasing enumeration \(\langle\delta_\zeta:\zeta<\kappa\rangle\), since \(\kappa\) is regular. Define \(a_0=0\), \(a_{\xi+1}=a_\xi+\theta_\xi\), and \(a_\xi=\sup_{\eta<\xi}a_\eta\) for limit \(\xi\le\kappa\). All \(a_\xi<\kappa\) for \(\xi<\kappa\) by regularity and \(\theta_\eta<\kappa\). Because every \(\theta_\xi\ge1\), \(a_\kappa=\kappa\). Hence the intervals \([a_\xi,a_{\xi+1})\) partition the index set into successive nonempty blocks of the required lengths. Label the cardinals in block \(\xi\) by
\[
\delta_{\xi,c}=\delta_{a_\xi+\operatorname{otp}(\{c'\in C_\xi:c'<_\xi c\})},
\qquad c\in C_\xi.
\]
The first cardinals in successive blocks tend to \(\kappa\). Each block has supremum below \(\kappa\). This only reorganizes the given index set \(\Delta\); it does not alter the forcing or introduce accumulation points belonging to \(\Delta\).

For each \(\xi\), let the nonempty ground set \(I_\xi=\prod_{c\in C_\xi}\delta_{\xi,c}\), and put
\[
I=\{(\xi,f):\xi<\kappa,\ f\in I_\xi\}.
\]
Each \(|I_\xi|<\kappa\) in \(V\). Indeed both the number of its coordinates and the supremum of their cardinals are below the strong limit \(\kappa\), so the relevant cardinal exponentiation remains below \(\kappa\). As there are \(\kappa\) nonempty blocks, \(|I|=\kappa\).

For every old sequence \(\vec B=\langle B_\delta:\delta\in\Delta\rangle\) with \(B_\delta\in U_\delta\), and every \(\gamma<\kappa\), define the tail rectangle
\[
L(\gamma,\vec B)=
\{(\xi,f)\in I:\xi\ge\gamma\text{ and }
               \forall c\in C_\xi\ (f(c)\in B_{\delta_{\xi,c}})\}.
\]

**Lemma 3.1 (a ground \(\kappa\)-complete rectangle filter).** The family of all tail rectangles generates a proper \(\kappa\)-complete filter on \(I\), in \(V\).

**Proof.** Every tail rectangle is nonempty; in fact it meets every block past its threshold, because every coordinate set \(B_\delta\) is nonempty and choice holds in the ground. Take any ground family \(\langle L(\gamma_i,\vec B^{\,i}):i<\eta\rangle\) of fewer than \(\kappa\) rectangles. Choose \(\gamma<\kappa\) above all \(\gamma_i\) and so far along the block ordering that every \(\delta_{\xi,c}>\eta\) whenever \(\xi\ge\gamma\). This is possible by regularity of \(\kappa\) and cofinal growth of the blocks. At the coordinates in those later blocks, set
\[
B_{\delta_{\xi,c}}=\bigcap_{i<\eta}B^{\,i}_{\delta_{\xi,c}},
\quad(\xi\ge\gamma),
\]
and at every coordinate in earlier blocks choose \(B_\delta=\delta\). The displayed intersections are in their respective \(U_{\delta_{\xi,c}}\) because the normal measure on \(\delta_{\xi,c}\) is \(\delta_{\xi,c}\)-complete and \(\eta<\delta_{\xi,c}\). The resulting ground rectangle \(L(\gamma,\vec B)\) is a subset of every rectangle in the family. Taking supersets proves properness and \(\kappa\)-completeness of the generated filter. \(\square\)

Use strong compactness of \(\kappa\) in \(V\) to extend this proper \(\kappa\)-complete filter to a \(\kappa\)-complete ultrafilter \(W\) on \(I\). This is the only use of strong compactness in constructing the old ultrafilter. It is uniform: all cobounded sets of blocks belong to it (use the rectangle with all \(B_\delta=\delta\)), and a ground subset of \(I\) of cardinality less than \(\kappa\) meets fewer than \(\kappa\) blocks, hence is disjoint from such a tail. We will transport \(W\) to \(\kappa\) using a fixed ground bijection at the end.

## 4. Independent choices coded by first Prikry points

Let \(G\) be generic for \(\mathbb P\). In \(V[G]\), denote by \(p_{\xi,c}\) the first point of the actual generic Prikry sequence at coordinate \(\delta_{\xi,c}\). The finite-stem conditions guarantee such a point exists: for every coordinate, extending the stem to be nonempty is dense.

For \(x=(\xi,f)\in I\), define a color \(\chi(x)\in C_\xi\) as follows. If the set
\[
\{c\in C_\xi:f(c)=p_{\xi,c}\}
\]
is nonempty, take its \(<_{\xi}\)-least member. Otherwise take the constant-zero member of \(C_\xi\). Here \(C_\xi\) and its well-order are the old ones, so the least matching coordinate is well-defined even though \(\chi\) belongs to the extension.

For every ground branch \(r\in R={}^{\kappa}2\cap V\), define
\[
A_r=\{x=(\xi,f)\in I:\chi(x)(r\restriction\xi)=1\}.
\]
For a bit \(b\in\{0,1\}\), write \(A_r^1=A_r\) and \(A_r^0=I\setminus A_r\).

**Lemma 4.1 (ground small signed intersections are positive relative to \(W\)).** Suppose \(X\in W\), \(J\subseteq R\) is in \(V\), \(|J|^V<\kappa\), and \(\varepsilon:J\to2\) belongs to \(V\). Then in \(V[G]\),
\[
X\cap\bigcap_{r\in J} A_r^{\varepsilon(r)}\ne\varnothing .
\]

**Proof.** We prove density in \(\mathbb P\). Let \(q\in\mathbb P\) be an arbitrary condition, with finite stems \(t^q_\delta\) and measure-one sets \(B^q_\delta\). If using the iteration presentation instead, first strengthen to a ground-coordinate condition by the source's Proposition 2.8, or work with the forcing-equivalent product directly.

Because \(\kappa\) is regular in \(V\) and \(|J|^V<\kappa\), there is \(\xi_0<\kappa\) such that, for every \(\xi\ge\xi_0\), all the sequences \(r\restriction\xi\), for \(r\in J\), are pairwise distinct. For nontrivial \(J\), take \(\xi_0\) above the first disagreement of every pair of distinct members; there are fewer than \(\kappa\) such pairs. For \(|J|\le 1\) the property is automatic.

Choose \(\gamma\ge\xi_0\) above every block that contains a nonempty stem of \(q\); only finitely many such blocks exist. The old tail rectangle \(L(\gamma,\vec B^{\,q})\), using all of \(q\)'s measure-one tails, is in \(W\) by construction. Hence \(X\cap L(\gamma,\vec B^{\,q})\in W\) is nonempty. Choose an old \(x=(\xi,f)\) in this intersection. All the stems in its block are empty, all the values \(f(c)\) belong to the corresponding \(B^q_{\delta_{\xi,c}}\), and \(\xi\ge\xi_0\).

Because the restrictions \(r\restriction\xi\) are pairwise distinct for \(r\in J\), there is \(c\in C_\xi\) satisfying
\[
c(r\restriction\xi)=\varepsilon(r)\qquad(r\in J).
\]
For example, extend these specified values by zero on every remaining element of \(R_\xi\). All data used to choose \(c\) are ground data, so this is a member of the old \(C_\xi\).

Strengthen \(q\) at the coordinate \(\delta_{\xi,c}\) so that the stem is the singleton \(f(c)\), shrinking its tail above \(f(c)\). This is legal because the old stem was empty and \(f(c)\) lies in its old measure-one tail. At every earlier-coordinate color \(c'<_{\xi}c\) in this block, keep the empty stem and shrink \(B^q_{\delta_{\xi,c'}}\) by deleting the singleton \(f(c')\). The result remains measure-one because \(U_{\delta_{\xi,c'}}\) is nonprincipal; do this simultaneously at all these coordinates. Leave every other coordinate unchanged. This strengthening is a condition: it introduces only one new nonempty stem and uses permitted coordinatewise direct extensions elsewhere. Crucially, the product permits measure-one tails to shrink at an arbitrary set of coordinates; no new nonempty stems are introduced at the earlier colors.

The new condition forces
\[
p_{\xi,c}=f(c),\qquad p_{\xi,c'}\ne f(c')\quad(c'<_\xi c),
\]
and therefore \(\chi((\xi,f))=c\). Consequently the old element \((\xi,f)\in X\) is forced to belong to every \(A_r^{\varepsilon(r)}\) for \(r\in J\). This proves the asserted density for each ground triple \((X,J,\varepsilon)\). Genericity meets the corresponding dense set for every such triple. \(\square\)

Notice two features of this argument. It uses only one new stem in the entire product, rather than adding infinitely many prescribed first Prikry points. The global ground rectangle ultrafilter lets us choose one tuple from the specified old \(W\)-set whose values satisfy all of the prescribed coordinate tails, without any lower strong compactness assumptions or additional measure-extension argument within a block.

## 5. From positive families to the maximal number of actual lifts

For each **ground** function \(\sigma:R\to2\), consider in the extension the family
\[
\mathcal B_\sigma=W\ \cup\ \{A_r^{\sigma(r)}: r\in R\}.
\]
We prove that every intersection of fewer than \(\kappa\) members of \(\mathcal B_\sigma\), allowing even new subfamilies in \(V[G]\), is nonempty.

Given such a subfamily, use choice in the extension to select an origin for each member: either an old \(W\)-set, or a branch label \(r\in R\) whose signed set it is. The collection of involved old \(W\)-sets is a subset of the ground set \(W\) of extension cardinality less than \(\kappa\); the collection of involved branch labels is a subset of the ground set \(R\), also of cardinality less than \(\kappa\). By Lemma 2.2, there are ground covering subfamilies \(\mathcal W\subseteq W\) and \(J\subseteq R\), both of ground cardinality less than \(\kappa\). Their sizes remain less than \(\kappa\) in the extension. In the ground,
\[
X=\bigcap\mathcal W\in W,\qquad \varepsilon=\sigma\restriction J\in V.
\]
The first assertion uses the ground \(\kappa\)-completeness of \(W\); for empty \(\mathcal W\) take \(X=I\). By Lemma 4.1,
\[
X\cap\bigcap_{r\in J}A_r^{\sigma(r)}\ne\varnothing.
\]
This intersection is contained in the intersection of the initially given subfamily, proving the claim.

It follows that the family of supersets of intersections of fewer than \(\kappa\) members of \(\mathcal B_\sigma\) is a proper \(\kappa\)-complete filter \(\mathcal F_\sigma\) on \(I\) in the extension. Here one uses preserved regularity of \(\kappa\) to combine fewer than \(\kappa\) collections each of cardinality less than \(\kappa\) into one of cardinality less than \(\kappa\), choosing witnesses using choice in \(V[G]\). Since \(\kappa\) remains strongly compact by Lemma 2.1, extend \(\mathcal F_\sigma\) to a \(\kappa\)-complete ultrafilter \(W_\sigma\) on \(I\) in \(V[G]\). This is an extension of \(W\) and has exactly the restriction \(W\) to old subsets of \(I\), since \(W\) was already an ultrafilter in \(V\).

If \(\sigma\ne\tau\), choose \(r\in R\) where they differ. One of \(W_\sigma,W_\tau\) contains \(A_r\), and the other its complement. Thus they are distinct independent of the particular choices of extensions. Choice in \(V[G]\) supplies a family choosing one such extension for each ground \(\sigma\). Each extension remains uniform: a new set \(Y\subseteq I\) of size less than \(\kappa\) is covered by a ground such set by Lemma 2.2, whose complement is in \(W\).

There are \((2^{2^\kappa})^V\) ground functions \(\sigma:R\to2\). The same old cardinal is preserved by \(\kappa^+\)-cc. Thus we have constructed at least that many distinct \(\kappa\)-complete ultrafilters extending one fixed ground \(W\).

To see that this is the actual maximum in the extension, denote \(\lambda=(2^\kappa)^V\), \(\nu=(2^\lambda)^V\). The product satisfies \(|\mathbb P|^V\le 2^\kappa\): at each of \(\kappa\) coordinates there are at most \(2^\kappa\) possible local conditions, and the full product is a subset of the product of these coordinate sets. Thus \(\lambda^\kappa=\lambda\) bounds the number of names for an antichain with assigned bits of size at most \(\kappa\). Every name for a subset of \(\kappa\) can, by the \(\kappa^+\)-cc, be represented using one such antichain for each possible member ordinal, at most \(\lambda^\kappa=\lambda\) many possibilities for the whole name. Since \(\kappa\) is preserved and \(\lambda\) is a preserved cardinal, the ground subsets and the name bound give \((2^\kappa)^{V[G]}=\lambda\). Likewise a name for a subset of \(\lambda\) can be represented by \(\lambda\) such antichains, yielding at most \(\lambda^\lambda=2^\lambda=\nu\) names in \(V\); preservation of \(\nu\) and the ground subsets give \((2^\lambda)^{V[G]}=\nu\). These are ordinary nice-name counts and do not assert the stronger \(\kappa\)-cc. Hence \((2^{2^\kappa})^{V[G]}=\nu\). Since \(|I|=\kappa\), all ultrafilters on \(I\) are subsets of its power set, so there are at most \(\nu\) of them. Our lower bound attains this upper bound.

Finally, transfer \(W\) and all its extensions via the same ground bijection \(I\to\kappa\). This gives the theorem exactly on \(\kappa\). \(\square\)

## 6. Consequences and limits

* The yes/no countability part of Question 7.1 has a negative relative-consistency answer. The counterexample is maximal, not merely uncountable.
* The theorem holds at every strongly compact cardinal carrying the cofinal discrete Magidor product in the source's setting. The required cofinal discrete set exists whenever the strongly compact cardinal is a limit of measurable cardinals: choose successively measurables strictly above the supremum of all earlier choices and above the corresponding stage ordinal. No strong compactness below \(\kappa\) is needed. If no measurables are cofinal below \(\kappa\), such a product is unavailable; the theorem does not claim otherwise.
* The broader characterization requested in Questions 7.1 and 7.3 is not supplied.
* Combined with Benhamou–Goldberg Theorem 1.5, our \(W\) in the displayed model cannot be one whose ultrapower factors into a finite iteration of normal ultrafilters. We do not need a new representation theorem for \(W\)'s ultrapower.
* The construction is pure ZFC set forcing over the specified large-cardinal model. Its \(\kappa^+\)-cc and canonical extension results are taken from the cited primary source; the covering lemma, global rectangle ultrafilter, independent signed-intersection argument, and maximal number of lifts are proved above.


## 6a. Sharp bounded versus cofinal distinction

For completeness, consider also a bounded discrete \(\Delta\subseteq\kappa\) and any ground \(\kappa\)-complete ultrafilter \(W\) on \(\kappa\). Then the same type of product has size \(<\kappa\): all coordinates, their supremum, and the number of coordinates are bounded below the inaccessible \(\kappa\). Its complete Boolean algebra \(\mathbb B=\operatorname{RO}(\mathbb P)\) consequently has size \(<\kappa\) as well (it has at most \(2^{|\mathbb P|}\) elements).

For any name \(\dot A\) for a subset of \(\kappa\), define the ground function \(f(\alpha)=\|\check\alpha\in\dot A\|_{\mathbb B}\). Because \(|\mathbb B|<\kappa\), the ground \(\kappa\)-complete ultrafilter selects one fiber \(X=f^{-1}\{b\}\in W\). In the actual extension, either \(b\) belongs to the induced Boolean generic ultrafilter, in which case \(X\subseteq A\), or \(\neg b\) belongs to it, in which case \(X\subseteq\kappa\setminus A\). Every extension of the ground \(W\) as an ultrafilter must therefore make the identical decision about \(A\), and the filter generated by \(W\) in the extension is already an ultrafilter. The canonical extension in §2 verifies \(\kappa\)-completeness. In particular it is unique, even among extensions with no assumed completeness.

Thus, within the stipulated discrete product setting at a strongly compact \(\kappa\), bounded \(\Delta\) permits no multiplicity for ground \(\kappa\)-complete ultrafilters on \(\kappa\), while every cofinal discrete \(\Delta\) permits the maximal multiplicity for some such ultrafilter. This is a sharp distinction for existence of many lifts, not a classification of lifts of each individual ground ultrafilter in the cofinal case. The bounded-product argument is the usual small-forcing Boolean-value mechanism behind Lévy–Solovay preservation.

## 7. References and priority check

1. Benhamou and Goldberg, *Applications of the Magidor iteration to ultrafilter theory*, Forum of Mathematics, Sigma (2026), DOI [10.1017/fms.2026.10211](https://doi.org/10.1017/fms.2026.10211), [arXiv:2412.09683v2](https://arxiv.org/abs/2412.09683): Theorem 1.1, Proposition 2.7, Proposition 2.8, Definition 2.9, Corollary 2.10, Lemma 3.4, §3.1 and Definition 3.6, Theorem 1.5, Question 7.1. Their canonical extension theorem is specifically credited above.
2. The source credits Kaplan for the normal-measure preservation theorem, Mitchell and Magidor for the ground-ultrafilter lifting construction, and Fuchs for the genericity of the complete-iteration Prikry sequences. We rely on these theorems as formulated by the source, not on a new proof of them.

As of 2026-12-29, searches of the journal article, the updated arXiv manuscript, author copies, publication records, and publicly indexed searches for discrete Magidor products with uncountably many lifts located the source problem and its conjecture, but no published answer giving this construction. Searches of Infinilux/xiaoti-kuangzuo commit messages for "Magidor product", "Magidor iteration", "uncountably many lifts", "ultrafilter lifts", and "2412.09683" returned no matching commits. Direct comprehensive Hexagon verification remains unavailable; this is a candidate priority claim, not a declaration that no other unpublished solution exists.


Status: AI-assisted paper-proof candidate, internally audited against the final journal text and arXiv v2, not Lean-verified or peer-reviewed.