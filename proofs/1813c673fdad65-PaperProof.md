# Uniform Hartogs and Lindenbaum bounds for bounded subsets in choiceless tree-Prikry extensions

## Statement and scope

Adkisson and Ben Neria, *On the strength of ultrafilters above choiceless large cardinals and their Prikry forcings*, [arXiv:2511.07622v1, §7.2, Question 69, p.22](https://arxiv.org/pdf/2511.07622v1#page=22), ask how many bounded subsets of a regular ordinal cardinal \(\rho\) can be added by their tree-Prikry forcing \(\mathbb P(U_\delta)\) when \(\rho\leq\delta\) is below the next almost supercompact cardinal. Their Corollary 25 gives nonaddition by sufficiently complete measures, and Corollary 6 proves preservation of ground strong-limit cardinals above the rank-Berkeley cardinal. Neither assertion bounds the size of an ordinal-indexed family of genuinely new bounded subsets when the forcing does add them.

We obtain a uniform bound independent of the size of the ultrafilter's carrier and a sharp dichotomy in the case that \(\rho\) is a powerset-strong-limit cardinal. For every strong-limit cardinal in the precise, more restrictive sense of ABN we compute **both** the Hartogs and Lindenbaum numbers of the new-only bounded power set, and show that the weaker powerset-strong-limit property survives forcing. This precisely answers two natural cardinal gauges of Question 69 in that class, with no need for regularity. It does **not** settle the question for arbitrary regular \(\rho\), or identify an actual bijection of the whole bounded power set with an ordinal (it need not be well-orderable). In ZF Hartogs and Lindenbaum numbers cannot in general be interchanged.

Work in ZF. For a set \(A\), write \(\mathfrak h(A)\) for its Hartogs number, the least ordinal not admitting an injection into \(A\), and \(\Theta(A)\) for its Lindenbaum number, the least nonzero ordinal that is not the surjective image of \(A\) (as in ABN p.4, notation restricted here to nonempty \(A\)). For clarity, call \(\rho\) a **powerset-strong-limit** cardinal if for every ordinal cardinal \(\beta<\rho\) there is no surjection from \(\mathcal P(\beta)\) onto \(\rho\). This is the convention of Goldberg, *Choiceless cardinals and the continuum problem*, p.4, and is weaker than ABN's explicit definition in §2 (p.4), which requires \(\Theta(V_{\xi+1})<\rho\) for all \(\xi<\rho\). We prove our own cardinal-preservation assertion under the weaker convention; we do not apply ABN Corollaries 3 or 6 outside their stated scope. Forcing extensions and all ordinal comparisons below have the same ordinals.

**Theorem.** Suppose \(\lambda\) is rank Berkeley, \(U\) is a \(\sigma\)-complete well-founded ultrafilter on a nonempty well-orderable set \(X\), and \(W=V[G]\) is an extension by the tree-Prikry set forcing \(\mathbb P(U)\) of ABN Definition 19. Then:

1. For every infinite ground cardinal \(\gamma>\lambda\),
   \[
   \mathfrak h^W(\mathcal P(\gamma)^W)
   \ \leq\ \mathfrak h^V\bigl(\mathcal P(\Theta^V(\mathcal P(\gamma)^V))^V\bigr).
   \tag{1}
   \]
   The right side is independent of \(X\) and \(U\). There is likewise an independent-carrier Lindenbaum upper bound: put
   \[ 
   h=\Theta^V(\mathcal P(\gamma)^V),\qquad
   \Gamma=\max\{(\lambda^+)^V,\Theta^V(\mathcal P(h)^V)\}.
   \]
   Then
   \[
   \Theta^W(\mathcal P(\gamma)^W)\leq\Theta^V(\mathcal P(\Gamma)^V).\tag{1'}
   \]
   In particular the same upper bounds apply to the old-indexed bounded power set of any ground infinite cardinal \(\rho>\lambda\), by taking \(\gamma=\rho\) and restricting to \(\mathcal P_{\rm bd}(\rho)^W\). These are general upper estimates, not necessarily equalities.
2. Suppose \(\rho>\lambda\) is a powerset-strong-limit ground cardinal. No hypothesis on its ground cofinality is needed. Every ground ordinal \(\beta<\rho\) satisfies
   \[\mathfrak h^W(\mathcal P(\beta)^W)\leq\rho.\tag{2}\]
   Moreover \(\rho\) remains a cardinal and
   \[\mathfrak h^W(\mathcal P_{\rm bd}(\rho)^W)=(\rho^+)^W.\tag{3}\]
3. Under the same assumption on \(\rho\), let \(A=\mathcal P_{\rm bd}(\rho)^W\setminus\mathcal P_{\rm bd}(\rho)^V\), the set of new bounded subsets. There is an exact dichotomy:
   \[
   \boxed{\quad
   \mathfrak h^W(A)=
   \begin{cases}
   1,&U\text{ is }\rho\text{-complete in }V,\\[2pt]
   (\rho^+)^W,&U\text{ is not }\rho\text{-complete in }V.
   \end{cases}\quad}
   \tag{4}
   \]
   Here \(\rho\)-complete has its usual meaning, closure under intersections of all ground sequences of length strictly less than \(\rho\). In the first case \(A=\varnothing\); in the second case there is an explicit injection of \(\rho\) into \(A\). No choice of nonempty unwellorderable sets is used in the proof, and no form of AC is assumed in the conclusion.

4. Suppose additionally that the ground \(\rho>\lambda\) satisfies ABN's strong-limit condition, \(\Theta^V(V_{\xi+1}^V)<\rho\) for all \(\xi<\rho\). Then no \(\mathcal P(\beta)^W\) with \(\beta<\rho\) surjects onto \(\rho\). In particular the powerset-strong-limit property of \(\rho\) survives forcing, and
   \[
   \Theta^W(\mathcal P_{\rm bd}(\rho)^W)=\mathfrak h^W(\mathcal P_{\rm bd}(\rho)^W)=(\rho^+)^W.\tag{16}
   \]
   If the forcing adds any bounded subset of \(\rho\), the family of genuinely new bounded subsets has the same two cardinal gauges as the full bounded power set. (For the empty family the Hartogs number is 1, as above; its least nonzero ordinal not surjected onto is also 1.)

## 1. An ordinal-indexed family gives distinct pure-decision quotient codes

For the moment only assume that \(U\) is a \(\sigma\)-complete ultrafilter. Write \(U^n\) for the finite left tensor powers of ABN Definition 21, with \(U^0\) the principal ultrafilter on \(X^0=\{\varnothing\}\). For any infinite ordinal \(\gamma\), form the ordinary set quotients
\[
Q_n=\bigl(\mathcal P(\gamma)^V\bigr)^{X^n}/U^n,
\tag{5}
\]
all in the ground model. Two functions represent the same element iff they agree on a \(U^n\)-large set. These quotients do not have to be well-orderable, and we do not choose representatives from their classes.

**Coding lemma.** If a condition forces an injection from a ground ordinal \(\tau\) into the power set of the ground ordinal \(\gamma\), then in the ground there is an injection
\[\tau\longrightarrow\prod_{n<\omega}Q_n.\tag{6}\]

*Proof.* Fix \(p=(s,T)\) forcing \(\dot F:\check\tau\to\mathcal P(\check\gamma)\) injective. For every \(a<\tau\), every \(n<\omega\), and every \(t\in T\cap X^n\), consider the condition \(p_t=(s^\frown t,T_t)\), in the source's relative-tree notation. By the Prikry property proved in ZF in ABN Corollary 24 (p.9), for each \(\xi<\gamma\) a direct extension of \(p_t\) decides the assertion \(\check\xi\in\dot F(\check a)\). Any two direct extensions of this one condition are compatible (intersect their U-large future trees), so the direction of the decision is unique. Define in the ground
\[
f_{a,n}(t)=\{\xi<\gamma:\text{some direct extension of }p_t\text{ forces }\check\xi\in\dot F(\check a)\}.
\tag{7}
\]
For \(t\notin T\cap X^n\) put \(f_{a,n}(t)=\varnothing\). This is a simultaneous definition of all the \(f_{a,n}\) via the forcing relation, not a choice of deciding extensions. Hence \(a\mapsto\langle[f_{a,n}]_{U^n}:n<\omega\rangle\) is a ground function into the displayed product.

Suppose distinct \(a,b<\tau\) have the same image. By ABN Remark 22(3) each \(T\cap X^n\) is \(U^n\)-large. Thus for every \(n\),
\[
B_n=\{t\in T\cap X^n:f_{a,n}(t)=f_{b,n}(t)\}\in U^n.
\]
These sets have a canonical simultaneous U-large pruning. For each \(n\), keep at length \(k\leq n\) the nodes \(t\in T\cap X^k\) for which the section \(\{r\in X^{n-k}:t^\frown r\in B_n\}\) is in \(U^{n-k}\). Association of finite Fubini products shows the resulting truncated tree is U-large at each nonterminal node, and its terminal nodes belong to \(B_n\). Extend it to a full tree by retaining all descendants from \(T\) of its terminal nodes; this extended tree is U-large and definable from \(T,B_n,U\). Let \(T^*\) be the intersection of these trees for all \(n<\omega\). The root survives and at each surviving node the successor set is the intersection of the countably many U-large successor sets. It is U-large by \(\sigma\)-completeness. This gives a direct extension \(p^*=(s,T^*)\leq^*p\) with \(f_{a,n}(t)=f_{b,n}(t)\) for every \(t\in T^*\cap X^n\).

It forces \(\dot F(\check a)=\dot F(\check b)\). Otherwise an extension would force different subsets, and a further extension would force their disagreement at some specified \(\check\xi\) with \(\xi<\gamma\). (For a forced existential over a ground ordinal, conditions deciding some ordinal witness are dense, by the forcing theorem in ZF; no maximal principle over arbitrary sets is used.) Such an extension \(q\) has stem \(s^\frown t\) for some \(t\in T^*\). It is a direct extension of the old \(p_t\), and the two direct decisions in (7) for this \(t,\xi\) agree. Intersecting \(q\)'s future tree with the trees of the two deciding direct extensions produces a common extension, contradicting disagreement. The choices here are only the two existing deciding extensions for a single coordinate. This contradicts injectivity forced by \(p\), proving (6). \(\square\)

## 2. Cardinal bounds for the quotient codes

Return to well-founded \(U\) and well-orderable \(X\). All \(U^n\) are well-founded. Here is a direct verification in ZF which avoids appeal to countable completeness being sufficient for well-foundedness without DC. For an ordinal \(\gamma>0\), the order of \(\gamma^{X^{n+1}}/U^{n+1}\) maps into the ordinal-function ultrapower of the wellorder \(\gamma^{X^n}/U^n\) by \(U\): for \(f:X^{n+1}\to\gamma\), send \(x\in X\) to the order rank of the class of \(t\mapsto f(x^\frown t)\) modulo \(U^n\), applying associativity of the finite tensor. This induces an order embedding of quotients. The induction hypothesis and the well-foundedness of \(U\) thus give well-foundedness of \(U^{n+1}\), starting with the principal \(U^0\). No representative selection is necessary.

Write
\[\vartheta_n=\operatorname{otp}(\gamma^{X^n}/U^n),\qquad\vartheta=\sup_{n<\omega}\vartheta_n.\tag{8}\]
The unique order isomorphism to the ordinal \(\vartheta_n\) will be denoted \(r_n\). There is a canonical ground injection
\[\Phi_n:Q_n\longrightarrow\mathcal P(\vartheta_n)\tag{9}\]
obtained by the membership test
\[
\Phi_n([f])=\bigl\{r_n([h]):h:X^n\to\gamma,\ \{t:h(t)\in f(t)\}\in U^n\bigr\}.
\tag{10}
\]
The value is well-defined modulo either equivalence class, because equality on a U-large set does not change the test. To see injectivity, if \([f]\neq[g]\), on the U-large set \(D=\{t:f(t)\neq g(t)\}\) define \(h(t)\) to be the least ordinal of \(f(t)\triangle g(t)\), choosing zero outside \(D\). The two possible orientations of its disagreement partition \(D\); one is U-large, and so \(r_n([h])\) lies in exactly one of the two images. All the maps (10) are uniquely defined from the ground quotient orders and hence form a sequence in the ground by Replacement, without Choice.

The sequence of images encodes any element of the product (6) into a subset of \(\omega\times\vartheta\). For infinite \(\gamma\), \(\vartheta\) is infinite, and the product of its cardinality with \(\aleph_0\) equals its cardinality in ZF by the ordinary arithmetic of well-orderable infinite cardinals. So there is a ground injection
\[\prod_{n<\omega}Q_n\longrightarrow \mathcal P(\vartheta)^V.\tag{11}\]
Together with (6) this gives, in any such extension,
\[\mathfrak h^W(\mathcal P(\gamma)^W)\leq\mathfrak h^V(\mathcal P(\vartheta)^V).\tag{12}\]
Indeed if an injection from the ordinal on the right into the left power set existed in the extension, a name and a condition forcing such an injection would give an injection into \(\mathcal P(\vartheta)^V\), a contradiction. This argument only uses the Hartogs definition and remains valid even if an ordinal that was a cardinal in the ground is collapsed.

### 2.1. Uniformity of the ordinal quotient bound, including countably cofinal heights

We now make the uniformity in ABN's Theorem 2 explicit. Merely choosing the surjection given by that theorem separately for each \(n\) would be unjustified without a choice principle. Instead the proof of that theorem already supplies a canonical form for the maps, as follows.

Fix an infinite ground cardinal \(\gamma>\lambda\). For each \(n\), ABN Lemma 14 (p.5) uses the weak equivalence relation on the ordinal-function quotient \(\gamma^{X^n}/U^n\): two functions are weakly equivalent if one is the other postcomposed, modulo the ultrafilter, with an injection on its range (the precise relation is Definition 13). Its weak classes admit a canonical wellorder by the least ordinary ordinal-quotient rank in each weak class. Let \(\mu_n\) be the order type of that wellorder. In the proof of ABN Theorem 15 (p.6) the bound established is
\[\mu_n<\lambda.\tag{13}\]
Their Theorem 17 (p.6), namely the fixed-point theorem for an actual well-founded ultrafilter on an ordinal, supplies exactly the embedding assumption of Theorem 15, after transporting \(U^n\) along a ground wellordering of \(X^n\). The latter transport exists since \(X\) is well-orderable; its particular choice does not affect weak-class counts or quotient order types. This is precisely the use of Theorems 15 and 17 in their proof of Theorem 2. For \(n=0\) there is just one weak class and the bound is immediate. Thus (13) follows separately for every \(n\) without selecting any sequence of embeddings.

Here is a canonical evaluation map, sharpening the uniformity of the source's Lemma 14(4). Given \(\xi<\mu_n\), let \(d_{n,\xi}\) be the least ordinary quotient class in the \(\xi\)-th weak class. For a partial injection \(t:\gamma\rightharpoonup\gamma\), extend it to a total function \(\hat t:\gamma\to\gamma\) by zero outside its domain. For any \(f\in d_{n,\xi}\), set the value at \((\xi,t)\) to \(r_n([\hat t\circ f])\). It is **uniquely determined** regardless of the choice of \(f\) in the ordinary quotient class. Every ordinary class in the \(\xi\)-th weak class is obtained in this way: use the injection witnessing weak equivalence from the representative of \(d_{n,\xi}\), or its partial inverse if the witness is oriented oppositely. Where that witness is defined modulo \(U^n\), the zero extension has no effect on the result. Thus the evaluation is onto \(\vartheta_n\) when all \(\xi<\mu_n\) and all such injections are allowed. This also works if one uses the source's presentation by total injective maps, since they are among the partial maps. We do not need to extend partial injections to total injections.

Fix once a ground pairing bijection between \(\gamma\times\gamma\) and \(\gamma\). It codes all partial injections by members of \(\mathcal P(\gamma)^V\) through their graphs. Decode each member accordingly if it codes a partial injection, and use a fixed zero output for invalid codes and indices \(\xi\geq\mu_n\). Using (13), we have **uniformly defined** surjections
\[\Psi_n:\lambda\times\mathcal P(\gamma)^V\longrightarrow\vartheta_n.\tag{14}\]
The only data used are the given sequence of finite tensor powers, their relation quotients and unique wellorders, and the one fixed pairing. Consequently (14) is a ground sequence by Replacement; no choice of any representative functions or of the embeddings from ABN Theorem 17 is involved.

We can now join the countably many maps into one surjection from \(\omega\times\lambda\times\mathcal P(\gamma)^V\) onto \(\vartheta=\sup_n\vartheta_n\), by evaluating the \(n\)-th map at its given pair of arguments. Indeed every ordinal below \(\vartheta\) is below some \(\vartheta_n\). As \(\lambda<\gamma\) and \(\gamma\) is an infinite well-orderable cardinal, \(\omega\times\lambda\times\mathcal P(\gamma)^V\) is equinumerous in ZF with \(\mathcal P(\gamma)^V\). One can code the well-orderable coordinates by tagged singleton labels and the last coordinate on a separate copy of \(\gamma\), using a pairing of finitely many copies of \(\gamma\) into \(\gamma\); the reverse injection is obtained by fixing the first two coordinates. Hence
\[
\boxed{\qquad\vartheta=\sup_{n<\omega}\operatorname{otp}(\gamma^{X^n}/U^n)<\Theta^V(\mathcal P(\gamma)^V).\qquad}\tag{15}
\]
In particular (12) proves (1). The strict inequality in (15), not just a separate bound on each \(\vartheta_n\), is important at a countably cofinal strong-limit cardinal.

### 2.2. Powerset-strong-limit heights

Every infinite powerset-strong-limit cardinal \(\rho\) is a limit cardinal in the present high range: if \(\rho=\kappa^+\) for an infinite cardinal \(\kappa\), wellorders on subsets of \(\kappa\), with their domains marked and their relations coded using \(\kappa\times\kappa\), give a surjection \(\mathcal P(\kappa)\to\kappa^+\) by taking order types. Every ordinal below \(\kappa^+\) has such a wellorder code and invalid codes can be sent to zero. This contradicts the assumed powerset-strong-limit property.

Now for any ordinal \(\beta<\rho\), choose an infinite ground cardinal \(\gamma>\lambda\) with \(|\beta|^V\leq\gamma<\rho\). This is possible since \(\rho>\lambda\) is a limit cardinal. A fixed ground injection of \(\beta\) into \(\gamma\) induces an injection \(\mathcal P(\beta)^W\to\mathcal P(\gamma)^W\). The powerset-strong-limit property gives \(\Theta^V(\mathcal P(\gamma)^V)\leq\rho\), and therefore (15) gives \(\vartheta<\rho\). Again by the powerset-strong-limit property no ground injection \(\rho\to\mathcal P(\vartheta)^V\) exists: such an injection would give a partial surjection onto \(\rho\), and filling in a constant on the remaining domain would give a total surjection. If \(\vartheta\) is not an initial ordinal, use its well-orderable cardinality, which is \(<\rho\). Equation (12) now gives \(\mathfrak h^W(\mathcal P(\beta)^W)\leq\rho\), as claimed in (2). No ground cofinality assumption is used, and the choice of the larger \(\gamma\) also deals with \(\beta\leq\lambda\).

In fact \(\rho\) remains a cardinal by (2) alone. If it were collapsed in \(W\), there would be an injection from \(\rho\) into some ordinal \(\beta<\rho\), hence into \(\mathcal P(\beta)^W\) using singletons. This contradicts (2). Thus we obtain the cardinal-preservation assertion directly even under the weaker powerset-strong-limit convention.

## 3. Exact well-orderable size of bounded subsets

By §2.2, \(\rho\) is still an infinite cardinal of \(W\), even if it changes cofinality.

Work in \(W\). Let \(f:\tau\to\mathcal P_{\rm bd}(\rho)\) be any injection from an ordinal. For each \(a<\tau\), let \(b(a)<\rho\) be the least ordinal \(\beta\) such that \(f(a)\subseteq\beta\); boundedness ensures it exists. For each \(\beta<\rho\), the fiber \(I_\beta=\{a<\tau:b(a)=\beta\}\), with the inherited ordinal order, has order type \(<\rho\). In fact restricting \(f\) gives an injection from that order type into \(\mathcal P(\beta)\), so (2) gives the assertion. The function
\[
a\longmapsto \bigl(b(a),\operatorname{otp}(I_{b(a)}\cap a)\bigr)
\]
is an injection into \(\rho\times\rho\), which has cardinality \(\rho\) in ZF. This uses only the given ordinal enumeration itself, not a choice of enumerations of the power sets. Conversely \(\alpha\mapsto\{\alpha\}\) injects \(\rho\) into \(\mathcal P_{\rm bd}(\rho)\). Thus (3) follows, with the successor computed in \(W\).

## 4. The exact new-subset dichotomy

If \(U\) is \(\rho\)-complete in the ground, for every \(\beta<\rho\) and every name for a subset of \(\beta\), ABN Corollary 25 with the trivial additional poset gives a direct extension deciding the whole subset as an old set. Hence no new bounded subsets of \(\rho\) are added.

Conversely suppose \(U\) is not \(\rho\)-complete. Fix a ground length \(\gamma<\rho\) sequence \(\langle A_i:i<\gamma\rangle\) of U-members whose intersection is not in \(U\). Define \(h:X\to\gamma+1\) by the least \(i<\gamma\) with \(x\notin A_i\), and \(h(x)=\gamma\) if no such \(i\) exists. Every fiber of \(h\) is U-small, since for \(i<\gamma\) it is disjoint from \(A_i\), and for the last value it is the specified small intersection. Let \(\langle x_n:n<\omega\rangle\) be the generic stem-union. The sequence \(z=\langle h(x_n):n<\omega\rangle\in W\) is not in the ground. For every old \(y\in(\gamma+1)^\omega\), at any condition with stem of length \(m\), directly prune its future tree so that the successor at depth \(k\) avoids \(h^{-1}(\{y(m+k)\})\). Each successor set is intersected with the complement of that U-small fiber, and remains U-large. This is a uniform direct pruning, needing no choices of trees. In particular it forces disagreement with \(y\) at every coordinate from \(m\) onwards. The resulting dense requirement for each old \(y\) shows \(z\notin V\).

The graph of \(z\) can be coded via a ground well-orderable pairing into some ordinal \(\beta_0<\rho\), since \(\gamma<\rho\) and \(\omega\times(\gamma+1)\) has ground cardinality below \(\rho\). Let \(B\subseteq\beta_0\) be this code. If \(B\) were old, decoding by the old code would make \(z\) old. Hence \(B\) is new. For every \(\alpha\in[\beta_0,\rho)\), the subset \(B\cup\{\alpha\}\) is bounded in \(\rho\), and it is new: otherwise its intersection with \(\beta_0\) would recover \(B\) in the ground. They are pairwise distinct. Since \(\rho\) remains a cardinal, the interval has cardinality \(\rho\) in \(W\), giving an injection of \(\rho\) into the new-only family. Its upper Hartogs bound follows from (3). In fact the new-only family is equinumerous with the entire bounded power set in this case: map any bounded subset \(D\) of \(\rho\) to the union of its image on even ordinal labels \(2\cdot\alpha\) and the image of this fixed new \(B\) on odd labels \(2\cdot\alpha+1\). These labels are disjoint and preserve boundedness below the infinite initial ordinal \(\rho\); the ordinal arithmetic is absolute and each value remains below \(\rho\). Every image is new, since its odd part decodes \(B\) using only an old ordinal-arithmetic rule, and its even part uniquely decodes \(D\). The reverse injection is inclusion; Cantor--Bernstein in ZF proves the equinumerosity. This does not determine the cardinality of the entire bounded power set beyond the well-orderable-size bound. This proves (4). \(\square\)

## 5. Bounding surjective size without choosing witness names

Fix an infinite ground cardinal \(\gamma>\lambda\). Keep the quotient set \(K=\prod_{m<\omega}Q_m\) of (5) and the ordinal \(\vartheta\) from (8); by (11) and (15), \(K\) has a ground injection into \(\mathcal P(\vartheta)\). Put
\[\mu=\Theta^V(\mathcal P(\vartheta)^V).\tag{17}\]
We first show, without any strong-limit assumption, that whenever a condition forces a surjection from the power set of \(\gamma\) onto an ordinal \(\tau\), there is in the ground an injection
\[\tau\longrightarrow\bigsqcup_{n<\omega}\mu^{X^n}/U^n.\tag{18a}\]
We will then derive both the general bound (1') and the exact computation under ABN's strong-limit condition.

Suppose a condition \(p=(s,T)\) forces \(\dot F:\mathcal P(\check\gamma)\twoheadrightarrow\check\tau\). For each \(a<\tau\) let
\[
E_a=\{q\leq p:\exists \dot A\ (q\Vdash \dot A\subseteq\check\gamma\text{ and }\dot F(\dot A)=\check a)\}.
\tag{18}
\]
These sets are dense open below \(p\). For density, the surjection hypothesis forces existence of a witness; by the truth lemma/definition of existential forcing in ZF there are further conditions and witness names below every condition. No name that works below all conditions as a single choice function is claimed. The definition of \(E_a\) is an ordinary Separation formula on the forcing set, quantifying over names. Alternatively one can restrict to a set of names built as subsets of \(\mathbb P(U)\times\{\check\xi:\xi<\gamma\}\): below any witnessing condition, for each ordinal \(\xi\) include all conditions below it forcing membership in the original name. The resulting subset name agrees there with the original witness, by the forcing theorem. This requires no maximal antichain selections.

Apply the source's **canonical** weak strong-Prikry lemma (ABN Lemma 23, p.8) to \(p,E_a\). We get, as ground functions of \(a\), a direct extension \(p^a=(s,T^a)\leq^*p\) and \(n_a<\omega\), such that for every \(t\in T^a\cap X^{n_a}\) a direct extension of the condition with stem \(s^\frown t\) lies in \(E_a\). This assertion chooses neither the individual extensions nor the witness names, and the canonical part of ABN Lemma 23 is essential for taking all \(a\) simultaneously. The level \(T^a\cap X^{n_a}\) belongs to \(U^{n_a}\).

For every finite relative stem \(t\in T\), let \(p_t=(s^\frown t,T_t)\) and define its set of realizable ordinal values
\[
D_t=\{a<\tau:\exists q\leq^*p_t\ \exists\dot A\ (q\Vdash\dot A\subseteq\check\gamma\text{ and }\dot F(\dot A)=\check a)\}.
\tag{19}
\]
We prove a uniform bound \(\operatorname{otp}(D_t)<\mu\) for every \(t\). If \(D_t\) is empty this holds immediately since \(\mu>0\). For each potential witness name \(\dot A\) define the pure-decision code in \(K\), now relative to \(p_t\), by exactly (7), with membership in \(\dot A\) replacing membership in \(\dot F(\check a)\). The direct-decision rule is defined for every ordinal \(\xi<\gamma\) even if \(p_t\) itself does not force the name to be a subset of \(\gamma\), since it is just a sentence in the forcing language.

Suppose two names with the same code, witnessed by direct extensions \(q_0,q_1\leq^*p_t\) as in (19), realized different ordinals \(a_0,a_1\). The same countable tree-pruning argument of §1 shows that a direct extension \(p_t^*\leq^*p_t\) forces agreement of the two names on membership of every ordinal below \(\gamma\). This argument only used equality of their codes and the Prikry property. Intersect the future trees of \(p_t^*,q_0,q_1\), which all have the same stem. The resulting condition forces that both names are subsets of \(\gamma\) and agree at every ordinal below it, hence are equal, and that their two different \(\dot F\)-values are equal. This is impossible.

Therefore the following is a well-defined ground partial map on \(K\): send a code to the unique ordinal \(a\in D_t\) if some name with that code and some direct extension witness (19). The map is onto \(D_t\) by the very definition, and no selection of a name realizing any code or ordinal is required. By (11) it gives a partial surjection from \(\mathcal P(\vartheta)^V\) onto \(D_t\). If nonempty, it extends to a total map by using the least ordinal in \(D_t\) on the remaining inputs. Composing with its unique increasing enumeration's inverse gives a surjection onto \(\operatorname{otp}(D_t)\), and then (17) yields
\[\operatorname{otp}(D_t)<\mu.\tag{20}\]

For each \(a<\tau\) define a ground ordinal-valued function on \(X^{n_a}\) by
\[
g_a(t)=\begin{cases}\operatorname{otp}(D_t\cap a),&t\in T\text{ and }a\in D_t,\\0,&\text{otherwise.}\end{cases}
\quad g_a:X^{n_a}\to\mu.
\tag{21}
\]
The good level of \(p^a\) ensures \(a\in D_t\) for \(U^{n_a}\)-almost all \(t\): the direct extension from (18) is also a direct extension of the original \(p_t\). If \(a<b\) and both have the same \(n=n_a=n_b\), on the intersection of their two good sets both ordinals belong to the same \(D_t\), and their increasing ranks are strictly ordered. Thus \([g_a]_{U^n}<[g_b]_{U^n}\). By the canonical choices in Lemma 23 and definitions (19), (21), the assignment
\[a\longmapsto(n_a,[g_a]_{U^{n_a}})\tag{22}\]
is a ground injection of \(\tau\) into the disjoint union \(\bigsqcup_{n<\omega}\mu^{X^n}/U^n\). No infinitely indexed selection of representatives is involved.

For the general bound (1'), by (15) we have \(\vartheta<h=\Theta^V(\mathcal P(\gamma)^V)\), so \(\mu\leq\Theta^V(\mathcal P(h)^V)\). Let the ground cardinal \(\Gamma\) be as defined in (1'). It is at least \(\mu\) and strictly above \(\lambda\). Each \(\mu\)-valued quotient canonically embeds in the corresponding \(\Gamma\)-valued quotient. By (15) applied to \(\Gamma\), the supremum of the order types of these latter quotients is strictly below the ground cardinal \(\Theta^V(\mathcal P(\Gamma)^V)\). The disjoint union in (18a) therefore has ground well-orderable cardinality strictly below this cardinal, including when the latter has countable cofinality. In particular taking \(\tau=\Theta^V(\mathcal P(\Gamma)^V)\) in (18a) is impossible. This proves (1'), regardless of whether this ordinal is preserved as a cardinal by the forcing. The bounds for \(\mathcal P_{\rm bd}(\rho)^W\) stated in part 1 follow by inclusion into the full power set of \(\rho\): a surjection of the subfamily onto a nonempty ordinal extends to the full family by assigning a constant to extra inputs, and any injection into a subfamily is an injection into the full family.

Now suppose \(\rho>\lambda\) has ABN's stronger ground strong-limit property, and fix any \(\beta<\rho\). Choose a ground infinite cardinal \(\gamma>\lambda\) with \(|\beta|^V\leq\gamma<\rho\), as in §2.2. A ground injection of \(\beta\) into \(\gamma\) codes its power set as a subfamily of the latter in every extension, so if a surjection from \(\mathcal P(\beta)^W\) onto \(\rho\) existed, one would exist from \(\mathcal P(\gamma)^W\) by using a constant on extra inputs. For this \(\gamma\), by §2.2, \(\vartheta<\rho\), and now (17) satisfies \(\mu<\rho\) since \(\mathcal P(\vartheta)\subseteq V_{\vartheta+1}\) and ABN's rank-wide strong-limit hypothesis gives \(\Theta^V(V_{\vartheta+1}^V)<\rho\). By (18a), the supposed surjection yields an injection from \(\rho\) into the disjoint union of \(\mu\)-valued quotients. Enlarge \(\mu\) if necessary to a ground infinite cardinal \(\gamma'\) with \(\lambda<\gamma'<\rho\) and \(\mu\leq\gamma'\); such a cardinal exists since \(\rho\) is a limit cardinal. Equation (15) applied to \(\gamma'\) bounds the supremum of the order types of the \(\gamma'\)-valued quotients strictly below \(\Theta^V(\mathcal P(\gamma')^V)\leq\rho\). Taking the disjoint union over \(n<\omega\) leaves its well-orderable cardinality strictly below \(\rho\), contradicting the injection of \(\rho\). Thus no surjection from \(\mathcal P(\beta)^W\) onto \(\rho\) exists for any \(\beta<\rho\), even if \(\operatorname{cf}^V(\rho)=\omega\) or the forcing changes its cofinality.

It remains to compute the Lindenbaum number of the bounded power set. In \(W\), for any surjection \(F:\mathcal P_{\rm bd}(\rho)\twoheadrightarrow\tau\) onto a nonempty ordinal, set \(R_\beta=F[\mathcal P(\beta)]\) for each \(\beta<\rho\). Then \(\operatorname{otp}(R_\beta)<\rho\), since otherwise the restriction together with the increasing enumeration's inverse would give a surjection from \(\mathcal P(\beta)\) onto \(\rho\) by clipping all ranks \(\geq\rho\) to zero. The union of the \(R_\beta\) is \(\tau\). Assign to each ordinal \(a<\tau\) the least \(\beta\) with \(a\in R_\beta\) and its increasing rank in \(R_\beta\). This injects \(\tau\) into \(\rho\times\rho\) in \(W\), where \(\rho\) remains a cardinal by §2.2. Hence no surjection onto \((\rho^+)^W\) is possible. Conversely the singleton coding of \(\rho\) in the bounded power set gives a surjection onto \(\rho\), and hence onto every nonzero ordinal of cardinality at most \(\rho\). This establishes (16). The new-only family conclusion follows from the equinumerosity in §4 if that family is nonempty, completing the proof. \(\square\)

## 6. Relation to the source and limitations of novelty

The pure-decision code argument in §1 is an extension of the source's own restricted-power technique, particularly ABN Theorem 26 (pp.9--10). There their quotient values are ordinal-valued and are used to bound collapses. We use **power-set-valued tables at every finite level**, with membership tests in the ordinal quotient, and the simultaneous countable pruning to control an entire new subset rather than one ordinal value. The individual ordinal quotient bound is their Theorem 2, and the weak-quotient rank bound comes from its proof, Lemma 14 and Theorems 15 and 17. We explicitly uniformize the source's evaluation map to bound the countable supremum in (15), and derive cardinal preservation rather than assume a stronger strong-limit hypothesis. The absence of new bounded subsets under completeness is their Corollary 25; the opposite direction is elementary tree pruning and is included to make the sharp partial answer exact.

The [arXiv abstract/version page](https://arxiv.org/abs/2511.07622), [Ben Neria's author copy, §7.2](https://math.huji.ac.il/~omerbn/WillOmer.pdf#page=22), and [Adkisson's June 27, 2025 author copy, §7.2](https://www.math.ucla.edu/~adkisson/Ultrafilters%20above%20Choiceless%20LCs.pdf#page=22) retain the question. Adkisson's [current CV, p.1](https://www.math.ucla.edu/~adkisson/CV.pdf#page=1) and [publication list](https://www.math.ucla.edu/~adkisson/) list the paper as submitted; no newer published version solving this question was located at the check of December 30, 2026. Searches using the authors' names, exact Question 69, well-orderable families, Hartogs numbers, and tree-Prikry forcing in the choiceless large-cardinal setting locate the above source and its adjacent cardinal preservation results, but no matching published Hartogs bound or sharp strong-limit dichotomy. This is a bounded literature check, not a claim of global priority. It is explicitly a partial answer in the specified cases: over ABN-strength strong-limit heights we obtain both ordinal cardinal gauges exactly, and over the weaker powerset-strong-limit heights the argument gives the Hartogs result. For arbitrary regular heights the uniform bounds (1) and (1') hold when the cardinal in question is above the rank-Berkeley cardinal, but an exact dichotomy for both gauges as a function of the ground cardinal and ultrafilter is not proved. A bijection of the entire bounded power set with a specified old set is not asserted.
