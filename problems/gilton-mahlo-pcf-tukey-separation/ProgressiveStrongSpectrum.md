# The Gilton Question 6.4 counterexample can be countable and progressive

**Supplement to the proof of Gilton Question 6.4.** The first construction uses one Laver-prepared supercompact cardinal and obtains a nonprogressive set \(A\) of regular cardinals such that some regular \(\lambda>\sup(A)\) belongs to \(\operatorname{pcf}(A)\), hence to \(\operatorname{spec}(A)\), but not to \(\operatorname{spec}^*(A)\). We show that the same relative consistency bound suffices for a countable progressive counterexample. This answers the same original question, not the separate Question 6.2.

**Theorem.** Relative to the consistency of a supercompact cardinal, there is a countable progressive set \(A\) of regular cardinals without a maximum and a regular cardinal \(\lambda>\sup(A)\) with
\[
\lambda\in\operatorname{pcf}(A)\setminus\operatorname{spec}^*(A).
\]
No ground GCH assumption or stronger large cardinal is needed.

## 1. Ground and tail

Repeat the preliminary forcing from the companion proof. In the Laver-prepared universe \(V\), where \(\kappa\) is supercompact and indestructible by \(<\kappa\)-directed closed forcing, set
\[
\mu=\kappa^{+\omega},\qquad C=\{\kappa^{+n}:1\leq n<\omega\},\qquad
\sigma=\big|\prod C\big|^V,
\]
and choose a regular \(\lambda>\max\{\sigma,\mu\}\). Force with \(\operatorname{Add}(\kappa,\lambda)\) to obtain \(W=V[G]\). This forcing is \(<\kappa\)-directed closed and \(\kappa^+\)-cc; it preserves the supercompactness of \(\kappa\) and all cardinals, and makes \(2^\kappa\geq\lambda\). In particular \(\kappa\) is measurable in \(W\). Take a normal measure \(U\) on \(\kappa\) there, and perform standard Prikry forcing for \(U\), yielding \(W'=W[H]\). This last forcing has the \(\kappa^+\)-cc, preserves all cardinals and the regularity of cardinals strictly above \(\kappa\), adds no bounded subsets to \(\kappa\), and gives \(\operatorname{cf}(\kappa)=\omega\).

The crucial feature of the tail \(C\) is that every product function in \(W'\) is bounded pointwise by a member of the original \((\prod C)^V\). For the first forcing step, given a name for a function on \(C\), a maximal antichain deciding the value at a coordinate \(c\in C\) has size at most \(\kappa\). Since each \(c>\kappa\) is regular, the possible values have supremum below \(c\), and choosing a strictly larger value at every coordinate gives a single ground product function bounding the name. Thus \((\prod C)^V\) is cofinal in \((\prod C)^W\). The identical argument applies to Prikry forcing over \(W\) (with its own \(\kappa^+\)-cc), so \((\prod C)^W\) is cofinal in \((\prod C)^{W'}\). Composing these bounds proves the claim. The same cardinals \(\lambda\) and \(\mu=\sup(C)\) are unchanged, and \((\prod C)^V\) remains a pointwise cofinal family of size at most \(\sigma<\lambda\) in \(W'\).

## 2. A countable lower scale of length \(\lambda\)

Use Kenta Tsukuura, *Prikry-type forcing and the set of possible cofinalities*, [arXiv:2201.02322v1](https://arxiv.org/pdf/2201.02322v1#page=4), specifically the proof of Theorem 1.3(2), PDF p.4, parts (i) and (ii). That proof produces a scale of the prescribed regular length on a countable set of regular cardinals cofinal in \(\kappa\) after Prikry forcing. We spell out the relevant strengthening of the displayed theorem because the entire set \(\kappa\cap\mathrm{Reg}\) would not itself be progressive.

Before applying Prikry forcing, work in \(W\), and form \(j:W\to N\), the normal ultrapower by \(U\). Since \(N^\kappa\subseteq N\), all subsets of \(\kappa\) belong to \(N\), so
\[
\kappa<\lambda\leq (2^\kappa)^W\leq(2^\kappa)^N<j(\kappa),
\]
where the final inequality uses the inaccessibility of \(j(\kappa)\) in \(N\). The regular cardinal \(\lambda\) of \(W\) is also regular in \(N\). Choose a function \(f_\lambda:\kappa\to\kappa\cap\mathrm{Reg}^W\) with \([f_\lambda]_U=\lambda\), modifying on a null set as necessary to use only infinite regular values. For each \(\alpha<\lambda\), choose a representative \(f_\alpha\) of the ordinal \(\alpha\) below \([f_\lambda]_U\) and trim it so that \(f_\alpha(\xi)<f_\lambda(\xi)\) everywhere. Choice for the set of these representatives is available in \(W\).

Because \([\mathrm{id}]_U=\kappa<\lambda\), the set
\[
X=\{\xi<\kappa:\xi<f_\lambda(\xi)\text{ and }(\forall\eta<\xi)\ f_\lambda(\eta)<\xi\}
\]
belongs to \(U\): the first clause holds on a measure-one set, and the second defines a club of closure points of \(f_\lambda\). Let \(s\) be the generic Prikry sequence, omitting a sufficiently long finite initial segment so that every element of the remaining sequence is in \(X\). This is possible by the Mathias criterion for Prikry genericity. Then \(B=f_\lambda[s]\) is countable and cofinal in \(\kappa\), and \(f_\lambda\restriction s\) enumerates it strictly increasingly. Every element of \(B\) remains regular in \(W'\), since no bounded subsets of \(\kappa\) have been added.

Transporting the functions \(f_\alpha\restriction s\) along this enumeration gives a strictly increasing cofinal sequence of length \(\lambda\) in \(\prod B\) modulo the ideal of bounded subsets of \(B\). Here is why both claims about the sequence hold, as in Tsukuura's proof.

* If \(\alpha<\beta<\lambda\), then \(f_\alpha<f_\beta\) on a set in \(U\), so this inequality holds eventually on the generic Prikry sequence.
* Fix any condition \(p=(b_*,Z_*)\) forcing that a given name represents a product function on the sequence, with values below \(f_\lambda(\xi)\) at the selected coordinates \(\xi\) on a tail. By strengthening \(p\) as needed we may require the tail to start after its finite stem, that \(Z_*\subseteq X\), and that the name is interpreted there; enlarging the finite initial segment omitted from \(s\) has no effect on eventual domination. For each finite admissible stem \(b\) extending \(b_*\) using points in \(Z_*\), with last point \(\xi\) beyond \(b_*\), the condition with stem \(b\) and tail \(Z_*\setminus(\xi+1)\) forces that \(\xi\) is selected and that the name's value there is below \(f_\lambda(\xi)\). By the Prikry property, a direct-extension measure-one tail \(Y_b\subseteq Z_*\setminus(\xi+1)\) decides that value, say \(\eta_b<f_\lambda(\xi)\). There are at most \(|\xi|+\aleph_0<f_\lambda(\xi)\) such stems ending at \(\xi\), for infinite \(\xi\in X\). Regularity of \(f_\lambda(\xi)\) gives a ground ordinal bound \(h(\xi)<f_\lambda(\xi)\) above all these \(\eta_b\). Use \(h(\xi)=0\) on remaining coordinates without such stems.

  For each \(\beta<\kappa\), intersect the sets \(Y_b\) for all the above stems ending at ordinals at most \(\beta\), taking the intersection to be \(\kappa\) if there are no such stems. There are fewer than \(\kappa\) of them, so the resulting \(Z_\beta\) belongs to \(U\). The normal diagonal intersection \(Z=\{\zeta<\kappa:(\forall\beta<\zeta)\ \zeta\in Z_\beta\}\cap Z_*\) also belongs to \(U\). In particular every selected \(\zeta>\max(b)\) from \(Z\) belongs to \(Y_b\). Strengthen \(p\) by replacing \(Z_*\) with \(Z\) (and omitting any boundedly many unsuitable initial points). Any extension which selects a point \(\xi\) beyond \(b_*\) has an initial stem \(b\) ending at \(\xi\), and its later stem points belong to \(Y_b\); its remaining measure-one tail can be intersected with \(Y_b\). It is therefore compatible with the deciding condition with stem \(b\) and tail \(Y_b\). This proves that the strengthened \(p\) forces the proposed product function to be eventually below \(h\) on the generic sequence. The normal-ultrapower representatives \(f_\alpha\), \(\alpha<\lambda\), are cofinal below \([f_\lambda]_U\), so some \(f_\alpha\) bounds \(h\) modulo \(U\); its transported function bounds the proposed product function eventually on \(s\). The argument works below every condition forcing that the name is a product function, which establishes the cofinality assertion. This is precisely Tsukuura's cofinality argument in part (ii).

Consequently there is an actual scale of regular length \(\lambda\) in the countable lower product, not merely a large number of distinct functions or an unproved equality between a pseudopower and a power-set cardinal. The sequence remains a scale after removing any finite initial segment of \(B\). Make this removal if necessary so that \(\min(B)>\omega\).

Extend the co-bounded filter on \(B\) to an ultrafilter \(D\). The same scale is strictly increasing and cofinal in \(\prod B/D\). Its cofinality is exactly \(\lambda\): any set of fewer than \(\lambda\) classes is bounded by one scale term, by regularity of \(\lambda\). Thus \(\lambda\in\operatorname{pcf}(B)\).

## 3. Finish in the progressive class

Put \(A=B\cup C\) in \(W'\). Then
\[
|A|=\aleph_0<\min(A),\qquad \sup(A)=\mu<\lambda,
\]
so \(A\) is progressive in Gilton's Definition 2.13 and has no maximum. Extend \(D\) to an ultrafilter on \(A\) by concentrating on \(B\). The reduced product is unchanged and hence \(\lambda\in\operatorname{pcf}(A)\subseteq\operatorname{spec}(A)\).

For any family \(F\subseteq\prod A\) of size \(\lambda\), select for each \(f\in F\) an original ground bound \(b_f\in(\prod C)^V\) dominating \(f\restriction C\) pointwise, which exists by §1. Since there are only \(\sigma<\lambda\) such bounds and \(\lambda\) is regular, there is \(F'\subseteq F\) of size \(\lambda\) and one common bound \(b\) on all its restrictions to \(C\). All unbounded coordinates of \(F'\) therefore lie in \(B\subseteq\kappa<\mu=\sup(A)\). They cannot be unbounded in the supremum of \(A\). This shows that \(F\) does not witness membership in the strong spectrum. As \(F\) was arbitrary, \(\lambda\notin\operatorname{spec}^*(A)\).

The theorem follows. The large-cardinal strength is unchanged from the companion proof; we have added only the ordinary Prikry forcing and used Tsukuura's explicitly established countable scale. This is a strengthening of the negative answer to Question 6.4, not another count of that question. In particular this example does **not** refute Gilton Question 6.2, since the exhibited cardinal lies in PCF itself.


**Independent audit.** The Prikry scale in Tsukuura's printed proof, precise regularity preservation, diagonal intersection over stem-indexed measure-one sets, and the pointwise tail bound were checked independently. No Lean or human peer review.
