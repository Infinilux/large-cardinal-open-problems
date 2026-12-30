# Full generic Vopěnka with non-Mahlo Ord has exactly the strength of a proper class of \(\omega\)-Erdős cardinals

**Problem.** Victoria Gitman and Dan Saattrup Nielsen, *The Virtual Large Cardinal Hierarchy*, arXiv:2109.06079v1, Question 6.2. This asks whether consistency of ZFC with one virtually Berkeley cardinal suffices for consistency of GBC with the full virtual (generic) Vopěnka principle and a non-Mahlo class of ordinals. Question 6.2 specifically follows their Corollary 5.13, which gives equiconsistency with one virtually Berkeley cardinal for the **finite-language** principle.

**Result (new candidate consistency calibration).** Over GBC,
\[
 \mathrm{gVP}+\text{Ord is not Mahlo}
 \quad\Longrightarrow\quad
 \text{there is a proper class of \(\omega\)-Erdős cardinals}
\tag{1}
\]
in the actual first-order universe \(V\). Consequently
\[
\begin{aligned}
T_{\mathrm{full}}&=\mathrm{GBC}+\mathrm{gVP}+
                    \text{Ord is not Mahlo},\\
T_{\mathrm{class}}&=\mathrm{ZFC}+
                    \text{there is a proper class of \(\omega\)-Erdős cardinals}
\end{aligned}
\]
are equiconsistent. The upper bound is Wilson's previously published Theorem 3.5, in its direction from a proper class of \(\omega\)-Erdős cardinals to GBC with gVP and the failure of the stronger, definable \(\Delta_2\)-Mahloness assertion. The new part is (1), for an arbitrary non-Mahlo witnessing class with no definability assumption. Since the consistency strength of a proper class of \(\omega\)-Erdős cardinals strictly exceeds that of one virtually Berkeley cardinal, the answer to the proposed relative-consistency reduction in Question 6.2 is negative in the standard consistency-strength sense. See §5 for the precise incompleteness qualification.

## 1. Encode the club and global choice together

Suppose \((V,\mathcal X)\models\mathrm{GBC}+\mathrm{gVP}\) with Ord not Mahlo. Here full gVP means the second-order principle quantifying over every proper class of first-order structures of the same set-sized signature. Choose a class \(C\in\mathcal X\) that is closed and unbounded in the ordinals and contains no regular cardinals. The global choice axiom of GBC provides a class global well-order \(\triangleleft\) of \(V\). One may take a set-like global well-order by ordering primarily by rank and using global choice for the well-order on each rank layer. In fact we only require that its restriction to any set is a well-order.

Use elementary class comprehension to put both predicates into a single unary class of sets:
\[
 A=\{\langle 0,\xi\rangle:\xi\in C\}
 \;\cup\;
 \{\langle 1,\langle x,y\rangle\rangle:x\triangleleft y\}.
\tag{2}
\]
The coding uses ordinary finite ordered pairs. In any sufficiently large rank, both predicates on the elements at the smaller ranks are recovered from membership in the indicated restriction of \(A\). In particular \(A\) is a legitimate class parameter for the second-order gVP characterization; it is not claimed to be definable without class parameters.

Gitman–Hamkins, *A model of the generic Vopěnka principle in which the ordinals are not Mahlo* (arXiv:1706.00843), Definition 6 and Theorem 7, prove over GBC the following exact characterization of full gVP: for **every class** \(A\) there are unboundedly many weakly virtually \(A\)-extendible cardinals. That means that for each such cardinal \(\kappa\) and every ordinal \(\lambda>\kappa\), there exist an ordinal \(\tau\) and, in a set-forcing extension,
\[
 j:(V_\lambda,\in,A\cap V_\lambda)
 \longrightarrow(V_\tau,\in,A\cap V_\tau),
 \qquad\operatorname{crit}(j)=\kappa.
\tag{3}
\]
There is no requirement \(j(\kappa)>\lambda\). We apply this second-order theorem to exactly (2). This is why the proof is not a consequence of the parameterfree finite-language VRP alone or the ordinary first-order gVP scheme.

For any such \(\kappa\) (and we choose arbitrarily large uncountable ones), \(\kappa\) is regular in \(V\). For if it were singular, choose the domain height high enough to contain a cofinal function \(g:\delta\to\kappa\) with \(\delta<\kappa\). Elementary embeddings fix all ordinals below the critical point; hence \(j(\delta)=\delta\) and for each \(i<\delta\),
\[
 j(g)(i)=j(g(i))=g(i).
\]
Then \(j(g)=g\) as functions, contrary to the elementary assertion that \(j(g)\) is cofinal in \(j(\kappa)>\kappa\) in the genuine target rank. Thus \(C\) does not contain \(\kappa\). By closedness of \(C\), the class \(C\cap\kappa\) is bounded in \(\kappa\). Put
\[
 d=\sup(C\cap\kappa)<\kappa,\qquad
 b=\min\{\xi\in C:\xi>d\}.
\]
Then \(b>\kappa\): there is no point of \(C\) strictly between \(d\) and \(\kappa\), and \(\kappa\notin C\). This argument also handles an empty \(C\cap\kappa\) with supremum zero.

Choose any limit height \(\lambda>b+\omega\) and a virtual embedding (3) at this height. Work temporarily in a set-forcing extension containing \(j\). Because its action on ordinals is an increasing injection of \(\lambda\) into \(\tau\), \(\tau\ge\lambda\). Both rank structures can decode the predicate for \(C\) on all ordinals through \(b\) (all codes have finite rank overhead and belong to the respective ranks). Both compute correctly that \(b\) is the first \(C\)-point strictly above \(d\). Since \(j(d)=d\) and \(j\) preserves the predicate \(A\), it follows that
\[
 j(b)=b.
\tag{4}
\]
This fixed ordinal lies strictly above the critical point and is obtained from the particular non-Mahlo club, without any appeal to definability of the club in the first-order universe.

## 2. A fixed variable-coloring witness

We show that in the ground universe
\[
 b\longrightarrow(\omega)^{<\omega}_\kappa .
\tag{5}
\]
This notation means every coloring \(f:[b]^{<\omega}\to\kappa\) has an increasing homogeneous sequence of order type \(\omega\), with a constant color on subsets of each fixed finite size (the constants may depend on that size).

Suppose (5) fails. For any ordinal \(\alpha\le b\), every coloring \(f:[b]^{<\omega}\to\alpha\), every candidate homogeneous subset of \(b\), every candidate sequence listing one in order type \(\omega\), and all finite-subset and function comparisons needed for these statements have rank less than \(b+\omega\). Therefore the failure of this partition relation is computed correctly in both \(V_\lambda\) and \(V_\tau\), with the same actual ground sets. In the target rank the assertion
\[
 \exists\alpha<j(\kappa)\quad
 b\not\longrightarrow(\omega)^{<\omega}_\alpha
\]
holds, witnessed by \(\alpha=\kappa\), by our assumed failure and \(\kappa<j(\kappa)<b\). By elementarity and (4), there is an actual \(\alpha<\kappa\) with
\[
 b\not\longrightarrow(\omega)^{<\omega}_\alpha .
\]
Choose in \(V\) the \(\triangleleft\)-least coloring \(f:[b]^{<\omega}\to\alpha\) witnessing this failure. All candidate colorings and their codes for the two-variable global order relation are in the two actual ranks, because every rank is bounded by \(b+\omega<\lambda\le\tau\). Accordingly both expanded rank structures compute the same set of candidates and their same least element, using the decoded second part of (2). The parameters \(b,\alpha\) are both fixed by \(j\). Elementarity of the definition of the least bad coloring then gives
\[
 j(f)=f.
\tag{6}
\]
This step uses the global well-order as an actual extra class parameter included in \(A\); it does not rely on finding a parameterfree least bad coloring in \(V\), on well-order computations in an arbitrary inner model, or on choosing a coloring after the forcing.

## 3. Homogeneity of the critical sequence

For completeness we supply the Silver-style critical-sequence argument, since mere invariance under shifting all entries at once would not alone imply homogeneity for arbitrary finite subsets.

In the extension containing \(j\), define \(\kappa_0=\kappa\), \(\kappa_{r+1}=j(\kappa_r)\) for \(r<\omega\). The sequence is strictly increasing and every \(\kappa_r<b\), by (4); hence every argument stays inside the source rank. Each finite subset of this sequence is a ground set of ordinals, although the entire sequence need not be in the ground universe.

We claim that for **every** ground coloring \(F:[b]^{<\omega}\to\alpha\) with \(\alpha<\kappa\) and \(j(F)=F\), the sequence
\[
 I=\{\kappa_r:r<\omega\}
\]
is homogeneous for \(F\). We show by induction on the finite size \(n\) that \(F\) is constant on \([I]^n\), establishing the assertion simultaneously for every such fixed \(F\). Size zero is trivial. For size one, \(j(F)=F\) and the fact that colors below \(\kappa\) are fixed imply \(F(\{\kappa_r\})=F(\{\kappa_{r+1}\})\) for every \(r\).

Suppose the assertion holds for size \(n-1\), \(n\ge2\), and fix any such \(F\). For every \(\xi<\kappa\), the coloring
\[
 F^\xi(u)=F(\{\xi\}\cup u),\qquad u\in[b]^{<\omega},
\]
is a ground set of rank below \(b+\omega\); it is fixed by \(j\), since \(F,b,\alpha,\xi\) are fixed and the defining set operation is absolute to both ranks. If \(t,u\in[I]^{n-1}\), the induction hypothesis applied to \(F^\xi\) gives
\[
 F(\{\xi\}\cup t)=F(\{\xi\}\cup u)\quad(\xi<\kappa).
\]
Thus the ground functions defined on \(\kappa\) by
\[
 g_t(\xi)=F(\{\xi\}\cup t),\qquad g_u(\xi)=F(\{\xi\}\cup u)
\]
are equal. Each belongs to \(V_\lambda\), since its rank is below \(b+\omega\) and its parameters are ground finite sets. Applying \(j\) to the equality, and evaluating at the actual ordinal \(\kappa<j(\kappa)\), gives
\[
 F(\{\kappa\}\cup j[t])
 = j(g_t)(\kappa)
 = j(g_u)(\kappa)
 = F(\{\kappa\}\cup j[u]).
\tag{7}
\]
The identities on the endpoints are the elementarity of the row-function definition; finite-set images are pointwise images. Every \(n\)-element subset of \(I\) with least member \(\kappa\) has the form \(\{\kappa\}\cup j[t]\) as in (7). Thus all such subsets have equal color. Every other \(n\)-element subset is the image under a finite iterate of \(j\) of one with least member \(\kappa\), by shifting its finite tuple of indices down by the index of its first element. These iterates are legitimate because all involved finite subsets still lie below the fixed \(b<\lambda\), and their colors are fixed ordinals below \(\kappa\). This completes the induction.

Taking \(n=2\) explicitly, the base case applied to \(F^\xi\) implies
\(F(\xi,\kappa_i)=F(\xi,\kappa_j)\) for every \(\xi<\kappa\) and every \(i,j\). Equality of these two row functions on \(\kappa\), after applying \(j\) and evaluating at \(\kappa\), gives
\(F(\kappa,\kappa_{i+1})=F(\kappa,\kappa_{j+1})\), and translating indices gives all pairs. Thus the induction covers arbitrary gaps, not only equal-length consecutive subsequences.

In particular it applies to the bad coloring \(f\) from (6). But existence of an order-type-\(\omega\) homogeneous subset for a ground coloring is absolute from any set-forcing extension back to the ground ZFC universe: the set tree of finite strictly increasing homogeneous sequences, ordered by extension, has an infinite branch exactly when such a subset exists. If it had no branch in \(V\), it would have an ordinal rank by well-foundedness and ZFC, and that rank could not admit an infinite decreasing sequence in the extension. This is the classical Silver well-founded-tree argument. Our critical sequence gives a branch in the extension, so the alleged absence of homogeneous subsets in \(V\) is impossible.

This contradiction proves (5).

## 4. Unbounded \(\omega\)-Erdős cardinals

The class of weakly virtually \(A\)-extendible cardinals from (3) is unbounded. For each of the arbitrarily large such \(\kappa\), the ground universe has \(b>\kappa\) with (5).

Wilson, *Weakly remarkable cardinals, Erdős cardinals, and the generic Vopěnka principle*, arXiv:1807.02207v1, pp. 1–2 immediately preceding Theorem 1.4, explicitly records the standard consequence of Schmerl's theorem that if \(\xi\ge2\) is a cardinal and there is a cardinal \(\eta\) such that \(\eta\to(\omega)^{<\omega}_\xi\), the least such cardinal is an \(\omega\)-Erdős cardinal strictly greater than \(\xi\). He states in particular the equivalence
\[
 \text{there is a proper class of \(\omega\)-Erdős cardinals}
 \quad\iff\quad
 \forall\xi\,\exists\eta\ [\,\eta\to(\omega)^{<\omega}_\xi\,].
\]
Here \(\omega\)-Erdős is the regressive-on-club version used in that paper, not the weaker property of merely lying above the first cardinal with the two-color nonregressive partition relation.

Choose a cardinal \(\eta\ge b\). Restricting any coloring on \(\eta\) to \(b\) gives \(\eta\to(\omega)^{<\omega}_\kappa\) by (5). Wilson's recorded consequence now gives an \(\omega\)-Erdős cardinal strictly above each of our unbounded \(\kappa\). This proves (1) in the first-order part of the original GBC universe.

## 5. The exact relative consistency statement

Wilson's Theorem 3.5 explicitly proves
\[
 \operatorname{Con}(T_{\mathrm{class}})
 \;\Longrightarrow\;
 \operatorname{Con}\bigl(
 \mathrm{GBC}+\mathrm{gVP}+\text{Ord is not \(\Delta_2\)-Mahlo}
 \bigr).
\]
This is the *full second-order gVP* over a GBC model of its definable classes, not merely an unrestricted definability scheme asserted without a class model. In Wilson's construction, starting with a proper class of \(\omega\)-Erdős cardinals, pass to \(L\) (the property is downward absolute by Silver's countable homogeneous-set tree argument), and truncate at the first inaccessible limit of \(\omega\)-Erdős cardinals if such a height exists in \(L\). The resulting model with its definable classes satisfies GBC, the full gVP by Wilson's Lemma 3.1, and has a definable class club of limits of \(\omega\)-Erdős cardinals that avoids regular cardinals. Therefore it satisfies Ord not Mahlo. This proves the upper bound for \(T_{\mathrm{full}}\) using entirely prior work. Our implication (1) provides the converse interpretation into \(T_{\mathrm{class}}\). Consequently these two theories have exactly the same consistency strength.

Gitman–Nielsen, Theorem 5.2 (Wilson), state that the existence of a virtually Berkeley cardinal and the existence of an \(\omega\)-Erdős cardinal are equivalent (the least virtually Berkeley cardinal is the least virtually club Berkeley, and virtually club Berkeley is the \(\omega\)-Erdős property). Thus the weaker starting theory in Question 6.2,
\[
 T_{\mathrm{one}}=\mathrm{ZFC}+\text{there exists a virtually Berkeley cardinal},
\]
is equivalent in strength to ZFC with a single \(\omega\)-Erdős cardinal. The theory \(T_{\mathrm{class}}\) proves \(\operatorname{Con}(T_{\mathrm{one}})\): take, for example, the rank universe below the second \(\omega\)-Erdős cardinal. That cardinal is inaccessible, this rank is a set model of ZFC and contains the first such cardinal; its \(\omega\)-Erdős property persists to this rank by the usual boundedness of the partition statement. By Theorem 5.2 that rank model has a virtually Berkeley cardinal.

This is a strict consistency-strength comparison. In particular suppose the stronger theory \(T_{\mathrm{full}}\) is consistent. If ZFC proved the implication \(\operatorname{Con}(T_{\mathrm{one}})\to\operatorname{Con}(T_{\mathrm{full}})\) asked for in Question 6.2, then \(T_{\mathrm{full}}\) would prove its own consistency: it includes ZFC, and by (1) its first-order universe satisfies \(T_{\mathrm{class}}\), which proves \(\operatorname{Con}(T_{\mathrm{one}})\). This contradicts Gödel's second incompleteness theorem for the recursively axiomatized stronger theory. Therefore, assuming consistency of that stronger theory, no such reverse relative-consistency implication is provable in ZFC (nor in a standard weaker base supporting the reductions). We do not assert that the arithmetic implication between two consistency sentences is false as an absolute metamathematical truth if both theories happen to be consistent. The result instead gives their exact relative-strength ordering and rules out the proposed equiconsistency.

## References and priority

* V. Gitman, D. S. Nielsen, *The Virtual Large Cardinal Hierarchy*, [arXiv:2109.06079](https://arxiv.org/abs/2109.06079), [author PDF](https://victoriagitman.github.io/files/VirtualHierarchy.pdf); Definition 5.1, Theorem 5.2, Corollary 5.13 and Question 6.2. The exact question uses GBC and full virtual Vopěnka with Ord not Mahlo, as distinguished from the finite-language variant. We use the paper's Theorem 5.2 for the one-cardinal starting theory and its equivalence to existence of an \(\omega\)-Erdős cardinal.
* V. Gitman, J. D. Hamkins, *A model of the generic Vopěnka principle in which the ordinals are not Mahlo*, Archive for Mathematical Logic 58 (2019), 245–265, [arXiv:1706.00843](https://arxiv.org/abs/1706.00843), Definition 6 and Theorem 7. This provides weak virtual extendibility relative to arbitrary classes, with no stronger moved-critical-point hypothesis.
* T. M. Wilson, *Weakly remarkable cardinals, Erdős cardinals, and the generic Vopěnka principle*, Journal of Symbolic Logic 84 (2019), [arXiv:1807.02207](https://arxiv.org/abs/1807.02207), §1 (partition characterization, explicitly noting Schmerl), Lemma 2.8 (a related fixed-ordinal argument over \(L\)), Lemma 3.1 and Theorem 3.5 (the known upper bound). We credit his proof of \(\omega\)-homogeneity by the Silver argument over \(L\); the proof above explicitly spells out the row-function induction, and uses **both an arbitrary class non-Mahlo witness and a global well-order as one class parameter** to obtain the partition relation in \(V\) itself.
* J. H. Silver, *A large cardinal in the constructible universe*, Fundamenta Mathematicae 69 (1970), 93–100, §1–2, DOI [10.4064/fm-69-1-93-100](https://doi.org/10.4064/fm-69-1-93-100).

Public web/arXiv searches for Question 6.2 and closely matching Mahlo/virtual-Vopěnka/ω-Erdős claims found the original question, Gitman–Hamkins and Wilson's known \(\Delta_2\)-Mahlo result, but no located resolution of the full arbitrary-class lower bound. Current repository commit searches for not Mahlo, Erdős, GBC gVP, virtual Vopěnka, and 6.2 (unrelated entries) showed no matching work. Direct Hexagon search was not exhaustive, so priority is provisional. Status: AI-assisted paper-proof candidate internally checked against the cited primary sources; pending independent human review. Not Lean-verified or peer-reviewed.