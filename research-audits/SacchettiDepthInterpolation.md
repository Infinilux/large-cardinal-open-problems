# The exact depth partition for interpolation in Sacchetti’s logics

**Status:** Complete paper proof, pending independent review.

**Scope.** Borja Sierra Miranda and Thomas Studer, [*Proof Theory and Interpolation for Sacchetti’s Logics*, arXiv:2607.06359v1](https://arxiv.org/abs/2607.06359), [Conclusion and future work, PDF p. 28](https://arxiv.org/pdf/2607.06359v1#page=28), propose including the depths of variable occurrences in the common interpolation vocabulary. They do not state a formal choice of precision. We determine all equivalence relations on depths that work, both for Craig–Lyndon interpolation and for its uniform version with vocabulary inherited from the input. Exact nonnegative integer depths do not work. The finest successful partition distinguishes depth zero and distinguishes each positive residue modulo \(n\).

This is a paper proof for independent review. It takes the ordinary uniform Lyndon interpolation theorem in [§5, Theorem 5.1](https://arxiv.org/html/2607.06359v1#S5) as prior work rather than reproving it.

## 1. Statement

Fix \(n\geq 1\). The normal modal logic \(\mathsf{wGL}_n\) extends \(\mathsf K\) by the scheme
\[
 \Box(\Box^n A\to A)\to\Box A .
\]
For \(n=1\), this is \(\mathsf{GL}\). The depth of an occurrence counts the surrounding modal operators. Let \(\sim\) be an equivalence relation on \(\mathbb N=\{0,1,\ldots\}\). Let \(\operatorname{voc}^{\pm}_{\sim}(A)\) contain \((p,[d]_\sim)\) iff \(p\) has an occurrence of the indicated polarity at depth \(d\) in \(A\).

The **uniform depth–Lyndon property** here means that for each formula \(A\) and allowed signed depth vocabularies \(V_+,V_-\), there exists a formula \(I\) with
\[
 \operatorname{voc}^{\pm}_{\sim}(I)
 \ \subseteq\ V_{\pm}\cap\operatorname{voc}^{\pm}_{\sim}(A),
 \qquad
 \mathsf{wGL}_n\vdash A\to I,
\]
such that for every formula \(B\) satisfying \(\operatorname{voc}^{\pm}_{\sim}(B)\subseteq V_\pm\), if \(\mathsf{wGL}_n\vdash A\to B\), then \(\mathsf{wGL}_n\vdash I\to B\). The two-formula **depth–Lyndon property** requires that whenever \(\mathsf{wGL}_n\vdash A\to B\), an interpolant uses only the intersection of their two signed depth vocabularies and satisfies both implications.

**Theorem.** The following are equivalent:

1. \(\mathsf{wGL}_n\) has the uniform depth–Lyndon property for \(\sim\).
2. \(\mathsf{wGL}_n\) has the two-formula depth–Lyndon property for \(\sim\).
3. \(d\sim d+n\) for every \(d\geq1\).

The finest successful partition is
\[
 \{0\},\qquad \{j+kn:k\in\mathbb N\}\quad(1\leq j\leq n).
\]
Thus ordinary congruence modulo \(m\geq1\) works exactly for \(m\mid n\); a literal depth-by-depth common-vocabulary requirement fails for every \(n\). The negative result already holds if one omits polarity from the two-formula property.

## 2. A syntax translation and its retraction

Use \(n+1\) states \(Q=\{0,1,\ldots,n\}\) and the next-state map \(a\) given by \(a(s)=s+1\) for \(s<n\), and \(a(n)=1\). Then
\[
 a^{n+1}(s)=a(s)\quad(s\in Q).
 \tag{1}
\]
The equality \(a^d(0)=a^e(0)\) gives exactly the displayed finest partition. Make a distinct atom \(p_t\) for every native atom \(p\) and \(t\in Q\). These tagged atoms form another countably infinite propositional alphabet; no extension of the logic is involved.

Define a family \(T_s\) of translations from native to tagged formulas and a family \(D_s\) in the reverse direction. They commute with truth constants and Boolean connectives. Their remaining clauses are
\[
\begin{split}
 T_s(p)&=p_s, &T_s(\Box F)&=\Box T_{a(s)}(F),\\
 D_s(p_t)&=\begin{cases}p&t=s,\\ \bot&t\ne s,\end{cases}
 &D_s(\Box F)&=\Box D_{a(s)}(F).
\end{split}
\]
In particular \(D_s T_s(F)=F\) by structural induction. Both procedures preserve polarity at every retained occurrence.

**Proof preservation.** For either family, denoted \(X_s\), if an input formula is a theorem, its image is a theorem at every starting state. Work with propositional tautology schemata, all instances of distribution and the displayed \(\mathsf{wGL}_n\) scheme, and modus ponens and necessitation. This is the usual presentation with fully instantiated axiom schemata; a separate uniform substitution inference is not needed. Propositional substitution instances remain instances because the Boolean shell is unchanged and each occurrence of a schematic argument in that shell is translated at the same state. Distribution is an instance with \(X_{a(s)}\) applied to both arguments. By (1), the other modal axiom takes the form
\[
 \Box\big(\Box^n X_{a(s)}(F)\to X_{a(s)}(F)\big)
 \ \to\ \Box X_{a(s)}(F),
\]
another instance of the same scheme. Modus ponens is preserved at each state separately. In a necessitation step, use the induction hypothesis on the premise at \(a(s)\), then necessitate. This proves preservation simultaneously for all states, without an assumption about finite frame completeness for \(\mathsf{wGL}_n\).

## 3. The uniform construction

We use ordinary uniform Lyndon interpolation in the following form: the interpolant of \(F\) over ordinary signed allowed sets \(W_\pm\) may be taken to use only \(W_\pm\cap\operatorname{voc}^{\pm}(F)\), while it remains strongest for **every** consequence whose signed variables are in \(W_\pm\). Indeed, take an ordinary uniform Lyndon interpolant J₁ of F over W±, using the cited Theorem 5.1. Apply ordinary Craig–Lyndon interpolation for wGLₙ (Iwata, recalled in the source’s Introduction) to F → J₁ to obtain J₂. Its signed vocabulary lies in the signed vocabulary of F intersected with that of J₁, hence also with W±. Since J₂ → J₁, it inherits every allowed consequence of J₁.

Assume (3). For \(s\in Q\) take \(d_s=s\); then \(a^{d_s}(0)=s\). If \(a^d(0)=s\), we have \(d\sim d_s\) by (3). For each of the signs, put
\[
 W_\pm=\{p_s:(p,[d_s]_\sim)\in V_\pm\}.
\]
Apply the ordinary theorem to \(T_0(A)\) over \(W_\pm\), in its input-intersection form. Write \(J\) for that ordinary interpolant and set \(I=D_0(J)\).

Proof preservation and the retraction give \(A\to I\). A signed occurrence of \(p\) in \(I\) at depth \(d\) comes from a same-signed \(p_s\) in \(J\), with \(s=a^d(0)\), since all other tagged occurrences were replaced by \(\bot\). It satisfies the allowed condition because \(p_s\in W_\pm\). It satisfies the input condition because \(p_s\) occurs with that sign in \(T_0(A)\), which means \(p\) occurs with that sign in \(A\) at a depth \(e\) with \(a^e(0)=s\). In particular \(d\sim e\). These claims are about occurrences of the resulting formula; replacing nonmatching atoms by a constant never inserts a new occurrence of an original atom.

If \(A\to B\) is provable and \(B\) uses only the specified allowed vocabulary, then \(T_0(A)\to T_0(B)\) is provable and \(T_0(B)\) uses only \(W_\pm\). Therefore \(J\to T_0(B)\) is provable. Apply \(D_0\) to prove \(I\to B\). This establishes (1), including the quantification over all consequences, even those with new native atoms. Taking \(V_\pm=\operatorname{voc}^{\pm}_{\sim}(B)\) proves (2).

## 4. Sharpness

The quoted Sacchetti consequence \(\Box F\to\Box^{n+1}F\) appears immediately after the definition in the source’s [§2.1](https://arxiv.org/html/2607.06359v1#S2.SS1). By substituting \(F=\Box^{d-1}p\), for each \(d\geq1\) we have
\[
 \mathsf{wGL}_n\vdash \Box^d p\to\Box^{d+n}p.
\]
If \(d\not\sim d+n\), the two depth vocabularies are disjoint, so any interpolant would be variable-free. Consider the same frame for two valuations: the strict order on \(0,\ldots,d+n\), pointed at 0. This is a sound frame for \(\mathsf{wGL}_n\). To verify the only non-\(\mathsf K\) scheme directly, if \(\Box F\) is false at \(x\), take the last \(F\)-false successor \(y\) in the chain. All later points satisfy \(F\), so \(y\models\Box^n F\) and \(y\not\models F\). This falsifies \(\Box(\Box^n F\to F)\) at \(x\).

With \(p\) true everywhere, \(\Box^d p\) is true at 0, which forces the putative interpolant there. Its variable-free truth does not change when \(p\) is made false everywhere. But with the latter valuation \(\Box^{d+n}p\) is false at 0, as witnessed by the full strict path of length \(d+n\). This contradicts the other interpolant implication. Thus (2) forces (3).

## Provenance and scope

The source’s §2.2 already uses residues of modal depth to control fixed points, and §5 supplies the ordinary uniform theorem used here. The two-formula depth-zero/positive distinction is already present in [Shamkanov, Theorem 4.1 (GL)](https://arxiv.org/pdf/1401.4002#page=8) and [Yuya Okawa’s dissertation, Theorem 12.7 (Sacchetti logics with \(n\geq2\))](https://da.lib.kobe-u.ac.jp/da/kernel/D1007785/D1007785.pdf#page=57), using marked literals. See also [Kurahashi–Okawa, NDJFL 2022](https://doi.org/10.1215/00294527-2022-0003) for depth-sensitive fixed points. The present advance is the uniform strengthening, with all the positive residues distinguished simultaneously, plus the exact maximality of this depth information. For \(n=1\) the finest partition is exactly the earlier two-formula depth-zero/positive partition; no novelty is claimed for that two-formula special case. In the two-formula property, the common-occurrence restriction is essential to the stated negative conclusion. We make no assertion about a weaker uniform notion that allows arbitrary output occurrences absent from the input’s depth vocabulary.
