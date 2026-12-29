# Small embeddings with a captured seed system: a characterization of strong cardinals

**Status:** candidate complete paper proof in ZFC, not Lean-verified or externally submitted. The contribution is a literal small-embedding condition with a materialized family of finite-support traces and an external seed-predecessor test. No extender is assumed to witness strongness; the corresponding strong ultrapower is constructed below.

## 1. Source and exact result

P. Holy, P. Lücke and A. Njegomir, *Small embedding characterizations for large cardinals*, Ann. Pure Appl. Logic **170** (2019), 251–271, DOI [10.1016/j.apal.2018.10.002](https://doi.org/10.1016/j.apal.2018.10.002), [authors' revised manuscript, p.21](https://www.math.uni-hamburg.de/personen/luecke/publications/small_emb.pdf#page=21), Question 8.2, asks for a small-embedding characterization of strong cardinals. Definition 1.1 calls \(k:M\to H(\theta)\) a small embedding for \(\kappa\) when it is an elementary embedding of the pure membership structures, \(M\in H(\theta)\) is transitive, and \(k(\operatorname{crit}k)=\kappa\). We give such a characterization, keeping the target \(H(\theta)\) and its ordinary meaning. This is the revised journal-manuscript numbering, not the older organization of arXiv:1708.06103v1.

The general method is related to their Corollary 6.2 for measurability and Lemma 6.1 for supercompactness (trace capture) but uses a system of separate finite seeds rather than a measure with a single seed. Standard \((\kappa,Y)\)-extenders, indexed by a transitive set \(Y\), are discussed in Kanamori [*The Higher Infinite*, 2nd ed., §26, especially Exercise 26.7 and the paragraph following it](https://doi.org/10.1007/978-3-540-88867-3). We give the construction of the needed ultrapower and its rank-capture proof explicitly; no prior theorem on small embeddings for strong cardinals is assumed.

Recall that \(\kappa\) is strong when for every ordinal \(\lambda\) there is an elementary embedding \(J:V\to N\), \(N\) a transitive inner model, \(\operatorname{crit}J=\kappa\), \(J(\kappa)>\lambda\), and \(V_\lambda\subseteq N\). As usual this large-cardinal assertion can be formulated by set extenders, and in the forward proof we take a definable (set-extender ultrapower) witnessing class map of sufficient strength. This is the ordinary strongness notion, not strong compactness or supercompactness.

**Theorem.** For an uncountable cardinal \(\kappa\), the following are equivalent:

1. \(\kappa\) is strong.
2. For every ordinal \(\lambda\ge\kappa+2\) and every regular cardinal \(\theta>|V_\lambda|\), the following small-embedding data exist.
3. For arbitrarily large ordinals \(\lambda\ge\kappa+2\), there is at least one regular cardinal \(\theta>|V_\lambda|\) for which the same data exist.

Here are the data, expressed entirely in terms of a small map and its evaluations in the actual target.

* There is a small embedding \(k:M\to H(\theta)\) for \(\kappa\), with \(\gamma=\operatorname{crit}k\), and some ordinal \(\bar\lambda\in M\) with \(k(\bar\lambda)=\lambda\). Put \(B=(V_\gamma)^M\), \(Y=(V_{\bar\lambda})^M\). These are sets in \(M\): \(H(\theta)\) correctly has \(V_\kappa,V_\lambda\) as sets, so elementarity gives their internal preimages. Thus \(k(B)=V_\kappa\), \(k(Y)=V_\lambda\). Both \(B,Y\) are externally transitive, and \(B\subseteq Y\).
* There is an external injection \(\sigma:Y\to V_\kappa\) preserving and reflecting membership, i.e. \(c\in a\) iff \(\sigma(c)\in\sigma(a)\) for all \(c,a\in Y\), with \(\sigma\restriction B=\mathrm{id}_B\). This is a seed-label map; it is not asserted to lie in \(M\) or to be \(k\restriction Y\).
* For a finite set of seed labels \(b\subseteq Y\), let \(D_b=(B^b)^M\), the set of assignments of a member of \(B\) to each label in \(b\). In fact all finite such assignments are in \(M\). Since \(k(b)=k``b\) for finite \(b\), define the actual seed assignment
  \[
  \sigma_b:k(b)\longrightarrow V_\kappa,\qquad \sigma_b(k(c))=\sigma(c)\quad(c\in b).
  \]
  This belongs to \(k(D_b)\). Form the trace family by evaluation,
  \[
  E_b=\{A\in(\mathcal P(D_b))^M:\sigma_b\in k(A)\},\qquad
  E=\langle E_b:b\in[Y]^{<\omega}\rangle .
  \tag{1}
  \]
  Require \(E\in M\). The entire labeled family is materialized in the domain, not just individual component traces. Nothing is assumed about these traces being a strong extender, complete in V, or giving well-founded class ultrapowers.
* **Seed-predecessor capture:** for every \(a\in Y\), finite \(b\subseteq Y\), and function \(f:D_b\to B\) in \(M\),
  \[
    k(f)(\sigma_b)\in\sigma(a)\quad\Longrightarrow\quad
    \exists c\in a\; k(f)(\sigma_b)=\sigma(c).
  \tag{2}
  \]
  It is an external test only on the actual values of the small embedding at the specified seeds. The restricted range \(B\), rather than every function into \(M\), is part of the condition. We will justify that this is enough for *all* predecessors in the class ultrapower.

This formulation is non-vacuous in the sense of the source's footnote 2. It does not require that the domain think its critical point is strong, or think that (1) is a strongness extender. The conditions instead require concrete agreement of the small map's finite evaluations, materialization of the resulting traces, and a seed-local no-extra-predecessors test. All completeness, coherence and actual rank capture follow. For clarity we include each of those steps.

Regularity of \(\theta\) is used only for the reverse implication's internal set operations; its forward implication in fact works for arbitrary cardinals above \(|V_\lambda|\). Thus the condition is cofinal in the very same target structures used by the source. Taking arbitrarily large \(\lambda\) suffices for ordinary strongness with its strict image inequality, as will be explicit below.

## 2. Forward implication: a large map yields the small data by reflection

Suppose \(\kappa\) is strong. Fix \(\lambda\ge\kappa+2\) and \(\theta>|V_\lambda|\). Choose a strongness embedding \(J:V\to N\), with critical point \(\kappa\),

\[
V_{\theta+\omega}\subseteq N,\qquad J(\kappa)>\theta+\omega.
\tag{3}
\]

Take the witness to be obtained from a set extender, so its set restrictions and all the sets defined below by bounded-domain applications of \(J\) are legitimate sets in V. Strongness provides such a witness of any required higher rank, by its standard extender formulation (Kanamori §26).

Let \(B_0=V_\kappa\), \(Y_0=V_\lambda\). For each finite \(b_0\subseteq Y_0\) define \(D^0_{b_0}=B_0^{b_0}\), a set of assignments. In \(N\) there is the seed assignment

\[
r_{b_0}:J(b_0)\longrightarrow V_{J(\kappa)}^N,\qquad r_{b_0}(J(c))=c\quad(c\in b_0).
\]

It is a finite function in \(N\), because \(b_0\subseteq Y_0\subseteq N\) and \(J(b_0)=J``b_0\), with each value below rank \(J(\kappa)\) by (3). Let the ground trace family be

\[
E^0_{b_0}=\{A\subseteq D^0_{b_0}:r_{b_0}\in J(A)\},\qquad E^0=\langle E^0_{b_0}:b_0\in[Y_0]^{<\omega}\rangle.
\]

We need it as a parameter, not as an assumed strongness conclusion. Notice that all parameters \(\kappa,\lambda,B_0,Y_0,E^0\) are in \(H(\theta)\). In fact each finite assignment domain has cardinality at most \(|B_0|+\aleph_0\), and the union of the hereditary supports of all the labels is contained in \(V_\lambda\). There are \(|Y_0|\) finite supports, and the collection of subsets of any domain has size at most \(2^{|B_0|}\le |Y_0|\), since \(\lambda\ge\kappa+2\). The transitive closure of the whole family therefore has size at most \(|Y_0|<\theta\). The same arithmetic ensures that every set of assignments, every finite-support subset of it, and their power sets as used below are in \(H(\theta)\).

Next define a total binary function on the set \(H(\theta)\) (an external expansion symbol, not required to be an element of \(H(\theta)\)) by

\[
F(f_0,b_0)=
\begin{cases}
J(f_0)(r_{b_0}) & \text{if } b_0\in[Y_0]^{<\omega},\ f_0:D^0_{b_0}\to B_0,\text{ and the value belongs to }Y_0,\\
\varnothing & \text{otherwise.}
\end{cases}
\tag{4}
\]

This is a set function by Replacement on the set of arguments, using the chosen definable \(J\). It has values in \(H(\theta)\). We include it to ensure closure under precisely the evaluations relevant to (2); it does not add a large-cardinal witness to the language of the final small map.

By downward Löwenheim–Skolem in the expanded set structure \((H(\theta),\in,F)\), choose an \(X\) of size \(\kappa\) elementary in it, containing \(\kappa,\lambda,B_0,Y_0,E^0\) as elements and containing every member of \(V_\kappa\) and every ordinal \(\le\kappa\). This is possible because strong cardinals are inaccessible, so \(|V_\kappa|=\kappa\). Let \(\pi:X\to M\) collapse the membership reduct of \(X\) and fix a bijection \(e:\kappa\to X\). The inverse collapse \(\pi^{-1}:M\to H(\theta)^V\) is elementary. It fixes \(V_\kappa\) pointwise (that entire transitive set is contained in \(X\)) and fixes the ordinal \(\kappa\). In particular,

\[
B=(V_\kappa)^M=\pi(B_0)=B_0,\qquad \bar\lambda=\pi(\lambda)>\kappa,\qquad Y=(V_{\bar\lambda})^M=\pi(Y_0).
\]

The sets \(X,M,\pi,e\) and the restriction \(\pi^{-1}\restriction Y\) all have rank less than \(\theta+\omega\). For instance \(X\subseteq H(\theta)\subseteq V_\theta\), its collapse is transitive of size \(\kappa\), and the graphs use only finite set-theoretic pairing above these ranks. By (3) these objects belong to \(N\).

Work now in \(N\). The map

\[
k'=J\circ\pi^{-1}:M\longrightarrow H(J(\theta))^N
\tag{5}
\]

is a set in \(N\). This assertion is important: strongness does not assert closure of \(N\) under arbitrary \(\lambda\)-sequences. Instead the map is reconstructed in \(N\) from \(\pi,e,J(e)\restriction\kappa\), via \(k'(\pi(e(\xi)))=J(e)(\xi)\) for \(\xi<\kappa\). Both \(\pi,e\in N\), \(J(e)\in N\), and \(J(\xi)=\xi\) for \(\xi<\kappa\), so this is exactly (5) and Replacement in \(N\) supplies its graph. The composition is elementary, since \(J(H(\theta)^V)=H(J(\theta))^N\) and formulas can be relativized to the set structures. This set-elementarity is absolute to \(N\). Its critical point is \(\kappa\), and \(k'(\kappa)=J(\kappa)\), since \(\pi^{-1}\) fixes all ordinals at most \(\kappa\). Also \(M\in H(J(\theta))^N\): it is transitive of size \(\kappa\) in \(N\), witnessed by \(\pi\circ e\). Thus (5) is literally a small embedding in \(N\) for \(J(\kappa)\), with \(k'(\bar\lambda)=J(\lambda)\).

Take \(\sigma'=\pi^{-1}\restriction Y\) in \(N\). Its range is \(X\cap V_\lambda\subset V_{J(\kappa)}^N\). It is an injection preserving and reflecting membership, and fixes \(B=V_\kappa\). For each finite \(b\subseteq Y\), writing \(b_0=\pi^{-1}(b)\), its seed assignment at \(k'(b)=J(b_0)\) is precisely \(r_{b_0}\). If \(A\in M\cap\mathcal P(D_b)\), write \(A_0=\pi^{-1}(A)\). Then

\[
\sigma'_b\in k'(A)\quad\Longleftrightarrow\quad r_{b_0}\in J(A_0)
\quad\Longleftrightarrow\quad A_0\in E^0_{b_0}
\quad\Longleftrightarrow\quad A\in(\pi(E^0))_b.
\]

The last equivalence is the elementary collapse of the labeled set function \(E^0\), not a claim that the collapse takes arbitrary subsets outside \(X\). All finite supports in the domain are represented by finite supports in \(X\). Hence the full trace family computed by (1) for these data is \(\pi(E^0)\in M\).

For predecessor capture, let \(a,b,f\) satisfy the premises of (2) for \(k',\sigma'\). Set \(a_0=\pi^{-1}(a)\), \(f_0=\pi^{-1}(f)\), \(b_0=\pi^{-1}(b)\); these are in \(X\). If \(k'(f)(\sigma'_b)=J(f_0)(r_{b_0})\in\sigma'(a)=a_0\), its value is in the transitive set \(Y_0\). By (4) and closure of \(X\) under the added function, this same value belongs to \(X\cap Y_0\). Its preimage under \(\pi\) is a member \(c\in a\), and \(k'(f)(\sigma'_b)=\sigma'(c)\). This establishes (2). All these conditions are also true in \(N\), since their domain sets, embeddings, seed assignments and traces are set objects in the transitive model \(N\); every quantifier in their evaluations ranges over the indicated sets. In particular no assertion that (4) itself, or an arbitrarily long image sequence, belongs to \(N\) is necessary.

We have therefore proved in \(N\) the set-theoretic assertion of the displayed small-embedding conditions with parameters \(J(\kappa),J(\lambda),J(\theta)\). It is first-order, using set satisfaction for the elementary map and the formulas (1) and (2), and the internal rank sets of its domain. By elementarity of \(J\), the analogous assertion with parameters \(\kappa,\lambda,\theta\) holds in V. This proves 1 implies 2, and 2 trivially implies 3.

## 3. What the captured traces imply internally

Assume the small data for a pair \(\lambda,\theta\) as in 3, with \(\theta\) regular. Then \(M\models\mathrm{ZFC}^-\). We first derive facts about the family \(E\) that are true **in \(M\)**.

### 3.1. Component measures and coherence

For each finite \(b\subseteq Y\), since \(\sigma_b\in k(D_b)\), the elementary map rules for complement and intersection show that the set (1) is a proper ultrafilter on the domain \(D_b\) as interpreted in \(M\). All such internally computed subsets exist as sets: \(H(\theta)\) correctly contains the appropriate power sets of finite domains using \(V_\kappa\) and finite labels in \(V_\lambda\), as follows from the size bound above; these statements reflect to \(M\). For any \(M\)-sequence \(\langle A_\xi:\xi<\mu\rangle\) of its members with \(\mu<\gamma\), the map \(k\) fixes \(\mu\) and all its indices, so \(\sigma_b\in k(A_\xi)\) for all \(\xi\) gives \(\sigma_b\in k(\bigcap_{\xi<\mu}A_\xi)\). Thus the component is \(\gamma\)-complete in \(M\).

If \(b\subseteq d\) are finite supports, the projection \(p_{db}:D_d\to D_b\) is restriction of assignments. Its image under \(k\) restricts from \(k(d)\) to \(k(b)\) and sends \(\sigma_d\) to \(\sigma_b\). Consequently for all \(A\in(\mathcal P(D_b))^M\),

\[
A\in E_b\quad\Longleftrightarrow\quad p_{db}^{-1}[A]\in E_d.
\tag{6}
\]

This is exactly projection coherence, derived rather than assumed. Empty supports cause no exception: the corresponding domain is the singleton empty assignment, and its proper filter is the principal singleton ultrafilter.

### 3.2. Completeness across supports

There is also an internally true coherent-assignment property, stronger than componentwise countable completeness. Let \(\langle(b_n,A_n):n<\omega\rangle\in M\) be any sequence with \(b_n\subseteq Y\) finite and \(A_n\in E_{b_n}\); put \(d=\bigcup_n b_n\) in \(M\). Since \(k\) fixes \(\omega\), and each \(b_n\) is finite,

\[
k(d)=\bigcup_n k(b_n)=\{k(c):c\in d\}.
\]

In the target, define the assignment \(h:k(d)\to V_\kappa\) by \(h(k(c))=\sigma(c)\) for \(c\in d\). It is a countable function with hereditary size at most \(|V_\lambda|\): every label \(k(c)\in V_\lambda\) and every assigned value is in \(V_\kappa\). Thus \(h\in H(\theta)\). Its restriction to \(k(b_n)\) is \(\sigma_{b_n}\in k(A_n)\) for each \(n\). Elementarity of \(k\) now says that **in \(M\)** there is an assignment \(h_0:d\to B\) with \(h_0\restriction b_n\in A_n\) for all \(n\). The same proof works for any \(M\)-sequence of length \(\mu<\gamma\): the indices are fixed and the target assignment still has hereditary size at most \(|V_\lambda|\). We only need the countable case across supports.

This derivation is the reason that the entire trace family being in \(M\) matters. We do not infer that arbitrary external sequences of these small-domain measures already satisfy \(M\)'s internal completeness property; after transfer to the full relevant rank in \(H(\theta)\), they will.

### 3.3. Seed membership and predecessor formulas not involving an ultrapower

For each \(a\in Y\) let \(p_a:D_{\{a\}}\to B\) be the coordinate function \(p_a(r)=r(a)\). Such functions are in \(M\). The following two statements about \(E\) are now true in \(M\). We formulate them using only set operations, so there is no hidden first-order or well-foundedness conclusion about an ultrapower in the premises.

First, for all \(c,a\in Y\), seed membership is encoded exactly by

\[
c\in a\quad\Longleftrightarrow\quad
\{r\in D_{\{a,c\}}:r(c)\in r(a)\}\in E_{\{a,c\}}.
\tag{7}
\]

To see this, the right side means precisely \(\sigma(c)\in\sigma(a)\) by (1), which is equivalent to the left side by the requirement on \(\sigma\). In exactly the same way, the measure of the equality relation of the two seed coordinates is one iff \(c=a\), since \(\sigma\) is injective.

Second, if \(a\in Y\), \(b\subseteq Y\) is finite and \(f:D_b\to B\) belongs to \(M\), the formula

\[
\{r\in D_{b\cup\{a\}}: f(r\restriction b)\in r(a)\}\in E_{b\cup\{a\}}
\quad\Longrightarrow\quad
\exists c\in a\;
\{r\in D_{b\cup\{c\}}: f(r\restriction b)=r(c)\}\in E_{b\cup\{c\}}
\tag{8}
\]

holds. Indeed by (1) its hypothesis is precisely the left side of (2), and its conclusion is the right side of (2), read through the new assignment function. These membership/equality subsets of finite assignment domains exist in \(M\) by Separation. Both (7) and (8) are first-order assertions about the set parameters \(B,Y,E\); the required quantifiers range over the internal rank sets and the relevant set functions. Their interpretations in transitive \(M\) match the displayed evaluations on its actual sets. This is the only rank-capture property that will need to be transferred.

## 4. Transfer to the actual universe at the full rank

Let \(\widehat E=k(E)\), \(\widehat B=k(B)=V_\kappa\), and \(\widehat Y=k(Y)=V_\lambda\). By elementarity, \(H(\theta)\) sees all the facts in Section 3 for these parameters, with \(\gamma\) replaced by \(\kappa\). They are also true externally in V, as we verify in each case.

* The indexing set consists of **all** finite subsets of \(V_\lambda\), since this rank set is an element of \(H(\theta)\). For a finite \(b\subseteq V_\lambda\), the actual set \(\widehat D_b=V_\kappa^b\) and its actual power set have hereditary size at most \(|V_\lambda|\); this was the point of \(\lambda\ge\kappa+2\). Therefore the internal finite domains and their subsets are the actual ones. Components of \(\widehat E\) are actual ultrafilters on these domains and (6) is actual coherence.
* Every sequence of length less than \(\kappa\) of constraints \((b_\xi,A_\xi)\), with finite supports in \(V_\lambda\) and subsets of the relevant finite domains, also has hereditary size at most \(|V_\lambda|\). Hence it belongs to \(H(\theta)\). The actual component measures are \(\kappa\)-complete. In particular the transferred coherent-assignment property of Section 3.2 is true for every V-countable list of such constraints. The coherent assignment supplied in \(H(\theta)\) is also an actual one.
* The sets in (7), and the equality versions, are the actual Boolean combinations of seed-coordinate conditions. For (8), every function \(f:\widehat D_b\to V_\kappa\) in V has hereditary size at most \(|V_\lambda|\): its domain is finite assignments from a finite set of labels, its range lies in \(V_\kappa\), and all labels belong to \(V_\lambda\). Thus it belongs to \(H(\theta)\). The formulas (7) and (8), after transfer, are true for **all such functions in V**, with the obvious interpretation of the hats. We have not asserted that \(H(\theta)\) captures every function into the entire universe. Section 5 will reduce the relevant functions to this bounded range.

No circular assumption that \(\widehat E\) is a strong extender enters this transfer. It gives actual coherent ultrafilters, coherent countable assignments, and the two explicit seed formulas. We now build the strong embedding from those facts.

## 5. The associated class ultrapower and rank capture

For brevity write \(D_b=V_\kappa^b\) and \(U_b=\widehat E_b\) in this section, for every finite \(b\subseteq V_\lambda\). Form the class of finite-support representatives \((b,f)\) where \(f:D_b\to V\) is an arbitrary set function. Declare equivalence and membership by

\[
\begin{aligned}
(b,f)\equiv(d,g)
&\iff \{r\in D_{b\cup d}: f(r\restriction b)=g(r\restriction d)\}\in U_{b\cup d},\\
[(b,f)]\in_E[(d,g)]
&\iff \{r\in D_{b\cup d}:f(r\restriction b)\in g(r\restriction d)\}\in U_{b\cup d}.
\end{aligned}
\tag{9}
\]

Use the usual Scott-class coding by representatives of least rank if needed, so the quotient elements are sets and the structure is a definable class. Projection coherence (6) and finite intersection in each component prove equivalence and well-definedness: move all finitely many involved supports to their finite union, where the deciding statements hold simultaneously on a measure-one set. Łoś's theorem follows by the standard induction on formulas applied at the finite union of the parameter supports. Boolean operations use the proper ultrafilter there, and for an existential witness on a measure-one subset of this set domain, Choice in V selects a set function of witnesses on that finite union of supports. The quotient consequently satisfies Extensionality and contains the elementary image of V by constant functions on the empty support.

**Well-foundedness.** Any descending membership sequence in (9) would have representatives \((b_n,f_n)\), chosen by countable choice from the Scott codes. For each \(n\), the membership assertion supplies a set

\[
A_n=\{r\in D_{b_n\cup b_{n+1}}:f_{n+1}(r\restriction b_{n+1})\in f_n(r\restriction b_n)\}\in U_{b_n\cup b_{n+1}}.
\]

The actual coherent-assignment property proved in Section 4 gives one assignment \(h\) on the countable union of these supports with all the displayed constraints true simultaneously at its restrictions. The sets \(f_n(h\restriction b_n)\) would form a descending membership sequence in V, contradicting Foundation. Thus there is no V-countable descending chain.

**Set-likeness.** Fix \([(d,g)]\). Any predecessor \([(b,f)]\) can change its representative to a function whose values all lie in the set \(\bigcup\operatorname{ran}(g)\cup\{\varnothing\}\). In fact on the measure-one subset of assignments to \(b\cup d\) witnessing membership, \(f(r\restriction b)\) already belongs to \(\bigcup\operatorname{ran}(g)\). Its projection gives that the set of appropriate assignments to \(b\) is in \(U_b\), by coherence and upward closure. Changing the other values to \(\varnothing\) preserves its equivalence class. There are only a set of finite supports \(b\subseteq V_\lambda\) and a set of functions to this fixed value set for each, so each quotient element has a set of predecessors. The structure is setlike. Its transitive predecessor closures (formed by countably many successive predecessor operations) are sets and, by the previous paragraph and Choice, well-founded. The extensional well-founded class therefore admits the usual coherent Mostowski collapse to a transitive class \(N_E\). Denote by \(i:V\to N_E\) the constant-function elementary embedding after collapse. Its target contains all ordinals, since \(i\) is increasing on ordinals, so it is an inner model of ZFC.

**Small ordinals are fixed.** If \(\alpha<\kappa\) and \([(b,f)]\in_E i(\alpha)\) in the quotient, then on a measure-one set the values of \(f\) are ordinals below \(\alpha\). The individual component \(U_b\) is \(\kappa\)-complete, hence one of the fewer than \(\kappa\) many fibers of \(f\) on those ordinals belongs to \(U_b\). Thus the predecessor is equivalent to a constant \(\beta<\alpha\). Inducting on \(\alpha<\kappa\) shows that the collapse of its constant representative is precisely \(\alpha\), that is, \(i(\alpha)=\alpha\).

**Actual seed rank capture.** For \(a\in V_\lambda\), let \(z_a=[(\{a\},p_a)]\) denote the canonical seed representative, with \(p_a(r)=r(a)\in V_\kappa\). By the transferred (7), for all \(c,a\in V_\lambda\),

\[
z_c\in_E z_a\quad\Longleftrightarrow\quad c\in a,
\]

and seed equality is exactly label equality by the transferred equality rule.

There cannot be any other predecessors of \(z_a\). Indeed, suppose \([(b,f)]\in_E z_a\), with \(f\) arbitrary. On the component-measure-one assignments to \(b\cup\{a\}\) witnessing this assertion in (9), the value \(f(r\restriction b)\) belongs to \(r(a)\in V_\kappa\), so it belongs to the transitive set \(V_\kappa\). By projection coherence,

\[
\{x\in D_b:f(x)\in V_\kappa\}\in U_b.
\]

Replace \(f\) by \(f^*:D_b\to V_\kappa\) agreeing on this set and taking the value \(\varnothing\) elsewhere. The representative stays equivalent. This **bounded-range** function is now one of the actual functions captured by \(H(\theta)\), as verified in Section 4, so the transferred (8) gives \(c\in a\) with \([(b,f^*)]=z_c\). It follows that the full predecessor set of \(z_a\) in the well-founded ultrapower is exactly \(\{z_c:c\in a\}\). Induction on the actual rank of \(a\) now shows that the Mostowski collapse sends \(z_a\) to \(a\) itself.

Consequently \(V_\lambda\subseteq N_E\). Furthermore every \(z_a\) is a member of the constant image of \(V_\kappa\), because \(p_a\) always takes a value in \(V_\kappa\). After collapse, this means

\[
V_\lambda\subseteq i(V_\kappa)=V_{i(\kappa)}^{N_E}.
\]

Every ordinal less than \(\lambda\) is therefore below \(i(\kappa)\), so \(i(\kappa)\ge\lambda>\kappa\). The earlier fixed-ordinal proof yields \(\operatorname{crit}i=\kappa\). Notice the precise inequality: we have not asserted \(i(\kappa)>\lambda\) from the \(V_\lambda\)-seed system alone. For any desired strength ordinal \(\eta\), condition 3 permits us to choose \(\lambda>\max(\kappa,\eta)\). The embedding so obtained gives \(i(\kappa)\ge\lambda>\eta\), and \(V_\eta\subseteq N_E\). This supplies the strict inequality in the original strongness definition. If aiming at a prescribed \(\lambda_0\)-strength, it suffices instead to use the seed rank \(V_{\lambda_0+1}\) (and \(\lambda_0+1\ge\kappa+2\)).

This proves 3 implies 1 and the claimed characterization.

**Optional equivalent strengthening, preserving the measurable small-embedding witness.** We may also require \(\sigma(\gamma)=\gamma\). The forward construction already satisfies the reflected version: \(\sigma'(\kappa)=\pi^{-1}(\kappa)=\kappa\) because \(\kappa+1\subseteq X\). Elementarity therefore supplies this strengthening in the resulting small embedding for \(\kappa\). Nothing in the reverse proof changes. Moreover every embedding meeting this strengthening has the raw critical-point trace required by the source's measurability characterization. For each \(A\in(\mathcal P(\gamma))^M\), let \(A^*=\{r\in D_{\{\gamma\}}:r(\gamma)\in A\}\), an internal subset of its singleton-support domain. The seed assignment on \(k(\{\gamma\})=\{\kappa\}\) takes the value \(\sigma(\gamma)=\gamma\), and hence

\[
A^*\in E_{\{\gamma\}}\quad\Longleftrightarrow\quad \gamma\in k(A).
\]

Since \(E\in M\), Separation and Replacement in \(M\) show \(\{A\in(\mathcal P(\gamma))^M:\gamma\in k(A)\}\in M\), as in HLN Corollary 6.2. This optional strengthening thus respects the source's desideratum that a witnessing small embedding for a stronger notion also witness an appropriate weaker one. It is the same strongness characterization, not a separate solved question.

## 6. Boundaries, prior ingredients, and novelty

* The construction genuinely uses the source's downward small elementary maps, not the traditional embedding whose critical point itself is the large cardinal. In particular the forward argument establishes membership of the small map (5) in the relevant target without assuming \(\lambda\)-sequence closure of a merely strong ultrapower. The only enumerated set needed for constructing its graph has size \(\kappa\), and \(J(e)\restriction\kappa\) exists directly in \(N\).
* The new trace condition is modeled on the existing standard transitive-range extender construction, credited above, and on the source's small characterizations of measurability and supercompactness. We do not claim a new classical definition of a strong extender. The distinct result is that actual small maps with the described seed-local tests, without an assumed strong extender, exactly characterize strongness. The explicit quotient proof verifies why the local tests suffice at every arbitrarily large rank. A formulation merely asking \(M\) to think its critical point is strong would be circular in the manner excluded by the source.
* The proof does not characterize all strongness embeddings as these small maps, use critical-point seed alone, or assert a higher consistency strength. It answers the open-ended Question 8.2, not automatically the separate correctness-property questions 8.4 and 8.5. The source's actual \(H(\theta)\) targets, not submodels artificially chosen to already satisfy strongness, are used throughout.
* Bounded web priority search on 29 December 2026 for the exact original DOI and Question 8.2, `small embedding characterization strong cardinals`, and `small embedding strong cardinal extender` returned the original question and standard large-cardinal/extender expositions, not a matching answer; the author's later publications list was also checked in the companion Q8.1 audit. This is not a guarantee of worldwide priority. Direct Hexagon Math works-API queries for `10.1016/j.apal.2018.10.002`, `strong small embedding`, `extender seed`, and `small embedding` returned total 0 each. Broad `strong cardinal` returned exactly two works, *Sixteen Problems on Locally Presentable and Accessible Categories* (2611.01442) and *Under large cardinals, HOD_{Ord^ω} is locally arbitrary* (2609.00114); their catalog abstracts were read and neither is about a small-embedding characterization of strong cardinals. The current project GitHub main recursive tree at `24dd66c342f20e868838ddb437d04023a5ee2de7` contained the separately completed Ramsey-cardinal Q8.1 path but no Q8.2 small-embedding proof path. The results establish only a bounded audit.

Importance: approximately 4.6/5, since this is a direct structural characterization at the strong-cardinal level of the large-cardinal hierarchy, answering an explicitly numbered open question, not a new foundational consistency claim. This is a logically separate answer from the Ramsey-cardinal Q8.1 characterization; only count it after independent validation. No Lean verification, remote push, or external submission has been performed.

## Independent audit (2026-12-29)

Two independent mathematical checks reviewed internal trace completeness, coherence, set-likeness, seed predecessor capture, and the forward reflection. Both found the argument sound. The revised author manuscript and journal DOI were checked directly. Targeted searches of the authors' subsequent work, arXiv and Hexagon (title, DOI, strong small embedding, extender seed, small embedding) found no matching solution; broader strong-cardinal search hits were unrelated. This is a candidate complete paper answer, not a claim of exhaustive novelty or peer review.
