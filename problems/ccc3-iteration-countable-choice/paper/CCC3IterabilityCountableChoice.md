# Countable choice is exactly the hypothesis for finite-support \(\mathsf{CCC}_3\) iterability

**Source questions.** Constance Bromham and Asaf Karagila, *Comments on Choiceless Chain Conditions*, [arXiv:2608.26230v2](https://arxiv.org/html/2608.26230v2) (18 November 2026, accepted version), [arXiv DOI](https://doi.org/10.48550/arXiv.2608.26230), Questions **5.3** and **5.4** in Section 5. They ask respectively whether choice is needed for two-step preservation of \(\mathsf{CCC}_3\), and which fragment of choice is exactly equivalent to iterability. Their Theorem 3.2 and Corollary 3.3 give a necessary countable-union/countable-choice-for-countable-sets principle, and Theorem 3.11 establishes finite-support iterability from dependent choice.

We use the notions in the same source. Section 2 explicitly allows a forcing notion to be a preorder with a largest element, not necessarily separative. Definition 3.1 calls a forcing \(\mathsf{CCC}_3\) if every predense subset has a countable predense subset. Countable includes finite. Predense means every condition is compatible with a member, where compatibility means existence of a common strengthening.

**Theorem (ZF).** The following statements are equivalent:

1. \(\mathsf{AC}_{\omega}\): every sequence of nonempty sets has a choice function.
2. Whenever \(P\) is \(\mathsf{CCC}_3\) and \(1_P\Vdash \dot Q\) is \(\mathsf{CCC}_3\), the two-step iteration \(P*\dot Q\) is \(\mathsf{CCC}_3\).
3. For every ordinal \(\delta\), the finite-support iteration of length \(\delta\) of \(\mathsf{CCC}_3\) forcings is \(\mathsf{CCC}_3\), assuming each preceding stage forces the next iterand to be \(\mathsf{CCC}_3\).

Thus the answer to Question 5.3 is yes in the sense that full countable choice is necessary, but full Choice is unnecessary. The exact fragment in Question 5.4, with the source's definition of forcing and iterability, is \(\mathsf{AC}_{\omega}\), not merely countable choice for countable sets. All the choices in the sufficiency proof take place in the ground model; we never assume that a forcing extension satisfies \(\mathsf{AC}_{\omega}\).

This is a paper proof, not a Lean-checked formalization.

## 1. Two-step preservation implies countable choice

Let \(\langle A_n:n<\omega\rangle\) be any sequence of nonempty sets. We assume (2), and construct a choice function without any other choice principle.

Use \(P\) with a largest element \(1_P\) and pairwise incompatible atoms \(b_n\), \(n<\omega\), with each \(b_n\leq 1_P\). It is countable and therefore \(\mathsf{CCC}_3\). For each \(n\) let
\[
Q_n=([A_n]^{<\omega},\supseteq)
\]
be the poset of finite subsets of \(A_n\), with larger finite subsets stronger, and largest element the empty set. Any two conditions in \(Q_n\) are compatible (their union is finite), so every singleton is predense. In particular \(Q_n\) is \(\mathsf{CCC}_3\) in ZF, regardless of the cardinality of \(A_n\).

Let \(\dot Q\) be the \(P\)-name whose value at atom \(b_n\) is the poset \(Q_n\). Such a name can be constructed uniformly from the given sequence, using the disjoint atomic branches; the definition of the sequence \(n\mapsto Q_n\) made no choices. Every atom forces that \(\dot Q\) is \(\mathsf{CCC}_3\), and the atoms are dense in \(P\), so \(1_P\) forces this. In fact forcing with \(P\) adds no sets, as each generic is the principal filter at an atom.

We employ precisely the canonical-set-of-names convention of the source's Section 2: the second coordinates of \(P*\dot Q\) belong to a fixed set \(\mathcal N\) of names which are forced by \(1_P\) to belong to \(\dot Q\). Whenever a name is a condition in \(\dot Q\) below a particular \(p\), some member of \(\mathcal N\) agrees with it below \(p\). This is the local-name patching construction available in ZF: one uses the named condition below \(p\) and the largest condition off \(p\). In the atomic poset here, for instance, the name assigning \(\{a\}\) at \(b_n\) and the empty set at every other atom is a universally legal name for a \(Q\)-condition. No simultaneous choice of a member of \(\mathcal N\) for each \(a\) is needed.

Consider the actual set of conditions
\[
D=\{(b_n,\dot u)\in P*\dot Q:
                    b_n\Vdash \dot u\text{ is a singleton subset of }\check A_n\}.
\]
It is predense. Given a condition \((p,\dot v)\), take an atom \(b_n\leq p\). There is an \(a\in A_n\), and there is a legal name \(\dot u\in\mathcal N\) for \(\{a\}\) below \(b_n\). These are individual existential choices. The atom forces that \(\dot v\) and \(\dot u\) are compatible in \(Q_n\), indeed their union is a common strengthening. Represent that strengthening below \(b_n\) by a universally legal name using the same local-name patching. Hence \((p,\dot v)\) is compatible with \((b_n,\dot u)\in D\).

By (2) the iteration is \(\mathsf{CCC}_3\). Take a countable predense \(D'\subseteq D\) and a surjection \(e:\omega\to D'\) in the ground model. Such a surjection exists for any single nonempty countable set in ZF: use one injection into \(\omega\), its least-indexed member for unused indices, and inversion on its image.

For every \(n\), some \(e(k)\) has first coordinate \(b_n\): a condition at any other atom cannot be compatible with \((b_n,\dot 1_Q)\). Let \(k_n\) be the least such \(k\), and write \(e(k_n)=(b_n,\dot u_n)\). The condition \(b_n\) forces \(\dot u_n\) to be a singleton subset of \(\check A_n\); because \(b_n\) is an atom, its \(P\)-name evaluation is determined by the principal filter at \(b_n\), a set in the ground model. The unique member \(a_n\) of this evaluated singleton therefore belongs to \(A_n\). The assignment \(n\mapsto a_n\) is a function by the definability of this evaluation and Replacement. It is the required choice function.

This proves \((2)\Rightarrow(1)\). In particular the necessity already occurs at length two and does not require the \(A_n\) to be countable. The \(Q_n\) are genuine partial orders, albeit directed and in general nonseparative. This is exactly within the preorders allowed in the source; no claim is made here that the same lower bound follows when every forcing is required instead to be separative. Such a change would matter in the absence of choice because taking a predense subset of the particular original preorder is part of the definition of \(\mathsf{CCC}_3\).

## 2. Preliminaries for sufficiency

For the rest of the proof assume \(\mathsf{ZF}+\mathsf{AC}_\omega\). We shall use two elementary consequences.

* A countable family of nonempty sets of possible witnesses admits a simultaneous selection. If the witnesses are names that are not initially drawn from a given set, for each index take the least rank at which a suitable name exists and the set of such names of that rank. These ranks and sets are defined without choice using the definable forcing relation, Separation, and Replacement. Then ordinary countable choice applies to the resulting family of sets.
* A countable union of countable sets is countable. Indeed choose enumerations of the nonempty members simultaneously, and use a fixed enumeration of \(\omega\times\omega\) to enumerate the union.

The property \(\mathsf{CCC}_3\) is inherited by cones. For a \(\mathsf{CCC}_3\) forcing \(P\) and \(p\in P\), if \(S\subseteq P\upharpoonright p=\{q:q\leq p\}\) is predense in the cone, add all conditions of \(P\) incompatible with \(p\). The resulting set is predense in \(P\): a condition compatible with \(p\) can be strengthened below \(p\) and then made compatible with \(S\). Take a countable predense subset of this larger set. Its members incompatible with \(p\) cannot meet any condition of the cone, so its intersection with \(S\) is countable and predense in the cone.

## 3. Countable choice suffices for two-step preservation

Suppose \(P\) is \(\mathsf{CCC}_3\), \(1_P\Vdash\dot Q\) is \(\mathsf{CCC}_3\), and \(D\subseteq P*\dot Q\) is predense. We must obtain a countable predense subset of the **given** \(D\), not merely a new countable dense family of convenient conditions.

Define the \(P\)-name
\[
\dot S=\{(\dot v,r):(r,\dot v)\in D\};
\]
here names are written with pairs (subname, condition). Its value in \(V[G]\) is the set of \(Q\)-conditions \(\dot v^G\) for which some \((r,\dot v)\in D\) has \(r\in G\).

### 3.1. The second-coordinate set is forced predense

We have
\[
1_P\Vdash \dot S\text{ is predense in }\dot Q.
\]
To verify the assertion using the forcing theorem, consider \(p\in P\) and a name \(\dot v\) such that \(p\Vdash \dot v\in\dot Q\). Represent \(\dot v\) below \(p\) by a universally legal name, as in Section 1. For every \(p'\leq p\), predensity of \(D\) gives some \((r,\dot u)\in D\) compatible with \((p',\dot v)\), that is, a common strengthening \((s,\dot w)\). Then \(s\leq p',r\), and \(s\) forces \(\dot w\) to strengthen both \(\dot v\) and \(\dot u\) in \(\dot Q\). Moreover \(s\Vdash\dot u\in\dot S\) by its definition. Thus below \(p\) it is dense to force some member of \(\dot S\) compatible with \(\dot v\). This proves the asserted predensity.

Since \(1_P\) forces \(\dot Q\) is \(\mathsf{CCC}_3\), it forces the existence of a function \(\omega\to\dot S\) with predense range in \(\dot Q\), using the existence in ZF of a surjection from \(\omega\) onto any single nonempty countable set. No choice in \(V[G]\) is used here.

### 3.2. Local enumerations at countably many first-coordinate conditions

The set
\[
B=\{p\in P:\exists\dot f\;\ p\Vdash
       \dot f:\omega\to\dot S\text{ has predense range in }\dot Q\}
\]
is dense by the forcing theorem's clause for existential statements, which permits local witnesses below stronger conditions without requiring the maximum principle.

By \(\mathsf{CCC}_3\), choose a countable predense subset \(\{p_i:i<\omega\}\subseteq B\), using repetitions if needed. For each \(i\), choose a witness name \(\dot f_i\) simultaneously by ground-model \(\mathsf{AC}_\omega\) using the first observation in Section 2. Thus
\[
p_i\Vdash \dot f_i:\omega\to\dot S
\quad\text{and its range is predense in }\dot Q.
\]

For each \(i,m<\omega\), let
\[
B_{i,m}=\{s\leq p_i:\exists(r,\dot u)\in D\
              (s\leq r\ \land\ s\Vdash\dot f_i(\check m)=\dot u)\}.
\]
This set is dense in the cone \(P\upharpoonright p_i\). Indeed \(p_i\Vdash\dot f_i(\check m)\in\dot S\). The membership clause of the forcing theorem for the name \(\dot S=\{(\dot u,r):(r,\dot u)\in D\}\) means that below each condition below \(p_i\) there is an \(s\) which extends such an \(r\) and forces equality to that \(\dot u\). Equivalently, in generic extensions containing \(p_i\) the enumerated value must be the interpretation of a subname of \(\dot S\) whose condition belongs to the generic, and the witnessing equality and membership in the generic can be forced locally. The name for a function value can, if needed, be obtained locally by the existential forcing clause; the displayed set only uses the formula of equality to the value, so no uniform choice of names for values is required.

By cone inheritance each \(B_{i,m}\) has a countable predense subset in the cone. Choose simultaneously, by \(\mathsf{AC}_\omega\), sequences \(\langle s_{i,m,j}:j<\omega\rangle\) enumerating such subsets. Here the witnesses are the enumerating functions themselves, all of which are sets. For every triple \((i,m,j)\) there is a witness
\[
d_{i,m,j}=(r_{i,m,j},\dot u_{i,m,j})\in D
\]
to the defining property of \(s_{i,m,j}\in B_{i,m}\). Choose these witnesses simultaneously by \(\mathsf{AC}_\omega\). All index sets at these steps are countable because they are finite powers of \(\omega\).

We claim that
\[
D_0=\{d_{i,m,j}:i,m,j<\omega\}
\]
is a countable predense subset of \(D\).

### 3.3. Verification of predensity

Let \((p,\dot v)\in P*\dot Q\) be arbitrary. Since \(\{p_i:i<\omega\}\) is predense in \(P\), pick \(i\) with \(p\) compatible with \(p_i\), and \(t\leq p,p_i\). By what \(p_i\) forces, one can strengthen \(t\) to \(t'\) and find a particular \(m<\omega\) and a name \(\dot w\) such that
\[
t'\Vdash \dot w\in\dot Q,\qquad
\dot w\leq_{\dot Q}\dot v,\ \dot f_i(\check m).
\]
This uses only the existential forcing clause: a name for an index in \(\check\omega\) can be strengthened to one particular natural number, and the existence of a common extension can then be witnessed locally by a name. Globalize that name for \(\dot w\) below \(t'\) by the canonical-name construction in Section 1.

Pick \(j\) such that \(s_{i,m,j}\) is compatible with \(t'\), using predensity below \(p_i\), and take \(z\leq t',s_{i,m,j}\). Put \(d_{i,m,j}=(r,\dot u)\). By its selection \(z\leq r\) and \(z\Vdash\dot f_i(\check m)=\dot u\). Also \(z\leq p\). Hence \(z\Vdash\dot w\leq_{\dot Q}\dot v,\dot u\), and \((z,\dot w)\) is a common strengthening of \((p,\dot v)\) and \(d_{i,m,j}\). This proves the claim about \(D_0\).

We have established \((1)\Rightarrow(2)\) for arbitrary names for \(\mathsf{CCC}_3\) iterands, without any assumption of countable choice in a \(P\)-generic extension.

## 4. The finite-support limit step under countable choice

Let \(\delta\) be a nonzero limit ordinal and \(P_\delta\) a finite-support iteration in the sense of Section 2 of the source. Suppose every \(P_\alpha\), \(\alpha<\delta\), is \(\mathsf{CCC}_3\). Given a predense subset \(D\subseteq P_\delta\), we shall construct a countable predense subset of \(D\).

For a condition \(p\in P_\delta\), its support is the finite set of coordinates with non-top names. Denote the restriction of \(p\) to \(P_\alpha\) by \(p\upharpoonright\alpha\).

We need an elementary compatibility fact. If \(p,q\in P_\delta\), \(p\upharpoonright\alpha\) and \(q\upharpoonright\alpha\) are compatible in \(P_\alpha\), and their supports are disjoint on \([\alpha,\delta)\), then \(p\) and \(q\) are compatible. To see this, start with a common strengthening \(r_0\in P_\alpha\) of their restrictions. Above \(\alpha\), take the non-top coordinate name from \(p\) or \(q\) wherever it occurs (uniquely by disjointness), and the top name elsewhere. This gives a function \(r\) of finite support because the two tails and \(r_0\) each have finite support. Induction over the coordinates, using the definition of the iteration order, verifies that its initial segments are legal conditions extending the corresponding restrictions of both \(p\) and \(q\). At a successor coordinate with a non-top name from one of \(p,q\), the earlier part of \(r\) extends that condition's earlier part and therefore forces that name to be admissible and to extend itself; the other coordinate is top. At a coordinate with both names top there is nothing to check, and at a limit the finite-support definition gives admissibility. Thus \(r\in P_\delta\) is a common strengthening. In particular this compatibility fact also applies when just one of the tails is empty.

For every \(\alpha<\delta\) the restrictions
\[
D\upharpoonright\alpha=\{d\upharpoonright\alpha:d\in D\}
\]
are predense in \(P_\alpha\). Given \(p\in P_\alpha\), view it as a condition in \(P_\delta\) by assigning top to the tail. A common strengthening with some \(d\in D\) restricts to a common strengthening in \(P_\alpha\). By \(\mathsf{CCC}_3\) choose a countable predense subset of \(D\upharpoonright\alpha\); using \(\mathsf{AC}_\omega\) on the nonempty fibers of restriction, lift its members to a countable \(C\subseteq D\). Thus for each \(\alpha<\delta\) there exists a countable \(C\subseteq D\) for which \(C\upharpoonright\alpha\) is predense. This is an existential assertion for each \(\alpha\), not a simultaneous choice of \(C\)'s for a family of uncountable length.

### 4.1. A limit of countable cofinality

If \(\operatorname{cf}(\delta)=\omega\), fix an increasing cofinal sequence \(\langle\alpha_n:n<\omega\rangle\) in \(\delta\). For each \(n\), there exists a countable \(C_n\subseteq D\) with \(C_n\upharpoonright\alpha_n\) predense. Choose such sets simultaneously by \(\mathsf{AC}_\omega\). Their union \(C=\bigcup_{n<\omega}C_n\) is countable. To verify predensity, for any \(p\in P_\delta\), its finite support is contained in some \(\alpha_n\). Take \(d\in C_n\) whose restriction to \(\alpha_n\) is compatible with that of \(p\). Since \(p\) has empty tail above \(\alpha_n\), the compatibility fact gives compatibility of \(d,p\) in \(P_\delta\). Hence \(C\) is predense.

### 4.2. A limit of uncountable cofinality

Suppose \(\operatorname{cf}(\delta)>\omega\). For every \(\alpha<\delta\) define \(b(\alpha)\) to be the **least** ordinal \(\beta\) with \(\alpha<\beta<\delta\) such that there exists a countable \(C\subseteq D\) satisfying
\[
C\upharpoonright\alpha\text{ is predense in }P_\alpha,
\qquad
\bigcup_{d\in C}\operatorname{supp}(d)\subseteq\beta.
\]
This ordinal exists. We have proved the existence of a countable \(C\) for the first requirement. Its combined support is a countable union of finite sets of ordinals and is countable. As \(\operatorname{cf}(\delta)>\omega\), it is bounded in \(\delta\). Enlarge an ordinal bound if necessary to strictly exceed \(\alpha\); because \(\delta\) is limit, a suitable \(\beta<\delta\) exists. Taking the least such \(\beta\) defines \(b\) by Replacement in ZF; it requires no arbitrary selections of the witness sets \(C\).

Start at \(\alpha_0=0\) and define by ordinary recursion on \(\omega\)
\[
\alpha_{n+1}=b(\alpha_n),\qquad
\lambda=\sup_{n<\omega}\alpha_n.
\]
The sequence is strictly increasing and \(\lambda<\delta\) by the cofinality assumption. The recursion selects only uniquely defined least ordinals, so in particular it is not an appeal to dependent choice. Once the entire sequence has been constructed, use \(\mathsf{AC}_\omega\) to choose countable witnesses \(C_n\subseteq D\) for the defining property of \(b(\alpha_n)=\alpha_{n+1}\). Let \(C=\bigcup_{n<\omega}C_n\), which is countable.

For every \(p\in P_\delta\), the finite set \(\operatorname{supp}(p)\cap\lambda\) is contained in some \(\alpha_n\). Select \(d\in C_n\) such that their restrictions to \(\alpha_n\) are compatible. The support of \(d\) lies entirely below \(\alpha_{n+1}<\lambda\), whereas \(p\) has no support in the interval \([\alpha_n,\lambda)\), by the choice of \(n\). Above \(\alpha_n\) their supports are therefore disjoint, and the compatibility fact shows that \(p,d\) are compatible in all of \(P_\delta\). This proves the predensity of \(C\).

The two cases exhaust the nonzero limit ordinals, since such an ordinal has infinite cofinality. The limit step is proved using countable choice alone.

## 5. Final induction and scope

Under \(\mathsf{AC}_\omega\), transfinite induction on the stage of any finite-support iteration proves that all stages are \(\mathsf{CCC}_3\): the initial trivial forcing is \(\mathsf{CCC}_3\), Section 3 handles successors, and Section 4 handles limits. The hypothesis at a successor is exactly that the preceding forcing forces the next iterand to be \(\mathsf{CCC}_3\); the proof only uses countable choice in the ambient ground of the entire iteration, not inside its intermediate extensions. Thus \((1)\Rightarrow(3)\). The implication \((3)\Rightarrow(2)\) is the length-two special case. With Section 1, the equivalence is complete.

The argument answers both original questions for the preorders explicitly allowed by Bromham–Karagila. It is independent of the paper's use of sufficient elementary submodels and of dependent choice. The distinction between a preorder itself and its separative quotient is explicitly retained. We make no claim about Question 5.5 (uniform iteration without even \(\mathsf{AC}_\omega\)), or about analogous closure principles for other definitions of chain condition.

## Priority check

The latest arXiv revision (v2, accepted paper) was checked directly: its Section 2 still permits preorders, Definition 3.1 still gives the same predensity condition, Theorem 3.11 assumes \(\mathsf{DC}\), and Questions 5.3–5.4 remain explicitly presented as open. Searches by arXiv ID, DOI, authors, title, question numbers, and countable-choice/two-step-iteration keywords found no corresponding answer beyond the source. No match appeared in the current repository research index, either local WRS index, or public indexed Hexagon and aiXiv results. These are bounded checks, not a universal priority guarantee.


Independent mathematical audit: v2 §2 expressly allows preordered forcing with maximum, supplies choice-free canonical local-name globalization, Definition 3.1 defines CCC3 by predense subsets and Questions 5.3–5.4 ask these exact questions. The two-step lower bound uses directed nonseparative finite subsets as valid preorders; the given predense D consists of all legal names locally representing singletons and a countable predense subcollection yields one per atomic branch, without choosing names for arbitrary cardinal families. For sufficiency, local names for predense range and their local equality witnesses are selected only at countably many ground-model indices. No maximum principle or ACω in any forcing extension is assumed. The limit argument uses predense restrictions and minimum bounding ordinals, after which one applies countable choice once; finite disjoint tails yield actual compatible original conditions. Direct Hexagon catalogue queries `2608.26230`, article title, `Bromham Karagila`, `CCC3 iteration`, `countable choice forcing iteration` returned no matching works. This is a candidate theorem for the source's exact preorder conventions, not a result for separative-only forcings; no external review or Lean verification.
