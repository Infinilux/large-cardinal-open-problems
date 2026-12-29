# The missing implications for cascading internal approachability

**Status:** complete ZFC candidate paper proof, 2026-12-30 (UTC+8); not yet independently peer-reviewed or verified in Lean.

**Source:** Hannes Jakob, *Cascading Variants of Internal Approachability*, [arXiv:2404.18571v2, §5, Questions 5.4 and 5.5, PDF p. 15](https://arxiv.org/pdf/2404.18571v2#page=15); accepted manuscript, *Journal of Symbolic Logic*, [DOI 10.1017/jsl.2026.10298](https://doi.org/10.1017/jsl.2026.10298). The questions ask whether the implications from failure of approachability or existence of a disjoint stationary sequence to stationary distinctions among internal approaches can fail without cardinal arithmetic hypotheses. We give negative answers to both clauses of Question 5.4 and to Question 5.5.

## 1. Statements

Let \(\mu\) be a regular uncountable cardinal, put \(\lambda=\mu^+\), and \(H=H(\lambda)\). We use Jakob's definitions of internally unbounded (IU), internally club (IC), internally approachable (IA), and their ordinal versions (On-IU, On-IC, On-IA). In particular, \(N\in[H]^\mu\) is IU if every member of \([N]^{<\mu}\) is contained in some member of \(N\cap[N]^{<\mu}\). Its ordinal versions are taken on \(N\cap\mathrm{On}\).

**Theorem A.** If \(\lambda\notin I[\lambda]\) (i.e. \(AP_\mu\) fails), then
\[
 \{N\in[H]^\mu: N\text{ is IU and is not On-IA}\}
\]
is stationary. No hypothesis on \(2^\mu\) or \(\lambda^{<\mu}\) is required.

Since on the elementary models used below IU implies On-IU and IA implies On-IA, this answers Question 5.4(1) and Question 5.5 negatively. Together with the forward half of Jakob's Theorem 5.3 it removes the cardinal arithmetic assumption from that equivalence.

**Theorem B.** If there is a disjoint stationary sequence on \(\lambda\), then
\[
 \{N\in[H]^\mu:N\text{ is IU and is not On-IC}\}
\]
is stationary, again without any cardinal arithmetic hypothesis.

This answers Question 5.4(2) negatively because IC implies On-IC.

## 2. A common chain lemma

Fix any club \(\mathcal C\subseteq[H]^\mu\), and take a sufficiently large regular \(\Theta\). We can also prescribe finitely many parameters belonging to \(H(\Theta)\). Construct a continuous increasing chain
\[
 \langle M_i:i<\lambda\rangle
\]
of elementary submodels of \(H(\Theta)\), each of size \(\mu\), with all of the following properties:

* \(\mu\subseteq M_i\) and \(\mu,\lambda,H,\mathcal C\in M_i\), together with the prescribed parameters;
* \(N_i=M_i\cap H\in\mathcal C\);
* \(M_i\in M_{i+1}\), \(i\in M_{i+1}\).

For completeness, the inverse image of the club \(\mathcal C\) under intersection with \(H\) contains a club of \([H(\Theta)]^\mu\), as in Jakob's Fact 1.7 (applied at the regular cardinal \(\lambda\) to \(\mu\)-sized sets). This elementary club lifting can also be seen by alternately closing a \(\mu\)-sized model under Skolem functions and enlarging its \(H\)-trace to an element of \(\mathcal C\), and taking the union after \(\omega\) steps. Intersect with the club of elementary models containing the prescribed parameters and \(\mu\) pointwise. At a successor stage the set of elements that must be included (the previous model's elements, the previous model itself, and the stage index) has size \(\mu\). The previous model belongs to \(H(\Theta)\) because \(\Theta\) is regular and \(\mu<\Theta\). At limits \(i<\lambda\), the union still has size \(\mu\), so lies in the club. The construction is ordinary ZFC recursion.

For each \(i\), \(M_i\cap\lambda\) is an ordinal strictly below \(\lambda\). Indeed, if \(\gamma\in M_i\cap\lambda\) and \(\mu\le\gamma\), elementarity supplies a surjection \(\mu\to\gamma\) in \(M_i\); since \(\mu\subseteq M_i\), all ordinals below \(\gamma\) belong to \(M_i\). For smaller \(\gamma\) this is immediate. By continuity and inclusion of the stage indices, the fixed-point set
\[
 D=\{\delta<\lambda:\ \delta\text{ is limit and }M_\delta\cap\lambda=\delta\}
\]
is club in \(\lambda\). For example, set \(f(i)=\sup(M_i\cap\lambda)+1<\lambda\) and take the club of limit ordinals closed under \(f\); inclusion of \(i\) at stage \(i+1\) gives the other inequality.

**Claim.** For every limit \(\delta<\lambda\) of cofinality \(\mu\), \(N_\delta\) is IU.

Let \(x\in[N_\delta]^{<\mu}\). Since the chain is continuous and \(\operatorname{cf}\delta=\mu\), there is \(i<\delta\) with \(x\subseteq N_i\) and \(i+1<\delta\). Notice the distinction between an arbitrary model \(M_i\) in the chain and its trace:
\[
 N_i=M_i\cap H\in M_{i+1}\cap H.
\]
The first membership follows from \(M_i,H\in M_{i+1}\); the second holds because a set of size \(\mu\) of elements of \(H(\mu^+)\) has hereditary size at most \(\mu\) (ZFC). In \(M_\delta\) there is a bijection \(b:\mu\to N_i\), by elementarity, since \(|N_i|=\mu\), and this bijection itself belongs to \(H\). As \(|x|<\mu\), the preimage \(b^{-1}[x]\) is bounded below \(\mu\). Choose \(\xi<\mu\) with \(x\subseteq b[\xi]\), and let \(y=b[\xi]\). Since \(\xi\in M_\delta\), \(y\in M_\delta\); since \(y\subseteq N_i\) and \(|y|<\mu\), \(y\in H\) and \(y\subseteq N_\delta\). Thus \(y\in N_\delta\cap[N_\delta]^{<\mu}\) is the required internal bound. This proves the claim using no cardinal arithmetic.

For \(\delta\in D\) one has \(N_\delta\cap\mathrm{On}=\delta\), since \(H=H(\lambda)\) has exactly the ordinals below \(\lambda\). On these models IU implies On-IU by intersecting a witness \(y\) with the ordinals. IA implies On-IA by projecting the internal approximating sequence to ordinals, including its initial segments; all these projections are definable in the ambient elementary model and lie in \(H\). IC implies On-IC: the projection of a club in \([N_\delta]^{<\mu}\) to \([\delta]^{<\mu}\) contains a club (Menas' club projection lemma), and the projected sets belong to \(N_\delta\) by elementarity. These verifications only concern the models of the chain.

## 3. Failure of approachability: Theorem A

The key is not to enumerate all of \([\lambda]^{<\mu}\). Instead, **after forming the chain**, enumerate
\[
 E=\bigcup_{i<\lambda}\bigl(M_i\cap[\lambda]^{<\mu}\bigr).
\]
This set has cardinality at most \(\lambda\) in ZFC. It in fact contains every singleton of \(\lambda\), because the chain includes all stage indices and every \(M_i\) is elementary. Choose a surjective enumeration \(\vec a=\langle a_\alpha:\alpha<\lambda\rangle\) of \(E\). This is a legitimate sequence of members of \([\lambda]^{<\mu}\) even if \(\lambda^{<\mu}>\lambda\); definition 1.1 of the source does not require enumeration of all of \([\lambda]^{<\mu}\).

For each \(i<\lambda\) put
\[
 g(i)=\sup\{\min\{\alpha:a_\alpha=x\}+1:x\in M_i\cap[\lambda]^{<\mu}\}<\lambda .
\]
The strict bound follows from regularity of \(\lambda\) and \(|M_i|=\mu\). Intersect \(D\) with the club of limit ordinals \(\delta\) such that \(g(i)<\delta\) for all \(i<\delta\). On this subclub continuity of the chain gives
\[
 M_\delta\cap[\lambda]^{<\mu}
       \subseteq \{a_\alpha:\alpha<\delta\}. \tag{*}
\]
We do **not** need \(\vec a\) or \(g\) to belong to \(M_\delta\).

The set of ordinals \(\delta<\lambda\) of cofinality \(\mu\) which are not approachable with respect to \(\vec a\) is stationary. Otherwise \(S^\lambda_\mu\in I[\lambda]\) by definition of the approachability ideal; as \(S^\lambda_{<\mu}\in I[\lambda]\) (Shelah, cited in Jakob's §1), this would imply \(AP_\mu\).

Choose such a nonapproachable \(\delta\) meeting the subclub above. Then \(N=N_\delta\in\mathcal C\) is IU by the claim, and \(N\cap\mathrm{On}=\delta\). Suppose toward a contradiction that \(N\) is On-IA, witnessed by an increasing continuous sequence \(\langle x_j:j<\mu\rangle\) of subsets of \(\delta\) of size \(<\mu\) whose union is \(\delta\), every proper initial segment of the sequence belonging to \(N\). Since \(\operatorname{cf}\delta=\mu\), each \(\sup(x_j)<\delta\). Put
\[
 A=\{\sup(x_j):j<\mu\}.
\]
It is cofinal in \(\delta\) and has ordertype \(\mu\): the sequence of suprema is nondecreasing, its range has ordertype at most \(\mu\), and a cofinal set has size at least \(\mu\). For each \(\beta<\delta\), choose \(j<\mu\) such that \(\sup(x_j)\ge\beta\). The initial segment \(A\cap\beta\) can be computed from the initial segment \(\langle x_\ell:\ell<j+1\rangle\in N\) together with \(\beta\in M_\delta\); the index \(j+1<\mu\). By elementarity it belongs to \(M_\delta\), and it has size \(<\mu\). By (*) it equals \(a_\alpha\) for some \(\alpha<\delta\). Thus \(A\) witnesses approachability of \(\delta\) with respect to \(\vec a\), contradiction.

Since \(\mathcal C\) was arbitrary, Theorem A follows. This upgrades the proof of Jakob's Theorem 5.3 by replacing the full enumeration with a chain-local enumeration and the closure club (*), and supplies the full internal unboundedness claim, not only ordinal internal unboundedness.

## 4. Disjoint stationary sequence: Theorem B

Let \(\langle S_\alpha:\alpha\in S\rangle\) be a disjoint stationary sequence, \(S\subseteq S^{\lambda}_\mu\) stationary and \(S_\alpha\subseteq[\alpha]^{<\mu}\) stationary for each \(\alpha\in S\), with \(S_\alpha\cap S_\beta=\varnothing\) for distinct indices. Prescribe the entire sequence and \(S\) among the parameters in the chain lemma. Choose any \(\delta\in S\cap D\). By the claim \(N=N_\delta\in\mathcal C\) is IU.

If \(y\in M_\delta\cap S_\delta\), there is a **unique** \(\alpha\in S\) with \(y\in S_\alpha\), by disjointness. Elementarity and the presence of the sequence in \(M_\delta\) give \(\alpha\in M_\delta\cap\lambda=\delta\). But uniqueness gives \(\alpha=\delta\), a contradiction. Hence
\[
 M_\delta\cap S_\delta=\varnothing.
\]
Since \(S_\delta\) is stationary on \([\delta]^{<\mu}\), \(N\cap[\delta]^{<\mu}\) contains no club there. This is precisely failure of On-IC. It implies failure of IC on these elementary models, as proved in Section 2. Arbitrary \(\mathcal C\) proves Theorem B.

## 5. Audit, limitations and priority

* The chain lemma uses traces \(N_i\), not \(M_i\) themselves, as elements of \(H(\mu^+)\). Taking a \(<\mu\)-sized initial part of an internal enumeration of \(N_i\) is necessary; using \(N_i\) directly as a bound would be the wrong size.
* In Theorem A the enumeration is chosen after the chain; it is not assumed to be available inside the models. The external closure club (*) replaces that unjustified assumption. The relevant witness family \(E\), unlike the full set \([\lambda]^{<\mu}\), has size exactly \(\lambda\). This is where the original cardinal arithmetic restriction is removed.
* The original paper's counterexample to the converse implications (stationary distinction does not imply failure of AP or existence of DSS without cardinal arithmetic) is unaffected. We prove only the directions asked in Questions 5.4 and 5.5, and the ordinal equivalence for AP follows because the other direction is already in the source Theorem 5.3.
* References: Jakob v2 Definitions 1.1, 1.3, 5.1, Fact 1.7 and Theorems 5.2, 5.3 (above); Shelah's membership of \(S^\lambda_{<\mu}\) in \(I[\lambda]\) cited by the source as [24, Lemma 4.4]. The disjoint-stationary argument is the standard one attributed to Krueger, augmented by the trace/internal-enumeration lemma.
* Priority check of the paper, later citations and public arXiv, Hexagon, aiXiv and WRS indexes located no resolution of these specific questions; the June 2026 arXiv v2 explicitly poses them, and the December 2026 JSL acceptance is bibliographically verified (the full accepted manuscript was not available in this check). This does not certify exhaustive priority. No Lean formalization or external review is claimed.
