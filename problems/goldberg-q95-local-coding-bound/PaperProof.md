# A bound on the first possible failure of local Lindenbaum coding

**Scope and status (2 January 2027).** Partial conditional progress, not a complete answer to Question 9.5. The paper argument passed an independent internal mathematical audit; it is not a Lean verification or external review. Source: Gabriel Goldberg, [*Choiceless cardinals and the continuum problem*, §9, Question 9.5 (p.32)](https://math.berkeley.edu/~goldberg/Papers/ChoicelessCardinalsContinuum.pdf#page=32). His two alternatives ask whether rank-Berkeley \(\lambda\), or merely a nontrivial elementary selfembedding of \(V_{\lambda+2}\), entails that \(\theta_{\lambda+2}\) is a strong limit. Theorem 8.1 proves strong limit given an additional rank-reflecting cardinal at or below the even level. Our result uses weak coding and bounded choice, not rank reflection, but only covers a restricted interval.

Write \(X=V_{\lambda+1}=\mathcal P(V_\lambda)\), for an infinite limit cardinal \(\lambda\), and \(\theta=\theta_{\lambda+2}=\aleph^*(X)\), the least nonzero ordinal not a partial surjective image of \(X\). We use \(A\preccurlyeq^* B\) for partial surjectivity from \(B\) onto \(A\). For nonempty codomains, partial surjections can be made total by a default value. Fixed finite rank-preserving tags give injections \(X^n\to X\) for each finite positive \(n\): encode the finitely many subsets of \(V_\lambda\) by tagged unions using a rank-preserving pairing. In particular \(X^2\preccurlyeq^*X\), and \(\lambda\preccurlyeq^*X\).

## 1. Uniform-prefix lemma from weak coding

We assume the following weak coding principle W, exactly the form supplied by Goldberg's Lemma 4.7 for \(\epsilon=\lambda\). For any limit ordinal \(\eta<\theta\) and any surjection \(\varphi:X\to\eta\), there exists a fixed family \(\Gamma\subseteq\mathcal P(X^2)\) with \(\Gamma\preccurlyeq^*X\) such that every relation \(R\subseteq X^2\) for which \(\varphi[\operatorname{dom} R]\) is cofinal in \(\eta\) has a subrelation \(S\in\Gamma\) with the same cofinality property.

**Lemma.** Let \(0<\eta<\theta\) be a limit ordinal. Suppose \(C\subseteq\eta\) is cofinal and there is a surjection
\[
q:X\longrightarrow\{(\beta,B):\beta\in C,\ B\subseteq\beta\}.
\]
Then \(\mathcal P(\eta)\preccurlyeq^*X\).

**Proof.** Fix a surjection \(\varphi:X\to\eta\). For \(x\in X\) let \(c(x)\) be the least member of \(C\) strictly above \(\varphi(x)\); it exists since \(\eta\) is limit and \(C\) is cofinal. For any \(A\subseteq\eta\) form
\[
R_A=\{(x,y)\in X^2:q(y)=(c(x),A\cap c(x))\}.
\]
This relation has full domain. Apply W to get \(S_A\in\Gamma\) contained in \(R_A\) with the required cofinality. No uniform choice of these \(S_A\)'s is claimed or needed. Define, for every \(S\in\Gamma\), a single decoder
\[
D(S)=\bigcup\{B:(x,y)\in S,\ q(y)=(\beta,B)\}.
\]
Its value is a subset of \(\eta\). For a witness \(S_A\), every term in the union is a prefix of \(A\), and the lengths of these prefixes are cofinal in \(\eta\). Hence \(D(S_A)=A\). Thus the decoder surjects onto \(\mathcal P(\eta)\), and the size bound on \(\Gamma\) proves the lemma. \(\square\)

## 2. Successor and short-cofinality closure

Call an ordinal \(\eta<\theta\) **coded** if \(\mathcal P(\eta)\preccurlyeq^*X\).

**Theorem A (ZF + W).** The coded ordinals are downward closed; every ordinal below or equal to \(\lambda\) that lies below \(\theta\) is coded. If an infinite cardinal \(\mu\) is coded and \(\mu^+<\theta\), then \(\mu^+\) is coded. Thus the least failure, if any, must be an infinite limit cardinal strictly above \(\lambda\).

Downward closure is restriction. The base follows from \(\mathcal P(\lambda)\subseteq X\). If an infinite ordinal has cardinality \(\mu\), any particular bijection with \(\mu\) induces a bijection of their powersets. No simultaneous selection of such bijections is required.

For successor closure, choose a particular total surjection from \(X\) to \(\mathcal P(\mu)\). A subset of \(\mu\) can code a triple consisting of a subset \(E\subseteq\mu\), a strict wellorder of \(E\), and a marked subset of \(E\). Use a fixed cardinal-arithmetic bijection between a finite tagged copy of \(\mu\times\mu\) and \(\mu\); this is available in ZF for wellordered infinite \(\mu\). Decode the triple to the order type \(\beta\) and the marked subset's image \(B\subseteq\beta\). Every pair with \(\beta<\mu^+\) and \(B\subseteq\beta\) occurs, by taking an injection of \(\beta\) into \(\mu\) and transporting the order and markings. Invalid codes may map to \((0,\emptyset)\). Thus composition gives a single uniform map as required by Lemma 1 with \(C=\mu^+\). Infinite initial ordinals are limit ordinals, so Lemma 1 applies. This proves successor closure.

**Theorem B (ZF + W + DC\(_\lambda\)).** If \(\eta<\theta\) is a limit cardinal of cofinality \(\tau\leq\lambda\) and all smaller cardinals are coded, then \(\eta\) is coded. Consequently, the first failure, if it exists, is a limit cardinal of cofinality strictly greater than \(\lambda\). In particular,
\[
\forall\eta<\min(\theta,\aleph_{\lambda^+})\quad
\mathcal P(\eta)\preccurlyeq^*X.
\]

Take a cofinal sequence of infinite cardinals \(\langle\mu_i:i<\tau\rangle\) below \(\eta\). The choice principle AC\(_\tau\), a consequence of DC\(_\lambda\), chooses surjections \(f_i:X\to\mathcal P(\mu_i)\). The single map \((i,x)\mapsto(\mu_i,f_i(x))\) has domain \(\tau\times X\preccurlyeq^*X\) and supplies exactly the uniform-prefix map for \(C=\{\mu_i:i<\tau\}\). Lemma 1 finishes the argument. This step individually needs only AC\(_\tau\), besides W. For the displayed lower bound, any infinite limit cardinal \(\aleph_\alpha\) at a nonzero limit index \(\alpha<\lambda^+\) has cofinality \(\operatorname{cf}(\alpha)\leq\lambda\); the aleph enumeration is strictly increasing and continuous. Together with Theorem A this rules out a first failure below that index. \(\square\)

**Downstream application to another explicit open question.** Independently of W, \(\lambda^+<\theta\): every ordinal less than \(\lambda^+\) can be coded by a wellorder on a subset of \(\lambda\), encoded in \(\mathcal P(\lambda)\subseteq X\). Decoding all such codes gives a surjection from \(X\) onto \(\lambda^+\). By the defining property of \(\theta\), this places \(\lambda^+\) strictly below it. Theorem A therefore proves \(\mathcal P(\lambda^+)\preccurlyeq^*V_{\lambda+1}\) under W, even without the higher limit step. In Goldberg's [*Even ordinals and the Kunen inconsistency*, §3.4, p.16](https://math.berkeley.edu/~goldberg/Papers/EvenOrdinalsAndTheKunenInconsistency.pdf#page=16), the author explicitly singles out \(S=\mathcal P(\epsilon^+)\) as a still-open special case of the reverse implication \(j_U[S]\in M_U\Rightarrow S\preccurlyeq^*V_{\epsilon+1}\). At the limit level \(\epsilon=\lambda\), the requisite surjectivity is thus obtained under W (in particular, the extra dependent choice in §3 below). We do not claim the unrestricted special case or any general transitive-set converse.

The **strong-limit consequence** is that, on this entire interval, no \(\mathcal P(\eta)\) surjects onto \(\theta\), since such a surjection could be composed with one from \(X\), contrary to the definition of \(\theta\). If additionally \(\theta\leq\aleph_{\lambda^+}\), the result establishes the entire strong-limit conclusion (with these extra hypotheses). We do not show that this bound on \(\theta\) follows from the original embedding hypotheses.

## 3. Large-cardinal input and limitations

Goldberg Lemmas 4.3 and 4.7 imply W from DC\(_\lambda\) and a nontrivial elementary selfembedding of \(V_{\lambda+2}\) with critical sequence cofinal in \(\lambda\). For a local embedding with a shorter critical-sequence supremum \(\sigma\leq\lambda\), the same lemmas apply with \(\mathrm{I}(\sigma,\lambda)\) and \(\mathrm{DC}_\sigma\); the limit-closure proof then bounds the first failing cardinal's cofinality strictly above \(\sigma\), while the base remains \(\lambda\). For rank-Berkeley \(\lambda\), the required I\((\lambda,\lambda)\) follows by the same two-embedding argument: if an instance fails at \(\alpha<\lambda\), take a selfembedding \(j\) of the level with \(\operatorname{crit}(j)>\alpha\) below \(\lambda\). It fixes \(\lambda\) by its rank definition and fixes \(\alpha\). Then \(j^2(A)\) is still a failing instance, but the restrictions \(j\restriction V_{\lambda+1}\) and its \(j\)-image have distinct critical points in \((\alpha,\lambda)\) and the same source predicate \(j(A)\), contradicting failure. This uses the rank-preserving coding of the restriction and predicates in Goldberg's Lemma 4.3. No claim that rank-Berkeley alone implies DC\(_\lambda\) is made.

A separate sufficient hypothesis, illustrating the obstacle rather than solving it, is \(\mathrm{I}(\sigma,\lambda)\) for some infinite \(\sigma\leq\lambda\) together with a set surjection \(q:X\times\delta\to\mathcal P(X)\). Closing each slice under pullbacks and images by the canonical lower-rank embeddings gives a small elementary pointclass, uniformly indexed by \(\delta\). Least slice indices provide both pointclass choice and local collection (the index range of an X-indexed family is itself surjected by X). Goldberg Lemma 4.7, Theorem 4.8 and Proposition 4.1 then yield full coding. This is the mechanism of Theorem 4.5 with a set enumeration instead of its definability hypothesis. But this extra enumeration is incompatible with a nontrivial elementary selfembedding of \(V_{\lambda+3}\): prewellorders on X are subsets of X², hence coded by subsets of X. For every \(0<\eta<\theta\), take the least slice containing a code for a prewellorder of order type \(\eta\); taking all valid codes in that slice and all X-inputs gives a canonical surjection \(X^2\to\eta\). Fix the map \(X\to X^2\) once and obtain a single sequence of surjections indexed by the nonzero ordinals below θ (the zero ordinal is handled by the empty partial map), forbidden by Goldberg Proposition 5.2. Thus that route does not yield the rank-Berkeley case.

The main missing assertion for Theorem B is uniform-prefix collection at a limit cardinal of cofinality greater than \(\lambda\), or a way to bypass it. Goldberg's Theorem 4.8 assumes the local collection principle; we have not derived it. His theorems on wellfounded ultrafilters (7.12–13) use rank reflection, and his introduction explicitly notes that related higher-rank intermediates can fail for a mere local embedding. The present argument deliberately does not claim the full coding lemma or unrestricted Q9.5.

## 4. Attribution and v1.3 provisional assessment

The weak coding lemma and the local-collection upgrade are Goldberg's results (Lemmas 4.3, 4.7, Theorem 4.8, Proposition 4.1). The new scoped deduction is the uniform-prefix decoder and its choice-free successor and bounded-choice limit-cardinal closure. Targeted searches of the author's paper, related I0/choiceless literature and repository, including Goldberg's *Measurable cardinals and choiceless axioms*, §2.4 (whose general wellordered collection bound is not a bound by this X) did not locate this exact restricted statement (not a comprehensive novelty verification or external priority claim). This is a partial result with additional hypotheses; no complete-question count is added.

Independent internal v1.3 assessment: K=4.1 (generalized continuum problem is an important core consequence of extreme embeddings); raw A=2.5 (substantial restricted interval and extra DC, not the entire original hypotheses); I=2.5 (short adaptation of known Theorem 4.8, removing full local collection over this interval); D=2.9 (separately singled-out powerset case in *Even ordinals* with additional DC); T=2.8 (reusable uniform-prefix reduction, no further actual independent application). Aeff=2.5, total = 2.96/5, plausible interval 2.70–3.20, below the 4.20 priority line. The proof was evaluated by a non-proving internal reviewer; neither this score nor the mathematical review is external peer review. The broad original question remains open.
