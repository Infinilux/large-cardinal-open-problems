# Maximal independence under AD without dependent choice

**Source and answer.** Stewart Bahrke and Nam Trang, *Independent families under determinacy-like hypotheses*, [arXiv:2611.14366v1, Question 3](https://arxiv.org/html/2611.14366v1#S3). The paper asks about infinite maximal independent families in the Chang model under AD without DC. We give a negative answer under the paper's standing assumption that infinite sets are Dedekind infinite. In fact, the proof works for every proper ideal on an ordinal, without requiring either of the two ideal hypotheses in the paper's Theorem 28, and without \(V=L(\mathrm{On}^{\omega})\). The statement does not exclude finite maximal families for arbitrary atomic ideals, which the original source discusses separately in Proposition 15. Candidate paper proof, internally independently checked, awaiting external review.

## 1. Two elementary observations in ZF

Let \(I\) be a proper ideal on an ordinal \(\kappa\). A family \(\mathcal F\) is \(I\)-independent when every finite Boolean combination is \(I\)-positive. Identify a finite partial function \(p:\mathcal F\rightharpoonup 2\) with the combination
\[
 B_p=\bigcap_{\substack{a\in\operatorname{dom}p\\p(a)=1}}a
 \;\setminus\!\bigcup_{\substack{a\in\operatorname{dom}p\\p(a)=0}}a.
\]
The empty intersection is \(\kappa\). If \(p,q\) agree on their common domain, \(B_p\cap B_q=B_{p\cup q}\).

Suppose that \(\mathcal F\) is maximal independent. For any \(U\subseteq\kappa\) some \(B_p\) satisfies \(B_p\subseteq_I U\) or \(B_p\subseteq_I(\kappa\setminus U)\), where \(A\subseteq_I B\) means \(A\setminus B\in I\). If both sides are \(I\)-positive and \(U\notin\mathcal F\), otherwise adding \(U\) preserves independence, which contradicts maximality. If \(U\in\mathcal F\), choose \(B_p=U\). If one side is \(I\)-small, any \(B_p\) is almost contained in the other side. Thus this observation applies to **all** subsets, not just positive co-positive ones.

We shall also use the density ideal
\[
 \operatorname{id}_I(\mathcal F)=\{Z\subseteq\kappa: \text{every }B_p\text{ has a refinement }B_q\subseteq B_p,\ B_q\cap Z\in I\}.
\]
It includes \(I\) and is an ideal: for two members, refine first for one and then for the other; finite unions follow. In particular no \(B_p\) can belong to this ideal, by taking a refinement of itself and using independence. These are the elementary observations in the original source, Propositions 12 and 17 and Fact 16.

## 2. A countable partition into density-small fibers

Assume that \(\mathcal F\) contains a countably infinite subfamily \(\langle a_m:m<\omega\rangle\) of distinct elements and that there is no injection \(\omega_1\to2^\omega\). Define \(\sigma:\kappa\to2^\omega\) by \(\sigma(\xi)(m)=1\) iff \(\xi\in a_m\).

The set \(E=\sigma[\kappa]\) of realized signatures is well-orderable, by taking the least ordinal in each nonempty fiber. It is infinite: each binary pattern on the first \(r\) members has positive, hence nonempty, Boolean combination, giving at least \(2^r\) distinct realized signatures. The hypothesis on reals then makes \(E\) countably infinite, since an uncountable well-ordered \(E\) would yield an injection from \(\omega_1\). Fix an enumeration without repetitions \(e_n\) of \(E\); this is one existential choice, not a choice sequence for an uncountable family. Put \(A_n=\{\xi<\kappa:\sigma(\xi)=e_n\}\).

For every finite partial assignment \(p\) and every finite set \(J\subseteq\omega\), there is an extension \(q\supseteq p\) with
\[
 B_q\cap\bigcup_{n\in J}A_n=\varnothing.
\]
Indeed, for each of the finitely many \(n\in J\), use a distinct index \(m\) with \(a_m\notin\operatorname{dom}(p)\) or among the previously selected coordinates; choose the least unused such index and require its value to be opposite to \(e_n(m)\). This is a finite extension of \(p\), so \(B_q\) remains \(I\)-positive and avoids every selected fiber. It follows that finite unions of the \(A_n\)'s belong to \(\operatorname{id}_I(\mathcal F)\). This derives the partition directly from the author's Lemma 18; it does not use countable completeness of \(I\).

## 3. Perfect almost disjoint family and finite counting

**Theorem (ZF).** Assume every subset of \(2^\omega\) has the Baire property and there is no injection \(\omega_1\to2^\omega\). There is no maximal \(I\)-independent family on an ordinal \( \kappa\) containing a countably infinite subfamily, for any proper ideal \(I\).

**Proof.** Suppose otherwise. Use the preceding partition and define for every \(t\subseteq\omega\)
\[
 U(t)=\bigcup_{n\in t}A_n,\qquad
 G=\{t\in2^\omega:(\exists p)\ B_p\subseteq_I U(t)\}.
\]
By maximality and the all-subsets observation, \(G\cup\{\omega\setminus t:t\in G\}=2^\omega\). If \(G\) were meager then its complement-image would also be meager, contradicting the Baire category theorem for Cantor space. The latter is available in ZF: a sequence of dense open sets admits a branch obtained recursively by least coded finite extensions. These operations do not require DC on arbitrary sets. By the Baire property there is a nonempty basic open set on which \(G\) is comeager.

The perfect almost disjoint family lemma (Miller, as proved in the source's Lemma 22) supplies a perfect almost disjoint \(P\subseteq G\) of infinite subsets of \(\omega\). For clarity, the lemma does not need choice here. Pass to the dense comeager space of infinite, co-infinite subsets and use increasing enumerations of infinite subsets. Inside a suitable basic open neighborhood choose a sequence of dense open requirements witnessing comeagerness (a single given meager-set witness suffices). Construct a binary tree of increasing finite sequences meeting the successive requirements. At each level, extend the two children of every current stem in a fixed order, requiring all *new* entries for each extension to be larger than every entry chosen in the preceding extensions at that level and all entries at earlier levels. A dense open requirement can be met beyond each such lower bound, by first extending the stem with a sufficiently large entry and then using density. The least finite extension in a fixed enumeration of finite sequences meets the requirement. This gives a deterministic recursion in ZF. Each infinite branch meets every requirement, distinct branches intersect only in a finite initial segment of their ranges, and the binary branches give an injection \(2^\omega\to P\). No uncountable choice of finite Boolean combinations has been made.

For every \(t\in P\), let \(n(t)\) be the least natural number \(n\) for which some \(p\) with domain of size \(n\) has \(B_p\subseteq_I U(t)\). This number exists by definition of \(G\). If \(t\ne u\) in \(P\), **any** two witnessing assignments \(p,q\) are incompatible. For if they were compatible,
\[
 B_{p\cup q}\subseteq_I U(t)\cap U(u)
   =\bigcup_{n\in t\cap u}A_n
   \in \operatorname{id}_I(\mathcal F).
\]
Alternatively, directly use the finite-fiber avoidance extension of \(p\cup q\) from §2 to contradict positivity of the extension. The density-ideal formulation also contradicts the observation in §1.

For each \(n<\omega\) put \(P_n=\{t\in P:n(t)=n\}\). We claim \(|P_n|\le 2^n\). Otherwise pick just \(2^n+1\) distinct members \(t_1,\ldots,t_{2^n+1}\) and one corresponding assignment of size \(n\) for each. Finite choice is provable in ZF. Let \(S\) be the finite union of their domains, of size \(s\). Each assignment has \(2^{s-n}\) total binary extensions on \(S\), and the extension sets are pairwise disjoint by incompatibility. The resulting \((2^n+1)2^{s-n}>2^s\) total extensions are impossible.

Finally, each \(P_n\) is a finite set of reals with a canonical ordering under the lexicographic order on \(2^\omega\). Send a member \(t\) to the pair of its unique \(n(t)\) and its position in that finite ordering. This is an injection \(P\to\omega\times\omega\) in ZF, contradicting the injection \(2^\omega\to P\) and Cantor's theorem. \(\square\)

## 4. Consequences and scope of novelty

AD gives the Baire property for all sets of reals and the nonexistence of injections \(\omega_1\to2^\omega\) (the paper's Fact 1). Its base theory explicitly assumes all infinite sets are Dedekind infinite, so every infinite \(\mathcal F\) satisfies the countable-subfamily hypothesis. Thus under the paper's very own hypotheses, even without DC, there is no infinite maximal \(I\)-independent family on any ordinal, in particular for the reasonable ideals of Theorem 28 and in the model asked about in Question 3. Non-atomic ideals also have no finite maximal independent families, by the original Proposition 15.

The novelty of the present argument relative to the source is the **finite cylinder counting** in place of the author's collapse forcing and \(\Delta\)-system argument (Theorem 25), combined with allowing an arbitrary set \(U(t)\) in the maximality test. The signature-fiber observation and perfect almost-disjoint lemma are credited to the source and Miller respectively. The ordinary \(\omega,\mathrm{Fin}\) case is not new (see e.g. [Brendle–Fischer–Khomskii, arXiv:1905.04756, p. 2](https://arxiv.org/pdf/1905.04756#page=2)); the answer here concerns the stated generalized question. Source/title/identifier and specific conclusion searches returned the original preprint and background references without a directly matching prior solution of the generalized question. This is a bounded, provisional literature check, not a priority guarantee.


**Further observation.** The argument that a nonmeager (G) contains a perfect almost disjoint family and leads to the finite counting contradiction uses only the given independent family, not maximality. Hence (G) itself is meager for any such family. So is its complement-image. Outside their union, the fiber union (U(t)) splits every finite Boolean combination; this provides a new independent member for every (t) in a comeager set. Source audit: Trang's author-hosted [manuscript, p.14](https://sites.cos.unt.edu/~ntrang/ADmifs.pdf#page=14) also retains Question 3. Independent source search and mathematical check found no matching generalized prior answer, except the classical countable case already credited.
