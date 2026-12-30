# Downward transference of Ramsey-like properties under inner-model powerset agreement

**Candidate answer to Apter–Friedman–Fuchs, Question 2.9**.

Source: A. W. Apter, S. Friedman, G. Fuchs, *More on HOD-supercompactness*, Annals of Pure and Applied Logic **172** (2021), 102901, [author's preprint, Definition 2.5, Question 2.9 and Observation 2.11, pp. 3–5](https://www.math.csi.cuny.edu/~fuchs/LargeCardinalsAndHOD.pdf#page=5), [DOI](https://doi.org/10.1016/j.apal.2020.102901), [published article, section 2](https://www.sciencedirect.com/science/article/pii/S0168007220301251). Their question asks whether an \( (N,\mathcal P(\kappa)) \)-measurable cardinal inherits properties in the inner model \(N\) stronger than ineffability, and asks about higher powerset agreement. We give affirmative answers, without assuming the HOD Hypothesis or that the inner model is fine-structural. All results here are paper proofs.

## Theorem

Suppose \(N\) is an inner model of ZFC and \(j:V\to W\) is an elementary embedding into a transitive class, with critical point \(\kappa\), as in the source. Write \(N'=j(N)\) in the source's sense (the union of the images of the rank initial segments of \(N\)). Assume

\[
\mathcal P(\kappa)^N=\mathcal P(\kappa)^{N'}.
\]

Then in \(N\), \(\kappa\) is both completely ineffable and **super weakly Ramsey** (hence weakly Ramsey, or 1-iterable). In fact, for every \(A\subseteq\kappa\) in \(N\), there is a transitive weak \(\kappa\)-model elementary in \(H_{\kappa^+}^N\), equipped in \(N\) with a weakly amenable normal ultrafilter with a well-founded ultrapower. These implications apply in particular to the source's \((N,\mathcal P(\kappa))\)-measurability hypothesis, and therefore also to every larger powerset-agreement hypothesis.

More strongly, fix the ordinal \(\mu=(2^\kappa)^N\). If additionally \(\mathcal P(\mu)^N=\mathcal P(\mu)^{N'}\), then \(\kappa\) is \(\omega\)-Ramsey in \(N\). Thus the higher-agreement part has the additional consequence, for example, under \((N,\mathcal P(\kappa^+))\)-measurability when \(N\) satisfies GCH at \(\kappa\) (or more generally when \(\mu\leq\kappa^+\), with \(\kappa^+\) computed as in the hypothesis). No GCH is required for the first two conclusions. Without the stated bound on \(\mu\), the last conclusion is asserted at powerset agreement up to \(\mu\), not automatically at \(\kappa^+\).

## 1. Agreement on hereditarily small sets and the derived measure

We use that if two transitive inner models of ZFC agree on the powerset of an infinite ordinal \(\chi\) which is a cardinal in one, then they agree on its cardinality and on all sets of hereditary cardinality at most \(\chi\) (computed internally). Indeed, use the canonical ordinal pairing on \(\chi\) and encode a well-founded extensional relation on a subset of \(\chi\), with a distinguished element, by a subset of \(\chi\). Cardinality of \(\chi\) is absolute between the two models: any bijection between \(\chi\) and a smaller ordinal is coded by such a subset. Their well-foundedness judgments on each well-founded code agree, because a well-founded relation in a transitive ZFC model has an ordinal rank function there; actual well-foundedness conversely implies internal well-foundedness. Both models therefore collapse the same codes to the same sets. This also gives agreement on \(\chi^+\), since the well-order types of relations on subsets of \(\chi\) determine that successor cardinal.

A critical point of a nontrivial elementary embedding of the ambient ZFC universe is inaccessible, and remains inaccessible in an inner model. Put

\[
H=H_{(\kappa^+)^N}^{N}=H_{(\kappa^+)^{N'}}^{N'}.
\]

In particular, any element, sequence, or structure whose hereditary size is at most \(\kappa\) in one of \(N,N'\) belongs to both. The models agree on elementary-submodelhood in the fixed set structure \((H,\in)\), by absoluteness of satisfaction for set structures. Define

\[
U=\{X\subseteq\kappa:\kappa\in j(X)\}.
\]

As usual, this is the ambient normal measure derived from \(j\). In particular its members are stationary in \(V\), and it is closed under diagonal intersections of ambient \(\kappa\)-sequences. The source's Observation 2.11 already establishes that its restriction to subsets in \(N\) is weakly amenable to \(N\). Here is the exact relevant argument. For any sequence \(\vec X=\langle X_\xi:\xi<\kappa\rangle\in N\) of subsets of \(\kappa\),

\[
\{\xi<\kappa:X_\xi\in U\}
=\{\xi<\kappa:\kappa\in j(\vec X)(\xi)\}\in\mathcal P(\kappa)^{N'}=\mathcal P(\kappa)^N.
\]

The right-hand set is formed by Separation in \(N'\), using \(j(\vec X)\in N'\). Consequently, for every \(m\in N\) of size at most \(\kappa\) in \(N\), the trace \(U\cap m\) belongs to \(N\): enumerate \(m\cap\mathcal P(\kappa)^N\) there, and use the displayed test. If this collection is empty the trace is empty; otherwise pad the enumeration to length \(\kappa\). These statements require no internal availability of the entire measure \(U\) in \(N\).

## 2. Complete ineffability

In \(N\), let \(S_0\) be the family of stationary subsets of \(\kappa\). Recursively form decreasing families

\[
S_{\xi+1}=\{S\in S_\xi:\text{for every }\kappa\text{-list }\vec a\text{ there are }A\subseteq\kappa\text{ and }T\in S_\xi,
\ T\subseteq S,\ T\subseteq\{\alpha<\kappa:a_\alpha=A\cap\alpha\}\},
\]

and take intersections at limits. Here a \(\kappa\)-list is a sequence with \(a_\alpha\subseteq\alpha\). All quantification in this recursion is internal to \(N\). The sequence stabilizes, as witnessed in \(N\) by a stage before the successor cardinal of the cardinality of \(\mathcal P(\kappa)^N\). Each stage is upward closed among subsets of \(\kappa\), by induction. This is the standard derivative characterization of complete ineffability; equivalently one can use homogeneous stationary sets for two-colorings of pairs (see Benhamou–Gitman, Definition 3.6 at \(\lambda=\kappa\), under the usual identification with the ordinal club).

We prove by external induction that every member of \(U\cap N\) belongs to every stage (where \(U\cap N\) here and below consists of subsets of \(\kappa\)). For the initial stage, ambient stationarity implies stationarity in \(N\). The limit step is immediate. At the successor stage let \(S\in U\cap N\) and let \(\vec a\in N\) be any \(\kappa\)-list. For each \(\xi<\kappa\) put \(X_\xi=\{\alpha<\kappa:\xi\in a_\alpha\}\). The sequence of these sets belongs to \(N\). Set \(A=\{\xi<\kappa:X_\xi\in U\}\), an element of \(N\) by the previous section. For each \(\xi\), let \(Y_\xi=X_\xi\) or its complement according to whether \(\xi\in A\). Every \(Y_\xi\) is in \(U\). Normality gives

\[
T=S\cap\triangle_{\xi<\kappa}Y_\xi\in U.
\]

Moreover \(T\in N\), because \(A,S,\vec a\) belong to \(N\). The defining property of diagonal intersection says exactly that for each \(\alpha\in T\), \(a_\alpha=A\cap\alpha\). By induction \(T\in S_\xi\). This verifies the successor condition. The fixed point of the derivative is therefore nonempty (it contains \(\kappa\)) and witnesses complete ineffability in \(N\).

To relate the list definition to the pair-coloring definition directly: if \(c:[\kappa]^2\to2\), take \(a_\alpha=\{\xi<\alpha:c(\{\xi,\alpha\})=1\}\). On a set \(T\) homogeneous for this list with thread \(A\), the two pieces \(T\cap A\), \(T\setminus A\) are pair-homogeneous. The fixed-point family obtained above can be taken to contain the actual ambient measure trace externally; alternatively, its fixed-point defining list property and the direct standard equivalence with the pair-coloring family formulation give complete ineffability. More explicitly, the same derivative proof works verbatim with the pair-coloring operator: from \(S\in U\cap N\) define \(A\) as above, choose the \(U\)-large piece of \(T\) according to membership in \(A\), and that piece is in \(U\cap N\) and homogeneous for \(c\). Thus there is no dependence on a convention about the definition of complete ineffability.

This generalizes the ambient stationary-set derivative argument for generic weakly amenable normal measures (Benhamou–Gitman, *Cardinals of the \(P_\kappa(\lambda)\)-Filter Games*, Theorem 3.7, [arXiv:2504.00119](https://arxiv.org/pdf/2504.00119#page=14)) to an external trace on an arbitrary inner model.

## 3. Super weakly Ramsey: a tree in the image inner model

Fix \(A\in\mathcal P(\kappa)^N\). Our construction uses a tree of compatible partial embeddings, in the spirit of Gitman–Welch, *Ramsey-like cardinals II*, Theorem 3.4, and Gitman–Schlicht, *Between Ramsey and measurable cardinals*, Theorem 2.15. The essential additional step is to construct the tree in \(N'\), not to assume that \(N\) contains the partial embeddings. The shared hereditary-size agreement will return the resulting model and ultrafilter to \(N\).

In \(V\), recursively choose \(m_n\) which belong individually to \(N\), such that 
- \(m_n\prec H\), \(\kappa+1\subseteq m_n\), and \(|m_n|^N=\kappa\);
- \(A\in m_0\);
- \(m_n, u_n\in m_{n+1}\) and \(m_n\subseteq m_{n+1}\), where \(u_n=U\cap m_n\).

This is possible because each \(m_n\) and each \(u_n\) has hereditary size at most \(\kappa\) in \(N\) and the latter belongs to \(N\) by weak amenability. Use downward Löwenheim–Skolem inside \(N\) on the set structure \(H\), adding at most \(\kappa\) many required parameters. The elementary-submodel relation also implies that successors containing the previous models as elements and \(\kappa+1\) as a subset can be taken to contain all elements of those models. We are not asserting that the externally constructed infinite sequence belongs to \(N\).

For each \(n\), choose in \(N\) a bijection \(e_n:\kappa\to m_n\). Its graph is in \(H\), hence in \(N'\). Since \(j(e_n)\in N'\) and \(j\) fixes the ordinals below \(\kappa\),

\[
h_n=j\upharpoonright m_n=(j(e_n)\upharpoonright\kappa)\circ e_n^{-1}\in N'.
\]

Let \(K=j(H)\), a fixed transitive set belonging to \(N'\). Since \(j\) restricts to an elementary map on the set structure \(H\), each \(h_n:m_n\to K\) is elementary, fixes each ordinal less than \(\kappa\), sends \(\kappa\) to \(j(\kappa)>\kappa\), and satisfies

\[
u_n=\{X\in m_n:X\subseteq\kappa,\ \kappa\in h_n(X)\}.
\]

We can now define inside \(N'\) a set-sized tree \(T\) of finite sequences \(\langle (p_i,g_i):i<\ell\rangle\), ordered by end extension. Require all of the following:

1. \(p_i\prec H,\ \kappa+1\subseteq p_i\), and \(|p_i|^{N'}=\kappa\); \(A\in p_0\) when \(\ell>0\).
2. Each \(g_i:p_i\to K\) is elementary, fixes every ordinal below \(\kappa\), and satisfies \(g_i(\kappa)>\kappa\).
3. Write \(v_i=\{X\in p_i:X\subseteq\kappa,\ \kappa\in g_i(X)\}\). For successive indices require \(p_i\subseteq p_{i+1}\), \(g_i\subseteq g_{i+1}\), and \(p_i,v_i\in p_{i+1}\).

All tests are first-order set predicates in \(N'\) with set parameters \(H,K,A,\kappa\); satisfaction for set models is definable. All nodes are bounded in the set of finite sequences of subsets of \(H\) and maps into \(K\). In particular the tree is a set in \(N'\). The externally constructed \(\langle(m_n,h_n):n<\omega\rangle\) is a branch in \(V\), since every finite node belongs to \(N'\) and all tests are absolute. If \(N'\) thought the strict-extension relation on this tree was well-founded, it would have an ordinal rank function for it, which would contradict that branch in \(V\). Thus \(N'\) has an infinite branch through \(T\) by its own ZFC.

In \(N'\) let \(p,g,v\) be the unions along this branch of \(p_i,g_i,v_i\) respectively. The elementary chain gives \(p\prec H\) and the compatible embeddings give an elementary \(g:p\to K\). It fixes ordinals below \(\kappa\) and sends \(\kappa\) above itself. The filter \(v\) is exactly the ultrafilter derived from \(g\) using the seed \(\kappa\). This is a normal \(p\)-ultrafilter, complete for \(p\)-sequences of length less than \(\kappa\); for example, normality follows by applying \(g\) to any diagonal sequence of measured sets in \(p\), and testing at \(\kappa\). In fact \(p\) is transitive: if \(a\in p\), then \(a\) has in \(H\) a bijective enumeration by some ordinal at most \(\kappa\); such an enumeration is in \(p\) by elementarity and every ordinal in its domain is in \(p\). Evaluation therefore gives \(a\subseteq p\). The same observation applies to each \(p_i\). In particular the weak \(\kappa\)-model we obtain is itself elementary in \(H\), not merely a collapse of a nontransitive substructure. Weak amenability follows from the inclusion of the previous traces: if \(x\in p\) has size at most \(\kappa\) in \(p\), choose a stage \(p_i\) containing \(x\) and a witnessing enumeration. Since all relevant ordinals are in \(p_i\), \(x\subseteq p_i\) and

\[
v\cap x=v_i\cap x\in p_{i+1}\subseteq p .
\]

The inclusion in \(p_{i+1}\) uses \(v_i,x\in p_{i+1}\) and definability of intersection in \(H\). Finally, the ultrapower by \(v\) is well-founded, because the map sending \([f]_v\) to \(g(f)(\kappa)\) is a membership-preserving and -reflecting map into the transitive set \(K\). These assertions are equivalently applied to the Mostowski collapse of \(p\); the collapse fixes \(\kappa+1\) pointwise and every subset of \(\kappa\) appearing in \(p\), so does not change \(v\) or \(A\).

Crucially, \(p,v\), as well as the collapsed model and its associated ultrafilter, belong to \(H\) as computed in \(N'\). Indeed \(p\) is a set of size \(\kappa\) of hereditarily \(\kappa\)-sized elements of \(H\), and \(v\subseteq p\); their transitive closures have size at most \(\kappa\). The collapsed model is transitive of size \(\kappa\). By the equality of the two hereditary-size structures, these sets belong to \(N\). All required small-model, normality, and weak-amenability statements are absolute about these shared structures, and actual well-foundedness of the ultrapower implies well-foundedness in \(N\). Since \(p\prec H\) is transitive and weak amenability is equivalent to the ultrapower preserving the subsets of \(\kappa\), the arbitrary parameter \(A\) shows that \(\kappa\) is **super weakly Ramsey** in \(N\), exactly Holy–Schlicht, [*A hierarchy of Ramsey-like cardinals*, Definition 4.5](https://www.dmg.tuwien.ac.at/holy/ramseylike.pdf#page=11). This property implies ineffability (their Lemma 4.7) and even is a weakly Ramsey limit of weakly Ramsey cardinals (Lemma 4.6). In particular it implies the ordinary weakly Ramsey/1-iterable conclusion (Gitman–Welch, Definition 2.11). We do not claim the ordinary weakly Ramsey property alone implies ineffability, nor confuse super weak Ramseyness with full Ramseyness, which would contradict the source's example of \(N=L\).

## 4. Stronger powerset agreement yields omega-Ramseyness

Let \(\mu=(2^\kappa)^N\), and assume the additional powerset agreement at \(\mu\). The coding argument in section 1 yields the common hereditary-size structure \(H_{\mu^+}\) of the two inner models. In particular, it yields equality of the interpretations of \(\mu\) and of the size of \(H\), which is \(\mu\) in each model. Consider, working in \(N\), the normal filter game of length \(\omega\) on its elementary \(\kappa\)-sized submodels of \(H\), with each model containing \(\kappa+1\) as a subset, and with the judge's terminal winning condition that the union ultrafilter have a well-founded ultrapower. This is the game \(\mathrm{RamseyG}^{\kappa^+}_\omega(\kappa)\) in Gitman–Schlicht, section 2. A challenger move at a later finite round includes the previous model and ultrafilter moves among its elements, and the models and filters extend earlier moves.

Suppose \(\sigma\) is a winning strategy for the challenger in this game in \(N\). The entire game arena of finite histories has size at most \(\mu\) in \(N\): \(|H|^N=\mu\), the number of \(\kappa\)-sized subsets is at most \(\mu^\kappa=\mu\), and filters and finite histories do not increase this bound. Each move is in \(H\). Consequently \(\sigma\) has hereditary size at most \(\mu\) in \(N\), and so \(\sigma\in N'\).

Build in \(N'\) the same tree as in section 3, replacing the initial requirement \(A\in p_0\) by the condition that each \(p_i\) is a move of the challenger according to \(\sigma\) against the preceding derived filters \(v_j\). Require the source game rules on the \(p_i\) explicitly, including closure under sequences of length less than \(\kappa\) and the internal coding of earlier finite histories. These closure tests agree in \(N\) and \(N'\): each such sequence in either model with entries in \(p_i\) has hereditary size at most \(\kappa\), so lies in the common \(H\). All finite histories and legality tests agree for the same reason. This remains a set tree. It has an external branch: follow \(\sigma\) in \(V\) and respond at each finite round with the trace of the actual \(U\) on the challenger's model. These traces are members of \(N\), all finite histories therefore belong to \(N\), and the challenger's responses are defined and legal. As before, the partial maps \(j\upharpoonright m_i\) individually belong to \(N'\), certifying the branch. The tree hence has a branch in \(N'\). Its sequence of moves (without the partial embeddings) has hereditary size at most \(\kappa\) in \(N'\), so it belongs to \(N\). The union ultrafilter is good by its factor embedding into \(K\), exactly as in section 3. The sequence is therefore a play in \(N\) winning for the judge against \(\sigma\), a contradiction.

In \(N\) the challenger has no winning strategy. By the Holy–Schlicht game characterization, as stated in Gitman–Schlicht, Theorem 2.14, this implies that \(\kappa\) is \(\omega\)-Ramsey there. The characterization uses absence of a challenger winning strategy, not an unwarranted assertion of determinacy of the good-ultrapower game. The improved conclusion at this larger threshold thus uses no assumption that the external measure or any of the high-rank partial embeddings belong to \(N\).

## Scope, precedents, and novelty checks

- The affirmative conclusion at \(\mathcal P(\kappa)\)-agreement answers the existential question about a stronger property; the proof supplies complete ineffability and super weak Ramseyness (both strengthen ordinary ineffability) rather than merely another proof of ordinary ineffability. The \(\omega\)-Ramsey result supplies a further conclusion at agreement up to \((2^\kappa)^N\), including the source's next powerset under the stated bound. It does not claim the whole possible downward hierarchy or its optimality.
- The ingredients are standard: the source's Observation 2.11 derives a weakly amenable normal trace; Gitman–Welch, [*Ramsey-like cardinals II*, Theorem 3.4 and Lemma 3.5](https://victoriagitman.github.io/files/ramseylikecardinalsii.pdf#page=6) use compatible partial embeddings and a tree to prove 1-iterability in \(L\); Gitman–Schlicht, [*Between Ramsey and measurable cardinals*, Theorems 2.14–2.15](https://arxiv.org/pdf/2311.12156#page=7), use related constructions between the Ramsey-like levels; and Benhamou–Gitman use a derivative for complete ineffability. The new proposed application is the tree in the image inner model together with the hereditary-size transfer to the source inner model, and the extension to an arbitrary inner model satisfying the precise Apter–Friedman–Fuchs agreement, not the invention of these general methods.
- The cited source itself rules out any unconditional conclusion incompatible with \(V=L\), by the special case \(N=L\). In particular full Ramsey or measurable cardinals in arbitrary such \(N\) are not claimed.
- Targeted literature review: searches by source title/Question 2.9 with weak Ramseyness, complete ineffability, and iterability located the above prior methods and downward absoluteness to \(L\), but no matching theorem for arbitrary inner-model powerset agreement. The author's 2018 preprint and the published 2021 journal article both contain the exact Question 2.9. Direct Hexagon searches for “More on HOD-supercompactness Question 2.9”, “inner model powerset measurable weakly Ramsey Fuchs”, and “HOD-supercompactness completely ineffable” each returned zero works, and the latest main research backlog had no matching entry. These are bounded novelty checks, not a claim of priority. These are candidate paper results, not peer-reviewed or Lean-checked.

- Additional prior result located during later source checking: Benhamou–Cummings–Goldberg–Hayut–Poveda, [*Compactness phenomena in HOD and the Optimality of Magidor's Covering theorem*, Proposition 3.5](https://arxiv.org/pdf/2608.24190#page=10), already establishes complete ineffability for the special case \(N=\mathrm{HOD}\), and points to iterability as a further consequence. That special case is not novel and is not independently counted. The present question is answered at the original arbitrary-inner-model scope, with the explicit super weak Ramsey construction and the additional agreement-threshold and countable-iterability results; no claim is made that analogous arguments are unavailable in other literature.

## Further strengthening

The [supplement on countable iterability](paper/CountableIterability.md) proves that the original powerset-agreement hypothesis suffices for every internally countable iterability level. This is not a separate original question and does not claim one measure iterable through all of ω₁.
