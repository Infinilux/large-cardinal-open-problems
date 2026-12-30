# Reducing the large-random-product Goldstern problem to one random real

**Status.** Complete ZFC proof of a reduction theorem. This resolves the new-real obstruction in the known delta-system approach, but does not independently establish its one-random hypothesis. The full unqualified consistency assertion is not counted as proved in this note.

## Statement

Write GP for the unrestricted Lebesgue-null Goldstern principle. Write B_I for the random algebra of the product of copies of Cantor probability space indexed by I. Let W be a ZFC universe satisfying b=d=omega_2. Assume that W[r] satisfies GP whenever r is one random real over W. (It is not necessary to separately assume GP in W.) Then for every nonempty index set I, W[G] satisfies GP for every B_I-generic G.

Consequently, proving one-random preservation over the CH-start Laver model suffices to obtain consistency of GP + continuum ≥ omega_3. In Goto's [December 2025 RIMS slides, pages 9–12](https://t-goto.jp/slides/rims2025.pdf#page=15) the one-random hypothesis is explicitly asserted as a partial result proposed by Brendle. The same slides explain that the attempted large-product proof fails because the ground union of intersections need not describe its new members. We give a new uniform Borel hull lemma that handles precisely that problem. We do not import the one-random assertion as an independently verified theorem: in the short slide proof the passage through uncountable intersections merits additional justification. If that assertion is independently available, the theorem here finishes the large-continuum construction. The original large-continuum question is [Goto, arXiv:2206.08147v4, Problem 11.1](https://arxiv.org/pdf/2206.08147#page=13).

## 1. A uniform ground hull for new random points

Let M be a ZFC universe with b=d=kappa, and suppose the extension by one random real satisfies GP. Fix in M an arbitrary sequence (C_beta: beta<kappa) of Borel Lebesgue-null sets in Cantor space X=2^omega. In forcing extensions always interpret each Borel code naturally, without interpreting a ground-model intersection as a new intersection.

We claim that there is a single Borel null set D coded in M such that in **every** product-random extension of M,
$$
\bigcup_{\alpha<\kappa}\ \bigcap_{\beta\geq\alpha} C_\beta \ \subseteq D.
$$
The sets C_beta need not be increasing.

To see this, single-random forcing is ccc and omega^omega-bounding, so b=d=kappa remains true. In M[r], apply GP to the increasing sequence of null sets given by the intersections over beta≥alpha (the no-null-tower characterization follows from a cofinal increasing scale and its finite modifications, as in Goto Theorem 5.1). Choose a name for a Borel null hull of their union. Borel reading of a random real name gives a ground Borel relation H⊂X×X such that H_r is this hull almost surely; all its vertical sections may be made null by modifying a ground null set of first coordinates. Write lambda for fair-coin probability on X.

Define the ground Borel null set
$$
D=\{y:\lambda(\{r:(r,y)\in H\})>0\}.
$$
Borel measurability follows from integration of a Borel indicator, and nullness follows from Fubini. We prove a much stronger ground assertion:
$$
\forall\nu\in\mathcal P(X)\;
\left[(\exists\alpha)(\forall\beta\geq\alpha)\ \nu(C_\beta)=1
\implies \nu(D)=1\right],
$$
where P(X) now means the Borel probability measures on X.

Fix such a measure nu in M (atoms allowed), and choose a ground Borel f:X→X with f_*lambda=nu, using the usual simulation of any Borel probability by an atomless standard probability space. On the compact group X use coordinatewise addition modulo 2. For each fixed ground t∈X, translation r↦r+t preserves lambda and randomness. For every beta≥alpha, the event f(r+t)∈C_beta has probability one. Therefore the one-random forcing forces the conjunction over all these ground ordinals, i.e. that f(r+t) belongs to the new intersection; this is a Boolean-valued conjunction, **not** a claim that an uncountable intersection of measure-one sets in M has measure one. The chosen name for the hull then gives
$$
\lambda\{r:f(r+t)\in H_r\}=1
$$
for each fixed t in M. The relation on (r,t) in this last display is Borel in M. Ordinary Fubini in M now gives, for lambda-almost every r,
$$
1=\lambda\{t:f(r+t)\in H_r\}=\nu(H_r).
$$
Fubini for lambda×nu implies \(\lambda\{r:y\in H_r\}=1\) for nu-almost every y. In particular nu(D)=1. This is a genuine simultaneous ground Borel hull for all probability laws with the eventual-full-measure property; no common exceptional set for the uncountably many C_beta was taken.

Finally take a name y in an arbitrary product-random extension and a condition p forcing its membership in the new liminf. Strengthen p to decide a bound alpha on the liminf membership. All real names and individual conditions in a product-random algebra are supported on countably many coordinates (take countably many Borel supports of antichains deciding the bits). The distribution nu in M of the Borel reading of y conditional on p is a Borel probability measure. For every beta≥alpha the very fact p forces y∈C_beta gives nu(C_beta)=1. Thus nu(D)=1 by the preceding assertion, so p forces y∈D. Since this works below every condition forcing liminf membership, the desired inclusion holds for absolutely all new random points. The case of a trivial countable support is handled by a Dirac measure, also covered above.

## 2. Weak delta-system reduction at omega_2

Assume W as in the theorem and suppose a B_I-name (A_alpha:alpha<omega_2) is increasing and each set null. The product algebra is ccc and bounding, so b=d=omega_2 is unchanged. It is enough to prove the union null.

Choose names for Borel null hulls B_alpha of A_alpha. If working below a condition p forcing these facts, define the names to be empty outside p, so all hulls are forced null. Every hull code has a ground countable support J_alpha⊂I. For clarity we establish the needed weak delta system directly in W. The union of omega_2 many countable supports has size ≤omega_2, and may be identified with a subset of omega_2. There is a club of ordinals beta<omega_2 with J_alpha⊂beta for all alpha<beta. For beta on this club of cofinality omega_1, J_beta∩beta is bounded below beta. Fodor's lemma gives a common bound gamma on a stationary subset. A fixed enumeration of gamma by at most omega_1 ordinals gives omega_1 many countable initial segments cofinal among countable subsets of gamma (if gamma is countable, use gamma itself). Thus there is a countable J⊂I and a cofinal collection S of indices such that for any distinct alpha,beta in S, J_alpha∩J_beta⊂J: for alpha<beta both in S, the intersection lies in J_beta∩beta. We can enlarge J to include the support of p if necessary. The petals P_alpha=J_alpha\J are pairwise disjoint. Reindex the cofinal subsequence in increasing order by omega_2.

Work in M=W[G_J]. If J is nonempty, its random forcing is equivalent to one random real. If J is empty, M=W. In either case M extended by one random real satisfies GP by hypothesis, since adjoining a countable product followed by one random is itself equivalent to one random (product probability and Fubini). Also M has b=d=omega_2.

For each alpha the hull B_alpha has a Borel reading as a relation K_alpha(s,y) in M, with s the petal random tuple. Its vertical sections in y are null for almost all s, since the original name is forced null. This remains true when we factor first through the root extension: the conditional exceptional set in s is null for root-almost every root, by Fubini, and each such statement is forced for every alpha. If P_alpha is empty use the trivial one-point probability. Define
$$
C_\alpha=\{y:\lambda_{P_\alpha}\{s:K_\alpha(s,y)\}>0\}.
$$
These are Borel null sets in M by Fubini (for an empty petal this is just the existing hull).

We check the key inclusion in the **entire** remaining product extension, not just M. For any name y, choose a countable support K for y in I\J. Only countably many nonempty pairwise disjoint petals meet K. For each alpha whose petal is disjoint from K, if y∉C_alpha the probability over that petal of y∈B_alpha is zero. Formally read y as a Borel function of the K-coordinates; Fubini on K×P_alpha shows the event y∉C_alpha and y∈B_alpha is null. Hence the full forcing forces y∈B_alpha→y∈C_alpha for all these alpha. In the given extension the countably many exceptional indices are bounded below omega_2. It follows that
$$
\bigcup_\xi A_\xi
\ \subseteq\ \bigcup_\alpha\bigcap_{\beta\geq\alpha}B_\beta
\ \subseteq\ \bigcup_\alpha\bigcap_{\beta\geq\alpha}C_\beta .
$$
The first inclusion uses increasing A_xi and our cofinal reindexing. The second uses the preceding name-by-name disjoint-support argument, which applies to every real in the full product extension.

Apply the uniform hull lemma in M to the C_beta. Its hypotheses hold because adjoining one random to M is equivalent to adjoining one random to W. We obtain a fixed ground-to-the-remaining-product Borel null hull D covering the new liminf. Thus the tower union is null. The same scale equivalence used in the lemma proves GP in W[G]. This proves the reduction theorem.

## 3. Application and exact remaining issue

The classical CH-start omega_2-Laver model W satisfies b=d=omega_2 and GP by Goto's [Theorem 5.3](https://arxiv.org/pdf/2206.08147#page=7). If the one-random preservation assertion in the RIMS slides holds for W, applying the reduction with |I|=omega_3 makes continuum at least omega_3 while retaining GP. The proof also gives the implication for any product size, not just omega_3.

The large-product proof in the slides already found a weak delta system and a Borel hull for intersections with disjoint coordinates. We credit that reduction. The new idea is the uniform Borel hull lemma derived by averaging **all translated samplers of every probability law**. This removes the precise obstruction noted in the slides: knowing a ground liminf is null does not automatically bound the new liminf. This proof instead controls every conditional distribution of every random-product name.

There is no circular use of the large-product conclusion. However the one-random hypothesis really is used, at the start of the uniform hull lemma. The slides' one-random proof bounds a ground liminf of Borel subsets of the product; a separate justification is needed to control its new points. Without an independently established proof of that assertion, this note should be cited as a reduction theorem and not an unconditional consistency proof. We record the exact remaining question: does a single random extension of the CH-start Laver model still satisfy GP? There is no need to tackle unbounded support products once that is resolved.

Public searches of Goto's exact question, author slides and indexed preprints did not reveal this translated-sampler argument. Priority is provisional; no exhaustive gated-index search or independent review is claimed. No Lean proof.
