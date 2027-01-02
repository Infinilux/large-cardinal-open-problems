# Transfinite-degree preservation in the dense-ideal model

**Status (2027-01-02):** internally checked candidate paper proof, not Lean-formalized or independently refereed. This is a follow-up to [PaperProof.md](PaperProof.md), not a second solution of Benhamou–Weltsch Question 3.23. It depends on the stage-local master lemma proved in §2 of that note. The new argument is the construction of a *single* master condition across short limit iterations. In particular, taking the union of finitely many lifted universes would not suffice.

**Theorem (relative consistency).** If there is a huge cardinal, there is a model of ZFC in which every successor of a regular infinite cardinal carries a normal dense ideal, and one cardinal \(\delta\) is \(\lambda\)-supercompact for every cardinal
\[
\delta\leq\lambda<\delta^{+\delta}.
\]
Here \(\delta^{+0}=\delta\), successors mean the next cardinal, and at limit indices the sequence is continuous. In particular the model has a \(\delta^{+\omega}\)-supercompact cardinal \(\delta\) whose successor carries a normal dense ideal.

## 1. Initial lift and short tails

Use the iteration and notation of Eskew–Hayut, [Dense Ideals, Theorem 56](https://arxiv.org/html/2410.14359v1#S6) (EH). Let \(\theta\) be huge, let \(H\subseteq P_\theta\) be generic, and put \(W=V[H]\). The theorem gives inaccessibility of \(\theta\) in \(W\) and the dense ideals in \(V_\theta^W\). Choose the preservation point \(\delta\) as in that proof, also at a closed enumeration point of the almost-huge set. We have
\[
i:V\longrightarrow N,\quad \operatorname{crit}(i)=\delta,\quad
i(\delta)=\theta,\quad {}^{<\theta}N\subseteq N,\quad
i(A\cap\delta)=A.
\]
As in §3 of the earlier note, the map lifts to \(e_0:W_0=V[H_\delta]\to M_0=N[H]\), and \(M_0\) is closed under \(<\theta\)-sequences in \(W\). All embeddings below are the definable lifts of this fixed almost-huge ultrapower.

Write the successive collapse-with-uniformizer blocks above \(\delta\) using the continuous enumeration \(\lambda_\xi=\kappa_{\delta+\xi}\) of the closure points, with \(\lambda_0=\delta\). A block goes from a regular base \(\mu_\xi\), equal to \(\lambda_\xi\) at regular points and \(\lambda_\xi^+\) at singular limit points, to the next inaccessible upper parameter \(\lambda_{\xi+1}\). This is consecutive-*block* notation for EH's iteration, including its singular-limit clause. Put \(W_\beta=V[H_{\delta+\beta}]\) at the corresponding block cut (the initial cut is \(W_0\)); at a limit take the actual Easton-support limit, not merely the union of intermediate extensions.

Fix \(\gamma<\delta\). Because \(i\) fixes \(\gamma\) and each of its elements, its image sends each tail index \(\delta+\xi\), \(\xi<\gamma\), to \(\theta+\xi\). The target segment is therefore consecutive, with no skipped coordinates, and its limit cuts are the corresponding image cuts. Let \(R_\beta\) be the actual target quotient after \(H\) through \(\beta\) of these blocks, as computed in \(M_0\), for \(\beta\leq\gamma\). Use the usual iteration representation of the quotient, with stage names evaluated over the initial generic \(H\). We may choose normalized set-sized names throughout. Because the tail starts at \(\theta\) and has length \(<\delta<\theta\), full support on this tail is allowed by the Easton support restrictions. The analogous source tail starts at \(\delta\) and has length \(<\delta\).

Every target block has base at least \(\theta\), and by EH Lemma 40 it is strongly strategically closed at its base. In \(M_0\), each \(R_\beta\) is strongly \(\theta\)-strategically closed. Here is the iteration argument. At each coordinate choose a name for a winning strategy for games of length \(\theta\) in that coordinate. Play the strategy coordinatewise: at a response, earlier coordinates force that the current coordinate's descending history is legal, so a name for its response can be chosen by the forcing theorem. At limit turns, the coordinate histories are the corresponding restrictions of the play; a legal first move, if there is one, is passed to the coordinate strategy. Full tail support is allowed even after all coordinates have appeared. Induction on the length of the iteration also shows that the earlier forcing is \(<\theta\)-distributive, so \(\theta\) remains regular and the hypotheses on the coordinate strategies persist. This constructs the strategy in the target model. (One can equivalently use the game in which the responding player moves first at limits, by the implication from EH's strong version.)

The same strategy is legal when \(R_\beta\) is forced over \(W\): any play of length \(<\theta\) with conditions in \(M_0\) belongs to \(M_0\). Thus that forcing adds no \(<\theta\)-length ordinal sequences over \(W\), including when restricted below a condition. In any such generic extension by \(K_\beta\subseteq R_\beta\), \(M_0[K_\beta]\) is still \(<\theta\)-closed in \(W[K_\beta]\). Indeed, code a short list of \(M_0\)-names for its elements by ordinals using a sufficiently large ground set of names; distributivity makes the list old in \(W\), and closure puts it in \(M_0\). Evaluating the list gives the sequence in the target extension.

## 2. A single master through a short limit

We construct, in \(W\), coherent \(p_\beta\in R_\beta^{M_0}\), \(\beta\leq\gamma\), with \(p_\chi\restriction\beta=p_\beta\) for \(\beta\leq\chi\), such that every \(W\)-generic \(K_\beta\) containing \(p_\beta\) admits a lift
\[
 e_\beta:W_\beta\longrightarrow M_0[K_\beta],
 \qquad \operatorname{crit}(e_\beta)=\delta,\quad e_\beta(\delta)=\theta.
\]
The invariant is specifically that \(p_\beta\) is below the quotient images of *all source conditions* in \(H_{\delta+\beta}\), once their initial parts have been evaluated over \(H\). This stronger invariant is needed at nontrivial limits, where coordinatewise membership in generic filters alone is insufficient.

The empty condition works for \(\beta=0\). Suppose \(p_\beta\) has been constructed. In any \(W\)-generic extension by \(R_\beta\) below \(p_\beta\), the current embedding \(e_\beta\) exists and its target is \(<\theta\)-closed. The next source block generic is already in \(W\). Its upper parameter is \(<\theta\), and its image base is \(\geq\theta\). Consequently the stage-local master lemma of [the original candidate proof, §2](PaperProof.md#2-a-stage-local-lifting-lemma) applies to the next block. It gives a master \(q\) in the *internal* target block, below the image of every member of the actual source block generic.

We need a single **target name** for such a master, not just an external choice of one after each possible \(K_\beta\). Choose in \(W\) a cofinal set of source block generic conditions of size \(<\theta\), and source initial-iteration names for them. Such a set exists using the canonical dense presentation of each EH block, with parameters below \(\theta\): the collapse coding triples have bounded rank and the uniformizer's bounded-length conditions have a dense presentation of size below \(\theta\) by inaccessibility. The source initial segment is likewise a set of size below \(\theta\). Applying the ground embedding to these names, and interpreting their initial target parts over \(H\), produces a \(<\theta\)-length list of \(R_\beta\)-names in \(M_0\). The entire list belongs to \(M_0\) by closure in \(W\).

In the target extension by any \(K_\beta\) below \(p_\beta\), evaluating this list gives precisely the images of the selected source conditions under \(e_\beta\). The previous paragraph shows that the internal assertion “there is a block condition below every evaluation of the list” holds in \(M_0[K_\beta]\). Therefore \(p_\beta\) forces that assertion in \(M_0\). Otherwise a stronger internal condition forcing its negation could be placed in a generic over \(W\), contrary to the local lemma. The maximum principle in \(M_0\) supplies a single internal name \(\dot q_\beta\). Define \(p_{\beta+1}=p_\beta^\frown\dot q_\beta\). Since a master below a cofinal subfilter bounds the whole source generic, this extension forces the required coordinate inequalities for every source condition, not merely for the named cofinal list.

Now let \(\beta\leq\gamma\) be nonzero limit. The already chosen coherent conditions have length \(<\delta<\theta\); their list is in \(M_0\). Their union at the limit is a valid condition in \(R_\beta^{M_0}\) because the short tail allows full support.

For precision, let \(a\in H_{\delta+\beta}\) be any actual source iteration condition. Its initial image belongs to \(H\). Its tail support has cardinality \(<\delta\), so the image of this restricted support is pointwise the image of its coordinates; there are no additional coordinates in the image tail. At each \(\xi<\beta\) on that support, evaluation of the source coordinate of \(a\) in the source prefix generic is a member of the corresponding source block generic. The master at coordinate \(\xi\) forces an extension of its lifted image. Since the prefix of \(p_\beta\) is \(p_\xi\), this is exactly the iteration-order inequality between the coordinate of \(p_\beta\) and that of the quotient image of \(a\), over the fixed initial generic \(H\). The inequalities for all coordinates imply \(p_\beta\leq i(a)/H\) in the quotient representation. This last step is the definition of the iteration order, not an inference from the projected generics. It applies also at successor cuts, and establishes the master invariant at the limit.

Thus any generic \(K_\beta\) below \(p_\beta\) has \(i[H_{\delta+\beta}]\subseteq H*K_\beta\). The ordinary lifting criterion supplies \(e_\beta\) over the actual source limit extension. The closure argument of §1 applies to its target. This completes the recursion.

All constructions are set-sized: for fixed \(\gamma\), name selections range over fixed sets of normalized conditions and names, and the recursion is of length \(<\delta\). A well-order in W of these sets can be used to make the choices. There is no invocation of a limit-stage lift as an extra hypothesis.

## 3. Cardinal range and stabilization in the source

Let \(\Lambda=\sup_{\xi<\delta}\lambda_\xi\) in \(W\). By the cardinal computation in EH Theorem 56, the enumeration is continuous, and each successive block produces at least the next cardinal after \(\lambda_\xi\) (at a singular limit it also retains the intervening successor base). Thus
\[
\lambda_\xi\geq \delta^{+\xi},\qquad \Lambda\geq\delta^{+\delta}.
\]
Every one of these cut ordinals is \(<\theta\). In particular, arbitrarily high regular block bases below \(\Lambda\) can be found at successor-indexed cuts.

For any infinite cardinal \(\nu<\theta\), EH gives an ideal of completeness \(\nu^{++}\) on \(\nu^{++}\) with quotient equivalent to \(\mathrm{Col}(\nu^+,\nu^{++})\). Its quotient is \(<\nu^+\)-distributive. EH Proposition 57, with \(\alpha=\nu\), \(\mu=\nu^+\), gives \(2^\nu<\nu^{++}\), so \(2^\nu=\nu^+\) in \(W\). All the objects involved are below the inaccessible \(\theta\). In particular \(2^\lambda<\Lambda\) for any cardinal \(\delta\leq\lambda<\delta^{+\delta}\).

Choose a successor-indexed cut \(\beta<\delta\) with regular next block base \(\mu=\lambda_\beta>2^\lambda\). In the tail from \(W_\beta\) to \(W\), all later blocks have base at least \(\mu\). The coordinatewise strategy argument for this original Easton-support tail gives \(<\mu\)-distributivity: a union of fewer than \(\mu\) many supports satisfies the Easton bound at every relevant regular cardinal, since those cardinals are regular and at least \(\mu\). This is the same tail argument used in EH Theorem 56 and the earlier finite-degree proof, starting at the chosen cut.

Consequently \(W_\beta\) and \(W\) agree on their \(<\mu\)-length ordinal sequences. Write \(S=P_\delta(\lambda)^W\). Then \(S=P_\delta(\lambda)^{W_\beta}\) and \(|S|^W\leq 2^\lambda<\mu\). To transfer an enumeration of \(S\), choose in \(W_\beta\) a well-order of \(S\). An enumeration in \(W\) of length \(<\mu\) codes as an ordinal sequence of indices in this well-order and is therefore already in \(W_\beta\). With this fixed enumeration, all subsets of \(S\), all regressive functions on subsets of \(S\), and all families of fewer than \(\delta\) subsets of \(S\) are the same in the two universes: their ordinal codes have length \(<\mu\).

## 4. Derive and pull back the measure

Apply §2 with \(\gamma=\beta\), and let \(K_\beta\) be generic over \(W\) below the constructed master. In \(W[K_\beta]\) there is a lifted embedding \(e_\beta:W_\beta\to M_\beta=M_0[K_\beta]\). Since \(M_\beta\) is \(<\theta\)-closed and \(\lambda<\theta=e_\beta(\delta)\), its seed \(t=e_\beta[\lambda]\) belongs to \(M_\beta\), with an enumeration there of length \(\lambda\). In particular \(t\in P_{e_\beta(\delta)}(e_\beta(\lambda))^{M_\beta}\).

Define the set
\[
F=\{X\in\mathcal P(S)^{W_\beta}:t\in e_\beta(X)\}.
\]
The seed argument gives a normal fine \(\delta\)-complete ultrafilter relative to \(W_\beta\): the seed contains each \(e_\beta(a)\) for \(a<\lambda\), the embedding fixes all indexing ordinals below \(\delta\), and the value of the image of any regressive function at \(t\) is some \(e_\beta(a)\) with \(a<\lambda\). The agreement from §3 means these are also exactly the ultrafilter, fineness, completeness and normality requirements over \(W\).

Finally \(F\subseteq\mathcal P(S)^W\), a ground set of size \(<\theta\) by inaccessibility of \(\theta\) in \(W\). The additional target forcing over \(W\) is \(<\theta\)-distributive and therefore cannot add this subset. Thus \(F\in W\). It and all the relevant witnessing sets have rank below \(\theta\). Hence the *same* model \(V_\theta^W\) witnesses that \(\delta\) is \(\lambda\)-supercompact.

The construction is performed separately for each \(\lambda\) in the indicated range, but every measure is pulled back to that same \(W\), so the conclusion holds simultaneously, without taking a union of outer generic extensions. EH's dense ideals still hold in \(V_\theta^W\); in particular the normal ideal on \(\delta^+\) has the stated density. This proves the candidate theorem.

## 5. Scope, priority, and unresolved boundary

- The starting iteration, the dense-ideal theorem and original measurability preservation are EH's results. The local master is the earlier repository candidate proof, not a new result of this supplement. The additional contribution is the short transfinite master recursion and consequent extension from all finite degrees to all degrees below \(\delta^{+\delta}\).
- The original open question already has a candidate answer in this directory; do not count this supplement as another solved question. The relative consistency upper bound remains a huge cardinal; no optimal lower bound is claimed.
- At length \(\delta\) the pointwise support argument breaks: \(i\) no longer fixes the tail length, and image supports can acquire extra positions. Nothing here proves \(\delta^{+\delta}\)-supercompactness, let alone full supercompactness.
- Targeted prior-art checks for this transfinite strengthening of EH's Theorem 56 found no exact published proof; this is not exhaustive priority verification. In particular the existing repository finite-degree result was explicitly checked first. The nontrivial dependency remains the detailed stage-local uniformizer master lemma in the earlier note. Both proofs require independent expert scrutiny before public mathematical claims.

**Further extension (2027-01-02).** See [StationaryConcentrationHierarchy.md](StationaryConcentrationHierarchy.md) for the stationary-many version and the iterated concentration hierarchy obtained by reflecting marked ground sets through the same lift. This is a candidate follow-up, not an independent proof of the master lemma.
