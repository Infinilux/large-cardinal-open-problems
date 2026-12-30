# A non-Magidor limit of I0 cardinals

**Candidate answer to Garti–Hayut, Question 3.4.** Source: Shimon Garti and Yair Hayut, *Magidor cardinals*, J. Math. Soc. Japan **70** (2018), 1–23, [DOI 10.2969/jmsj/07017327](https://doi.org/10.2969/jmsj/07017327), [official PDF, §3, Q3.4, p. 18](https://www.jstage.jst.go.jp/article/jmath/70/1/70_1/_pdf#page=18); [preprint p. 21](https://arxiv.org/pdf/1508.04903#page=21). The question asks whether a countable increasing limit of I0 cardinals can consistently be non-Magidor. Theorem 2.8 of that paper treats disjoint I1 instances, but the question explicitly raises the I0 strengthening as open.

## Theorem (relative consistency)

Suppose ZFC holds and there is a strictly increasing countable sequence of I0 cardinals \(\lambda_i\), and put \(\Lambda=\sup_i\lambda_i\). There is a set-forcing extension in which each \(\lambda_i\) is still I0, but \(\Lambda\) is not Magidor.

We may choose witnesses
\[
j_i:L(V_{\lambda_i+1})\longrightarrow L(V_{\lambda_i+1}),
\qquad \kappa_i=\operatorname{crit}(j_i),\qquad
\lambda_i<\kappa_{i+1}\quad(i<\omega).
\]
Indeed, the proper-embedding replacement and finite iteration theorem of Woodin imply that the critical point of an I0 witness at a given \(\lambda\) can be placed above any prescribed ordinal below \(\lambda\); see Dimonte–Friedman, [Definition 2.3 and the following paragraph, pp. 4–5](https://users.dimi.uniud.it/~vincenzo.dimonte/Dimonte_Friedman.pdf#page=4). The proper iterate still witnesses I0 at the same \(\lambda\). Thus the separated critical intervals can be arranged, and are not an additional consistency assumption. Each \(\lambda_i\) is the supremum of the critical sequence of its resulting witness. We will lift these chosen witnesses. This answers the relative-consistency question from precisely the assumed increasing sequence of I0 cardinals, with no additional large-cardinal or indestructibility hypothesis.

We give the construction with its local closure and reflection details, rather than assume that a general directed-closed I0 preservation theorem applies to square forcing. In particular, the small-cofinality obstruction to a master condition is dealt with explicitly.

## 1. Partial-square forcing

We use the partial-square orders from Garti–Hayut, proof of Theorem 2.6. Fix an uncountable regular \(\theta\). A partial \(\theta\)-square on an ordinal interval is a sequence \(\langle C_\xi\rangle\) of empty sets or clubs in their respective limit ordinals, of order type at most \(\theta\), with a nonempty club at every ordinal of cofinality \(\theta\), and with coherence
\[
\zeta\in\operatorname{acc}(C_\xi)\quad\Longrightarrow\quad C_\zeta=C_\xi\cap\zeta.
\]
We may require clubs at \(\xi=\theta\) too. The definition uses only limit ordinals as nonempty club coordinates.

For a regular cardinal \(\delta>\theta\), let \(S(\delta,\theta)\) consist of such sequences through a last coordinate \(\gamma<\delta\), ordered by end extension (stronger means longer). Include a trivial empty condition. Compatible conditions are comparable. Suppose that a partial \(\theta\)-square exists through each ordinal \(\eta<\delta\). Then:

* For every \(\gamma<\delta\), it is dense to extend a condition's endpoint beyond \(\gamma\): paste a partial square on an appropriate translated ordinal interval strictly above its old endpoint. Clubs in the pasted portion have all their accumulation points there, so impose no constraints on the old condition.
* \(S(\delta,\theta)\) is strategically closed for every length \(\mu<\delta\), in the usual convention where the player ensuring closure supplies lower bounds at limits. In fact fix a partial \(\theta\)-square \(D\) through \(\mu\). Choose a strictly increasing continuous sequence of good-player milestones \(b_\xi\), taking successor milestones above the opponent's last endpoint, and at limit \(\eta\) taking \(b_\eta=\sup_{\xi<\eta}b_\xi\) and appending at that new endpoint the club \(\{b_\xi:\xi\in D_\eta\}\) (empty when \(D_\eta\) is empty). Coherence at accumulation milestones follows from coherence of \(D\). Since \(\delta\) is regular the endpoint is below \(\delta\), and since the milestones are strictly increasing and continuous their limit cofinalities are the corresponding index cofinalities. This supplies legal moves at all limits. Successor milestones can be chosen successor ordinals, and the density assertion supplies all required extensions. This same strategy permits meeting any prescribed sequence of fewer than \(\delta\) dense subsets.

Here is an elementary gluing fact used to verify the hypothesis of these assertions. If for each uncountable regular cardinal \(\nu\leq\eta\) above \(\theta\) a partial \(\theta\)-square of length \(\nu\) is available, then there is one through \(\eta\). Induct on \(\eta\). At \(\eta\leq\theta\), use all initial segments at limit coordinates (they have order type at most \(\theta\)); successors just append empty. At a regular cardinal \(\eta>\theta\), use the given sequence and append empty at \(\eta\). Otherwise, when \(\eta\) is limit and not a regular cardinal, let \(\langle a_\xi:\xi<\nu\rangle\), \(\nu=\operatorname{cf}(\eta)<\eta\), be strictly increasing, continuous, cofinal, starting at 0, with \(a_\nu=\eta\). At the limit-index cut points \(a_\xi\) (including the final endpoint), transport the partial square through \(\nu\), supplied by the induction, via this sequence. On each successive interval \((a_\xi,a_{\xi+1}]\) paste a translated partial square obtained by induction on its strictly smaller order type. These two sorts of coordinates are disjoint, and the respective club accumulation points remain of their own sort. The continuity of the cuts handles all limit-index cofinalities; ordinal translation handles all interior cofinalities. This proves the assertion.

## 2. A single square iteration

Choose Mahlo cardinals \(\theta_i\) with
\[
\omega<\theta_0<\kappa_0,\qquad
\lambda_{i-1}<\theta_i<\kappa_i\quad(0<i<\omega).
\]
Such cardinals are unbounded below each \(\kappa_i\), which is a critical point of an I0 (hence I1) embedding. Choose them in the ground model and keep this sequence fixed. These and all the ordinals in each critical sequence are strongly inaccessible Mahlo cardinals in the ground; the usual I3 critical-point argument takes place at ranks below the relevant \(\lambda_i\), where cardinal arithmetic and stationarity are correct.

Let \(P=P_\Lambda\) be the reverse Easton support iteration of length \(\Lambda\) in which the stage-\(\delta\) forcing, over \(V^{P_\delta}\), is trivial unless \(\delta\) is an uncountable regular cardinal there. At such a stage use
\[
Q_\delta=\prod_{i:\theta_i<\delta} S(\delta,\theta_i).
\]
The index set is finite for every \(\delta<\Lambda\); an empty product is trivial. Direct limits are imposed at ground inaccessible cardinals, inverse limits at other limits, with the usual requirement that supports intersect each ground inaccessible in a bounded set.

We use low-rank names for the square approximations: since these are sequences of bounded subsets of \(\delta\), nice names can be obtained by coding them as subsets of a fixed finite Cartesian power of \(\delta\); all names can be normalized to be names for actual conditions everywhere (using the trivial condition outside the part of the forcing where a given name is valid). Use all such bounded-rank totalized condition codes, rather than selecting representatives by an arbitrary well-order; this is a canonical recursive definition with no external well-order parameters. At a successor, the rank and cardinality of the name space are bounded in terms of the preceding iteration and the stage ordinal. Thus, for each ground inaccessible \(\rho\leq\Lambda\) and \(\alpha<\rho\), all conditions of \(P_\alpha\), the iteration up to \(\alpha\), and their order and canonical codes lie in \(V_\rho\), and \(|P_\alpha|<\rho\). This follows by induction at successor and limit stages using strong inaccessibility of \(\rho\). At \(\rho\) itself, the direct limit gives \(|P_\rho|\leq\rho\), with every condition of rank below \(\rho\) after trivial coordinates are omitted.

We record the standard support arguments here, since they also matter for the embedding lifts.

**Closure/distributivity.** Each active \(Q_\delta\) is strategically closed for every length below \(\delta\). This is proved simultaneously by induction on the stages. Indeed, in \(V^{P_\delta}\), each regular cardinal \(\nu<\delta\) above a specified \(\theta_i\) was regular at stage \(\nu\); set forcing cannot restore a lost cardinal or regularity. That stage added its partial square of length \(\nu\) by the density assertion. The intervening tail, all of whose active regular stages are above \(\nu\), is distributive for sequences of length \(\nu\) by the inductively known strategic closure and the support argument below. Consequently the partial square still covers all ordinals of cofinality \(\theta_i\) below \(\nu\) in the current model. The gluing fact supplies all the partial squares required in section 1 for the stage \(\delta\). Finite products preserve the strategic closure by playing their coordinate strategies. The fixed \(\theta_i\)'s are preserved at their own stages and thereafter as explained next; before their own stage their regularity follows from the chain-condition argument for \(P_{\theta_i}\).

For completeness, the support argument is the usual coordinatewise strategy for a reverse Easton iteration: on a tail whose active stages are regular ordinals strictly above \(\mu\), strategies for plays of length \(\mu\) are names over their preceding stages; play these strategies coordinate by coordinate. At limits the union of the earlier supports is permitted, because at every relevant ground inaccessible \(\rho>\mu\) it is a union of at most \(|\mu|\) bounded subsets of \(\rho\). The same argument works for any initial truncation of a tail. For a quotient after a cut \(\alpha<\rho\), the preceding forcing has size below each ground inaccessible \(\rho>\alpha\); when taking names for the tail supports, the possible ground supports on an antichain can be united (fewer than \(\rho\) choices), preserving the same boundedness. More explicitly, the tail in the intermediate extension has the usual iteration presentation with these stage names: a name over the cut forcing for a tail condition is converted, by substitution of names, into a condition of the whole iteration extending the condition forcing its validity. Its ground support can be taken to be a union of the candidate supports on maximal antichains at the cut. The preceding size bounds ensure this union satisfies the Easton rule. This supplies the same coordinatewise strategy for the quotient, not merely a strategy in a larger support iteration. Thus tails strictly above any \(\mu\) add no ordinal sequences of length \(\mu\) (or less). Tails starting at a regular stage \(\rho\) add no ordinal sequences of length less than \(\rho\). The full forcing adds no new countable ordinal sequences because all active stages are above \(\omega\).

**Mahlo preservation and small covers.** If \(\rho\) is ground Mahlo, \(P_\rho\) is \(\rho\)-cc. To see this, suppose there are \(\rho\) many purported pairwise incompatible conditions \(p_\xi\). Take a club of \(\eta<\rho\) such that all \(p_\xi\) with \(\xi<\eta\) belong to \(P_\eta\). For inaccessible \(\eta\) in this club, \(p_\eta\restriction\eta\) belongs to some \(P_\gamma\) for \(\gamma<\eta\) by the support rule. Press down to make \(\gamma\) fixed on a stationary set, and then fix the actual restriction there, since \(|P_\gamma|<\rho\). For two such indices \(\eta<\zeta\), the earlier condition is wholly below \(\zeta\), and is compatible with the later condition's restriction there (its restriction agrees with the earlier condition on the common bounded part). Combining with the later tail gives compatibility, a contradiction.

Therefore \(P_\rho\) preserves the regularity and cardinality of \(\rho\), and the tail starting at \(\rho\) is distributive for all sequences of length less than \(\rho\) by the preceding induction. These arguments apply at all \(\theta_i\) and to all the critical-sequence Mahlo cardinals. They also ensure these cardinals remain strongly inaccessible: for any \(\alpha<\rho\), choose a ground regular cardinal \(\gamma\) with \(\alpha<\gamma<\rho\). The forcing through stage \(\gamma\) has size below \(\rho\), hence has fewer than \(\rho\) nice names for subsets of \(\alpha\); its remaining tail is distributive for sequences of length \(\alpha\). This uses the regularity of \(\rho\), preserved by its initial forcing and tail. In particular the iteration is nontrivial only at the stated regular stages, and no issue arises from possible collapses of other cardinals.

A consequence used below is that in any \(P_\beta\)-extension, \(\beta\geq\rho\), every set of fewer than \(\rho\) members of any fixed ground set is covered by a ground set of size less than \(\rho\). The tail after \(P_\rho\) adds no sequences of length less than \(\rho\), and \(\rho\)-cc forcing gives this cover by taking the union of <\(\rho\) maximal antichains of possible values of a name for an enumeration.

## 3. Simultaneous master conditions

We explain how to preserve each indicated I0 witness. Throughout the following stage analysis, fix \(i\) and abbreviate \(\lambda_i\) as \(\lambda\), \(j_i\) as \(j\), \(\kappa_i\) as \(\kappa\). Write
\[
\kappa^{(s)}=j^s(\kappa),\qquad \lambda=\sup_{s<\omega}\kappa^{(s)}.
\]
The parameters \(\theta_0,\dots,\theta_i\) are fixed by \(j\), and no later \(\theta_m\) occurs below \(\lambda\). The canonical construction of all \(P_\alpha\) below \(\lambda\) is absolute to \(L(V_{\lambda+1})\): each bounded piece, including the forcing relations for the definitions of its stage orders and names, is computed from data in bounded rank below \(\lambda\). One can equivalently use the complete recursive coded sequence, which is an element of \(V_{\lambda+1}\). At the cutoff \(\lambda\), the canonical inverse-limit definition therefore agrees internally and externally: every ambient condition is a function coded as a subset of \(V_\lambda\), hence itself in \(V_{\lambda+1}\), and the support and name validity tests for its bounded restrictions have just been seen to be absolute. Conversely an internally valid condition passes those same tests externally. Thus the entire cutoff forcing \(P_\lambda\), including its definable order, is the same set forcing in \(L(V_{\lambda+1})\) and in the ground. Elementarity and the fixed parameters yield
\[
j(P_\alpha)=P_{j(\alpha)}\quad(\alpha<\lambda),\qquad j(P_\lambda)=P_\lambda.
\]
All forcing operations below a bounded stage can likewise be performed in this inner model. In the proof only the set restriction of \(j\) to the set of forcing conditions and their defining data is used externally; an I0 witness is taken with its usual amenable set restrictions.

For \(\beta\in[\kappa,\kappa^{(1)})\) there are no nontrivial image coordinates there: each condition restricted below \(\kappa\) has bounded support and is fixed, while the tail beginning at \(\kappa\) is sent above \(\kappa^{(1)}\).

For \(s\geq1\), the image coordinate at \(\beta\) in \([\kappa^{(s)},\kappa^{(s+1)})\) is already determined by a strictly earlier input prefix:
\[
\sigma=\begin{cases}
\kappa^{(s-1)}+1,& \beta=\kappa^{(s)},\\
\kappa^{(s)},&\kappa^{(s)}<\beta<\kappa^{(s+1)}.
\end{cases}
\]
Indeed \(j(p\restriction\sigma)=j(p)\restriction j(\sigma)\). Here \(\sigma<\beta<j(\sigma)\). We allow a prefix condition to be regarded as a condition of any longer iteration by filling trivial coordinates.

Construct one condition \(q\in P_\Lambda\) recursively by stages. It is trivial on coordinates outside the disjoint intervals \([\kappa_i,\lambda_i)\), and on each initial gap \([\kappa_i,\kappa_i^{(1)})\). At an active coordinate \(\beta\) in an image interval as above, assume that \(q\restriction\beta\) has already been defined. We maintain the following induction assertion for every ground \(p\in P_\lambda\) and every ground \(r\in P_\beta\):
\[
 r\leq q\restriction\beta,\ p\restriction\beta
 \quad\Longrightarrow\quad r\leq j(p)\restriction\beta.\tag{1}
\]
Before the critical point this holds because the bounded prefixes are fixed; on the first image gap the image tail is trivial. At limit stages (1) holds by the definition of the iteration order, checking every coordinate. This formulation avoids assuming that membership in a generic filter at an inverse limit follows just from membership of all its projections.

In a \(P_\beta\)-extension containing \(q\restriction\beta\), write \(G_\beta\) for its generic and \(G_\sigma\) for the projection. By (1), for each \(p'\in G_\sigma\) (filled with trivial tail), \(j(p')\restriction\beta\in G_\beta\). We may therefore form in this extension the directed family of image conditions
\[
D=\{j(p')(\beta)^{G_\beta}:p'\in G_\sigma\}\subseteq Q_\beta.
\]
Directedness follows by taking a common extension of two input prefixes in \(G_\sigma\), applying \(j\), and using their image restrictions' membership in \(G_\beta\). The family is a finite product of end-extension chains.

We show that \(D\) has a lower bound.

### 3.1 Bounding the endpoints

If \(\beta=\kappa^{(s)}\), then \(|D|\leq|P_{\kappa^{(s-1)}+1}|<\beta\) in the ground, by the low-rank bounds. Otherwise \(|D|\leq|P_{\kappa^{(s)}}|\leq\kappa^{(s)}<\beta\). At an active stage \(\beta\) is regular in the intermediate extension. The bounds therefore imply that the supremum of the endpoints, separately in each finite square coordinate, is strictly below \(\beta\).

### 3.2 No small-cofinality obstruction

Fix a square coordinate with parameter \(\theta_m<\kappa\). Ignore it if the chain has a largest endpoint (then the condition attaining that endpoint is already its lower bound). Otherwise let \(b\) be the supremum of the endpoints, a limit ordinal. Suppose for a contradiction that \(\operatorname{cf}(b)\leq\theta_m<\kappa\). Choose fewer than \(\kappa\) many input prefixes in \(G_\sigma\) whose image endpoints at this coordinate are cofinal in \(b\). By the small-cover assertion in section 2, they are covered by a ground family \(B\subseteq P_\sigma\) of size less than \(\kappa\). (If \(B\) has extraneous members, retain them; the argument does not require that all of \(B\) be generic.)

Let \(E\) be the union of the ground supports of the members of \(B\), restricted to stages \(\alpha\geq\kappa\). It is an allowed support: the union uses fewer than \(\kappa\) Easton supports, no stages below \(\kappa\), and each relevant inaccessible strictly above \(\kappa\) is regular in the ground. For each \(\alpha\in E\) and each square factor active at \(\alpha\), choose a \(P_\alpha\)-name \(u_\alpha\) for an ordinal strictly above all the endpoint names of the corresponding square conditions of members of \(B\) at this coordinate. Such a name exists: at an active coordinate \(\alpha\) the ordinal \(\alpha\) is regular in the intermediate model and \(|B|<\kappa\leq\alpha\), since \(\kappa\) is preserved. Inactive coordinates use a trivial default. Names of conditions are totalized as in section 2, so this assertion concerns all the ground prefixes, not just compatible ones. The finite tuple of names for each \(\alpha\), the entire resulting name family \(u\) on \(E\), and \(B\) are in bounded rank below \(\lambda\), since \(\sigma<\lambda\).

It is dense in \(P_\sigma\) to have support containing \(E\) and to have, at each active square coordinate of \(E\), an endpoint at least the corresponding name \(u_\alpha\). Indeed from any condition construct an extension coordinate by coordinate with support its union with \(E\), using the endpoint-extension density assertion from section 1. At each stage these choices are names over the preceding stages and the support is valid. Choose \(p^*\in G_\sigma\) from this dense set.

Since \(|B|<\operatorname{crit}(j)\), \(j(B)=j''B\). The forcing assertions defining the bounds \(u\) and witnessing that \(p^*\restriction\alpha\) forces its endpoint to be at least \(u_\alpha\) are absolute to the inner model at the bounded stages. Inactive square coordinates use no endpoint requirement. Applying \(j\) gives that the corresponding names \(j(u)\) strictly bound the endpoint names of the image conditions of \(B\) on \(j(E)\), and that \(j(p^*)\)'s endpoint names are at least these bounds on \(j(E)\). The chosen cofinal family had nontrivial endpoints at \(\beta\), so \(\beta\in j(E)\): their input supports below \(\kappa\) are bounded and fixed, and their remaining supports belong to \(E\). By (1), \(j(p^*)\restriction\beta\in G_\beta\). Evaluation in \(G_\beta\) shows that the endpoint of \(j(p^*)(\beta)^{G_\beta}\) is strictly above every endpoint in the chosen cofinal family. It is consequently above or equal to their supremum \(b\). It cannot be equal to \(b\), because the chain was assumed to have no largest endpoint, while every endpoint is below \(b\). It cannot be above \(b\) by the definition of \(b\). This contradiction rules out \(\operatorname{cf}(b)\leq\theta_m\).

We have \(b<\beta\) and \(\operatorname{cf}(b)>\theta_m\) in the no-maximum case. The union of the end-extension chain, with the empty club appended at its last coordinate \(b\), is a legal condition extending the entire chain. At this top coordinate no nonempty club is required, and no new coherence constraint is imposed by an empty club. Together with the maximum case, this gives a lower bound in each of the finitely many factors, and hence in \(Q_\beta\).

### 3.3 Completing the condition

The preceding argument is valid in every \(P_\beta\)-extension containing \(q\restriction\beta\), so choose a name for the indicated lower bound as \(q(\beta)\), totalized outside this part of the forcing. At stages where the support of all the possible images is empty, let \(q(\beta)\) be trivial. If \(r\leq q\restriction(\beta+1),p\restriction(\beta+1)\), then in every extension of \(r\restriction\beta\), the input \(p\restriction\sigma\) belongs to \(G_\sigma\). The name \(q(\beta)\) is a lower bound for its image coordinate. Therefore \(r\restriction\beta\) forces \(r(\beta)\leq j(p)(\beta)\), and (1) at stage \(\beta\) gives the rest of (1) at stage \(\beta+1\).

There is no support-size problem. For \(\beta\) in the open interval \((\kappa^{(s)},\kappa^{(s+1)})\), possible image supports are covered by the supports of the at most \(\kappa^{(s)}\) conditions \(j(p')\), \(p'\in P_{\kappa^{(s)}}\). At every inaccessible \(\rho\) in this interval (or at its upper endpoint), the union of that many bounded supports is bounded in \(\rho\). At the lower endpoint use the preceding interval's bound, and isolated endpoint coordinates do not violate a support restriction. These bounds are made in the ground using all possible prefixes, not only generic ones. Across the disjoint intervals indexed by \(i\), everything from the preceding intervals is bounded below the next critical point; hence the union of these supports is an allowed support for \(P_\Lambda\). In particular the recursion constructs a single ground condition \(q\).

For any \(P_\Lambda\)-generic \(G\) containing \(q\), assertion (1) at \(\lambda_i\) gives
\[
j_i''G_{\lambda_i}\subseteq G_{\lambda_i}.
\]
Indeed for any \(p\in G_{\lambda_i}\) choose a common extension \(r\in G_{\lambda_i}\) of \(p\) and \(q\restriction\lambda_i\); (1) gives \(r\leq j_i(p)\). The construction works for every \(i\) simultaneously.

## 4. Lifting I0, not just I1

Fix \(i\), again writing \(\lambda=\lambda_i\), \(j=j_i\), and put \(M=L(V_{\lambda+1})\) and \(H=G_\lambda\). From section 3, \(j(P_\lambda)=P_\lambda\in M\) and \(j''H\subseteq H\). The filter \(H\), generic over the ambient ground, is generic over \(M\) as well. The usual forcing lift (the forcing theorem holds in ZF) gives an elementary
\[
j^*: M[H]\longrightarrow M[H],\qquad
j^*(\tau^H)=j(\tau)^H.
\]
It remains essential to see that this yields a self-embedding of the actual new \(L(V_{\lambda+1})\), rather than just an old-model extension.

Let \(W=V[H]\). We claim
\[
(V_{\lambda+1})^W\subseteq M[H].\tag{2}
\]
For a rank below \(\lambda\), take a critical-sequence cutoff \(\kappa^{(t)}\) well above this rank. It remains inaccessible and the tail from that cutoff is distributive below \(\kappa^{(t)}\), hence does not change this bounded rank segment (induct on ranks, using the size bound from inaccessibility). A slightly higher ground critical-sequence cutoff bounds both the lower forcing and ordinary rank-bounded names for these sets. The usual name recursion for a forcing of size and rank below an inaccessible yields such names in \(V_\lambda\). Thus the bounded-rank sets are in \(M[H]\).

For an arbitrary subset \(x\) of \((V_\lambda)^W\), form its restrictions \(x_t=x\cap(V_{\kappa^{(t)}})^W\). Each belongs to a bounded initial forcing extension (use a higher critical-sequence cutoff, whose tail adds no subsets of the specified segment). Choose ground names \(\tau_t\in V_\lambda\) for these restrictions. The entire forcing adds no countable ordinal sequences. Applying a ground well-order of the set \(V_\lambda\), the chosen sequence of names is therefore a ground sequence. Its rank is at most \(\lambda\), so the sequence is in \(V_{\lambda+1}\subseteq M\). Evaluating this sequence and taking the union of the interpretations in \(M[H]\) gives \(x\). This proves (2).

The transitivity of \(M[H]\) now gives
\[
(V_{\lambda+1})^{M[H]}=(V_{\lambda+1})^W
\]
as sets. Since \(j^*(\lambda)=\lambda\), this parameter is fixed by \(j^*\). The constructible universe over it is absolute between these transitive models with the same ordinals. Relativizing elementarity to this definable class gives the desired nontrivial embedding
\[
L((V_{\lambda+1})^W)\longrightarrow L((V_{\lambda+1})^W)
\]
with critical point \(\kappa_i\). In particular we have not needed to assert that \(M[H]=L((V_{\lambda+1})^W)\).

The remaining tail of \(P_\Lambda\) is distributive for sequences of length \(\lambda_i\), since \(\lambda_i\) is singular of countable cofinality and every active regular stage on the tail is strictly above \(\lambda_i\). Thus it adds no subsets of the rank segment of size \(\lambda_i\) and does not change \((V_{\lambda_i+1})^W\). The lifted embedding remains an I0 witness in the full extension.

## 5. Destroying Magidority at the limit

In \(V[G]\) each \(\lambda_i\) is still a singular strong limit cardinal of cofinality \(\omega\) (as a limit of its preserved critical-sequence inaccessibles). Likewise \(\Lambda\) is a cardinal of cofinality \(\omega\). The preserved \(\theta_i\) are regular and cofinal in \(\Lambda\).

For each \(i\), a local partial \(\theta_i\)-square of length \(\delta\) has been added at every regular cardinal \(\delta\in(\theta_i,\Lambda)\) of the final model. Such a cardinal was regular at its own stage, and the subsequent tail does not change cofinalities below it. In the final model use the gluing fact from section 1 (at the singular ordinal \(\Lambda\)) to obtain a coherent partial \(\theta_i\)-square on \(\Lambda\).

Here are explicitly the local details of Garti–Hayut Claim 2.3. Fix \(\theta=\theta_i\) and partition \(S^\theta_\omega\) into \(\theta\) stationary pieces \(T_\gamma\), \(\gamma<\theta\), by the standard stationary partition theorem for a regular uncountable cardinal. For \(\xi<\Lambda\) of cofinality \(\omega\) assign label \(\gamma\) if \(\xi<\theta\) and \(\xi\in T_\gamma\); if \(\xi>\theta\) and \(C_\xi\neq\varnothing\), assign the label of \(\operatorname{otp}(C_\xi)\) in the partition. This order type has cofinality \(\omega\) and is strictly below \(\theta\), because the club order types are at most \(\theta\) and \(\theta\) is regular uncountable. For remaining cofinality-\(\omega\) points (empty club above \(\theta\)) assign label 0. Let \(S_\gamma\) be the set of points with label \(\gamma\).

For every \(\eta<\Lambda\) of cofinality \(\theta\), each \(S_\gamma\cap\eta\) is stationary in \(\eta\). At \(\eta=\theta\) this is the chosen stationary partition. For \(\eta>\theta\), \(C_\eta\) is nonempty and has order type exactly \(\theta\). Let \(c:\theta\to C_\eta\) be its increasing continuous enumeration. Given a club in \(\eta\), pass to its tail above \(\theta\); its preimage under \(c\) is a club in \(\theta\). Pick from that preimage an index \(\zeta\in T_\gamma\). The point \(c(\zeta)\) lies above \(\theta\), has cofinality \(\omega\), and by coherence its club is \(C_\eta\cap c(\zeta)\), of order type \(\zeta\). Hence it lies in \(S_\gamma\) and in the given club. This yields their quilshon \(\pitchfork_{S^\Lambda_\omega,\theta}\), using only the partial square on \(\Lambda\), not a class-global square. Their Theorem 2.2 proves that a Magidor \(\Lambda\), with first omitting cardinal \(\alpha_M<\Lambda\), cannot have this quilshon for a regular \(\theta_i\in[\alpha_M,\Lambda)\). Since the \(\theta_i\)'s are cofinal in \(\Lambda\), Magidority is impossible.

Each I0 \(\lambda_i\) is Magidor by the standard I1/I2 implication used in Garti–Hayut. Thus all the required properties coexist in the forcing extension. \(\square\)

## Provenance and scope

This construction is an adaptation of Garti–Hayut's partial-square iteration and master-condition argument (Theorems 2.6 and 2.8). For the I0 lifting strategy we also credit Vincenzo Dimonte and Sy-David Friedman, *Rank-into-rank hypotheses and the failure of GCH*, [Theorem 3.5 and Lemmas 3.6–3.7](https://users.dimi.uniud.it/~vincenzo.dimonte/Dimonte_Friedman.pdf#page=7). Their directed-closure hypothesis is not a hypothesis of the square orders used here. The specific master argument above uses the cover and endpoint domination properties rather than assuming that closure. It uses only the inclusion of the new rank segment in the old inner model's forcing extension, not an equality of constructible extensions; compare the caution concerning such equality in Trang's [*I0 and combinatorics at \(\lambda^+\)*](https://www.math.uci.edu/~ntrang/I0-Comb_at_lambda%5E%2B.pdf). No additional consistency strength beyond an increasing countable sequence of I0 cardinals is assumed: the displayed separated witnesses are obtained from the proper finite-iteration theorem. No claim of a first-order consistency proof for I0 itself is made.
