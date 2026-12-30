# Chain compactness of full second-order logic implies compactness somewhere in ZF

**Correction of 30 December 2026.** The answer to [Duncan–Karagila–Osinski, Question 4.4, p. 7](https://arxiv.org/pdf/2612.26418v1#page=7), with infinite cardinal indices, is **no**. The earlier proposed relative consistency answer in this file is withdrawn. The following is a paper proof. No machine verification or priority claim is made.

**Theorem (ZF).** For plain finitary second-order logic $\mathcal L^2$ with full semantics, the following are equivalent.

1. There is an infinite $\kappa$ at which $\mathcal L^2$ is $\kappa$-chain compact.
2. There is an infinite $\lambda$ at which $\mathcal L^2$ is $\lambda$-compact in the sense of DKO.
3. There is a weakly extendible cardinal $\delta$ in the sense of DKO. For each $a>\delta$ there is an elementary $j:V_a\to V_b$ with critical point $\delta$ for some $b$.

The proof allows different indices. The implication from 1 to 2 answers the question directly. It uses neither a consistency hypothesis nor a Vopěnka scheme.

## 1. What the diagrams give

We use Hope Duncan, Asaf Karagila and Jonathan Osinski, [*Characterising large cardinals via compactness in ZF*, v1, 16 December 2026](https://arxiv.org/abs/2612.26418v1), [§2, pp. 3–4](https://arxiv.org/pdf/2612.26418v1#page=3). The chain index is an infinite initial ordinal, possibly singular. Every stage of an increasing chain must have a model. Ordinary $\lambda$-compactness asks for a model of $T$ whenever every $S\subseteq T$ with $\aleph^*(S)\le\lambda$ has one. Here $\aleph^*(S)$ is the least nonzero ordinal onto which $S$ does not surject. For nonzero $\lambda$ the displayed inequality is equivalent to the absence of a surjection $S\to\lambda$, by composition with surjections onto smaller nonzero ordinals. Vocabularies and theories need not be well orderable.

For ordinals $\eta$ write

$$
 R(\eta)\quad\Longleftrightarrow\quad
 \forall a>\eta\ \exists b\ \exists j:V_a\longrightarrow V_b
 \quad(j\text{ elementary and }j(\eta)\ge a).
$$

All embeddings here are elementary for first-order membership. With the universal quantifier on $a$, one can equivalently require $j(\eta)>a$ by taking a witness on a sufficiently larger rank and restricting. For infinite cardinals $\kappa$ put

$$
 D(\kappa)\quad\Longleftrightarrow\quad
 \text{at arbitrarily large }t\text{ there is an elementary }
 j:V_t\longrightarrow V_u
 \text{ with }\sup j[\kappa]<j(\kappa).
$$

For $D$ we require the source ranks to have, above each ordinal, two larger limit ordinals. This first-order condition transfers to the target. Below either height there is room above every $a$ for $a+\omega+\omega$, so the hierarchy through $V_a$, all subsets of each given set, the graphs of maps between two given smaller ranks and the tables for first-order set satisfaction are present and absolute. In particular, $j\restriction V_a:V_a\to V_{j(a)}$ is elementary for $a<t$, by relativization. Also $u\ge t$, since $j$ is increasing on ordinals. In the definition of $R$ we can always ask for witnesses on arbitrarily tall ranks with this closure.

**Claim.** For each infinite cardinal $\lambda$, ordinary $\lambda$-compactness is equivalent to $R(\lambda)$. For each infinite cardinal $\kappa$, chain compactness at $\kappa$ is equivalent to $D(\kappa)$.

*From the two compactness properties to embeddings.* For a sufficiently high $t$ as above, take the full **first-order** elementary diagram of $(V_t,\in)$ with a constant $c_x$ for each $x\in V_t$. Add Magidor's second-order sentence forcing the membership reduct to be isomorphic to some $(V_u,\in)$ for limit $u$ [DKO, Fact 2.2](https://arxiv.org/pdf/2612.26418v1#page=4). This use of a single sentence is possible in ZF. For example require well-foundedness using all subsets, extensionality, no last ordinal, realization of every external subset of each internal set, existence of the cumulative hierarchy through every internal ordinal, and that every element occur on some level. In the transitive collapse the subset clause makes the power sets correct, and induction identifies the levels with the true ones. Our tall source satisfies all these requirements. Any model of the diagram and the sentence gives $j(x)=c_x^M$ after collapse.

* For the chain, choose $t>\kappa$ and a new ordinal constant $d$. At stage $\alpha<\kappa$ impose $c_i\in d\in c_\kappa$ for $i<\alpha$. The identity interpretation with $d=\alpha$ works. In a model of the union, $d^M$ bounds $j[\kappa]$ below $j(\kappa)$. Every $i<\kappa$ occurs because $\kappa$ is a limit ordinal. This proves $D(\kappa)$.
* For ordinary compactness, given $a>\lambda$ choose an initial ordinal $\chi>a$ and $t$ well above $\chi$. With a new $d$ add, for each $i<\chi$, the conjunction of $c_i\in d$ and the assertion that $d$ injects into some ordinal below $c_\lambda$. If a subtheory does not surject onto $\lambda$, the set $I$ of its displayed indices has order type below $\lambda$. Otherwise its first $\lambda$ distinct indexed sentences yield a surjection from the subtheory onto $\lambda$, extending by a constant elsewhere. Thus $d=I$ works in $V_t$ with the identity constants, using the order isomorphism in that rank. In a model of all the sentences, $i\mapsto j(i)$ injects $\chi$ into $d^M$, which injects into an ordinal below $j(\lambda)$. Therefore $j(\lambda)>\chi$. Restriction to $V_a$ proves $R(\lambda)$.

*From embeddings back to compactness.* Choose a tall source containing the vocabulary, theory, index, and the given chain when applicable. It can contain a model for each required test theory. Bound the **least ranks** of witnesses over the set of tests by Replacement. There is no need to choose a family of models. Tests for smallness are absolute because all subsets and possible surjections between the indicated sets are present. Full finitary second-order truth on any given structure in these ranks is absolute as well. All relations of each finite arity on its domain, assignments, and the finite-formula satisfaction computations are present. This also justifies using a single first-order assertion about all tests.

* Given $D(\kappa)$, apply $j$ to the increasing sequence of satisfiable theories. In the target, stage $\sup j[\kappa]<j(\kappa)$ of the image sequence is satisfiable and contains $j[T]=\{j(\varphi):\varphi\in T\}$.
* Given $R(\lambda)$, choose the source also with $t>\aleph^*(T)$, and $j(\lambda)\ge t$. By elementarity the target sees that every subset of $j(T)$ not surjecting onto $j(\lambda)$ has a model. In particular $j[T]\subseteq j(T)$ belongs to $V_u$ by fullness. Externally $j[T]$ is in bijection with $T$, so it cannot surject onto $j(\lambda)\ge t>\aleph^*(T)$. A surjection inside $V_u$ would be a real one. Thus $j[T]$ has a model.

In both cases take the reduct to the image of the vocabulary and relabel by the original symbols. Every formula is finite, so by induction its image is exactly its renaming. Natural number codes and finite arities are fixed. This step places no requirement that the critical point equal the compactness index. The resulting structure is a genuine model of $T$. This proves the claim.

## 2. The obstruction to separation

Suppose $D(\kappa)$ and assume towards a contradiction that ordinary compactness fails at every infinite cardinal. Then $R(\eta)$ fails for **every ordinal** $\eta$, since if it held, restricting attention to heights above any infinite cardinal $\lambda>\eta$ would yield $R(\lambda)$.

For each $\eta$ let $F(\eta)$ be the least $a>\eta$ such that **no** elementary $k:V_a\to V_b$ into any rank has $k(\eta)\ge a$. Define a strictly increasing sequence $s$ of length $\kappa+2$ by

$$
 s_0=\omega,\qquad
 s_{\xi+1}=F(s_\xi)\quad(\xi\le\kappa),\qquad
 s_\delta=\sup_{\xi<\delta}s_\xi\quad(0<\delta\le\kappa\text{ limit}).
$$

**Bounded accuracy.** All sufficiently tall closed ranks of the kind used in §1 compute this recursion correctly through the original index $\kappa+1$. Indeed, for every $\xi\le\kappa$ and $s_\xi<a<s_{\xi+1}$, take the least target ordinal $b$ for which there is an elementary $k:V_a\to V_b$ with $k(s_\xi)\ge a$. There are set many pairs $(\xi,a)$, and these least ordinals are bounded by Replacement. Choose the threshold above them, above $\kappa+2$, and above the rank of $s$. All these positive tests then have their actual witnesses inside the rank, with correct satisfaction. At $a=s_{\xi+1}$ no internal embedding can pass the test, since such an embedding would be a genuine one. Induction, with ordinary unions at limits, proves the accuracy assertion. No simultaneous choice of embeddings is involved.

Take a witness $j:V_t\to V_u$ to $D(\kappa)$ above that threshold. In fact we now only need $j(\kappa)>\kappa$, which follows from $\sup j[\kappa]\ge\kappa$. By elementarity $j(s)$ satisfies the same recursion with last index $j(\kappa)+1$ in $V_u$. The seed is fixed. The bounded accuracy just proved gives

$$
 j(s)\restriction(\kappa+2)=s .
$$

Nothing is assumed about external correctness of the rest of the recursion. Its strict increase is absolute. Consequently

$$
 j(s_\kappa)=j(s)_{j(\kappa)}
       \ \ge\ j(s)_{\kappa+1}
       \ =\ s_{\kappa+1}.
$$

Now $j\restriction V_{s_{\kappa+1}}$ is an elementary embedding into $V_{j(s_{\kappa+1})}$ taking $s_\kappa$ at least to the height of its source. This contradicts the defining failure at $s_{\kappa+1}=F(s_\kappa)$. The weak inequality in the test covers even the endpoint. This proves 1 implies 2.

## 3. The role of the critical point

If $R(\lambda)$ holds, the witnesses at arbitrarily large closed heights move $\lambda$, hence have a critical point at most $\lambda$. Such a critical point is an uncountable cardinal. It is a limit ordinal above $\omega$, and a surjection from a smaller ordinal onto it would have unchanged domain and values but would have to surject onto the larger image ordinal. A single critical point $\delta\le\lambda$ occurs at unbounded heights. Otherwise the least upper bounds for each possible critical point form a set, contradicting the unboundedness. Restriction to any specified height above $\delta$ gives weak extendibility of $\delta$. Conversely, witnesses to weak extendibility of $\delta$ have $\sup j[\delta]=\delta<j(\delta)$, so $D(\delta)$ holds. This proves the rest of the theorem.

Here is the exact issue with the previous solution. The last paragraph of the proof of [DKO Proposition 4.2, printed p. 6](https://arxiv.org/pdf/2612.26418v1#page=6) extracts a recurring critical point after dropping the infinitary part of the diagram. The large image guaranteed by that diagram is $j(\lambda)$ for the **marked compactness index** $\lambda$. The extraction by itself gives no bound $j(\delta)>a$ at the recurring critical point $\delta$ when $\delta<\lambda$. That bound is needed for extendibility. The earlier draft used this step to pass from the absence of extendibles to the absence of ordinary compactness. Section 2 shows directly why this cannot produce the proposed separation in a universe with a weakly extendible cardinal. We make no use of the disputed least-cardinal inference and draw no conclusion here about the consistency of the large cardinals involved.

**Index convention.** The infinite reading is the one used by the chain diagrams and the least-cardinal assertions in [DKO §4](https://arxiv.org/pdf/2612.26418v1#page=5). Section 2 of DKO does not expressly exclude finite indices. If positive finite chain indices are allowed, every such chain has a last stage. The literal separation then just asks for absence of ordinary compactness at all cardinals. Finite ordinary indices themselves fail, as witnessed by arbitrarily large finite minimally unsatisfiable theories (assert finitely many independent atomic sentences and deny their conjunction). For this degenerate reading the theory is equiconsistent with ZF. A weakly extendible $\delta$ already gives $V_\delta\models\mathrm{ZF}$ by the boundedness proof in Appendix Lemma 2, which only uses critical point $\delta$ for that part. Given a model of ZF, use its first rank satisfying ZF if there is one, or the whole model otherwise. In either case there is internally no rank model of ZF, by absoluteness of set satisfaction. The theorem then excludes every infinite ordinary compactness index.

**Credit.** The two diagrams and the image-theory argument adapt [DKO Propositions 4.2 and 4.3](https://arxiv.org/pdf/2612.26418v1#page=6). For cardinals, $R$ is the $(0,\infty)$-extendibility of Gabriel Goldberg, [*Measurable cardinals and choiceless axioms*, Ann. Pure Appl. Logic 175 (2024), 103323, p. 6](https://par.nsf.gov/servlets/purl/10472499#page=6). His [Lemma 2.4](https://arxiv.org/pdf/2106.05916v3#page=6) uses the least-failure recursion with a marked ordinal under lightface Vopěnka. Here one bounded prefix and a single embedding moving its index suffice. The result concerns unrestricted chains in the plain logic, as distinct from the specified rank-types of [DKO Corollary 4.9](https://arxiv.org/pdf/2612.26418v1#page=8).

## Appendix. Scope of the former consistency argument

We retain the independent part of the [previous draft](https://github.com/Infinilux/xiaoti-kuangzuo/blob/a372468de9cee2a6c870f977723bcd5ef4798e8a/problems/dko-q44-rank-berkeley-strength/PaperProof.md) so the correction is explicit. The proposed comparison below concerned two large-cardinal theories.

* (A) ZF + there is a rank-Berkeley cardinal.
* (B) ZF + there is a weakly extendible cardinal and there are no extendible cardinals.

The argument for their equiconsistency is separate from the logical question. By §§1–3, **(B) already gives ordinary compactness at some cardinal**. Thus the upper-bound construction below cannot give the separation in Q4.4. Only the first part of Lemma 2 is used for the finite-index observation above.

In fact (B) entails in the *same universe* that there is a rank-Berkeley cardinal of countable cofinality strictly above any given weakly extendible cardinal. In the interpretation of (B) obtained from (A), weakly extendible cardinals are unbounded below the preserved rank-Berkeley cardinal. No weak choice, class embedding, VP or global sequence of witnesses is assumed.

### Conventions

A cardinal \(\kappa\) is weakly extendible if for each \(a>\kappa\) there are \(b\) and an elementary \(j:V_a\to V_b\) with critical point \(\kappa\). Extendibility adds \(j(\kappa)>a\). A cardinal \(\rho\) is rank-Berkeley if every \(\xi<\rho<z\) admits an elementary \(i:V_z\to V_z\) fixing \(\rho\) with \(\xi<\mathrm{crit}(i)<\rho\). These are the definitions on p. 3 of the source (the word "weakly extendible" is used differently in some literature).

Some recurring rank facts: let \(V_t\) be so high that for every \(a<t\) we have \(a+\omega+\omega<t\). Its rank hierarchy and satisfaction for any of its set-rank structures are absolute; graphs of self-embeddings of \(V_a\), their elementary-embedding tests, and their parameter codes also occur below \(t\). The indicated closure of ordinal height is expressible internally, for example by requiring a limit ordinal above each ordinal (twice, or iterate finitely); it holds in arbitrarily high ranks and transfers to the target of an elementary embedding. More precisely the property "above every ordinal there are two larger limit ordinals" suffices. If \(j:V_t\to V_u\) is elementary between such ranks, \(u\ge t\) since \(j\) is strictly increasing on ordinals and \(j(a)\ge a\). For every \(a<t\), relativization of each formula to the set \(V_a\) gives \(j\restriction V_a:V_a\to V_{j(a)}\) elementary. This uses the fullness of the actual rank segments, not surjectivity of \(j\).

### Upper bound

**Lemma 1.** If \(\rho\) is rank-Berkeley, weakly extendible cardinals are unbounded in \(\rho\).

Fix \(\xi<\rho\). If no cardinal in \((\xi,\rho)\) is weakly extendible, assign to each such cardinal \(\gamma\) its least height \(a_\gamma>\gamma\) at which it admits no weak extendibility witness; Replacement bounds these heights. Choose a height \(t\) with the rank closure just described above the bound and above \(\rho\), and a \(\rho\)-witness \(j:V_t\to V_t\). Its critical point \(\gamma\) belongs to \((\xi,\rho)\) and is a cardinal. Indeed a surjection from a smaller ordinal onto \(\gamma\) would be fixed pointwise in its values but would have image \(j(\gamma)>\gamma\) after applying \(j\). Restrict at \(a_\gamma\) to contradict its definition.

**Lemma 2.** An extendible cardinal implies unboundedly many \(h\) such that \(V_h\models\mathrm{ZF}\).

For an extendible \(\kappa\), any sufficiently tall witnessing embedding fixes \(V_\kappa\) pointwise (induct on rank below its critical point). Hence no \(f:V_\xi\to\kappa\), \(\xi<\kappa\), is cofinal: taking a domain containing \(f\), elementarity makes \(j(f):V_\xi\to j(\kappa)\) cofinal, although every value is \(f(x)<\kappa\). The same boundedness holds for a map on \(a\in V_\kappa\), by extension to a containing level. The critical point is an uncountable limit ordinal: \(\omega\) and successor operations are fixed below it. Consequently \(V_\kappa\models\mathrm{ZF}\). For Replacement, for an internally defined functional relation on a set \(a\in V_\kappa\), form in the universe the map taking each input to the rank of its unique output, using satisfaction for the set \(V_\kappa\); its range is bounded in \(\kappa\), so the output set belongs to \(V_\kappa\). The other ZF axioms follow directly from rank closure. This reasoning works uniformly for formula codes.

Given any \(d\), use extendibility at \(a>d,\kappa+\omega+\omega\) of the above closure type, obtaining \(j:V_a\to V_b\) with \(j(\kappa)>a\). Source and target correctly compute satisfaction for their set ranks, so \(V_{j(\kappa)}\models\mathrm{ZF}\). This proves the lemma.

Start with a universe of (A), with rank-Berkeley \(\rho\). If there is no \(h>\rho\) with \(V_h\models\mathrm{ZF}\), keep this universe. Otherwise pass to \(M=V_h\) for the least such \(h>\rho\). Then \(M\) still sees \(\rho\) as rank-Berkeley: for every \(z<h\) all required rank self-embedding graphs and their correctness tests are present. Also, \(M\) has no rank \(V_d\models\mathrm{ZF}\) above \(\rho\), by minimality and absoluteness. In either case Lemma 2 precludes an extendible, and Lemma 1 yields weakly extendible cardinals cofinal in \(\rho\). The test \(V_h\models\mathrm{ZF}\) is first-order definable using satisfaction for the *set* \(V_h\) and the recursive ZF axiom predicate, not a truth predicate for the universe. The argument is internal to each model; in the second case its rank structure is the required model (with standard external axioms true there as well). This proves the upper relative consistency bound.

### Lower bound

Work in a universe of (B) and fix one weakly extendible \(\kappa\).

**An obstruction function.** For each ordinal \(v\), let \(b(v)>v\) be the first \(a>v\) for which there is no elementary \(k:V_a\to V_d\) with critical point \(v\) and \(k(v)>a\). This exists: for cardinals it follows from absence of extendibles; for noncardinals pick a sufficiently tall \(a\) containing a bijection with a smaller ordinal, which rules out such a critical point. Define the nondecreasing, strictly inflationary ordinal function
\[
B(v)=\sup\{b(w)+1:w\le v\}+1,
\qquad s_0=\kappa,\quad s_{n+1}=B(s_n),\quad L=\sup_{n<\omega}s_n .
\]

**Bounded correctness before the embedding is chosen.** For all ranks of the above closure type beyond one ordinal \(\Gamma>L\), their calculations of \(b(v),B(v)\) are the true ones for every \(v\le L\). To see this, first bound all \(b(v),B(v)\) for \(v\le L\). For every pair \(v\le L,\ v<a<b(v)\), also bound the least rank height containing some witnessing graph, its target, and its elementary-embedding verification. These least heights form a set by Replacement, without selecting even one graph per pair. After increasing \(\Gamma\) above these bounds, every smaller good height is seen to be good, and no embedding can appear at a globally bad height: any local candidate gives a genuine embedding by satisfaction absoluteness for the two set ranks. This also proves the claim for \(B\), since the initial interval of indices in its supremum is absolute.

Make \(\Gamma\) large enough for a second purpose. For every \(m\le L\) and \(c<m\), if there exists \(z>m\) with no elementary self-embedding of \(V_z\) fixing \(m\) and having critical point strictly between \(c\) and \(m\), bound the *least* such \(z\). Again these ordinal bounds form a set. In every rank of the stated closure type above the enlarged bound, the following is true: if \(m\le L\) has an offending pair \((c,z)\), its lexicographically least such pair (first minimize \(c\), then \(z\)) is calculated correctly. Indeed for every \(z\) in the rank, the set-rank self-embedding test is absolute, since all possible graphs and satisfaction relations for \(V_z\) are already there; thus there are no spurious local failures near the top. Furthermore genuine failures at some height for \(c\) are witnessed below the bound, so none are missed.

**A common fixed bound.** Choose one sufficiently high rank \(V_t\) of the stated type, \(t>\Gamma\), and by weak extendibility take \(j:V_t\to V_u\) with critical point \(\kappa\). Both its source and its target satisfy the bounded correctness assertions. The restriction of \(j\) to \(V_{b(\kappa)}\) shows \(j(\kappa)\le b(\kappa)\), or else the very first obstruction would have a witness. We prove \(j(s_n)\le s_{n+1}\) by induction. It holds at \(0\); if it holds at \(n\), then \(j(s_n)\le s_{n+1}<L\). By elementarity, bounded correctness on *both* sides, and monotonicity,
\[
j(s_{n+1})=j(B(s_n))=B(j(s_n))\le B(s_{n+1})=s_{n+2}.
\]
Since \(j(s_n)\ge s_n\) and \(j\) preserves suprema of \(\omega\)-sequences in its domain, \(j(L)=L\). The sequence \(\langle s_n:n<\omega\rangle\) and its supremum computation belong to \(V_t\).

**An actual rank-Berkeley cardinal.** Let \(\kappa_0=\kappa,\ \kappa_{n+1}=j(\kappa_n)\), and \(m=\sup_n\kappa_n\). These iterates are all defined and below \(L\): \(j(L)=L\) and the ordinal action of \(j\) is strictly increasing. They strictly increase, hence \(m\le L\) has cofinality \(\omega\) and \(m>\kappa\). They are cardinals: cardinality for ordinals below \(L\) is absolute in both high ranks, so this follows inductively from elementarity. Thus \(m\) is a cardinal. The orbit sequence, although constructed externally to \(V_t\) using \(j\), has rank below \(L+\omega+\omega<t\); it is a member of \(V_t\). Its image is the tail sequence, giving \(j(m)=m\). No ordinal in \([\kappa,m)\) is fixed: for \(\kappa_n\le a<\kappa_{n+1}\), \(j(a)\ge\kappa_{n+1}>a\).

If \(m\) were not rank-Berkeley, let \((c,z)\) be its least offending pair as above. It is the same unique pair defined from \(m\) in both \(V_t\) and \(V_u\). Because \(j(m)=m\), both \(j(c)=c\) and \(j(z)=z\). The former implies \(c<\kappa\), since \(c<m\). The latter ensures that \(j\restriction V_z:V_z\to V_z\) is elementary. This restriction fixes \(m\), and its critical point is \(\kappa\in(c,m)\), contradicting the choice of \(z\). This proves (A) directly in the universe of (B), including the stated cofinality and location, completing the equiconsistency.

### Scope and credit

Existence of a rank-Berkeley cardinal gives an interpretation of (B), while (B) gives an actual rank-Berkeley cardinal *in the same universe*. This does not prove outright consistency in ZF, derive a contradiction from a Berkeley cardinal, or entail that VP holds in the one-rank-Berkeley upper-bound model. No large-cardinal consistency claim stronger than the relative one is made.

DKO Fact 4.6 attributes a related *proper-class* calibration with VP to M. S. Mohammd. The least-counterexample restriction at the first fixed point appears in [Mohammd, *Berkeley Cardinals and Vopěnka’s Principle*, Theorem 6.7 and Corollary 6.8](https://arxiv.org/pdf/2404.10455v2#page=14) and [G. Goldberg, *Choiceless cardinals and the continuum problem*, §6](https://math.berkeley.edu/~goldberg/Papers/ChoicelessCardinalsContinuum.pdf). Mohammd obtains unboundedly many rank-Berkeley cardinals from a Vopěnka scheme and bounded suitable extendibles, using correctness in the Vopěnka argument. For an additional, especially close precedent concerning least failed rank heights, see [Goldberg, *Measurable cardinals and choiceless axioms*, Lemma 2.4](https://arxiv.org/pdf/2106.05916#page=6): under lightface VP, the recursion uses least failure heights for moving a marked ordinal above the source rank. The present construction does not assume VP. The lower-bound step in this appendix is the bounded obstruction function producing a common fixed interval from a *single weakly extendible cardinal*, without any VP scheme or globally correct target assumption. Restriction and cardinal-critical-point arguments are standard. DKO themselves discuss the known ZFC reduction using Kunen inconsistency and explicitly leave their unrestricted question open after giving a rank-type-specific consistency result.
