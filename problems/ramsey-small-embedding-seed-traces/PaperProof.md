# Small embeddings with captured moving-seed traces: a characterization of Ramsey sets and Ramsey cardinals

**Status:** candidate complete paper proof in ZFC; no Lean verification or external submission. We answer Holy–Lücke–Njegomir Question 8.1 and give a set-level version relevant to Cody's question. The building blocks (good indiscernibles, direct-limit Ramsey measures, and the ordinary Mitchell characterization) are established results; the contribution here is the small-embedding seed-trace criterion and automatic normalization at a least seed.

## 1. Source and statement

P. Holy, P. Lücke and A. Njegomir, *Small embedding characterizations for large cardinals*, Annals of Pure and Applied Logic **170** (2019), 251–271, DOI [10.1016/j.apal.2018.10.002](https://doi.org/10.1016/j.apal.2018.10.002), [authors' revised manuscript](https://www.math.uni-hamburg.de/personen/luecke/publications/small_emb.pdf#page=21), Question 8.1, asks whether Ramsey cardinals admit a small-embedding characterization. Definition 1.1 calls an elementary map \(j:M\to H(\theta)\) a small embedding for the cardinal \(\kappa\) if \(M\in H(\theta)\) is transitive and \(j(\operatorname{crit}j)=\kappa\). We retain this target and definition literally. The source's introductory footnote 2 explicitly excludes the vacuous criterion that the domain merely believe its critical point has the target large-cardinal property; our condition is instead external evaluation of the actual map. It is analogous to the derived-trace condition in their Corollary 6.2, but with a chain of internal small structures and a seed allowed to move within \([\operatorname{crit}j,\kappa)\). We do not claim the version requiring a fixed seed equal to the critical point.

B. Cody, *A refinement of the Ramsey hierarchy via indescribability*, [arXiv:1907.13540v5](https://arxiv.org/pdf/1907.13540v5#page=30), §8 immediately before the generic-embedding results, explicitly reiterates Question 8.1 while asking about small-embedding versions of his characterization for Ramsey sets. We give a characterization of the whole ordinary Ramsey ideal on any regular uncountable \(\kappa\). This does not address the stronger iterated Ramsey or indescribability ideals in the rest of that paper.

Recall that a weak \(\rho\)-model is a transitive set satisfying \(\mathrm{ZFC}^{-}\) (with Collection), containing \(\rho\), of cardinality \(\rho\). A normal weak-model ultrafilter is a uniform ultrafilter on its collection of subsets of \(\rho\), which is complete and normal for the sequences in the weak model. A Ramsey set \(S\subseteq\kappa\) is one for which each regressive coloring of its finite nonempty subsets has a homogeneous subset of size \(\kappa\) (one color for each finite arity). This is exactly Cody's \(\mathcal R([\kappa]^{<\kappa})^+\). The case \(S=\kappa\) is equivalent to the usual binary partition definition of a Ramsey cardinal.

**Theorem A (Ramsey sets).** Let \(\kappa\) be a regular uncountable cardinal, \(S\subseteq\kappa\). The following are equivalent:

1. \(S\) is Ramsey.
2. For every \(A\subseteq\kappa\) and every cardinal \(\theta>\kappa\), there are a small embedding \(j:M\to H(\theta)\) for \(\kappa\), with \(\gamma=\operatorname{crit}j\), a sequence \(\langle m_n:n<\omega\rangle\in M\), and an ordinal \(\delta\in S\cap[\gamma,\kappa)\), satisfying the following:
   * \(A,S\in\operatorname{ran}(j)\). Write \(\bar A=j^{-1}(A)\), \(\bar S=j^{-1}(S)\); both belong to \(m_0\). Each \(m_n\) is a transitive structure that is a weak \(\gamma\)-model as computed in \(M\), and \(m_n\prec m_{n+1}\), \(m_n\in m_{n+1}\). Here the claims about pure set theory and elementarity of the set-sized structures are external; their internal size witnesses belong to \(M\). In particular \(M\) regards \(\gamma\) as a regular uncountable cardinal by elementarity.
   * Define the traces, **by evaluating \(j\)**, not by choosing filters:
     \[
     t_n=\{x\in m_n:x\subseteq\gamma\text{ and }\delta\in j(x)\}.
     \]
     The whole sequence \(\langle t_n:n<\omega\rangle\) is an element of \(M\), and each trace \(t_n\) belongs to \(m_{n+1}\).
   * Put \(m=\bigcup_{n<\omega}m_n\). For every \(f\in m\) that is a function regressive on \(\operatorname{dom} f\subseteq\gamma\), if \(\delta\in j(\operatorname{dom}f)\), then \(j(f)(\delta)<\gamma\). This is only an evaluation test on the small embedding and its seed; it does not assume an embedding with critical point \(\kappa\), a Ramsey measure, or an external completeness condition.
3. The same assertion as 2 holds for one fixed regular cardinal \(\theta>\kappa\) for every \(A\subseteq\kappa\).

**Theorem B (automatic normality for cardinals).** For a regular uncountable \(\kappa\), the assertions of Theorem A for \(S=\kappa\) are still equivalent to Ramseyness when the last, regressive evaluation test is omitted entirely. Thus the cardinal is characterized by actual small maps with captured nested traces alone. In fact a least admissible seed, allowing finite tails of the proposed sequence of internal structures, automatically satisfies that evaluation test. If the criterion is used for arbitrary infinite cardinals, the existence of the small map already enforces uncountable regularity: any singularity of \(\kappa\) would supply in its domain a cofinal map into \(\gamma\) of length \(<\gamma\), which \(j\) fixes pointwise, and which cannot then be cofinal in \(\kappa\). Likewise no nontrivial elementary map as specified can move a finite ordinal or \(\omega\). Consequently the regularity restriction in Theorem B is harmless for the general cardinal characterization.

## 2. Obtaining nested traces from the classical indiscernible construction

We make explicit a feature of the standard proof of the Mitchell characterization. We use the detailed construction in V. Gitman, *Ramsey-like cardinals*, J. Symbolic Logic **76** (2011), 519–540, [arXiv:0801.4723v2, §4, Lemmas 4.2.1–4.2.12](https://arxiv.org/pdf/0801.4723v2#page=17). Its set-relative form is already established in Cody [Theorem 2.10, pp.10–11](https://arxiv.org/pdf/1907.13540v5#page=10): with any Ramsey set \(S\) and \(A\subseteq\kappa\), choose a good set \(I\subseteq S\) of indiscernibles of cardinality \(\kappa\) for \(\mathfrak A=(L_\kappa[A,S],\in,A,S)\). In particular, for each \(\alpha\in I\), \((L_\alpha[A\cap\alpha,S\cap\alpha],\in,A\cap\alpha,S\cap\alpha)\prec\mathfrak A\), and the tail \(I\setminus\alpha\) is indiscernible over all ordinal parameters less than \(\alpha\). The same source explicitly obtains the eventual-tail description of the resulting weak-model ultrafilter.

We need the following extra bookkeeping fact about this very construction, not a stronger version of the Ramsey hypothesis.

**Lemma.** The classical construction yields a chain \(\langle N_n:n<\omega\rangle\) of transitive weak \(\kappa\)-models with \(A,S\in N_0\), \(N_n\prec N_{n+1}\), \(N_n\in N_{n+1}\), whose union \(N\) carries a weakly amenable, normal, countably complete \(N\)-ultrafilter \(U\) with \(S\in U\), such that \(U\cap N_n\in N_{n+1}\) for each \(n\). Moreover for any \(x\in N\cap\mathcal P(\kappa)\),

\[
x\in U\quad\Longleftrightarrow\quad I\setminus\alpha\subseteq x\text{ for some }\alpha<\kappa.
\tag{1}
\]

**Proof.** First use Gitman's original finite levels; for clarity we temporarily index these by \(r\). Write \(\alpha_1<\cdots<\alpha_{r+2}\) for the first \(r+2\) members of \(I\) strictly above \(\alpha\in I\), and put

\[
K_\alpha^r=\operatorname{Hull}^{\mathfrak A}(\alpha+1\cup\{\alpha_1,\dots,\alpha_r\}),\qquad
B_\alpha^r=K_\alpha^r\cap H_{\alpha^+}^{L_\kappa[A,S]}.
\]

These use the canonical definable Skolem functions of the relativized constructible structure, with the predicates included, exactly as in Gitman. Lemmas 4.2.1–4.2.3 show that the \(B_\alpha^r\) are transitive and elementarily increasing in \(r\) and that the indiscernible-shift maps \(e_{\alpha\beta}^r:B_\alpha^r\to B_\beta^r\) are elementary, with critical point \(\alpha\) and \(e_{\alpha\beta}^r(\alpha)=\beta\). These maps extend coherently with \(r\). Let \(D_\alpha^r=\{x\in B_\alpha^r\cap\mathcal P(\alpha):\alpha\in e_{\alpha\beta}^r(x)\}\) for any \(\beta\in I\) above \(\alpha\); indiscernibility makes this independent of \(\beta\).

Two materialized sets are important.

* \(B_\alpha^r\in B_\alpha^{r+1}\). Indeed, uniformly in \(\alpha,\alpha_1,\dots,\alpha_{r+1}\), the appropriate finite Skolem hull is computed using the set satisfaction relation of the elementary initial segment \(L_{\alpha_{r+1}}[A\cap\alpha_{r+1},S\cap\alpha_{r+1}]\), and intersected with \(H_{\alpha^+}^{L_\kappa[A,S]}\). This is correct because all hull parameters are in that elementary initial segment. The canonical Skolem functions are given by least witnesses in the definable constructible wellorder; least witnesses with parameters in the segment are the same as in the full structure by elementarity. Uniform truth for the set segment permits ranging over the finite formula codes. The hull in question has size at most \(\alpha\) internally, by its enumeration using finite tuples below \(\alpha\) and Skolem terms, and so does its submodel of hereditary-size-\(\alpha\) elements, which is transitive. Therefore the latter is an element of \(H_{\alpha^+}^{L_\kappa[A,S]}\). The uniform definition and parameters put it in \(K_\alpha^{r+1}\). The same definition is preserved by the indiscernible shift at level \(r+1\), so \(e_{\alpha\beta}^{r+1}(B_\alpha^r)=B_\beta^r\).
* \(D_\alpha^r\in B_\alpha^{r+2}\), by Gitman's Lemma 4.2.5. More explicitly, the definition enumerates each subset \(x\) of \(\alpha\) in the hull by a Skolem term with finitely many ordinal parameters below \(\alpha\) and the tuple \((\alpha,\alpha_1,\ldots,\alpha_r)\), then checks whether \(\alpha\) is in the value of the same term with the tuple shifted to \((\alpha_1,\ldots,\alpha_{r+1})\). The truth predicate in \(L_{\alpha_{r+2}}[A,S]\) suffices and the resulting collection has hereditary size at most \(\alpha\). This is uniform in the \(r+3\) displayed ordinal parameters. Consequently the same definition also gives \(e_{\alpha\beta}^{r+2}(D_\alpha^r)=D_\beta^r\); it is important to preserve the actual trace as a set, not just pointwise membership.

Let \(B_\alpha=\bigcup_r B_\alpha^r\), \(D_\alpha=\bigcup_r D_\alpha^r\). Use the direct-limit construction in Gitman's Lemmas 4.2.7–4.2.12, with the predicate \(S\) added exactly as in Cody Theorem 2.10. It gives transitive weak \(\kappa\)-model \(N\), maps \(i_\alpha:B_\alpha\to N\), elementary in the membership language and preserving the predicates (including atomic membership in the ultrafilter), and the normal, countably complete, weakly amenable \(N\)-ultrafilter \(U\). They fix ordinals below \(\alpha\) and map \(\alpha\) to \(\kappa\). The direct limit is well-founded because any countable descending membership chain would have representatives in one later \(B_\alpha\), since \(I\) is unbounded in regular uncountable \(\kappa\). The resulting ultrafilter is characterized by (1), exactly Gitman's Lemma 4.2.10 and Cody's set-relative proof. In particular \(S\in U\) since \(I\subseteq S\).

For each \(r\), let \(N^r\) be the union of the images \(i_\alpha``B_\alpha^r\) as \(\alpha\in I\). By coherence of the materialized hulls, **as a set in \(N\)** it equals \(i_\alpha(B_\alpha^r)\) for every \(\alpha\in I\). To check equality, represent an arbitrary element of either side in one common later \(B_\beta\). There the question is exactly whether its representative belongs to \(B_\beta^r\). This also proves \(U\cap N^r=i_\alpha(D_\alpha^r)\), by coherence of the materialized traces and preservation of the ultrafilter predicate. Hence

\[
N^r\in N^{r+1},\qquad U\cap N^r\in N^{r+2}.
\tag{2}
\]

Each \(N^r\) is transitive: if \(x\in N^r\), \(y\in x\) in \(N\), move representatives to a common later \(B_\beta\) with the representative of \(x\) in \(B_\beta^r\). Transitivity of \(B_\beta^r\) puts the representative of \(y\) there as well. By elementarity of the finite hull layers and the direct systems, \(N^r\prec N^{r+1}\prec N\); they are models of \(\mathrm{ZFC}^{-}\). They contain \(\kappa\), and have cardinality exactly \(\kappa\): they are subsets of the size-\(\kappa\) direct limit and contain all ordinals below \(\kappa\). The truncations \(A\cap\alpha,S\cap\alpha\) are elements of each \(B_\alpha^r\) (definable from the predicates and \(\alpha\)); their coherent direct-limit values are \(A,S\) respectively, as in Lemma 4.2.12. In particular each layer contains \(A,S\).

Finally \(N=\bigcup_r N^r\), and replacing the sequence by \(N_n=N^{2n+2}\) makes both conditions of (2) hold at consecutive indices. This gives the asserted chain and concludes the lemma. \(\square\)

## 3. Forward implication: collapse and a single moving seed

Assume \(S\) is Ramsey. For fixed \(\theta>\kappa\) and \(A\), take the witnesses of the lemma, including \(I,N,U,\langle N_n\rangle\) and \(\langle U\cap N_n\rangle\). Every one of these sets has hereditary size at most \(\kappa\), so belongs to \(H(\theta)\), regardless of whether \(\theta\) itself is regular. Choose an elementary substructure \(X\prec H(\theta)\) of size less than \(\kappa\) containing all these objects, \(A,S,\kappa\), with \(X\cap\kappa=\gamma\) an ordinal less than \(\kappa\). Such \(X\) exist at club many \(\gamma\), by the standard Skolem-hull/continuous-chain construction for regular \(\kappa\). We can take \(\gamma\) to be an uncountable cardinal in V, and indeed inaccessible if desired (\(S\) Ramsey implies \(\kappa\) Ramsey, hence Mahlo). This extra external choice is not needed as a premise for the reverse implication. Let \(\pi:X\to M\) be the transitive collapse and \(j=\pi^{-1}\). Then \(j:M\to H(\theta)\) is exactly a small embedding: \(\pi(\kappa)=\gamma\), ordinals below \(\gamma\) are fixed, and \(M\in H(\theta)\) since \(|M|=|X|<\kappa\).

Put \(m_n=\pi(N_n)\). These are transitive set models, elementarily increasing, of size \(\gamma\) as computed in \(M\), and all other chain membership properties follow by collapsing the pure set assertions in the lemma. Satisfaction of set-sized structures is absolute here: formulas with their finite sequences of assignments and bounded satisfaction data for the size-\(\kappa\) structures belong to \(H(\theta)\), and their corresponding collapsed statements transfer by elementarity. In particular the chain and \(\bar A,\bar S\) are as required. Also \(M\) regards \(\gamma\) as regular uncountable since \(H(\theta)\) correctly regards \(\kappa\) so (and as inaccessible since \(\kappa\) is inaccessible).

Choose \(\delta=\min(I\setminus\gamma)\). This is defined externally and is an ordinal in \(S\cap[\gamma,\kappa)\); it need not equal \(\gamma\). For every \(x\in m_n\cap\mathcal P(\gamma)\), let \(y=j(x)\in X\cap N_n\cap\mathcal P(\kappa)\). Since \(U\) is an ultrafilter on \(N\)'s subsets and (1) holds, either \(I\) is eventually contained in \(y\) or eventually disjoint from \(y\). In either case the least ordinal cutoff witnessing the eventual behavior is definable in \(H(\theta)\) from \(I,y\) and belongs to \(X\cap\kappa=\gamma\). Therefore

\[
\delta\in j(x)\quad\Longleftrightarrow\quad j(x)\in U.
\tag{3}
\]

No stationarity of \(I\), and no requirement that \(\gamma\in I\), is being asserted. This is the reason for the moving seed. It follows that the actual traces satisfy \(t_n=\pi(U\cap N_n)\), their whole sequence belongs to \(M\), and \(t_n\in m_{n+1}\), by (2).

For the regressive evaluation test, suppose \(f\in m=\bigcup_n m_n\) is regressive on domain \(d\subseteq\gamma\) and \(\delta\in j(d)\). By (3), \(j(d)\in U\), and \(j(f)\in N\) is regressive on that domain. By the normality of \(U\) there exists \(\eta<\kappa\) with \(\{\xi\in j(d):j(f)(\xi)=\eta\}\in U\). This assertion, with the parameters \(U,j(f),j(d)\) and the relevant fibers, is correctly seen by \(H(\theta)\) (all sets involved have hereditary size at most \(\kappa\)). Every parameter is in \(X\), so such an \(\eta\) may be found in \(X\cap\kappa=\gamma\). The resulting fiber belongs to \(X\cap N\) by elementarity. Its eventual tail property (1) again gives a cutoff below \(\gamma\). Thus it contains \(\delta\), and \(j(f)(\delta)=\eta<\gamma\), as claimed. This proves Theorem A(1) implies (2), and (2) implies (3) is immediate.

## 4. The reverse implication and derived normality

Fix a regular \(\theta>\kappa\) and assume condition (3). Since \(H(\theta)\models\mathrm{ZFC}^{-}\), it follows that \(M\models\mathrm{ZFC}^{-}\). In particular it can take the unions of the two given sequences, giving actual sets

\[
m=\bigcup_{n<\omega}m_n\in M,\qquad u=\bigcup_{n<\omega}t_n\in M.
\tag{4}
\]

The chain is transitive and elementary, so \(m\models\mathrm{ZFC}^{-}\) by the elementary chain theorem (including each instance of Collection), and \(M\) also correctly computes that \(m\) is a transitive weak \(\gamma\)-model. For the last size assertion, within \(M\) each \(m_n\) has size \(\gamma\), and Collection and Choice give a sequence of internal cardinality witnesses and hence a surjection from \(\omega\times\gamma\) onto their union; \(m\) contains \(\gamma+1\). The transitivity and elementarity assertions for these set models are absolute. Importantly (4) is a union taken **in** \(M\), not merely an external union of sets in \(M\).

It follows directly from the definition and the increasing chain that

\[
u=\{x\in m\cap\mathcal P(\gamma):\delta\in j(x)\}.
\tag{5}
\]

The seed \(\delta\) is in \(j(\gamma)=\kappa\), so Boolean operations show that \(u\) is an ultrafilter on the Boolean algebra \(m\cap\mathcal P(\gamma)\). It is uniform: for \(\beta<\gamma\), \(j(\beta)=\beta\), so every tail above \(\beta\) belongs to it; the boundedness of any subset enumerated within \(m\) by fewer than \(\gamma\) ordinals also follows by applying \(j\) and fixing that enumeration length. It is complete for \(m\)-sequences of length less than \(\gamma\), because for such a sequence of members, \(j\) fixes its length and evaluates the image coordinatewise, witnessing membership of the intersection by \(\delta\). The last evaluation test ensures normality: if \(f\in m\) is regressive on \(d\in u\), it says \(\eta=j(f)(\delta)<\gamma\); since \(j(\eta)=\eta\), the fiber with value \(\eta\) belongs to \(u\). As usual this regression property is equivalent to diagonal intersection closure for sequences in \(m\). In one direction, a failure of a diagonal intersection defines the least bad index, a regressive function; in the other direction the complements of all fibers yield a diagonal-intersection contradiction. All constructions use Separation/Collection in the transitive weak model.

Weak amenability follows from **trace capture**, not from an assumption that \(u\) is weakly amenable. Given \(\vec a=\langle a_\xi:\xi<\gamma\rangle\in m\) of subsets of \(\gamma\), choose \(n\) with \(\vec a\in m_n\). By transitivity every \(a_\xi\) is in \(m_n\). Thus

\[
\{\xi<\gamma:a_\xi\in u\}=\{\xi<\gamma:a_\xi\in t_n\}\in m_{n+1}\subseteq m,
\tag{6}
\]

using Separation in \(m_{n+1}\) with the actual element \(t_n\in m_{n+1}\). This is precisely weak amenability. In addition \(\bar S\in u\) because \(j(\bar S)=S\) and \(\delta\in S\).

The countable-completeness step uses a different fact. For **every sequence** \(\vec x=\langle x_i:i<\omega\rangle\in M\) of members of \(u\), even if it is not in \(m\), its image has length \(\omega\) and \((j(\vec x))_i=j(x_i)\). The same ordinal \(\delta\) is in all of these image sets. Consequently \(H(\theta)\) sees a common element, and elementarity of \(j\) gives a common ordinal below \(\gamma\) in \(M\). In fact this argument works for every length less than \(\gamma\) in \(M\). Thus \(M\) judges \(u\) countably complete in its **ambient sense**, not just for sequences from \(m\). We make no claim that \(u\) has to be externally countably complete for arbitrary V-sequences absent from \(M\).

All the other properties just established are also correctly judged by \(M\), since \(m,u\in M\) and \(M\) is transitive and has the relevant set operations and satisfaction relation. Applying \(j\), \(H(\theta)\) judges that \(j(m)\) is a weak \(\kappa\)-model containing \(A,S\) and that \(j(u)\) is a uniform, normal, weakly amenable, countably complete \(j(m)\)-ultrafilter containing \(S\). These assertions are true in V as well. Indeed \(H(\theta)\) contains a cardinality witness for size \(\kappa\), and transitivity ensures that \(j(m)\) and \(j(u)\) have hereditary size at most \(\kappa\). Every V-countable sequence of elements of \(j(u)\) has hereditary size at most \(\kappa\) and hence belongs to \(H(\theta)\). So countable completeness after transfer really is external, not an artifact of an undersized model. The weak-model axioms and weak-amenability checks are statements about specified set-sized structures and their actual elements. No assumption \(\theta>2^\kappa\) is needed for these absoluteness claims.

Since \(A\subseteq\kappa\) was arbitrary, Mitchell's characterization for Ramsey sets (Cody Theorem 2.10) now shows \(S\) is Ramsey. This completes Theorem A.

## 5. Least-seed normalization: no regression hypothesis for the cardinal

For \(S=\kappa\), suppose only the first two bulleted conditions of Theorem A(2) or (3), for the fixed \(A,\theta\). Among all witnesses for this \(A,\theta\), choose one with least seed \(\delta\). Equivalently, it suffices to fix any witness \(j,\langle m_n\rangle\) and minimize the seed over admissible witnesses with this \(j\) and finite tails of that sequence. This is a minimum of a nonempty subset of \(\kappa\), so no class choice or continuity issue arises. The chain is still a witness after dropping a finite initial segment, since \(\bar A,\bar S\) belong to every later structure; the trace sequence of a tail is in \(M\).

Suppose the regressive test failed for some \(f\in m\) regressive on \(d\subseteq\gamma\), with \(\delta\in j(d)\), but \(j(f)(\delta)\ge\gamma\). Put

\[
\delta'=j(f)(\delta).
\]

By regressiveness, \(\gamma\le\delta'<\delta<\kappa\). For all sufficiently large \(n\) both \(f,d\in m_n\) (and hence also in \(m_{n+1}\)). Define the trace for the new seed at those levels. Elementarity gives, for every \(x\in m_n\cap\mathcal P(\gamma)\),

\[
\delta'\in j(x)\quad\Longleftrightarrow\quad\delta\in j(f^{-1}[x])\quad\Longleftrightarrow\quad f^{-1}[x]\in t_n,
\tag{7}
\]

where \(f^{-1}[x]\subseteq d\) is formed in \(m_n\). Thus the new trace is

\[
t'_n=\{x\in m_n:x\subseteq\gamma\ \wedge\ f^{-1}[x]\in t_n\}.
\]

It belongs to \(m_{n+1}\) by Separation using the actual parameters \(m_n,f,t_n\in m_{n+1}\). This is specifically why we required the nesting \(m_n\in m_{n+1}\), and not just inclusion or elementarity. The new trace sequence on the tail belongs to \(M\) via Replacement applied to this expression and the original two sequences, since \(f\in M\). It follows that \(j\), this finite tail of the chain, and \(\delta'\) satisfy all the remaining witness conditions (for \(S=\kappa\)). This contradicts minimality. Hence the regressive evaluation test automatically holds. Theorem A then yields Ramseyness. The converse was already proved in Section 3.

The argument need not preserve \(\delta'\in S\) for a proper subset \(S\subsetneq\kappa\). Accordingly we retain the regressive evaluation test in Theorem A for general Ramsey sets and make no stronger omission claim there.

**Optional refinement: read traces at the critical point after an internal pre-map.** In both Theorems A and B we may additionally require that the seed have the form \(\delta=j(g)(\gamma)\) for a function \(g:\gamma\to\gamma\) in \(M\). In the forward construction, the map \(F:\kappa\to\kappa\), \(F(\xi)=\min(I\setminus\xi)\), is defined from \(I,\kappa\), has hereditary size \(\kappa\), and belongs to \(X\). Set \(g=\pi(F)\). Then \(j(g)(\gamma)=F(\gamma)=\delta\). The corresponding stage condition is equivalently

\[
t_n=\{x\in m_n\cap\mathcal P(\gamma):\gamma\in j(g^{-1}[x])\}.
\]

Thus one may use the critical point itself as the evaluation seed on pullbacks by an internal function, without requiring that function to belong to the smaller measured structures \(m_n\). The least-seed argument for the cardinal version preserves this refinement: given a regressive \(f\) as in Section 5, compose \(f\) with \(g\) in \(M\), extending by zero outside the preimage of \(d\). The resulting total function \(g'\in M\) satisfies \(j(g')(\gamma)=j(f)(\delta)=\delta'\) since \(\delta\in j(d)\). Hence the smaller-seed witness also has the required form. This is not the raw fixed-seed condition \(\gamma\in j(x)\) on the original subsets; we do not claim that stronger condition is equivalent.

## 6. Scope, priority audit, and relationship to prior results

* The source's definition of small embedding and its open Question 8.1 are used literally, not a differently directed embedding with critical point \(\kappa\). The characterization does not assume that \(M\) already thinks \(\gamma\) is Ramsey; it requires actual seed evaluations and materialized traces in an internal chain. In the cardinal-only case it requires neither weak amenability nor normality nor any form of countable completeness as conditions: each is derived in the proof. Thus it is not the trivial elementarity paraphrase excluded by HLN's introductory footnote 2.
* The old direction from Ramsey combinatorics to an eventual-tail model ultrafilter is due to Dodd, Mitchell and Gitman, with the Ramsey-set version explicitly in Cody Theorem 2.10. We have made the finite-stage trace/hull coherence in that proof explicit to establish the new criterion. The ordinary Mitchell characterization is also an indispensable credited ingredient in the reverse implication. These old results are not claimed as discoveries here.
* Theorem A is a characterization of \(\mathcal R([\kappa]^{<\kappa})^+\), not of all the iterated Ramsey ideals in Cody's hierarchy. Theorem B resolves HLN's cardinal question in its open-ended small-embedding form. We do not claim a characterization using critical-point seed only, a pure correctness condition with no auxiliary internal models, or an answer to their other numbered questions.
* Relevant comparison literature: [Cody, *Large cardinal ideals*, arXiv:2102.09591](https://arxiv.org/pdf/2102.09591#page=21), provides generic embedding characterizations (Theorem 3.35), rather than the actual downward small-embedding criterion here; [P. Holy, *Ramsey-like operators*, Fund. Math. 259 (2022)](https://www.dmg.tuwien.ac.at/holy/operators.pdf), continues to distinguish small and generic embedding questions. [V. Gitman and P. Schlicht, *Between Ramsey and measurable cardinals*](https://victoriagitman.github.io/files/babyMeasurables.pdf), uses internal filter models with varying collection/separation hypotheses, not this exact seed criterion. Web searches for the original DOI and exact open question, later author research pages, Cody's follow-up papers, and the technical moving-seed/trace-capture formulation did not find a matching prior solution. Direct Hexagon Math works-API queries on 29 December 2026 for the DOI, the two arXiv identifiers `1708.06103` and `1907.13540`, `Ramsey small embedding`, `Ramsey seed trace`, `Holy Lücke Njegomir`, `small embedding`, and `Ramsey ideal` returned total 0 each. The broad query `Ramsey cardinal` returned exactly one unrelated work, *A Two-Color Bound for Pairs at the Second Uncountable Cardinal* (2612.08403). The longer exact-title query returned HTTP 400; we do not count it as a successful zero. The current GitHub tree at `e48115627c0a2adb044a078c1c921e1a20b19d88` had no matching small-embedding or Ramsey-ideal proof path and the DOI search returned no matching files. This is bounded, not exhaustive, priority verification.

Importance estimate: 4.3/5 (an original explicitly posed large-cardinal characterization with extension to its normal ideal; structural criterion, not a new consistency claim). Count as one answer to the overlapping questions about ordinary Ramsey small embeddings, not two separate breakthroughs. No publication, Lean check, or journal priority is claimed.

Independent mathematical audit verified the actual materialized finite hulls and traces from Gitman Lemmas 4.2.1–5, their coherent direct-limit images, the moving-seed tail test, the transfer of ambient countable completeness, and the least-seed normalization with the predecessor model present as an element. Exact Q8.1 in the authors' revised manuscript (PDF p. 21) and Cody's reiteration (PDF p. 30) were checked independently. This is a candidate answer to the ordinary Ramsey question and its set-level extension, counted once.
