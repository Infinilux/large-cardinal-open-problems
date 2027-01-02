# Absolute gluing of surviving measures and preservation above the small forcing

**Status (2027-01-02):** candidate paper proof supplement to [PaperProof.md](PaperProof.md) for Hayut–Poveda, [*The Gluing Property*, Question 5](https://arxiv.org/html/2212.03333v2#S8). No external referee or Lean verification. The additional theorem concerns gluing at all ordinal lengths, not merely the lengths covered by the RK characterization. It is important to distinguish the survival of all old measures from the survival of measurability itself.

We use the exact embedding formulation of Hayut–Poveda [*The directedness of the Rudin–Keisler order at measurable cardinals*, arXiv:2601.10614v1, Definition 3.1](https://arxiv.org/html/2601.10614v1#S3): a sequence of nonprincipal \(\kappa\)-complete ultrafilters is glued by a definable elementary embedding with critical point \(\kappa\), target closed under \(\kappa\)-sequences, and a strictly increasing sequence of ordinal seeds below the image of \(\kappa\). The seed list need not be an element of the target.

**Theorem C (downward absoluteness for surviving measures).** Let \(V\subseteq W=V[G]\) be a set-forcing extension satisfying the \(\delta\)-approximation and cover properties for regular \(\delta<\kappa\). Suppose that a sequence \(\langle U_\xi:\xi<\alpha\rangle\in V\) of ground nonprincipal \(\kappa\)-complete ultrafilters on \(\kappa\) has some sequence of \(\kappa\)-complete ultrafilter extensions in \(W\), which is glued in \(W\). Then the original ground sequence is glued in \(V\).

Thus if *every* ground measure on \(\kappa\) has a \(\kappa\)-complete extension in \(W\), and \(W\) has the \(\alpha\)-GP, then \(V\) has the \(\alpha\)-GP, for every ordinal \(\alpha\). This conclusion about the universal gluing property is conditional on survival of the measures, or at least appropriate simultaneous survival of each old sequence. It does not follow merely from the continued measurability of \(\kappa\).

**Theorem D.** Let \(\mathbb P\in V\) be of size \(<\kappa\) and \(\lambda\geq\kappa\) an infinite cardinal. Then
\[
 V\models\text{\(\kappa\) has the \(\lambda\)-GP}
 \quad\Longleftrightarrow\quad
 V[G]\models\text{\(\kappa\) has the \(\lambda\)-GP}.
\]
This holds for the ordinary gluing property, including lengths \(\lambda>2^\kappa\), with no GCH. At shorter infinite cardinal lengths preserved by the forcing, the same equivalence holds if \(\mathbb P\) is \(\lambda^+\)-cc, as in Theorem A(3) of the preceding note. It follows in particular that having gluing for all cardinals is invariant under small forcing.

## 1. Recover an actual old gluing embedding

Let \(j:W\to \bar N\subseteq W\) witness the gluing of the extension sequence in Theorem C, with \({}^{\kappa}\bar N\subseteq\bar N\) in \(W\), and write \(\tau=j(\kappa)\). By Hamkins [*Extensions with the approximation and cover properties have no new large cardinals*, arXiv:math/0307229v2, Theorem 3 and Corollaries 4, 22](https://arxiv.org/pdf/math/0307229), the restriction \(e=j\upharpoonright V:V\to N=\bar N\cap V\) is an amenable elementary embedding, \(N\subseteq V\), and \(N\) is closed under \(\kappa\)-sequences in \(V\). The regular \(\delta\) and the closure of \(\bar N\) verify the embedding theorem's hypotheses. In particular \(\kappa\) is measurable in \(V\). Amenability alone, however, is not the assertion that \(e\) is a definable class in \(V\). We use a set-derived extender embedding, as in the tallness argument of Hamkins's Corollary 23, and record the details for the seed comparisons needed here.

Put \(S=V_\kappa^V\) and \(B=e(S)=V_\tau^N\). Both are actual sets in \(V\), by amenability. For \(a\in B\) form
\[
E_a=\{X\in\mathcal P(S)^V: a\in e(X)\}.
\]
The entire system \(E=\langle E_a:a\in B\rangle\) is in \(V\) because \(e\upharpoonright\mathcal P(S)^V\) is a set in \(V\). It consists of \(\kappa\)-complete ultrafilters, including principal ones for some indices.

For completeness, the resulting extender ultrapower has representatives \([a,f]\) with \(a\in B\) and \(f\) any ground function on \(S\). For two such representatives, use the index \(c=\langle a,b\rangle\in B\) and the ground pair projections \(p_0,p_1:S\to S\) (defined with a fixed default off pairs). Equality is tested by
\[
\{z\in S:f(p_0(z))=g(p_1(z))\}\in E_c,
\]
and membership is defined analogously. Finite tuples of indices lie in \(B\), since \(N\models\tau\) is inaccessible, and finite-tuple projections provide the same tests for any finite number of representatives. Consequently the evaluation \([a,f]\mapsto e(f)(a)\) identifies this ultrapower with the elementary hull in \(N\)
\[
H=\{e(f)(a):a\in B,\ f:S\to V\text{ in }V\}.
\]
Elementarity follows either by Łoś for the coherent system or directly: given a finite tuple of seed parameters and functions, combine the seeds into a single tuple and use ground Choice to choose witnesses for an existential formula at each point of the source domain where such a witness exists. Elementarity of \(e\) makes the resulting evaluated function a witness in \(H\).

This system has a well-founded, set-like membership relation. For well-foundedness use the evaluation into the transitive \(N\); the evaluation of any set of representatives is available via amenability. For set-likeness, if \([b,g]\in[a,f]\), then \(g\) takes values in \(\bigcup\operatorname{ran}(f)\) on an \(E_b\)-large set, as is seen by projecting the defining membership test from the pair index to \(b\). Replacing all other values of \(g\) by a fixed default gives an equivalent representative with values in a fixed set. Thus all predecessors of \([a,f]\) have representatives in one set of the ground. The ordinary well-founded collapse produces a definable (from the set \(E\)) elementary embedding
\[
i:V\longrightarrow M_E,\qquad k:M_E\longrightarrow N,\qquad k\circ i=e,
\]
where the range of the factor map \(k\) is precisely \(H\). The model \(M_E\) is a transitive inner model: the constant functions give a cofinal map on ordinals, and the transitive collapse of this elementary class ultrapower contains all ordinals. This construction does not require a ground predicate for all of \(e\).

The range of \(k\) contains all of \(B\) (use the identity function on \(S\)). In particular it contains every ordinal below \(\tau\); it also contains \(\tau=e(\kappa)\). An elementary ordinal map whose range contains every ordinal at most \(\tau\) fixes each of those ordinals, as follows by induction on the least possibly moved ordinal. Thus \(i\) has critical point \(\kappa\), \(i(\kappa)=\tau\), and for every \(X\subseteq\kappa\) in \(V\) and ordinal \(s<\tau\),
\[
s\in i(X)\quad\Longleftrightarrow\quad s\in e(X).
\tag{1}
\]

We must show the target closure, not just obtain the same seed decisions. Take in \(V\) a sequence \(\langle y_\rho:\rho<\kappa\rangle\) of elements of \(M_E\). Choose in \(V\) representatives \(\langle(a_\rho,f_\rho):\rho<\kappa\rangle\) of them (the extender is a set parameter, so ordinary Collection and Choice suffice). By the closure of \(N\), the sequence \(a^*=\langle a_\rho:\rho<\kappa\rangle\) belongs to \(N\); in \(N\) it has rank below \(\tau\) because \(\tau\) is inaccessible there and \(\kappa<\tau\). Hence \(a^*\in B\subseteq H\). Also \(e(\langle f_\rho:\rho<\kappa\rangle)\in H\), by the constant-function representation, and \(\kappa\in H\). Its restriction to \(\kappa\) is exactly \(\langle e(f_\rho):\rho<\kappa\rangle\) because \(e\) fixes ordinals below \(\kappa\). The unique evaluation operation on these two sequences therefore gives
\[
\langle e(f_\rho)(a_\rho):\rho<\kappa\rangle\in H.
\]
Its preimage under \(k\) is \(\langle y_\rho:\rho<\kappa\rangle\), since \(k\) fixes \(\kappa\) and each index below it. This proves \({}^{\kappa}M_E\subseteq M_E\) in \(V\).

## 2. Recover the entire increasing seed array without assuming it old

The extension has an increasing sequence of seeds \(\langle s_\xi:\xi<\alpha\rangle\) below \(\tau\), with the property that its induced measures extend the specified \(U_\xi\)'s. The point is that even with \(e\upharpoonright\mathcal P(\kappa)^V\) in \(V\), this sequence of ordinals need not itself be in \(V\).

In \(V\), define for every \(\xi<\alpha\) the set
\[
A_\xi=\{s<\tau:\ \forall X\in\mathcal P(\kappa)^V\
  (s\in e(X)\ \longleftrightarrow\ X\in U_\xi)\}.
\]
These are ground sets, uniformly, using the **set** \(e\upharpoonright\mathcal P(\kappa)^V\). There is an increasing choice sequence from them in \(W\), given by the \(s_\xi\)'s. Build a canonical choice sequence in \(V\) by transfinite recursion: at \(\xi\) pick the least \(t_\xi\in A_\xi\) strictly exceeding every \(t_\zeta\), \(\zeta<\xi\), if it exists. This recursion never fails. Indeed, externally in \(W\), induction shows \(t_\xi\leq s_\xi\) since each \(s_\xi\) strictly exceeds every prior \(t_\zeta\), and \(s_\xi\) is itself a candidate in the ground set \(A_\xi\). Thus the ground recursion runs for \(\alpha\) stages. This argument only uses ordinal order, and works even if \(\alpha\) is huge and the new array has no old cover of length \(\kappa\).

By (1) the ground array \(\langle t_\xi:\xi<\alpha\rangle\) and the ground definable embedding \(i\) glue every original \(U_\xi\). The preceding section verified the requisite target closure. This proves Theorem C. The argument deliberately does not claim that the selected array lies inside \(M_E\) for \(|\alpha|>\kappa\); it is the ordinary, not super, gluing property.

## 3. Small forcing and high degrees

For the downward direction of Theorem D, small forcing has the approximation and cover properties at a regular cardinal below \(\kappa\) (Hamkins Lemma 13, using the trivial second forcing), and Lévy–Solovay guarantees that all ground measures on \(\kappa\) survive. Apply Theorem C. All cardinals \(\lambda\geq\kappa\) are preserved since the forcing is of size below \(\kappa\). The trivial case of forcing adding no new sets is automatic.

For the upward direction let \(\lambda\geq\kappa\) and suppose the ground has the \(\lambda\)-GP. Let \(\vec U^G=\langle U_\xi^G:\xi<\lambda\rangle\) be any actual extension sequence; here \(U_\xi\) denotes its ground trace, not an assumed ground sequence of those traces. Fix a name for this sequence. Take an infinite cardinal \(\mu<\kappa\) in \(V\) at least the size of the forcing.

By the uniqueness and existence theorem of Lévy–Solovay, each possible trace \(U_\xi\) belongs to the fixed ground set \(\mathfrak U_\kappa^V\); a name for the sequence of traces can be chosen. For each \(\xi<\lambda\), choose in \(V\) a maximal antichain deciding its trace, enumerate the possible values and pad to length \(\mu\) by repeating one ground measure. Because the forcing has size at most \(\mu\), this covers all possible actual values. Form one ground-ordered list indexed by \(\mu\cdot\lambda\), in successive blocks of size \(\mu\) for the successive \(\xi\)'s. As \(\lambda\) is an infinite initial ordinal and \(\mu<\lambda\), ordinal multiplication gives \(\mu\cdot\lambda=\lambda\); this uses \(|\mu\cdot\beta|<\lambda\) for each \(\beta<\lambda\), including when \(\lambda\) is singular. Therefore the ground \(\lambda\)-GP supplies \(e_0:V\to M\) and increasing seeds for this entire ground list without having to assume gluing for a larger ordinal length.

Recode the small forcing into \(V_\kappa\), so \(e_0(\mathbb P)=\mathbb P\) and every condition is fixed. The same \(G\) is generic over \(M\subseteq V\), and the elementary embedding lifts to \(\widehat e:V[G]\to M[G]\). Its critical point is \(\kappa\). The lifted embedding is definable in \(V[G]\) from the ground parameter coding \(e_0\), the ground-model definition in the set-forcing extension, and \(G\).

The target \(M[G]\) is closed under \(\kappa\)-sequences in \(V[G]\). Indeed, choose in the extension a sequence of \(M\)-names for the entries of any given \(\kappa\)-sequence of target elements. Such a sequence of old objects is covered by a ground collection of size at most \(\kappa\), by taking possible old values of names under the small forcing; one can choose ground covers consisting exclusively of \(M\)-names, using the fact that \(M\) is a definable class in the ground. Enumerate that cover in \(V\) by a sequence of length at most \(\kappa\), which belongs to \(M\) by closure. The index sequence picking the chosen names from this list is a sequence of at most \(\kappa\) ordinals below \(\kappa\) in \(V[G]\). It has a nice \(\mathbb P\)-name in \(M\): a maximal antichain deciding each coordinate is of size \(<\kappa\), the conditions and possible ordinal values lie in \(M\), and closure under \(\kappa\)-sequences puts the whole name there. The index sequence is therefore in \(M[G]\); evaluating the selected names there gives the desired target sequence.

For every actual entry \(U_\xi^G\), choose the corresponding position in the \(\xi\)-th ground block, and use the seed at that position. As the blocks are disjoint consecutive intervals, the resulting seeds are strictly increasing. The measure derived at each seed from \(\widehat e\) is a \(\kappa\)-complete extension of the ground trace \(U_\xi\). By uniqueness of the small-forcing lift it is exactly \(U_\xi^G\). Thus the actual extension list is glued. This proves the upward direction and Theorem D.

## 4. Consequences and limitations

* At all lengths \(\lambda\geq\kappa\), no small forcing can either create or destroy ordinary gluing. This rules out a whole family of possible high-degree tuning constructions for Question 5.
* The earlier [small-forcing RK theorem](PaperProof.md) controls the smaller lengths, in particular yields exact downward changes only through the effect on sizes or cofinalities of unbounded families; the combination is not contradictory.
* General approximation/cover forcing cannot newly glue a ground family of measures that all survive to a gluable family. In particular any attempt to *create* a new universal gluing property with a closure point must either already have the property in the ground, or destroy at least one old \(\kappa\)-complete ultrafilter's ability to extend. The existence of one surviving normal measure does not suffice to infer this universal downward implication.
* No result about the super gluing property at high lengths, or the consistency strengths in the 2026 paper's Questions 2–3, is asserted. There is no claim of cardinal-preserving destruction for every degree.

This uses the established embedding restriction and extender derivation in Hamkins, Theorem 3 and Corollary 23; the additional arguments are the explicit ordered seed recovery and preservation of arbitrary long ordinary gluing under small forcing. Searches in both current Hayut–Poveda papers and public indexes combining gluing, small/gap forcing, approximation/cover, and preservation did not locate the exact preservation and surviving-family statement. No exhaustive priority claim, independent mathematical review, or new counted solution is made.

中文：补证两个范围精确的结果。① 对有 δ-逼近与覆盖的扩张，若某个旧超滤子族在外模型都有延伸且能被同一嵌入粘合，则原族已经在 ground 可粘合。用 Hamkins 限制嵌入，导出真正 ground extender，以最小种子递归将任意长的序列带回，不能假设原外部种子列本身是旧的。② 小强迫对所有 \(\lambda\geq\kappa\) 的普通 gluing 性质双向不变，即使超过 \(2^\kappa\) 也成立。一般 gap forcing 可能毁掉一部分旧测度，因此没有无条件的“任何扩张都不创造普遍 gluing”结论。这是 Q5 的同一贡献补充，不重复计题。
