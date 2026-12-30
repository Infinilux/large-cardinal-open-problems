# A superstrong upper bound for the restricted-closure normal-measure problem

**Status:** candidate paper proof; independent internal mathematical review passed for both parts, not Lean-verified or externally peer-reviewed.

**Scope.** This gives a consistency upper bound for Apter–Cummings Question 2.12. It does not identify the exact consistency strength, establish a matching lower bound, or assert a fully \(\kappa^+\)-closed normal ultrapower. It also does not require the measure to have Mitchell order zero or the measurable cardinal to be the least measurable.

## 1. Statement and provenance

**Theorem.** Suppose \(V\models\mathrm{ZFC}\) has a superstrong cardinal \(\kappa\) with an inaccessible target \(\lambda\): there is a superstrong extender embedding \(j:V\to N\) with \(\operatorname{crit}(j)=\kappa\), \(j(\kappa)=\lambda\), \(V_\lambda\subseteq N\), and \(\lambda\) inaccessible in \(V\). There is a set-forcing extension \(W\) of \(V\) in which \(\kappa\) is measurable, the original \(\kappa^+\) and \(\kappa^{++}\) are preserved, \(2^\kappa=2^{\kappa^+}=\kappa^{++}\), and some normal measure \(U\) on \(\kappa\) satisfies
\[
j_U^W(\kappa)=\lambda,\qquad
({}^{\kappa^+}\lambda)^W\subseteq\operatorname{Ult}(W,U).
\]
Here \(\lambda\) is the original ordinal, which has cardinality \(\kappa^{++}\) in \(W\). No GCH assumption is needed.

Arthur W. Apter and James Cummings, *Normal measures on large cardinals*, Trans. Amer. Math. Soc. Ser. B **10** (2023), 129–154, [Q2.12, p.153](https://par.nsf.gov/servlets/purl/10431202#page=25), ask the consistency strength of the existence of a normal measure with this restricted ordinal-sequence closure. Their [Theorem 2.1, PDF p.16 (printed p.144)](https://par.nsf.gov/servlets/purl/10431202#page=16) gives an upper bound from GCH and \(\kappa^+\)-supercompactness, with the additional conclusions that \(\kappa\) is the least measurable cardinal and the normal measure has Mitchell order zero. The [proof, §2.3, PDF pp.21–23](https://par.nsf.gov/servlets/purl/10431202#page=21) uses Woodin's idea of prescribing the evaluations at the critical point of the lifted Cohen functions. Their Remark 2.14 attributes to Moti Gitik both an observation that the full upper assumption can be reduced and an outlined lower bound at the level of superstrong cardinals. The precise lower-bound hypothesis and the details of the announced reduction are not stated there. This note provides an explicit proof of a weaker upper hypothesis, without attributing a precise lower bound to that remark. It credits Woodin's coding idea, as reported and used in Apter–Cummings §2.3.

A distinctive step here is allowing a final auxiliary forcing that is distributive for sequences of length \(\kappa^+\). The normal measure is first derived from an embedding of a smaller forcing extension; the no-new-short-sequences property makes it an actual normal measure of the final universe and makes the ordinal computation and closure transfer to that universe's ultrapower. We do not try to lift the embedding through this auxiliary forcing.

## 2. Preparatory facts

Replace the starting superstrong embedding by the ultrapower by its derived \((\kappa,\lambda)\)-extender. The factor into the original target fixes all ordinals below \(\lambda\) and maps the new image of \(\kappa\) to \(\lambda\), so that this image is still exactly \(\lambda\). The usual recovery of rank-\(<\lambda\) sets through the factor, or the standard characterization by superstrong extenders, gives \(V_\lambda\subseteq N\). Thus we take
\[
 N=\{j(f)(a): n<\omega,\ f:[\kappa]^n\to V,\ a\in[\lambda]^n\}.
\tag{1}
\]
Finite tuples can be used instead of finite sets throughout. The model \(N\) is closed in \(V\) under \(\kappa\)-sequences. Indeed, for a \(\kappa\)-sequence \(x_i=j(f_i)(a_i)\) of its elements choose representatives in \(V\). Since \(\lambda\) is regular in \(V\), the sequence of the finite seeds \(a_i\) belongs to \(V_\lambda\subseteq N\). Apply \(j\) to the sequence of the \(f_i\)'s, restrict it to the first \(\kappa\) entries (which have indices fixed by \(j\)), and evaluate these entries at the respective seeds inside \(N\).

We use a simple Easton-support iteration \(\mathbb P_\xi\), uniform in its length \(\xi\): at each ground-model inaccessible \(\alpha<\xi\), force, as computed in the intermediate extension, with
\[
 \mathbb C_\alpha=\operatorname{Fn}_{<\alpha}
       ((\alpha^{++})\times\alpha,\alpha);
\tag{2}
\]
all other stages are trivial. Conditions are partial functions of the displayed size, ordered by extension. At an inaccessible limit the iteration uses bounded supports. Ordinal-valued rather than binary Cohen functions make the later coding literal. At an inaccessible \(\alpha\) the forcing is \(<\alpha\)-closed and \(\alpha^+\)-cc since \(\alpha^{<\alpha}=\alpha\).

Here are the preservation and rank-locality facts about this iteration that we need. We spell them out to avoid requiring that the inaccessible target be Mahlo in the ambient universe.

* For every ground inaccessible \(\tau\), the initial iteration \(\mathbb P_\tau\) has a presentation with conditions in \(V_\tau\), of size at most \(\tau\); each proper initial segment belongs to \(V_\tau\) and has size \(<\tau\). Choose the standard uniform nice-name presentation of the iterands, using names for partial functions as subsets of a sufficiently large ground ordinal product. The assertion about proper initial segments follows by induction: a forcing of size \(<\tau\) preserves the inaccessibility of \(\tau\), so the cardinal bounds on the next iterand at an index below \(\tau\) can be bounded by a ground ordinal below \(\tau\), and the set of corresponding nice names has rank and cardinality below \(\tau\). At a limit index below \(\tau\), regular strong limit of \(\tau\) bounds both the supports and the products of the earlier name sets. At \(\tau\), use the direct limit. This presentation is uniform and absolute between models agreeing on \(V_\tau\).
* The iteration preserves the inaccessibility of each ground inaccessible \(\tau\) through stage \(\tau\). For the initial segment up to but not including \(\tau\), use induction on the inaccessible stages. For any desired bound \(\gamma<\tau\), if the inaccessible stages below \(\tau\) are unbounded, choose an inaccessible \(\delta\) with \(\gamma<\delta<\tau\) and cut just before its stage. The tail is \(<\delta\)-closed in the intermediate extension: each later iterand has this closure by induction, and a union of fewer than \(\delta\) supports is Easton. When writing this as a quotient of the ground iteration, supports of a new short sequence of tail conditions can be covered in the ground by taking the union of their possible supports over the head forcing, which has size at most \(\delta\). At every ground inaccessible \(\eta>\delta\), this is a union of fewer than \(\eta\) sets bounded in \(\eta\); no tail coordinate is below \(\delta\). The usual coordinate recursion for lower bounds therefore applies. Equivalently, one can use the Easton-support tail presentation in the intermediate extension. If the inaccessible stages are bounded below \(\tau\), the entire nontrivial head has size \(<\tau\), and no tail argument is needed. In either case a given sequence of length \(\gamma<\tau\) of ordinals, or power set of a cardinal \(\gamma<\tau\), is determined by a head of size \(<\tau\). Such a head preserves inaccessibility of \(\tau\); the tail adds no relevant sequences. In particular \(\tau\) remains regular strong limit. This establishes the inductive assertion used for later iterands. The forcing at \(\tau\) itself is \(<\tau\)-closed and preserves its inaccessibility.
* At a ground Mahlo \(\tau\), the direct-limit iteration \(\mathbb P_\tau\) is \(\tau\)-cc. For an alleged antichain \((p_i:i<\tau)\), press down on the stationary set of inaccessible \(i<\tau\) using the boundedness of \(p_i\restriction i\). On a stationary subset these initial restrictions are all one fixed condition (the relevant earlier iteration has size \(<\tau\)). Choose two indices \(i<i'\) in this subset with \(i'\) above the support of \(p_i\). Their union has a common extension, a contradiction.
* If two ground universes agree about \(V_\tau\), for a common inaccessible \(\tau\), they compute the same nice-name \(\mathbb P_\tau\) and agree about \(V_\tau\) after using the same \(\mathbb P_\tau\)-generic filter over the larger. Indeed, all stages below \(\tau\) are computed by the rank-local recursion described above. For each rank bound below \(\tau\), factor at an inaccessible stage sufficiently high below \(\tau\), or use the bounded nontrivial head if there is no such stage. The head has size \(<\tau\) and all needed names for the bounded ranks can be taken in \(V_\tau\); this follows by the usual induction on the name rank using regular strong limit of \(\tau\). The closed tail adds no sets of the bounded ranks, since its closure starts above their sizes in the head extension. The same observation applies to a common initial subiteration of size \(<\tau\).

The first and fourth assertions also follow by the standard local computation of an Easton-support iteration; these arguments use inaccessibility, not Mahlo-ness, of the target. The application of the chain condition in the third assertion will be only at the measurable \(\kappa\). Its regular successors are consequently preserved through the initial iteration and the \(\kappa\)-stage Cohen forcing.

## 3. The initial lift and the ambient generic

Let \(G_\kappa*g\) be \(V\)-generic for \(\mathbb P_{\kappa+1}\), and put
\[
 V_a=V[G_\kappa],\quad V_b=V[G_\kappa][g],\quad
 \mu=(\kappa^{++})^V.
\]
By §2, \(\kappa\) remains inaccessible and the two successors \(\kappa^+\) and \(\mu\) are unchanged. In \(V_a\) the \(\kappa\)-stage is
\(\operatorname{Fn}_{<\kappa}(\mu\times\kappa,\kappa)\), with total generic function \(g:\mu\times\kappa\to\kappa\).

Since \(V_\lambda\subseteq N\), the target \(j(\mathbb P_\kappa)=\mathbb P_\lambda^N\) is the same iteration computed in \(V\) using the rank-local presentation, and its initial segment through \(\kappa\) is the above \(\mathbb P_{\kappa+1}\). In particular the same generic through \(\kappa\) works in both models. Force over \(V_b\) with its remaining tail to \(\lambda\), using generic \(H\), and write
\[
 G_\lambda=G_\kappa*g*H,\qquad V_c=V[G_\lambda],\qquad N_1=N[G_\lambda].
\]
There are unboundedly many inaccessible stages below \(\lambda\): \(N\) thinks \(\lambda\) is measurable and we have rank agreement below \(\lambda\). If \(\delta\) is the first inaccessible stage above \(\kappa\), then the tail is \(<\delta\)-closed by §2, and \(\delta>\mu\). In fact the head through \(\kappa\) has size \(<\delta\), since \(\delta\) is inaccessible. Thus the extension from \(V_b\) to \(V_c\) adds no sequences of ordinals of length at most \(\kappa^+\). Further,
\[
 \lambda\text{ remains inaccessible in }V_c,\qquad
 V_\lambda^{V_c}=V_\lambda^{N_1}
\tag{3}
\]
by the preservation and locality facts.

The initial generic \(G_\kappa\) consists of conditions in \(V_\kappa\), hence is pointwise fixed by \(j\), and belongs to the \(\mathbb P_\lambda\)-generic filter. The lifting lemma therefore gives
\[
 j_0:V_a\longrightarrow N_1,\qquad j_0(\kappa)=\lambda,\quad j_0(\mu)=j(\mu).
\tag{4}
\]
Every element of \(N_1\) still has the form \(j_0(f)(a)\) with \(f:[\kappa]^n\to V_a\), \(a\in[\lambda]^n\). To see this, represent a \(\mathbb P_\lambda\)-name in \(N\) by (1) and evaluate the ground representative's \(\mathbb P_\kappa\)-names using \(G_\kappa\). The representative can first be modified on a set null for the seed's derived ultrafilter so that all of its values really are names.

Also
\[
({}^{\kappa}N_1)^{V_c}\subseteq N_1.
\tag{5}
\]
Indeed \(N^\kappa\subseteq N\) in \(V\) by §2. Initial forcing \(\mathbb P_{\kappa+1}\) is \(\kappa^+\)-cc in \(V\) (the first piece is \(\kappa\)-cc and the last is forced \(\kappa^+\)-cc), and is common to \(V,N\). It preserves \(\kappa\)-sequence closure of \(N\) in the two extensions. This standard closure fact follows by choosing names for the sequence's entries from the smaller model: the chain condition allows these choices to be covered by at most \(\kappa\) ground names per entry, and the deciding antichains, their names and associated conditions are then a ground \(\kappa\)-sequence in \(N\). Reconstruction and evaluation take place in the smaller extension. For clarity in the covering step, bound the ranks of the chosen names, enumerate the resulting ground set of smaller-model names by ordinals, and use the chain condition to bound all possibilities for each index to at most \(\kappa\) entries. The resulting antichains and all name choices belong to \(N\) by its original closure. Now the tail from \(V_b\) to \(V_c\) adds no \(\kappa\)-sequences of ordinals and consequently none of old sets (well-order any ground range bound). A \(\kappa\)-sequence of members of \(N_1\) can be represented by a \(\kappa\)-sequence of tail names in \(N[G_\kappa][g]\). Such a sequence of names belongs to \(V_b\), hence by closure to \(N[G_\kappa][g]\), and evaluating it gives (5).

The remaining target forcing to lift through \(g\) is
\[
 \mathbb D=\operatorname{Fn}_{<\lambda}(j(\mu)\times\lambda,\lambda)^{N_1}.
\]
We use a larger forcing instead, namely
\[
 \mathbb D^{\rm full}=
  \operatorname{Fn}_{<\lambda}(j(\mu)\times\lambda,\lambda)^{V_c}.
\]
Every condition of \(\mathbb D\) is one of the full forcing, with the same compatibility relation. The inclusion is a regular suborder with respect to every maximal antichain of \(\mathbb D\) in \(N_1\). In fact, let such an antichain \(A\) be given. Since \(\lambda\) is inaccessible also in \(N_1\), the generalized delta-system lemma bounds its \(N_1\)-size by \(\lambda\). The union \(S\) of the domains of all its members likewise has \(N_1\)-size at most \(\lambda\). Choose a bijection \(b:\zeta\to S\) in \(N_1\) with \(\zeta\le\lambda\). If \(p\in\mathbb D^{\rm full}\), the domain and range of the pullback of \(p\restriction S\) along \(b\) are bounded in \(\lambda\), since \(p\) has size \(<\lambda\) and \(\lambda\) is ambient regular. This partial function has rank \(<\lambda\) and is in \(N_1\) by (3). Pushing forward by \(b\) gives \(p\restriction S\in\mathbb D\). Its domain has \(N_1\)-size \(<\lambda\) since its ordinal code is bounded in \(\lambda\). Some member of \(A\) is compatible with it in \(\mathbb D\), hence with \(p\) in the full forcing.

Force over \(V_c\) with \(\mathbb D^{\rm full}\), obtaining its total generic function \(h:j(\mu)\times\lambda\to\lambda\). Thus \(h\) induces an \(N_1\)-generic for \(\mathbb D\). This forcing is \(<\lambda\)-closed in \(V_c\). Finally force with the Levy collapse given by partial functions \(\mu\to\lambda\) of size \(<\mu\), obtaining a surjection \(\langle v_\eta:\eta<\mu\rangle\) onto \(\lambda\). Let \(W\) denote the final ambient extension. The cardinal \(\mu=\kappa^{++}\) is still regular immediately before and after this collapse; the forcing is \(<\mu\)-closed. Thus all three auxiliary forcings after \(V_b\) add no sequences of ordinals of length at most \(\kappa^+\). In particular they add no \(\kappa\)-sequences of sets from any earlier universe, and (5) remains true with \(V_c\) replaced by \(W\). They preserve the power sets of \(\kappa,\kappa^+\), which in \(V_b\) have size \(<\lambda\) by inaccessibility. The \(\kappa\)-stage added \(\mu\) distinct subsets of \(\kappa\) (or equivalently \(\mu\) distinct \(\kappa\)-valued functions on \(\kappa\)). After the collapse their power-set sizes in \(W\) are consequently
\[
2^\kappa=2^{\kappa^+}=\mu.
\tag{6}
\]

## 4. Surgery and the normal factor

Modify the total function \(h\) in \(W\) only at the designated rows of its image columns:
\[
\begin{split}
 h^*(j(\eta),\nu)&=g(\eta,\nu) \quad(\eta<\mu,\ \nu<\kappa),\\
 h^*(j(\eta),\kappa)&=v_\eta \quad(\eta<\mu).
\end{split}
\tag{7}
\]
Elsewhere let \(h^*=h\). We verify that it still induces an \(N_1\)-generic for \(\mathbb D\).

For a maximal antichain \(A\in N_1\), let \(S\) again be the union of domains of its members and let \(T\subseteq j(\mu)\) be the projection of \(S\) to its first coordinate. Then \(T\in N_1\), \(|T|^{N_1}\le\lambda=j_0(\kappa)\). By the representation after (4), \(T=j_0(F)(a)\) for \(F\in V_a\) of finite-arity domain over \(\kappa\). We may assume \(F(x)\subseteq\mu\) and \(|F(x)|\le\kappa\) everywhere: modify the other values to the empty set; the value at the seed remains \(T\), by elementarity and its displayed size bound. Set \(X=\bigcup_x F(x)\in V_a\), so \(|X|\le\kappa\). Then \(T\subseteq j_0(X)\), and for \(\eta<\mu\) the implication
\(j(\eta)\in T\Rightarrow\eta\in X\)
follows from elementarity. Hence
\[
 |T\cap j''\mu|\le\kappa.
\tag{8}
\]
This uses only the finite-seed representation of the extender lift, not membership of \(j''\mu\) in the target.

By (8), at most \(\kappa\) points of \(S\) are subject to modification (7). Their coordinates and the old and new values form a set that is coded by a \(\kappa\)-sequence of ordinals in \(W\). By (5) and preservation of short sequences, this modification data belongs to \(N_1\). Within \(N_1\), at each of these points use the transposition of the two specified values in \(\lambda\) (identity if equal), and elsewhere the identity. The pointwise action on partial functions defines an automorphism \(\pi\in N_1\) of \(\mathbb D\). The transformed \(h\) meets \(A\) because \(\pi\) is an internal automorphism and \(h\) is \(N_1\)-generic. On \(S\) its values coincide with \(h^*\). Hence \(h^*\) meets \(A\). This holds for every \(N_1\)-maximal antichain, which proves that
\[
 H^*=\{p\in\mathbb D:p\subseteq h^*\}
\]
is a filter generic over \(N_1\). Filterhood itself follows directly from finite compatibility and unions of two \(N_1\)-conditions.

For every condition of the original \(\kappa\)-stage generic, its image under \(j_0\) is obtained by applying \(j_0\) pointwise to its entries, since the condition has size \(<\kappa\). Its row and values are fixed, and its column indices are mapped by \(j\). The first line of (7) thus ensures \(j_0''g\subseteq H^*\) in the sense of the associated generic filter. We obtain a second lift
\[
 j^*:V_b\longrightarrow N_1[H^*],\qquad j^*(\kappa)=\lambda.
\tag{9}
\]
In \(V_b\), write \(f_\eta:\kappa\to\kappa\) for the \(\eta\)-th generic column. By (7),
\[
 j^*(f_\eta)(\kappa)=v_\eta\qquad(\eta<\mu).
\tag{10}
\]

In \(W\) derive \(U=\{Y\in\mathcal P(\kappa)^{V_b}:\kappa\in j^*(Y)\}\). The embedding is a lift of a set-extender embedding, so the derived measure is a set of \(W\). For now let \(M_b\) be the transitive ultrapower of \(V_b\) by \(U\), computed externally in \(W\), with ultrapower map \(i_b\). It is well-founded by its factor into the transitive target of (9). Normality makes the identity-function seed equal to \(\kappa\), and the factor
\[
 k:M_b\longrightarrow N_1[H^*],\qquad
 k([f]_U)=j^*(f)(\kappa)
\]
satisfies \(k\circ i_b=j^*\). By (10) every ordinal below \(\lambda\) is in its range. Induction on ordinals shows that \(k\) fixes each of those ordinals (an elementary map is order preserving and never decreases ordinals); also \(k(i_b(\kappa))=\lambda\), so \(i_b(\kappa)=\lambda\) and \(k(\lambda)=\lambda\). Since \(\lambda=i_b(\kappa)\) is inaccessible in \(M_b\), \(k\) is the identity on each rank \(<\lambda\) and its two models agree on these ranks. Indeed for each \(\gamma<\lambda\), \(V_\gamma^{M_b}\) has \(M_b\)-size \(<\lambda\). Enumerate it in \(M_b\) by an ordinal \(<\lambda\); the image enumeration is indexed by the same ordinal. Induction on rank now proves that its range is pointwise unchanged and equals \(V_\gamma^{N_1[H^*]}\). In particular
\[
 i_b(\kappa)=\lambda,\qquad
 V_\lambda^{M_b}=V_\lambda^{N_1[H^*]}.
\tag{11}
\]

## 5. Passing to the actual final ultrapower

The auxiliary forcings add no subsets of \(\kappa\), so \(U\) is an ultrafilter on the full \(\mathcal P(\kappa)^W\). They add no sequences of length \(\kappa\) of elements of the old set \(\mathcal P(\kappa)^{V_b}\). For every \(<\kappa\)- or \(\kappa\)-sequence used to check completeness or normality, the sequence is already in \(V_b\). Since the measure derived in (9) obeys the completeness and diagonal-intersection properties for such sequences there, it is a normal measure in \(W\). This does not assert that \(U\) itself belonged to \(V_b\).

The transitive collapse of the old-functions ultrapower of \(V_b\) embeds by inclusion into the transitive collapse of the full ultrapower of \(W\), and this inclusion is literally the identity on the old transitive model. Here is the needed closure argument. The equivalence and membership relations between old representatives are the same, since they use the same \(U\). If a new representative \(t:\kappa\to W\) belongs in the full quotient to the class of an old representative \(f:\kappa\to V_b\), then
\[
 B=\{\xi<\kappa:t(\xi)\in f(\xi)\}\in U.
\]
In particular \(B\in V_b\). Replace \(t\) outside \(B\) by the empty set. Its range now belongs pointwise to the old set \(\bigcup_{\xi<\kappa} f(\xi)\cup\{\varnothing\}\). No new \(\kappa\)-sequence from that old set was added, by a ground well-ordering of it, so the modified representative belongs to \(V_b\); it has the same quotient class. Thus the old quotient is predecessor-closed in the full well-founded quotient. Uniqueness of the transitive collapse proves the assertion. In particular the constant-\(\kappa\) representative has the same value in both, so
\[
 M_b\subseteq\operatorname{Ult}(W,U),\qquad
 j_U^W(\kappa)=i_b(\kappa)=\lambda .
\tag{12}
\]

Finally any \(s:\kappa^+\to\lambda\) in \(W\) already belongs to \(V_b\). In \(V_b\) the ordinal \(\lambda\) is inaccessible, so \(s\) has bounded rank below \(\lambda\), and (3) places it in \(N_1\subseteq N_1[H^*]\). By (11) it belongs to \(M_b\), and then by (12) to the final ultrapower. Together with (6) this proves the theorem.

## 6. Strength comparison and limits of the answer

Superstrongness with inaccessible target is a standard strengthening of superstrongness. Benhamou and Goldberg, [*The Galvin property under the ultrapower axiom*, DOI 10.4153/S0008414X2400052X, p.26](https://math.berkeley.edu/~goldberg/Papers/GalvinUnderUA.pdf#page=26), explicitly note that every subcompact cardinal is a limit of superstrong cardinals with inaccessible target. The usual subcompact witness with target \(H_{\alpha^+}\), for an inaccessible subcompact \(\alpha\), yields a superstrong extender with target \(\alpha\): restrict the embedding to the elements of \(V_{\bar\alpha+1}\) by relativizing quantifiers to rank at most \(\bar\alpha\) (each such element belongs to \(H_{\bar\alpha^+}\); the whole rank segment need not itself be an element), and derive the \((\bar\alpha,\alpha)\)-extender. Countable completeness follows from the set embedding, and its bounded-rank ultrapower calculation gives the superstrong restriction. Thus a subcompact cardinal suffices for the new upper hypothesis.

For comparison, under GCH a \(\kappa^+\)-supercompactness embedding contains the restriction of itself to \(H_{\kappa^+}\), which has size \(\kappa^+\). Applying elementarity with an arbitrary predicate on \(H_{\kappa^+}\) proves that \(\kappa\) is subcompact. The same target agrees on all subsets of \(H_{\kappa^+}\) and all the witnessing smaller embeddings, by its \(\kappa^+\)-sequence closure, so it knows that \(\kappa\) is subcompact. Reflecting this statement shows that subcompacts are unbounded below \(\kappa\). A subcompact \(\alpha<\kappa\) yields the indicated superstrong extender with target \(\alpha<\kappa\); this bounded-rank witness is already in the transitive ZFC model \(V_\kappa\) and verifies the upper hypothesis there. In this precise relative-consistency sense the upper hypothesis proved here is strictly weaker than the one used in Apter–Cummings Theorem 2.1.

The lower-bound information in their Remark 2.14 is not a precise matching theorem. In particular, this note does not replace it by a claim that bare superstrongness is necessary or sufficient, or determine whether superstrongness with an inaccessible target has the exact strength asked for.

The distinction between restricted and full closure is essential: even in \(W\) the normal ultrapower is continuous at the regular cardinal \(\kappa^+\), so \(j_U''\kappa^+\) is cofinal in \(j_U(\kappa^+)\) and cannot be an element of the ultrapower. Our closure concerns only sequences of ordinals below \(j_U(\kappa)=\lambda\).

**Prior-art status.** An initial bounded search for the paper title, Q2.12 (preprint Q2.9), superstrong normal measures, and the cited Woodin construction located the published source and the Gitik remark above, but not a detailed public proof of this precise upper bound. The source cites Woodin's related construction as personal communication ([reference 27](https://par.nsf.gov/servlets/purl/10431202#page=26)). No claim of universal novelty is made, in particular relative to the unpublished improvement already mentioned by the authors. Further exact prior-art checks are desirable before any public use.



---

# Strengthening: targets of sufficiently large cofinality

# Extension of the upper bound to superstrong targets of sufficiently large cofinality

**Scope.** This is a variant of the proof in the accompanying manuscript, *A superstrong upper bound for the restricted-closure normal-measure problem*. It replaces the assumption that the target ordinal is an inaccessible cardinal in the ambient universe by its having cofinality greater than \(\kappa^+\). It does not give a matching lower bound or solve Question 2.12's exact-strength problem. No strict consistency separation between the two superstrong hypotheses is asserted.

**Theorem.** Suppose there is a \((\kappa,\lambda)\)-superstrong extender with ultrapower \(j:V\to N\), \(j(\kappa)=\lambda\), \(V_\lambda\subseteq N\) and \(\operatorname{cf}^V(\lambda)>\kappa^+\). The ordinal \(\lambda\) need not be regular in \(V\). Then the conclusion of the accompanying theorem still holds: a set-forcing extension \(W\) preserves \(\kappa^+\) and \(\kappa^{++}\), has \(2^\kappa=2^{\kappa^+}=\kappa^{++}\), and has a normal measure \(U\) on \(\kappa\) with
\[
j_U^W(\kappa)=\lambda,\qquad ({}^{\kappa^+}\lambda)^W
       \subseteq\operatorname{Ult}(W,U).
\]

Here are the modifications, with the other steps unchanged.

## 1. Shared initial forcing and no-new-short-sequences tail

The target \(N\) regards \(\lambda\) as inaccessible, indeed measurable, and \(V_\lambda^N=V_\lambda\). Consequently \(\lambda\) is at least a strong limit cardinal in \(V\): all bounded rank computations, including enumerations of smaller power sets, agree. No assertion of ambient regularity is made. The finite-seed representation of \(N\) gives ambient \(\kappa\)-sequence closure just as before, because \(\kappa<\operatorname{cf}^V(\lambda)\) bounds the ranks of a \(\kappa\)-sequence of finite seeds.

Use the same Easton-support iteration through \(\kappa\) in \(V\), with generic \(G_\kappa*g\), and notation \(V_a,V_b,\mu=\kappa^{++}\). Its size is \(<\lambda\), and it is \(\kappa^+\)-cc, as before. Thus \(\lambda\) remains a cardinal of cofinality \(>\kappa^+\) in \(V_b\). Power sets of \(\kappa,\kappa^+\) have size \(<\lambda\), by strong limit of \(\lambda\) and the counting of names over a forcing of size \(<\lambda\).

Let \(N_b=N[G_\kappa][g]\). Even at a singular ambient target we have
\[
 V_\lambda^{V_b}=V_\lambda^{N_b}.
\tag{1}
\]
In fact the common initial forcing \(\mathbb P_{\kappa+1}\) has rank and size below \(\lambda\). Inside \(N\), where \(\lambda\) is inaccessible, use the standard rank-recursion of complete families of names for each bounded rank in its extensions. For example, start with a name for \(\varnothing\), use all subsets of the preceding name family times the forcing at successor steps, and take the union of the name families at limit steps. Each family at an ordinal \(\beta<\lambda\), and the sequence of the families up to any such \(\beta\), have rank below \(\lambda\) in \(N\). They are therefore actual sets of the common \(V_\lambda\). Their recursion is also correct in \(V\): at successor steps all subsets of the indicated set belong to \(V_\lambda\) and are the same in both universes; at limit steps the \(N\)-sequence of the earlier families agrees with the \(V\)-recursion by uniqueness. The usual induction on rank shows these families provide names for all actual sets of the respective bounded ranks in \(V_b\). Their evaluations are in \(N_b\), proving (1).

The image \(j(\mathbb P_\kappa)\) is the iteration \(\mathbb P_\lambda^N\) using bounded supports at \(\lambda\). Each proper initial segment agrees with its ambient \(V\) computation, by rank-locality below \(\lambda\); this uses the individual ground inaccessible stages below \(\lambda\), which are shared, and not the regularity of \(\lambda\) in \(V\). The complete iteration in \(N\) is their direct limit. Therefore we may use this same direct-limit poset in \(V\), and force over \(V_b\) with its quotient after the initial generic. Let \(H\) be generic, \(G_\lambda=G_\kappa*g*H\), \(V_c=V[G_\lambda]\), \(N_1=N[G_\lambda]\). The lifting and finite-seed representation of \(j_0:V_a\to N_1\) remain identical.

The quotient tail adds no ordinal sequences of length at most \(\kappa^+\). Here one must check bounded supports at the singular ambient limit rather than blindly invoke full tail closure. It has a dense quotient presentation closed under descending sequences of these lengths, by the ordinary coordinate lower-bound recursion with the following support check. A sequence of at most \(\kappa^+\) quotient conditions has a name over the head \(\mathbb P_{\kappa+1}\). Each entry, represented by a ground condition in the original iteration, has at most \(\kappa\) possible ground representatives by the head's \(\kappa^+\)-chain condition. Taking the union of their supports yields the requisite ground support cover. There are at most \(\kappa^+\) supports in this union. Each is bounded in \(\lambda\), and because \(\operatorname{cf}^{V}(\lambda)>\kappa^+\), the union is still bounded in \(\lambda\). At each ground inaccessible \(\gamma>\kappa\) the union of that many bounded subsets of \(\gamma\) is bounded in \(\gamma\), since the first nontrivial tail stage is an inaccessible \(\delta>\kappa^{++}\). Hence the support cover is allowed. At every coordinate of this cover the iterand is forced \(<\gamma\)-closed, \(\gamma>\kappa^+\); in the intermediate quotient recursion a lower bound is chosen by a name at that coordinate. The fixed allowed ground support cover permits these names to be assembled into a quotient condition. This is the usual factoring argument for Easton-support iterations and does not require closure of all longer sequences at \(\lambda\). It gives the stated distributivity, preserves \(\kappa^+,\mu\), and preserves the inequality \(\operatorname{cf}^{V_c}(\lambda)>\kappa^+\).

As in the original manuscript, \(({}^\kappa N_1)^{V_c}\subseteq N_1\). For the head, use the chain condition and closure of \(N\), and for the quotient tail use the fact that no \(\kappa\)-sequences of old names are new. The model \(N_1\) still computes \(\lambda\) as inaccessible: perform the usual iteration preservation proof within \(N\), where this target is inaccessible.

## 2. Restricted short-sequence agreement after the tail

Although full ambient rank agreement after the tail is unnecessary, we have
\[
 \text{if }\xi\le\kappa^+,\quad
 (x_i:i<\xi)\in V_c,\quad x_i\in V_\lambda^{N_1},
 \text{ then }(x_i:i<\xi)\in N_1.
\tag{2}
\]
To prove this, work first internally in \(N\). At its inaccessible \(\lambda\), the progressive-closure and bounded-rank name facts of the original proof show that each \(x\in V_\lambda^{N_1}\) has a \(\mathbb P_\lambda^N\)-name in \(V_\lambda^N\): for its rank bound pass to a sufficiently high proper initial segment, with a tail adding no sets of that rank, and use a bounded-rank name there. View that name as a name for the full iteration.

In \(V_c\), choose such names \(\tau_i\in V_\lambda^N\) for the given \(x_i\)'s. Since the tail adds no sequences of ordinals of length \(\xi\), it adds no such sequence from the fixed old set \(V_\lambda^N\) (use a ground well-ordering). Thus \((\tau_i:i<\xi)\in V_b\). The ranks of these names are bounded in \(\lambda\), since \(\operatorname{cf}^{V_b}(\lambda)>\kappa^+\). The whole sequence is an element of \(V_\lambda^{V_b}\), which by (1) equals \(V_\lambda^{N_b}\). Evaluating it by \(G_\lambda\) inside \(N_1\) gives (2).

## 3. A locally constrained ambient forcing

The top target Cohen forcing is still
\[
 \mathbb D=\operatorname{Fn}_{<\lambda}(j(\mu)\times\lambda,\lambda)^{N_1}.
\]
We no longer use ordinary full ambient Cohen forcing, since pullbacks of arbitrary ambient domains may fail to be bounded in a singular \(\lambda\). Instead, in \(V_c\) let \(Z=j(\mu)\times\lambda\) and define
\[
\mathbb D^\dagger=
\{p:\ p\text{ is a partial function }Z\to\lambda,\quad
 \forall S\in N_1\,[S\subseteq Z,\ |S|^{N_1}\le\lambda
              \ \Rightarrow\ p\restriction S\in\mathbb D]\},
\tag{3}
\]
ordered by extension. No separate ambient bound on the size of \(\operatorname{dom}(p)\) is imposed. This is a set poset: the relevant sets \(S\) are a subset of \(\mathcal P(Z)^{V_c}\), and the target \(N_1\) and its set \(\mathbb D\) are definable from the extender and its generic objects. Every \(\mathbb D\)-condition is included.

**Closure.** Suppose \((p_i:i<\xi)\) is a descending sequence in \(\mathbb D^\dagger\) with \(\xi<\mu\), where \(\mu=\kappa^{++}\) is regular in \(V_c\). Its length need not be an initial ordinal or be \(\le\kappa^+\) as an ordinal; it has ambient cardinality at most \(\kappa^+\). Fix any \(S\in N_1\) with \(S\subseteq Z\) and internal size at most \(\lambda\), and a bijection \(b:\zeta\to S\) in \(N_1\) with \(\zeta\le\lambda\). For each \(i<\xi\), the code in \(N_1\) for \(p_i\restriction S\) pulled back by \(b\) is a partial function on \(\zeta\) with domain and range bounded in \(\lambda\), since \(N_1\) regards \(\lambda\) as regular and the condition as having size \(<\lambda\). It therefore belongs to \(V_\lambda^{N_1}\). Reindex the codes by an ambient ordinal \(\le\kappa^+\) using a surjection onto the index set \(\xi\), and apply (2). This produces in \(N_1\) a short sequence whose range is exactly the family of codes (the order of the reindexing is irrelevant). Its union inside \(N_1\) has size \(<\lambda\), and is a function because the original conditions are compatible. Pushing by \(b\) shows
\((\bigcup_{i<\xi}p_i)\restriction S\in\mathbb D\).
This works for every \(S\) in (3); thus the full union is a \(\mathbb D^\dagger\)-condition. Consequently \(\mathbb D^\dagger\) is \(<\mu\)-closed in the ambient universe.

**Genericity.** Each \(N_1\)-maximal antichain \(A\) in \(\mathbb D\) has \(N_1\)-size at most \(\lambda\), and its domain union \(S\) has internal size at most \(\lambda\). For \(p\in\mathbb D^\dagger\) some \(a\in A\) is compatible with \(p\restriction S\in\mathbb D\). They are compatible also with full \(p\). Moreover \(p\cup a\) belongs to \(\mathbb D^\dagger\), since its restriction to any relevant \(S'\) is the compatible union of two \(\mathbb D\)-conditions in \(N_1\). Thus \(A\) is predense in \(\mathbb D^\dagger\). For every point of \(Z\) a one-point function belongs to \(\mathbb D\), and the same union argument ensures the dense set of \(\mathbb D^\dagger\)-conditions deciding that point. Forcing over \(V_c\) with \(\mathbb D^\dagger\) therefore yields a total function \(h:Z\to\lambda\) inducing an \(N_1\)-generic for \(\mathbb D\).

This replacement forcing, like full Cohen forcing in the original proof, adds no \(\kappa^+\)-sequences of ordinals.

## 4. The remaining steps

Collapse \(\lambda\) to cardinality \(\mu\) by the same \(<\mu\)-closed collapse, or use an existing enumeration if it already has this size. The final universe \(W\) has acquired no new ordinal sequences of length at most \(\kappa^+\) over \(V_b\), and has the required continuum equalities. The \(\kappa\)-sequence closure of \(N_1\) persists into \(W\). Apply the identical local-antichain surgery argument: for any \(N_1\)-antichain its support projection intersects \(j''\mu\) in at most \(\kappa\) columns by the finite-seed representation, and the modification data on those columns belongs to \(N_1\). The local transpositions yield the generic \(h^*\), and the coding at row \(\kappa\) puts all ordinals \(<\lambda\) in the range of the factor of the lifted embedding. Hence the same proof yields a normal measure \(U\) in \(W\) with the old-functions ultrapower \(M_b\) satisfying
\[
i_b(\kappa)=\lambda,\qquad
V_\lambda^{M_b}=V_\lambda^{N_1[H^*]},\qquad
M_b\subseteq\operatorname{Ult}(W,U),\qquad
j_U^W(\kappa)=\lambda .
\]
No step of the surgery or the passage to the actual final ultrapower uses regularity of \(\lambda\) in \(V\); the internal target regards it as inaccessible.

Lastly any \(s:\kappa^+\to\lambda\) in \(W\) is already in \(V_b\), and there has bounded rank below \(\lambda\) because \(\operatorname{cf}^{V_b}(\lambda)>\kappa^+\). By (1) it is in \(N_b\subseteq N_1[H^*]\), hence in \(M_b\) and the final ultrapower as required. This proves the extended theorem.

