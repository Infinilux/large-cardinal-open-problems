# A ZFC version of Lücke–Poveda's exacting-cardinal successor theorem

**Source question.** Philipp Lücke and Alejandro Poveda, *The effects of forcing on exacting and ultraexacting cardinals*, [arXiv:2609.32338v1, Question 9, printed p.46](https://arxiv.org/pdf/2609.32338v1#page=46), asks whether their Theorem 1.9 can be obtained with a model of ZFC in place of ZF. Theorem 1.9, under I2, gives a transitive model of ZF with an exacting cardinal \(\lambda\) whose successor is extendible in \(\mathrm{HOD}_x\) for every \(x\subseteq\lambda\). Their precise construction is Theorem 6.6, printed pp.42–44. The question notes the difficulty of replacing supercompact Prikry forcing by extender-based Prikry forcing without losing the fixed-point argument. We answer the question affirmatively without this replacement.

**Theorem.** If there is an I2-embedding, then there is a transitive set model \(W\) of ZFC with a cardinal \(\lambda\) such that \(\lambda\) is exacting in \(W\) and

\[
   W\models\text{``for every }x\subseteq\lambda,\;\lambda^+\text{ is extendible in }\mathrm{HOD}_x\text{''}.
\]

In particular the original consistency assumption is unchanged. The new step is to first take the authors' choiceless model, and only then add a well-order of its power set of \(\lambda\) by an ordinal-definable, weakly homogeneous forcing that adds no \(\lambda\)-sequences to that model. The source's own preservation lemma preserves exactingness; a sandwich argument using its original continuum coding and bounded subextensions preserves the stronger simultaneous HOD conclusion. We do not claim that the original I2-embedding lifts through this last forcing, nor is such a lift required.

## 1. Source inputs and their exact scope

Use the construction in Lücke–Poveda Theorem 6.6. As in the source's deduction of Theorem 1.9, the ground can be prepared by their cited GCH/continuum-coding preservation of I2 (Lemma 2.6 and Friedman, Theorem 2), so start with an I2-embedding and assume CCA holds in \(V_\lambda\) at its first nontrivial fixed point. We use their original supercompact Prikry forcing and its projections, not a new extender-based forcing.

Write \(\bar M=(M_\omega)_{j_{0,\omega}(\lambda)}\) for their ZFC ground of the symmetric construction, \(\mu=j_{0,\omega}(\mu_0)\) for the image of the chosen internal extendible cardinal (called \(j_{0,\omega}(\mu)\) in the source), and \(\bar\lambda=j_{0,\omega}(\lambda)\) for the height of \(\bar M\). The notation \(\mu\) below always means this image, not the original \(\mu_0\). Their full Prikry extension is the transitive set model of ZFC

\[
    K=\bar M[\vec x],
\]

with the same ordinal height as \(\bar M\). For \(\alpha\in\mathcal R\) (the \(\bar M\)-regular cardinals in \([\lambda,\mu)\)), let \(K_\alpha=\bar M[\vec x_\alpha]\) be the projected supercompact Prikry extensions. The symmetric/constructible model in the source is

\[
   N=\bar M(A),\qquad A=\bigcup_{\alpha\in\mathcal R}\mathcal P(\lambda)^{K_\alpha}.
\]

Here \(\bar M(A)\) means the smallest transitive ZF model with the same ordinals containing \(\bar M\) and having \(A\) as an element. The source's four claims, using Kafkoulis's results, and its final sandwich proof establish the following facts (we list all that are used):

1. \(\bar M\subseteq N\subseteq K\); \(N\models\mathrm{ZF}+\mathrm{DC}_{<\lambda}\); \(\lambda\) is a strong limit cardinal of countable cofinality in \(N\), and \(\mu=(\lambda^+)^N\). Every set of ordinals of \(N\) belongs to some \(K_\alpha\).
2. \(\lambda\) is exacting in \(N\). The original proof already supplies \(V_\lambda\in\bar M\) with the correct rank in \(N\); moreover \(\lambda=j_{0,\omega}(\kappa)\) is inaccessible in \(\bar M\) by elementarity. Consequently \(\bar M\) contains a bijection from \(\lambda\) onto this \(V_\lambda\), and the bijection belongs to \(N\). This uses the actual full rank inclusion, not merely some well-order of unknown length.
3. \(\mu\) is extendible in \(\bar M\). Each \(K_\alpha\) is a set forcing extension by projected supercompact Prikry forcing of \(\bar M\)-size less than \(\mu\). For example the domain \(\mathcal P_\lambda(\alpha)^{\bar M}\) and its power set have cardinality below \(\mu\) since \(\mu\) is inaccessible in \(\bar M\) and \(\alpha<\mu\); the forcing consists of a finite stem and a measure-one set from this power set. In particular \(\mu\) is regular in every \(K_\alpha\).
4. For each \(x\in\mathcal P(\lambda)^N\), the source proves that some \(\alpha\in\mathcal R\) satisfies

   \[
      \bar M\subseteq\mathrm{HOD}_x^N\subseteq K_\alpha .       \tag{1}
   \]

5. The source explicitly uses that every set of ordinals in \(\bar M\) is coded into the continuum-function pattern cofinally often below the common model height \(\bar\lambda\): this is the transferred CCA assumption, as used in the last claim of Theorem 6.6 to establish \(\bar M\subseteq\mathrm{HOD}^N\).
6. The source's Proposition 2.18(1) (printed p.18) says in ZF that an ordinal-definable weakly homogeneous poset adding no subsets to \(V_\lambda\) preserves exactingness of \(\lambda\).

These are results of Lücke–Poveda's existing paper, not claims of new construction of the symmetric model. First observe that \(A=\mathcal P(\lambda)^N\): transitivity gives one inclusion from \(A\in N\), and the bounded-projection assertion for sets of ordinals gives the converse.

There is one further immediate consequence of the bounded-projection assertion that is important for the new forcing. **\(\mu\) is regular in \(N\).** Indeed any cofinal map \(r:\beta\to\mu\) in \(N\) from an ordinal \(\beta<\mu\) has a canonical set-of-ordinals code, hence belongs to some \(K_\alpha\). There it would contradict the regularity of \(\mu\) just proved. This argument does not assume that successor cardinals are regular in arbitrary models of ZF.

## 2. Restoring choice with no new \(\lambda\)-sequences

Work first internally to \(N\). Define the poset

\[
   \mathbb Q=\bigcup_{\beta<\mu}{}^\beta A
\]

ordered by end extension (a longer function is stronger). Conditions are arbitrary functions into \(A\) of ordinal length less than \(\mu\), with repetitions allowed. The top condition is the empty function. This is a set in \(N\), definable from the ordinal \(\lambda\) alone, since \(A=\mathcal P(\lambda)^N\) and \(\mu=(\lambda^+)^N\). It is the indicated **fixed poset of \(N\)** throughout; no assertion is made that a larger model has the same collection of functions or that it regards this poset as closed.

Because \(N\) sees \(\mu\) regular, every descending sequence of conditions of length \(<\mu\) that belongs to \(N\) has a lower bound in \(N\): its union is a function of length the supremum of those domain ordinals, still less than \(\mu\). Thus \(N\models\mathbb Q\text{ is }<\mu\text{-closed}\).

Here closure implies the required distributivity even without full Choice. The source gives \(\mathrm{DC}_{<\lambda}\) and \(\operatorname{cf}(\lambda)=\omega\) in \(N\). At a singular cardinal, DC of all smaller lengths implies DC at the singular length (see Jech, *The Axiom of Choice*, Ch.8, §1, or the following direct block argument). Fix in \(N\) an increasing sequence of cardinals \(\lambda_n<\lambda\) cofinal in \(\lambda\). To decide a \(\mathbb Q\)-name for a sequence of ordinals of length \(\lambda\), start below any prescribed condition. For each \(n\), from any current condition use \(\mathrm{DC}_{\lambda_n}\) to build a descending chain of length \(\lambda_n\) deciding all coordinates below \(\lambda_n\), using closure to obtain a bound along the way and at the end of the block. Such a block extension exists from every current condition. Apply ordinary DC to choose the successive block extensions, then take their common lower bound by closure. This single condition decides the whole sequence. The same argument with padding treats shorter sequences. This is a density argument entirely in \(N\), so **\(\mathbb Q\) adds no ordinal sequences of length at most \(\lambda\) over \(N\)**. The proof uses the forcing theorem in ZF and dependent choice only at lengths promised by the source; it does not invoke the maximum principle as an AC principle.

The bijection in item 2 implies no new subsets of \(V_\lambda^N\). Indeed every such subset is coded by a subset of \(\lambda\), whose characteristic function has length \(\lambda\). Inductively there are no new sets of rank at most \(\lambda\): each next-rank candidate up to \(\lambda\) would be a subset of an old bounded rank and hence of the old \(V_\lambda\); limit ranks are unions. Consequently

\[
   V_{\lambda+1}^{N[H]}=V_{\lambda+1}^{N},\qquad
   \mathcal P(\lambda)^{N[H]}=A.                               \tag{2}
\]

Likewise \(\lambda\) and \(\mu\) remain cardinals: any collapse of either to a smaller ordinal would give a new ordinal sequence of length at most \(\lambda\) (for a domain \(\beta<\mu=\lambda^+\) use its already existing well-orderable size at most \(\lambda\) in \(N\)). There are no new intervening cardinals created by forcing. Thus \(\mu=(\lambda^+)^{N[H]}\).

The poset is weakly homogeneous in \(N\). Given two conditions \(p,q\), for each coordinate of their common domain use the permutation of \(A\) exchanging their two displayed values (identity if equal), and use identity permutations on all remaining coordinates. These coordinate permutations are defined by the set parameters \(p,q\); no choice of a well-order of \(A\) is needed. Coordinatewise application is an automorphism of \(\mathbb Q\) which makes the image of \(p\) compatible with \(q\). With (2), item 6 now implies that \(\lambda\) remains exacting in \(N[H]\).

For every \(a\in A\) the set of conditions that have \(a\) in their range is dense, because one can append \(a\); and conditions of length above any prescribed \(\beta<\mu\) are dense (pad with a fixed element of \(A\)). Thus for \(N\)-generic \(H\), the function \(h=\bigcup H\) is a surjection \(\mu\twoheadrightarrow A\). Taking the least preimage well-orders \(A\) in \(N[H]\).

## 3. Why the resulting model is ZFC

We record an explicit verification, rather than assuming that well-ordering \(A\) suffices for every choiceless model. Recall that here \(N=\bar M(A)\). The generic surjection \(h:\mu\to A\subseteq\mathcal P(\lambda)\) has a canonical set-of-ordinals code \(b\), coding its membership matrix on \(\mu\times\lambda\) (use a fixed ordinal pairing; repetitions cause no difficulty). It is interdefinable with \(h\) from ordinal parameters.

For the model construction choose \(H\) generic for the **fixed** set poset \(\mathbb Q\in K\) over \(K\), for example by forcing with it in the ambient universe. Density for this same set and order is bounded absolute, so it is also generic over \(N\). Then \(K[H]\) is a set-forcing extension of the ZFC ground \(\bar M\), via the original full Prikry forcing and a name for this additional poset.

Consider the minimum transitive ZF model \(\bar M(b)\) containing \(\bar M\) and the set of ordinals \(b\), within this common-height outer extension. The model construction is given by the absolute bounded constructible hierarchies over \(\bar M_\zeta\cup\{b\}\) as \(\zeta<\bar\lambda\) varies (standard \(M(X)\), cf. Usuba, [arXiv:1912.10246, §2](https://arxiv.org/pdf/1912.10246)). Every transitive model of that height containing the ground and the parameter contains those levels. By the usual intermediate-model theorem **for a set-of-ordinals generator in a set-forcing extension of a ZFC ground**, \(\bar M(b)\) is itself a ZFC forcing extension of \(\bar M\). In explicit Boolean terms, let \(\mathbb B\) be the ground completion of the two-step forcing and \(\dot b\) a name for the subset of a fixed ordinal coding \(h\); take its complete subalgebra generated by the Boolean values \(\lVert\xi\in\dot b\rVert\). The generic trace on this subalgebra is recoverable from \(b\): iterate ground complements and ground-set joins to generate the subalgebra, and at a join a trace contains the join exactly when it contains one of that ground set of summands, by genericity. This recursively determines its membership decisions from those on the generating values. The trace in turn recovers \(b\). Thus the intermediate extension by this complete subalgebra is precisely the minimal model, and satisfies ZFC. This argument only treats ordinal-coded generators; it does not assert Choice in arbitrary intermediate ZF models.

The model \(\bar M(b)\) contains \(h\), hence \(A=\operatorname{ran}(h)\), hence \(N=\bar M(A)\) by the absolute minimal-model characterization. It therefore contains \(\mathbb Q\), and recovers

\[
     H=\{p\in\mathbb Q:p\subseteq h\}.                       \tag{3}
\]

For (3), in the end-extension poset each displayed initial segment is compatible with every condition of \(H\); the dense set of conditions either extending it or incompatible with it implies it belongs to the generic filter. Or, as \(h\) is the union of a filter with unbounded condition lengths, choose a longer condition of \(H\) and use upward closure of the filter. Thus \(N[H]\subseteq \bar M(b)\). Conversely \(N[H]\) is transitive ZF of the same height, contains \(\bar M\) and \(b\), and so contains \(\bar M(b)\). We have proved

\[
    N[H]=\bar M(b)\models\mathrm{ZFC}.                         \tag{4}
\]

A direct version of the same argument would well-order each \(L(\bar M_\zeta\cup\{A\})\) level in \(N[H]\) using the new well-order of \(A\) and old well-orders of the ground ranks; then use bounded name sets to well-order any interpreted set. The set-of-ordinals code argument (4) is shorter. In particular no general claim about all ZF models being forceable to AC is used.

## 4. Preserve the simultaneous HOD extendibility conclusion

Use the choice of generic over the larger model from Section 3. We do not require that closure or homogeneity of the fixed poset hold in \(K\); Section 2 applies internally to \(N\). The two extensions satisfy

\[
    \bar M\subseteq W:=N[H]\subseteq K[H].                    \tag{5}
\]

The right-hand model is a set-forcing extension of \(\bar M\): first take its original full supercompact Prikry forcing producing \(K\), then use a \(\bar M\)-name for the set poset \(\mathbb Q\in K\). As usual restrict below a condition forcing the name to be a poset, or use a trivial fallback elsewhere. The two-step iteration is a **set in \(\bar M\)**, and has some \(\bar M\)-cardinality \(\chi<\bar\lambda\), since \(\bar M\) is a model of ZFC. This is enough even though the common height \(\bar\lambda\) need not be inaccessible. No bound on the size of \(\mathbb Q\) *as computed in the choiceless model* is needed.

Forcing of size \(\chi\) over a ZFC model preserves all of its cardinals above \(\chi\), and at such cardinals preserves the continuum values: old subsets give the lower bound and nice names, coded by subsets of the product of the forcing with the cardinal, give the upper bound. Thus \(K[H]\) and \(\bar M\) agree on every continuum pattern at sufficiently high cardinals. By (4)–(5), \(W\) is a ZFC model lying between them with the same ordinals. Every ground cardinal preserved in the outer model is also a cardinal in \(W\), and every ordinal that is a non-cardinal in the ground still has its ground witness to non-cardinality in \(W\). The same power-set cardinality bounds sandwich the continuum values in \(W\). Therefore the arbitrarily high CCA codes of item 5 survive in \(W\). To be precise, choose a code wholly above \(\chi\) and use as ordinal parameter the actual starting ground cardinal of that code; the succession of higher cardinals is the same in all three models. This avoids relying on the absolute numerical index of an \(\aleph\) after the possible lower collapses. The continuum pattern recovers each ground set of ordinals, so it is ordinal-definable in \(W\). Encoding the transitive closure of any other ground set by a ground well-order and a set of ordinals yields the hereditary version. We conclude

\[
       \bar M\subseteq\mathrm{HOD}^{W}\subseteq\mathrm{HOD}_x^W
              \quad (x\in\mathcal P(\lambda)^W).               \tag{6}
\]

Second, for each such \(x\), (2) gives \(x\in A\subseteq N\). Since \(\mathbb Q\) is ordinal-definable and weakly homogeneous **in \(N\)**, the standard downward HOD lemma with the fixed ground parameter \(x\) gives

\[
           \mathrm{HOD}_x^W\subseteq\mathrm{HOD}_x^N .          \tag{7}
\]

For clarity, if a set of ordinals is definable in the extension from ordinals and \(x\), weak homogeneity decides each membership statement independently of the particular generic, and the ordinal definition of the poset makes the resulting set of ordinals definable in \(N\) from the same type of parameters via the forcing relation. For arbitrary members of \(\mathrm{HOD}_x\), apply this to a canonical ordinal-definable-from-\(x\) well-founded extensional code of the transitive closure and decode in the ground. Since \(x\) itself is a set of ordinals, the relative HOD possesses its usual definable well-order, and all such codes exist. This is the same standard homogeneity mechanism used in Proposition 2.18; it requires no homogeneity in the larger outer model.

Fix arbitrary \(x\subseteq\lambda\) in \(W\). Combine (6), (7), and source (1) to obtain some \(\alpha\in\mathcal R\) with

\[
   \bar M\subseteq\mathrm{HOD}_x^W\subseteq\mathrm{HOD}_x^N
                 \subseteq K_\alpha .                          \tag{8}
\]

The outer model in (8) is not the full \(K[H]\), where \(\mu\) could have been collapsed. It is the particular projected Prikry extension whose forcing had \(\bar M\)-size less than the extendible \(\mu\). Since \(\mathrm{HOD}_x^W\) is a ZFC inner model (all these models have the same ordinal height), the ordinary intermediate-model theorem makes it a generic extension of \(\bar M\) by a complete subalgebra of the Boolean completion of this projected forcing. The Boolean completion is still of size less than \(\mu\) in \(\bar M\) because \(\mu\) is inaccessible there. By the standard Lévy–Solovay small-forcing preservation of extendibility, \(\mu\) remains extendible in \(\mathrm{HOD}_x^W\). This holds for **every** \(x\subseteq\lambda\) of \(W\), not merely ground parameters from a smaller subclass: (2) ensures no new subsets of \(\lambda\), and (1) applies individually to each old one. As \(\mu=(\lambda^+)^W\), this is exactly the desired conclusion.

## 5. Extract the transitive model under the original assumption

The exhibited \(W\) is a transitive set model of ZFC in the ambient generic extension used to get \(H\). The statement that a countable transitive model of the theory

\[
  \mathrm{ZFC}+\text{``there exists an exacting }
  \lambda\text{ whose successor is extendible in every }
  \mathrm{HOD}_x\;(x\subseteq\lambda)\text{''}
\]

exists is a \(\Sigma^1_2\) assertion: code the countable membership structure by a real, require well-founded extensionality and satisfaction of the recursive axiom list plus the indicated first-order sentence. Exactingness has the first-order definition of the source (Definition 2.14 in ZF, equivalent in ZFC); relative HOD and extendibility in it are first-order expressible. A countable elementary submodel of the set model \(W\) gives such a real by Mostowski collapse, and Shoenfield absoluteness reflects its existence back from the ambient set-forcing extension. First use this absoluteness across the last ambient set forcing to obtain the real already in the prepared universe. If the preliminary GCH/CCA preparation is by class forcing, as in the source, its progressive set-stage factorization places that real in a bounded set stage; well-foundedness and coded satisfaction are absolute to that stage, and a second use of Shoenfield reflects existence back to the original ground (as in the source's Theorem 1.3). Thus no additional consistency assumption is introduced. This proves the theorem starting from I2, and answers Question 9. ∎

## Relationship to earlier work and scope

The sophisticated original Lücke–Poveda–Kafkoulis symmetric model and its exactingness and bounded-HOD proofs are essential input, expressly credited. We use the standard singular dependent-choice fact, the minimal \(M(X)\) construction and small-forcing preservation, not new theorems about these notions. The new application to this source model is that its bounded set-of-ordinals capture makes \(\mu\) regular there, allowing the homogeneous enumeration forcing \(A^{<\mu}\) to add Choice while preserving the full \(V_{\lambda+1}\). The high continuum coding recovers the base ground despite this forcing, and the original bounded Prikry projections still bound each relative HOD in the final ZFC model. This avoids the source's proposed obstacle involving fixed generics for extender-based Prikry forcing; it does not assert that such generics are fixed or that the original self-embedding survives. No result is claimed for Question 1, 2, 3, 5, 6, 7, or 8 of this paper.

The arXiv record checked on 30 December 2026 shows only v1 (26 September 2026), which expressly leaves Question 9 open. The exact source theorem, its Prikry projection claims, Proposition 2.18 and Question 9 have been checked in the full PDF. Bounded searches for the authors, paper title, exact Q9, ZFC exacting successor extendible in HOD, and homogeneous/closed choice-restoration variants found no matching later result. Native Hexagon Math catalog queries for the exact source identifier, paper title, exacting successor extendibility, author pair and ultraexacting each returned zero matching works. A fresh scan of repository main (tree f1aed8337051d29c7b5889a547736a054113c0d2) and backlog found no matching answer to this question. This is a candidate proof of the stated source question, not a claim of worldwide priority or of settling the more general rank-into-rank problems.

## 6. A sharp parameter cutoff in the constructed model

The construction also locates precisely the parameter-size threshold for the simultaneous HOD conclusion. In the final ZFC model \(W\), the generic enumeration of \(\mathcal P(\lambda)\) has domain \(\mu=\lambda^+\). By Cantor's theorem it follows that \(2^\lambda=\lambda^+\).

For every ordinal \(\beta<\mu\) and every \(y\subseteq\beta\) in \(W\), choose a well-order on a subset of \(\lambda\) of order type \(\beta\), marked at the points whose ranks belong to \(y\). This is possible because \(|\beta|^W\leq\lambda\). Code the relation, domain and marking by a single \(x\subseteq\lambda\). The marked order recovers \(y\) by its unique well-founded collapse, so \(y\) is definable from \(x\) and \(\mathrm{HOD}_y^W\subseteq \mathrm{HOD}_x^W\). By (6) and (8), \(\bar M\subseteq\mathrm{HOD}_y^W\subseteq K_\alpha\) for some projected Prikry extension \(K_\alpha\). The same intermediate-model and small-forcing argument proves that \(\mu\) is extendible in \(\mathrm{HOD}_y^W\). This does not appeal to downward absoluteness of extendibility between arbitrary inner models.

At the next parameter size the conclusion fails in this very model: take \(b\subseteq\mu\) coding the membership matrix of the generic enumeration \(h:\mu\to\mathcal P(\lambda)\) (use a ground ordinal pairing, with \(\mu\) as an ordinal parameter). By (4), \(W=\bar M(b)\), and by (6) every ground set is hereditarily ordinal-definable in \(W\). Since relative HOD is a transitive ZF inner model of the same height containing \(\bar M\) and \(b\), the minimal-model characterization yields \(W\subseteq\mathrm{HOD}_b^W\); the reverse inclusion is automatic. Thus \(\mathrm{HOD}_b^W=W\). As \(\mu=\lambda^+\) in the ZFC model \(W\), it is not extendible there. Hence the cutoff is sharp for this construction. These are consequences of the same candidate proof, not an additional original problem or an independent consistency-strength claim.
