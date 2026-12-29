# Chang-model generic absoluteness transfers to DC-preserving symmetric extensions

**Candidate affirmative answer to Asperó–Karagila, Question 9.2.**

Source: D. Asperó and A. Karagila, *Dependent choice, properness, and generic absoluteness*, Review of Symbolic Logic **14** (2021), 225–249, [arXiv:1806.04077, Definition 7.1, Theorem 9.1 and Question 9.2](https://arxiv.org/pdf/1806.04077#page=20), [DOI 10.1017/S1755020320000143](https://doi.org/10.1017/S1755020320000143). The original Question 9.2 asks whether Chang-model generic absoluteness over a model of ZF+DC under DC-preserving ordinary set forcing transfers to every DC-preserving symmetric extension. The preceding Theorem 9.1 gives a version under a specific strong large-cardinal hypothesis.

## Theorem

Let \(M\models\mathsf{ZF}+\mathsf{DC}\) be a transitive model, and suppose that \(C^M\equiv C^{M[F]}\) for every ordinary set-forcing extension \(M[F]\models\mathsf{ZF}+\mathsf{DC}\), where \(C\) is the ordinary (\(\omega\)-)Chang model of Definition 7.1 of the source. If \(N\models\mathsf{ZF}+\mathsf{DC}\) is a symmetric extension of \(M\), then

\[
C^M\equiv C^N.
\]

No further large-cardinal hypothesis is imposed. In particular, it is unnecessary to assume that a particular full generic extension in which \(N\) is realized satisfies DC, or that \(N\) separately has Chang-model generic absoluteness.

The proof establishes a stronger structural bridge: for every such \(N\), there is, in a further set-forcing extension of a full extension of \(M\), an ordinary DC-preserving set-forcing extension \(W\) of \(M\) which is a countably closed forcing extension of \(N\). In particular \(C^W=C^N\). The same argument works whenever the intermediate model is generated over \(M\) by a single set and satisfies DC, even if it is not presented by a specified symmetric system.

## 1. A ZF intermediate-model lemma for a set of ordinals

We give the Boolean-algebra argument explicitly, as the usual intermediate-model theorem is often stated with choice.

**Lemma.** Let \(M\models\mathsf{ZF}\), \(M[J]\) be an ordinary set-forcing extension, and \(a\subseteq\gamma\) in \(M[J]\) for an ordinal \(\gamma\). The smallest transitive inner model of ZF containing \(M\) and \(a\), denoted \(M(a)\), is an ordinary set-forcing extension of \(M\).

Pass to the ground regular-open complete Boolean algebra \(B\in M\) of the forcing, and write \(J\) also for its induced \(M\)-generic ultrafilter. Both regular-open completion and the forcing theorem are available in ZF. Choose a ground name \(\dot a\) for \(a\). By the forcing theorem we may restrict to a condition in the given generic forcing that \(\dot a\subseteq\check\gamma\). Work in \(M\) and put

\[
b_\xi=\|\check\xi\in\dot a\|_B\quad(\xi<\gamma).
\]

Define an increasing sequence of subsets of \(B\) by \(D_0=\{0,1\}\cup\{b_\xi:\xi<\gamma\}\),

\[
D_{\nu+1}=D_\nu\cup\{\neg b:b\in D_\nu\}
  \cup\{\bigvee_B X:X\subseteq D_\nu\},
\]

and unions at limit stages. All power sets and joins in this recursion are computed in \(M\). It stabilizes before the Hartogs ordinal of \(\mathcal P(B)^M\): otherwise the distinct stages would give an injection of that ordinal into the ground power set. Let \(D=D_\theta=D_{\theta+1}\) be a stable stage. Closure under complements and arbitrary ground joins makes \(D\) a complete Boolean subalgebra of \(B\) in \(M\), with the same joins for its ground subsets.

Put \(J_D=J\cap D\). It is \(M\)-generic for \(D\setminus\{0\}\). To check the possibly relevant ZF point, if \(E\subseteq D\setminus\{0\}\) is dense in \(M\), each nonzero \(b\in B\) has a nonzero projection

\[
\pi(b)=\bigwedge_B\{d\in D:b\le d\}\in D.
\]

Every nonzero \(d\in D\) with \(d\le\pi(b)\) is compatible with \(b\); if not, \(b\le\neg d\), contradicting \(0<d\le\pi(b)\le\neg d\). Taking \(d\in E\) below \(\pi(b)\), we see that \(E\) is predense in \(B\setminus\{0\}\). Its downward closure there is a dense ground set, and \(J\) meets it. Thus \(J_D\) meets \(E\), without any appeal to maximal antichains or choice.

For a ground set \(X\subseteq B\), genericity gives the exact truth rule

\[
\bigvee_BX\in J\quad\Longleftrightarrow\quad X\cap J\ne\varnothing.\tag{1}
\]

Indeed, the set of nonzero conditions that lie below \(\neg\bigvee_BX\) or below some \(x\in X\) is dense. For a given nonzero \(p\), either \(p\wedge\neg\bigvee_BX\ne0\), or, by distributivity of a meet over a complete join, \(p\wedge x\ne0\) for some \(x\in X\). Meeting this dense set proves the forward direction; the reverse follows from upward closure.

Now reconstruct \(J_D\) in **any** transitive inner model of ZF containing \(M\) and \(a\). Use the whole ground sequence \(\langle D_\nu:\nu\le\theta\rangle\) and the ground power sets \(\langle\mathcal P(D_\nu)^M:\nu<\theta\rangle\), both sets of \(M\), as parameters. The recursion starts with

\[
F_0=\{1\}\cup\{b_\xi:\xi\in a\}.
\]

At successors set

\[
F_{\nu+1}=F_\nu
  \cup\{\neg b:b\in D_\nu\setminus F_\nu\}
  \cup\{\bigvee_BX:X\in\mathcal P(D_\nu)^M,\ X\cap F_\nu\ne\varnothing\},
\]

and union at limits. An induction using (1), the ultrafilter complement rule, and the actual truth values \(b_\xi\in J\iff\xi\in a\) shows \(F_\nu=J\cap D_\nu\) at every stage. Multiple expressions for the same Boolean element cause no issue because every expression gives the actual membership in \(J\); no choice of expressions is made. In particular \(J_D=F_\theta\) belongs to the given inner model.

Conversely, \(a=\{\xi<\gamma:b_\xi\in J_D\}\) belongs to \(M[J_D]\). The ordinary forcing extension \(M[J_D]\) therefore contains \(M\) and \(a\); every transitive inner model of ZF containing them contains \(J_D\) by the recursion, and hence every evaluation of any ground \(D\)-name. This proves \(M(a)=M[J_D]\), with no choice assumption on \(M\). \(\square\)

## 2. The Chang-preserving bridge

Take a set-generic extension \(M[G]\) containing \(N\) as a symmetric submodel. The generation theorem for symmetric extensions, in ZF, gives a set \(x\in N\) such that

\[
N=M(x),
\]

the smallest transitive model of ZF containing \(M\) and \(x\). For the exact choiceless statement see Usuba, *Geology of symmetric grounds*, [Lemma 4.1](https://arxiv.org/pdf/1912.10246v3#page=9), and Karagila–Schilhan, *Intermediate models and Kinna–Wagner principles*, [Theorem 5.5](https://eprints.whiterose.ac.uk/id/eprint/229337/1/kwt.pdf#page=11), which credit Grigorieff. This invocation uses precisely the symmetric-extension hypothesis, not the generally false claim that every intermediate ZF model has a set generator.

Work in \(N\). Let \(S=\operatorname{TC}(\{x\})\), a nonempty transitive set containing \(x\), and let \(\delta=\omega_1^N\). Let \(Q\) consist of partial functions from \(\delta\) into \(S\) with countable domain **in \(N\)**, ordered by reverse inclusion. In ZF+DC, countable unions of countable sets are countable. It follows that \(Q\) is countably closed in \(N\): unions of descending countable sequences of conditions are conditions. The density of extending the domain to each \(\xi<\delta\), and the density of putting each \(s\in S\) in the range, are immediate, since every countable subset of \(\delta\) misses some point. Thus an \(N\)-generic filter for \(Q\) supplies a total surjection from \(\delta\) onto \(S\).

To place this extension in an ordinary set-forcing extension of \(M\), first force over \(M[G]\) with the **same set poset** \(Q\in N\subseteq M[G]\), obtaining a filter \(H\). This is automatically \(N\)-generic, because every dense subset in \(N\) remains a dense subset of that fixed poset in \(M[G]\). We neither enlarge \(Q\) by taking the countable partial functions of the outer model, nor require \(Q\) to remain countably closed in that model. Write

\[
f=\bigcup H:\delta\twoheadrightarrow S.
\]

The extension \(M[G][H]\) is itself an ordinary set-forcing extension of \(M\) by the standard two-step iteration using a ground name for the fixed poset \(Q\), restricting to a condition that forces it to be a poset, if necessary. This works in ZF using bounded-rank representatives of second-stage names; one does not require the maximum principle for arbitrary classes of names. The original source explicitly discusses ordinary two-step iteration names without choice after Theorem 4.7.

As \(Q\) is countably closed **in \(N\)**, its extension \(W=N[H]\) satisfies DC (source Proposition 4.4 and Theorem 4.6). Moreover it adds no countable sequences of ordinals over \(N\). For this familiar last assertion, in \(N\) use DC to successively strengthen a condition to decide the values of a name for an omega-sequence of ordinals, then take a common lower bound in \(Q\). For each name and starting condition there is thus a stronger condition deciding the entire sequence to be a ground sequence. The choices can be taken from a set: the name's possible ordinal values are bounded by its rank (or a bound on the ranks of the values forced by the initial condition), and the conditions form a set. Therefore the dense-set argument does not assume any form of uncountable choice. In particular the countable subsets of the ordinals in \(N\) and \(W\) agree.

By the source's Definition 7.1, the Chang model is the constructible model generated by the class of countable subsets of the ordinals. The generating classes have just been shown to be the same in \(N\) and \(W\); the relativized constructible hierarchy is absolute for a fixed such class, since satisfaction in set structures and restriction to earlier levels are absolute. Hence

\[
C^W=C^N.\tag{2}
\]

We claim that \(W\) is an **ordinary** set-forcing extension of \(M\), not merely a symmetric or intermediate model. In \(W\), encode by a subset \(a\) of an ordinal the two relations on \(\delta\)

\[
E_{=}\;:\;(\xi,\eta)\mapsto f(\xi)=f(\eta),
\qquad
E_{\in}\;:\;(\xi,\eta)\mapsto f(\xi)\in f(\eta),
\]

together with the least \(\xi_0<\delta\) such that \(f(\xi_0)=x\). Use a fixed ordinal coding of the two copies of \(\delta\times\delta\) and one copy of \(\delta\), available in \(M\); \(\delta\) is an ordinal of all the models, regardless of their cardinal arithmetic. These data form a set of ordinals \(a\in W\subseteq M[G][H]\).

In any transitive inner model of ZF containing \(M\) and \(a\), take the quotient of \(\delta\) by \(E_=\) and its induced membership relation from \(E_\in\). This set structure is isomorphic externally to \((S,\in)\): its quotient classes correspond bijectively to the distinct values of the surjection \(f\). Since \(S\) is transitive, the relation is well-founded and extensional. The same construction inside this inner model is well-founded (actual well-foundedness implies internal well-foundedness) and extensional, and the unique Mostowski collapse is absolute. Consequently the model reconstructs the very same \(S\), the map \(f\) (collapse of each quotient class), and \(x=f(\xi_0)\). Equivalently, one could use the set of least ordinal representatives, which is definable without choice.

Such an inner model contains \(N=M(x)\) by minimality, hence contains the poset \(Q\). It reconstructs

\[
H=\{q\in Q:q\subseteq f\}.
\]

For justification, each \(q\in Q\) compatible with all conditions of \(H\) belongs to \(H\): the ground dense set of conditions extending \(q\) or incompatible with \(q\) is met by \(H\). If \(q\subseteq f\), it is indeed compatible with every member of \(H\), because functions agree on their common domain and their union is a countable partial function in \(N\). The converse inclusion is by definition of \(f\). Thus the inner model also contains \(H\), and evaluates all \(Q\)-names from \(N\) by the usual well-founded set recursion. It therefore contains \(W=N[H]\).

Conversely \(W\) itself contains \(M\) and \(a\). We have proved \(W=M(a)\). Since \(a\) belongs to the ordinary set-forcing extension \(M[G][H]\) of \(M\), the lemma shows \(W=M[J_D]\) for an ordinary ground set forcing.

Finally, if the phrase “DC-preserving set-forcing” is interpreted to mean that the forcing's top condition forces DC rather than merely that the particular extension satisfies DC, restrict the ground forcing to a condition in \(J_D\) forcing DC. Such a condition exists by the forcing truth lemma because \(W\models\mathsf{DC}\); DC is expressible as a single first-order assertion. The restriction gives exactly the same extension \(W\) and has top condition forcing DC. Thus in either reading of the source's hypothesis,

\[
C^M\equiv C^W.
\]

Combining with (2) gives the required \(C^M\equiv C^N\). \(\square\)

## Sources, scope, and bounded novelty checks

- The central source is Asperó–Karagila, [Question 9.2, p. 20 of the preprint](https://arxiv.org/pdf/1806.04077#page=20) and [published article (2021)](https://doi.org/10.1017/S1755020320000143). Their source Theorem 9.1 proves the analogous conclusion from a stronger large-cardinal hypothesis, assuming also that the full initial extension preserves DC. Neither stronger premise is used here. The result isolates the desired transfer from the abstract generic-absoluteness assumption itself (and does not claim that assumption follows from ZF+DC alone).
- The set-generation theorem for symmetric extensions is old: it is due to Grigorieff, *Intermediate submodels and generic extensions in set theory*, Annals of Mathematics **101** (1975), 447–490; it is explicitly recalled for ZF models in Usuba, [*Geology of symmetric grounds*, arXiv:1912.10246v3, Lemma 4.1](https://arxiv.org/pdf/1912.10246v3#page=9), and Karagila–Schilhan, [*Intermediate models and Kinna–Wagner principles*, Proc. AMS **154** (2026), 393–403, Theorem 5.5](https://doi.org/10.1090/proc/17425), [author accepted manuscript](https://eprints.whiterose.ac.uk/id/eprint/229337/1/kwt.pdf#page=11). Usuba's Lemma 4.2 also obtains ordinary extensions over the ground through a sufficiently large ordinary collapse, but that collapse can add countable sequences of ordinals, and so it does not provide the required preservation of the Chang model. Here one uses the countably closed collapse of the single generator's transitive closure instead, together with ordinary ordinal-subset intermediate forcing. The intermediate-model Boolean-algebra argument is standard and credited to that body of work; it was included above to avoid importing a ZFC-only version.
- Searches by the exact question number and the Chang-model/symmetric-extension terminology, subsequent citations, related intermediate-model characterization papers (including the 2026 Karagila–Schilhan paper), and direct Hexagon queries revealed the source and these structural ingredients but no explicit affirmative solution to Question 9.2 under precisely its abstract hypothesis. The current repository backlog does not list a matching solution. This is a bounded search, not a claim of priority; the proof should be regarded as a candidate direct consequence of established machinery.
- No claim is made for arbitrary intermediate models lacking a set generator, for symmetric extensions without DC, or that the full generic theory of \(N\) is absolute merely because the single comparison has been shown. No Lean formalization or external referee review is claimed.
