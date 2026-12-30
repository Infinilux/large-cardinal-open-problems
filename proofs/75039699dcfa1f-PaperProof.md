# A measurable Laver diamond need not have a nonmeasurable-domain witness

## Source and precise scope

Joel David Hamkins, *A class of strong diamond principles*, [arXiv:math/0211419v1](https://arxiv.org/abs/math/0211419), 2002, p. 15, Question 10, first sentence (and the first equivalence in the paragraph immediately following it).

Write \(\Delta^{\mathrm{meas}}_\kappa\) for Hamkins' measurable Laver diamond, and write \(\Delta^{\mathrm{meas}}_\kappa(D)\) for the assertion that a witness can be chosen to have domain contained in \(D\). Put

\[
N=\{\alpha<\kappa:\alpha\text{ is a nonmeasurable cardinal}\}.
\]

The first independently stated question is whether \(\Delta^{\mathrm{meas}}_\kappa\) implies \(\Delta^{\mathrm{meas}}_\kappa(N)\). We give a relative-consistency counterexample. In fact we exclude a Laver function with domain contained in the *larger* set of all nonmeasurable ordinals below \(\kappa\). We do not settle the independently stated weak-compactness version of Question 10.

The result is a consequence of two published ingredients: the description of normal measures in Mitchell models and Habič's Laver-diamond theorem for canonical extender models. We credit both ingredients; the additional argument identifies the particular domain obstruction asked about by Hamkins.

## 1. A necessary cardinality bound for a prescribed domain

Let \(V\models\mathrm{ZFC}\), let \(\kappa\) be measurable, and let \(D\subseteq\kappa\). Denote by

\[
\mathcal U_D=\{U:U\text{ is a normal nonprincipal }\kappa\text{-complete ultrafilter on }\kappa,\ D\in U\}.
\]

**Lemma 1.** If \(\ell:\kappa\rightharpoonup V_\kappa\) is a measurable Laver function whose domain is contained in \(D\), then \(|\mathcal U_D|\geq 2^\kappa\).

**Proof.** Hamkins' definition (pp. 3–4) quantifies over elementary embeddings \(j:V\to M\) with critical point \(\kappa\), and explicitly permits replacing each such embedding by its derived normal-measure ultrapower when guessing targets in \(H_{\kappa^+}\). Here is the factor argument, including its domain condition.

If \(j(\ell)(\kappa)=a\), set
\(U=\{X\subseteq\kappa:\kappa\in j(X)\}\), let \(i:V\to M_U=\operatorname{Ult}(V,U)\) be the transitive normal ultrapower, and let
\(k:M_U\to M\) be the elementary factor map, with \(k([f]_U)=j(f)(\kappa)\). In particular \(k(\kappa)=\kappa\), since the normal-ultrapower representative for \(\kappa\) is the identity function. The map \(k\) fixes all ordinals up to \(\kappa\) and satisfies \(k\circ i=j\).

As \(\kappa\in j(\operatorname{dom}\ell)\subseteq j(D)\), we have \(D\in U\) and \(\kappa\in i(\operatorname{dom}\ell)\). Evaluation gives

\[
k(i(\ell)(\kappa))=a.
\]

For the subfamily of targets \(a\subseteq\kappa\), elementarity of \(k\) and \(k(\kappa)=\kappa\) imply that \(i(\ell)(\kappa)\subseteq\kappa\). The factor map fixes each such subset in its domain pointwise and as a set: its image is also a subset of \(\kappa\), and membership of each \(\xi<\kappa\) is preserved. Therefore \(i(\ell)(\kappa)=a\). A single normal ultrafilter in \(\mathcal U_D\) produces at most one value of \(i(\ell)(\kappa)\). Choosing all \(2^\kappa\) subsets of \(\kappa\) as targets proves the bound. \(\square\)

This argument works without any restrictions on the range of \(\ell\) other than those in the original definition. For a finite obstruction in place of the full cardinality bound, the targets \(\varnothing\) and \(\{0\}\) already suffice if \(|\mathcal U_D|\leq 1\).

## 2. Which normal measures can guess from nonmeasurable stages?

For a normal measure \(U\) on \(\kappa\), let \(o(U)\) be its Mitchell rank, where \(W\triangleleft U\) means \(W\in M_U\). Let

\[
B=\{\alpha<\kappa:\alpha\text{ is measurable in }V\},\qquad D^*=\kappa\setminus B.
\]

**Lemma 2.** \(D^*\in U\) if and only if \(o(U)=0\).

**Proof.** By normality and Łoś's theorem, \(B\in U\) if and only if \(M_U\models\) “\(\kappa\) is measurable.” The normal ultrapower \(M_U\) contains all \(\kappa\)-sequences of its elements that exist in \(V\). In particular it has the same subsets of \(\kappa\) as \(V\), and it contains every \(<\kappa\)-sequence of such subsets and every regressive function on a subset of \(\kappa\). Consequently a normal measure on \(\kappa\) in \(M_U\) is an actual normal measure on \(\kappa\) in \(V\): ultrafilterhood, \(\kappa\)-completeness, and normality are all tested by objects already in \(M_U\). Conversely, a normal measure from \(V\) on \(\kappa\) which belongs to \(M_U\) is a normal measure there. Thus \(M_U\models\) “\(\kappa\) is measurable” if and only if \(U\) has a strict Mitchell predecessor. Since \(U\) is an ultrafilter, exactly one of \(B,D^*\) belongs to it, proving the equivalence. \(\square\)

Combining the lemmas, a measurable Laver diamond with nonmeasurable domain entails at least \(2^\kappa\) **Mitchell-rank-zero** normal measures. Full Laver diamond without a domain restriction only entails at least \(2^\kappa\) normal measures of arbitrary ranks. In particular, in any model in which the normal-measure Mitchell order on \(\kappa\) is linear, no nonmeasurable-domain measurable Laver witness can exist: the well-founded linear order has a unique least element.

## 3. The canonical-model counterexample

For precision, the inner-model hypothesis used is that there is an iterable pure-normal-measure model with a measurable \(\kappa\) of Mitchell rank at least \(\kappa^+\). Such models are the standard Mitchell models \(L[\vec U]\), equivalently in their Jensen-indexed fine-structural presentation \(L[\vec E]\). We take the minimal model with this rank. In this model every normal measure on \(\kappa\) appears in the coherent sequence; all computations of \(\kappa^+\) and Mitchell rank are internal to this model.

This is a standard available relative-consistency hypothesis, not a new fine-structure theorem in this note. Mitchell's construction from a measurable cardinal of sufficiently high Mitchell rank yields a model of this form. More explicitly, Mitchell's *Inner Models for Large Cardinals*, discussion of coherent measures on pp. 7–8, states the construction from rank \(\delta\) giving either coherent length \(\delta\), or length \((\kappa^{++})^{L[\vec U]}<\delta\), with all normal measures on the sequence. Taking \(\delta\geq(\kappa^+)^V\) suffices in both cases for a model with rank at least its own \(\kappa^+\). One may also assume directly the existence of this canonical model. The first two facts in the next paragraph are the familiar coherent-sequence properties of this model.

Work inside \(W=L[\vec U]\). The distinct normal measures on \(\kappa\) are exactly \(U_{\kappa,\beta}\), \(\beta<o(\kappa)\), where \(U_{\kappa,\beta}\) has Mitchell rank \(\beta\). The defining coherence guarantees \(U_{\kappa,\gamma}\in\operatorname{Ult}(W,U_{\kappa,\beta})\) for \(\gamma<\beta\); the absence of off-sequence measures gives the precise ranks and uniqueness at rank zero. Therefore exactly one normal measure belongs to \(\mathcal U_{D^*}\), namely \(U_{\kappa,0}\), by Lemma 2.

For the positive unrestricted side we use Habič, *Joint diamonds and Laver diamonds*, [arXiv:1708.02145v2](https://arxiv.org/pdf/1708.02145v2#page=16), Theorem 28 (p. 16), published in *J. Symbolic Logic* **84** (2019), [DOI 10.1017/jsl.2019.3](https://doi.org/10.1017/jsl.2019.3). That theorem applies to a canonical extender model in which all normal measures on \(\kappa\) appear on the extender sequence, and proves that \(o(\kappa)\geq\kappa^+\) entails the full measurable Laver diamond. Its proof uses \(\xi\mapsto o(\xi)\) to anticipate all ordinals below \(\kappa^+\), then uses the canonical well-order, which is preserved on the needed initial segments by the coherent Jensen-indexed extender ultrapowers (Habič Lemma 26 and Corollary 27), to anticipate arbitrary elements of \(H_{\kappa^+}\). Immediately after its statement Habič explicitly singles out the least inner model with the required number of measures. Our chosen pure-measure canonical model is such an application.

Hence \(W\) satisfies

\[
\Delta^{\mathrm{meas}}_\kappa\quad\wedge\quad
|\mathcal U_{D^*}|=1.
\]

Lemma 1 now gives \(W\models\neg\Delta^{\mathrm{meas}}_\kappa(D^*)\), and since the original set \(N\) is contained in \(D^*\), also \(W\models\neg\Delta^{\mathrm{meas}}_\kappa(N)\). This is the required negative relative-consistency answer to the first part of Hamkins' Question 10. \(\square\)

## 4. Boundaries and attribution

The counterexample is local to one cardinal. It does not contradict Hamkins' Lemma 9.1, whose hypothesis is a *universal* measurable Laver function working at every measurable cardinal, including those strictly below \(\kappa\). That universal hypothesis is stronger than the local hypothesis in Question 10. Likewise, no claim is made about whether the domain can be restricted to the non-weakly compact cardinals in the weak compactness version, or about the optimal consistency strength of failure of the local implication.

The needed canonical-model and unrestricted-Laver-diamond theorems are known, and their authors deserve credit. The only new implication claimed here is the domain-specific obstruction and its application to the precise first implication in Hamkins' question. It is not a claim to have first constructed measurable Laver functions in Mitchell models.

## References and bounded prior-work check

* J. D. Hamkins, *A class of strong diamond principles*, [arXiv:math/0211419v1](https://arxiv.org/abs/math/0211419), especially pp. 3–4, Lemma 9.1 and Question 10 (p. 15). This is the original question source.
* M. E. Habič, *Joint diamonds and Laver diamonds*, [arXiv:1708.02145v2](https://arxiv.org/abs/1708.02145), pp. 14–16, Lemma 25, Lemma 26, Corollary 27, and Theorem 28; [journal DOI](https://doi.org/10.1017/jsl.2019.3), 2019. This is the exact unrestricted-diamond input.
* W. J. Mitchell, *Sets constructed from sequences of measures: Revisited*, [DOI 10.2307/2273452](https://doi.org/10.2307/2273452); and Mitchell, [*Inner Models for Large Cardinals*](https://people.clas.ufl.edu/wjm/files/inner_model_history.pdf), pp. 7–8 of the manuscript, explanation of coherent sequences, rank realization, and exhaustion of the normal measures in \(L[\vec U]\). See also the original core-model paper [DOI 10.1017/S030500410006151X](https://doi.org/10.1017/S030500410006151X).

A bounded search checked the original question, the full Habič paper and author bibliography, the author's later cited source literature, and targeted searches for Hamkins' exact Question 10, nonmeasurable-domain Laver functions, Mitchell-order-zero Laver functions, and coherent-model answers. The Habič paper proves the unrestricted theorem used here but does not state the domain-separated conclusion. The following direct Hexagon works-index queries returned zero results: `Hamkins Laver function non-measurable cardinals`, `Laver diamond Mitchell order zero`, `Hamkins question 10 Laver diamond`, `Laver diamond nonmeasurable domain`. The current repository tree was checked for Laver-diamond duplicates (only unrelated Laver forcing/ultrafilter entries were present). No explicit prior answer to this precise domain question was located in these bounded checks; this is not a proof of absence of prior work.

**Independent audit.** The local first sentence of Hamkins Q10, Habič Theorem 28, Mitchell's coherent pure-measure model exhaustion and rank realization, the derived normal factor and κ-closure were independently checked. No specific mathematical gap was identified. The weak-compactness question remains open here; no Lean or external referee review. Importance 4.4/5.
