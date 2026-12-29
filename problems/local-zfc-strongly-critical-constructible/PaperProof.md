# Strongly critical models do not refute constructibility in local ZFC

**Candidate paper proof, not externally refereed.** Athanassios Tzouvaras, *Large transitive models in local ZFC*, Archive for Mathematical Logic 53 (2014), 233–260, [DOI 10.1007/s00153-013-0364-5](https://doi.org/10.1007/s00153-013-0364-5), [author-posted arXiv:2303.15287v1, §5, Question 5.5, PDF p.22](https://arxiv.org/pdf/2303.15287v1#page=22). The question asks whether the Tall Model Axiom can be omitted from Theorem 5.4, i.e. whether LZFC plus existence of a strongly critical model implies \(V\ne L\). The same question appears unnumbered immediately after Theorem 5.4 in the author's other accessible manuscript and in the 2011 lecture *Localization principles in set theory*, [slide 149](https://www.cse.uoi.gr/~pls8/A.Tzouvaras-slides.pdf#page=149).

We give a negative answer relative to one weakly compact cardinal, without assuming an inaccessible above it.

## 1. Definitions and statement

The source's LZFC is Basic Set Theory (extensionality, empty set, pairing, union, Cartesian products, existence of \(\omega\), bounded separation) together with \(\mathrm{Loc}(\mathrm{ZFC})\): every set is an element of some transitive set model of ZFC. It is not full ZFC. For an elementary embedding \(j:N\to K\) of transitive ZFC models, a set \(M\in N\) is critical for \(j\) when \(j\restriction M=\mathrm{id}_M\) and \(j(M)\ne M\). According to Definition 4.7, a transitive set model \(M\) of ZFC is *strongly critical* if, for every set \(x\), there are transitive set models \(N,K\) of ZFC and an elementary embedding \(j:N\to K\) such that \(M,x\in N\) and \(M\) is critical for \(j\).

**Theorem.** If there is a weakly compact cardinal, then in the constructible universe there is a transitive set \(W\) satisfying
\[
\mathrm{LZFC}+V=L+\text{there is a strongly critical model}.
\]
In fact, working inside \(L\), if \(\kappa\) is weakly compact, one may take \(W=H_{\kappa^+}\) and the strongly critical model to be \(M=V_\kappa\). Moreover \(W\) satisfies the greatest-cardinality axiom (GC), with greatest cardinal \(\kappa\).

The classical downward absoluteness of weak compactness to \(L\) (Jech, *Set Theory*, third millennium edition, [Theorem 17.22](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/17-large_cardinals.pdf#page=14)) permits us to prove the assertion in a ZFC universe with \(V=L\) and weakly compact \(\kappa\). In the rest of the proof all set constructions, including the compactness applications, are performed in that universe. In particular all resulting sets and embeddings really belong to \(L\); no external elementary embedding of \(L\) is assumed.

## 2. A weakly compact cardinal supplies the local models

We first show that, in ZFC with weakly compact \(\kappa\),
\[
\tag{1}\text{For each }x\in H_{\kappa^+}\text{ there is a transitive }N\models\mathrm{ZFC}
\text{ of size }\kappa\text{ with }x,V_\kappa\in N.
\]
The construction avoids assuming an inaccessible above \(\kappa\).

Fix \(x\in H_{\kappa^+}\). Choose an ordinal \(0<\delta\le\kappa\) and a bijection \(b:\delta\to\operatorname{tc}(\{x\})\), where the transitive closure includes \(x\). Let \(R\subseteq\delta\times\delta\) be the relation transported from membership by \(b\), and choose \(\xi<\delta\) with \(b(\xi)=x\). The relation \(R\) is well founded and extensional. Each ordered pair of ordinals below \(\delta\) belongs to \(V_\kappa\), since \(\kappa\) is inaccessible. Hence \(R\), though possibly not an element of \(V_\kappa\), may serve as a unary predicate there.

Consider \(\mathcal A=(V_\kappa,\in,R)\) in a language with this predicate and a constant \(c_a\) for each \(a\in V_\kappa\). Its membership reduct satisfies ZFC. Form an \(L_{\kappa,\kappa}\)-theory \(T\) consisting of the following.

* The complete ordinary first-order elementary diagram of \(\mathcal A\) with its constants.
* A fresh constant \(d\), the assertion that \(d\) is an ordinal, and \(c_\alpha\in d\) for every \(\alpha<\kappa\).
* For every \(a\in V_\kappa\), the exhaustion sentence
\[
     \forall u\,(u\in c_a\ \longrightarrow\ \bigvee_{z\in a}u=c_z).
\]
For \(a=\varnothing\) this says \(c_a\) has no members. The disjunction is permitted because every old set has size less than \(\kappa\).
* The single \(L_{\kappa,\kappa}\)-sentence excluding all descending membership chains of length \(\omega\):
\[
     \neg\exists\langle u_n:n<\omega\rangle\,
                  \bigwedge_{n<\omega}(u_{n+1}\in u_n).
\]

The vocabulary and first-order elementary diagram have size \(\kappa\), because \(|V_\kappa|=\kappa\). There are only \(\kappa\) many additional sentences, and each has length less than \(\kappa\). Every subtheory of size less than \(\kappa\) is satisfiable in \(\mathcal A\): interpret the old constants by their genuine values and take \(d<\kappa\) above the fewer than \(\kappa\) many ordinals demanded by that subtheory, using regularity. All other clauses hold in the actual transitive \(V_\kappa\).

By weak compactness for \(L_{\kappa,\kappa}\), there is a structure \(\mathcal B\models T\). Take an ordinary first-order elementary substructure of \(\mathcal B\) of size \(\kappa\) containing all the named elements including \(d\). The elementary diagram and ordinal assertion are preserved. So are the exhaustion conditions because the named witnesses to the disjunction remain in the substructure. Its membership relation is externally well founded by inheritance from \(\mathcal B\), without appealing to first-order elementarity for an infinitary sentence. The reduct satisfies Extensionality and full ZFC by ordinary elementarity. Its Mostowski collapse is therefore a transitive ZFC model \(N\) of size \(\kappa\), carrying a transported predicate \(R^N\).

Induction on actual membership in \(V_\kappa\) shows that the collapse sends the interpretation of each \(c_a\) to \(a\): the diagram provides the old members and the exhaustion clauses exclude any others. Thus \(V_\kappa\subseteq N\). The image of \(d\) is an ordinal at least \(\kappa\), so \(\kappa\in N\) by transitivity. The internal rank segment \((V_\kappa)^N\) equals the actual \(V_\kappa\): rank segments of transitive \(N\) are included in the actual ones, and all sets of actual rank below \(\kappa\) are already in \(N\). Since \(N\models\mathrm{ZFC}\) and \(\kappa\in N\), its \(\kappa\)-th rank segment is a set in \(N\). Hence \(V_\kappa\in N\).

We must obtain the **set** \(R\in N\), not merely an external predicate. The first-order sentence
\[
 \forall u\,\exists v\,\forall w\,
           (w\in v\leftrightarrow(w\in u\land R(w)))
\]
holds in \(\mathcal A\), because every subset of a member of \(V_\kappa\) belongs to \(V_\kappa\). It therefore holds in the transported expanded model \(N\) by the ordinary elementary diagram. The ordinal \(\delta\le\kappa\) is in \(N\), as is \(\delta\times\delta\); every element of this Cartesian product is an old set in \(V_\kappa\). The diagram declares precisely which old pairs satisfy the predicate. Applying the sentence to \(\delta\times\delta\) produces the actual \(R\) as a member of \(N\).

The model \(N\) recognizes well-foundedness and extensionality of \(R\): each nonempty subset of its domain in \(N\) has an actual \(R\)-minimal element, and extensionality is bounded and absolute. Its internal Mostowski collapse of \(R\) is the actual unique collapse to \(\operatorname{tc}(\{x\})\), by transitivity and uniqueness. Evaluating that collapse at the ordinal \(\xi\in N\) yields \(x\in N\). This proves (1).

## 3. Critical embeddings with small transitive targets

Fix \(x\in H_{\kappa^+}\) and choose \(N\) as in (1). We use weak compactness a second time. The language has constants \(c_a\) for all \(a\in N\), and we take its ordinary complete elementary diagram. The model \(N\) is transitive of size \(\kappa\) and \(\kappa\in N\).

Adjoin a fresh constant \(e\), specifying that it is an ordinal, \(e\in c_\kappa\), and \(c_\alpha\in e\) for all \(\alpha<\kappa\). For every \(\alpha<\kappa\) include the exhaustion sentence
\[
 \forall u\,(u\in c_\alpha\longrightarrow
                       \bigvee_{\beta<\alpha}u=c_\beta).
\]
Finally include the same infinitary no-descending-\(\omega\)-chain sentence as in §2.

The theory again has size \(\kappa\) in \(L_{\kappa,\kappa}\). Every subtheory of size less than \(\kappa\) is satisfied in \(N\), interpreting \(e\) as an actual ordinal below \(\kappa\) but above all demanded \(\alpha\)'s. In particular the additional condition \(e\in c_\kappa\) is satisfied. The whole theory has a model by weak compactness. Take an ordinary elementary substructure of size \(\kappa\) containing all constants, and collapse its externally well-founded extensional membership relation, as in §2. The resulting transitive model of ZFC is \(K\).

The map \(j:N\to K\) sending \(a\) to the collapsed interpretation of \(c_a\) is elementary by the complete ordinary diagram. Induction on \(\alpha<\kappa\), using the exhaustion clauses and diagram, gives \(j(\alpha)=\alpha\). The fresh ordinal in the target is at least \(\kappa\) and below \(j(\kappa)\), so \(j(\kappa)>\kappa\); the critical point is precisely \(\kappa\). We claim no self-embedding or embedding of the whole background universe.

The model \(N\) contains the genuine \(V_\kappa\) as its \(\kappa\)-th rank segment. For each \(a\in V_\kappa\) an enumeration by an ordinal below \(\kappa\) lies in \(V_\kappa\subseteq N\) (by inaccessibility); using this enumeration, induction on rank gives \(j(a)=a\). This is also the source's Lemma 4.1(ii). But \(j(V_\kappa)\ne V_\kappa\): \(N\) sees the ordinal height of \(V_\kappa\) as \(\kappa\), and \(K\) sees the height of its image as \(j(\kappa)>\kappa\). These heights are absolute.

Both \(N,K\) are transitive sets of size \(\kappa\). The graph of \(j\) has hereditary size at most \(\kappa\), since its members are ordered pairs from \(N\) and \(K\). Thus \(N,K,j\in H_{\kappa^+}\).

## 4. The local countermodel

Set \(W=H_{\kappa^+}\) in our constructible background universe. It is transitive and satisfies Basic Set Theory: it contains \(\omega\) and is closed under pairing, union, Cartesian product and subsets of each of its elements, by hereditary-cardinality estimates. In particular it satisfies bounded separation. By (1), every \(x\in W\) belongs to a transitive ZFC model \(N\in W\), so \(W\models\mathrm{Loc}(\mathrm{ZFC})\). The assertions that a specified set is a transitive ZFC model and that a specified map is elementary between set structures are correctly evaluated by \(W\): their ordinary first-order satisfaction relations have hereditary size at most \(\kappa\), as do the coding objects. Transitivity supplies the correct natural-number formula codes, and ordinary set satisfaction is absolute. Thus these predicates in the source definition of LZFC and strongly critical are correctly evaluated.

Since the background is \(V=L\), condensation gives \(H_{\kappa^+}=L_{\kappa^+}\). Moreover \(W\) correctly constructs every constructible level below \(\kappa^+\): the stage sequence and first-order satisfaction data used for it have hereditary size at most \(\kappa\), and the recursion is absolute. Therefore \(W\models V=L\). Equivalently, the model \(N\) of (1) satisfies \(V=L\) by its ordinary elementary diagram of the background \(V_\kappa=L_\kappa\); a constructible-level witness to \(x\in L\) inside that transitive \(N\in W\) is also valid inside \(W\). This verifies the internal meaning of constructibility, rather than merely \(W\subseteq L\).

The point \(M=V_\kappa\) is a transitive ZFC model and belongs to \(W\). For every \(x\in W\), §§2–3 provide \(N,K,j\in W\) with \(M,x\in N\), \(j\restriction M=\mathrm{id}_M\), and \(j(M)\ne M\). Thus \(M\) is strongly critical in \(W\) as in Definition 4.7. Finally each member \(a\) of \(W\) has an injection into \(\kappa\) whose graph belongs to \(W\); \(\kappa\) is a cardinal in \(W\) by transitivity. Hence \(W\models\mathrm{GC}\) with greatest cardinal \(\kappa\). This is the countermodel. \(\square\)

This proves
\[
 \operatorname{Con}(\mathrm{ZFC}+\text{a weakly compact cardinal exists})
 \Longrightarrow
 \operatorname{Con}(\mathrm{LZFC}+V=L+
 \text{there is a strongly critical model}).
\]
Consequently, relative to one weakly compact cardinal, the implication asked for in Question 5.5 fails, and the Tall Model Axiom cannot simply be deleted from Theorem 5.4. We make no claim that the consistency upper bound is optimal. The failure is for local ZFC, not for full ZFC with the original theorem's extra conditions.

## 5. Source, prior work, and scope check

The ingredients are classical: \(L_{\kappa,\kappa}\)-compactness at a weakly compact cardinal and the elementary end-extension construction from that compactness. The paper details both constructions so targets are genuine small transitive sets, and explicitly handles the arbitrary parameter \(x\in H_{\kappa^+}\) and the constructible ground. Their application answers the precise question about the local theory. The 2023 arXiv upload is a version of work published in 2014, not a newly published 2023 result. The question is numbered 5.5 in that arXiv version and occurs after Theorem 5.4 in the author's other accessible manuscript. The author's publication list and Springer metadata verify the 2014 citation.

Do **not** count the different Tall Model Axiom consistency question 5.8 as a new solved problem. The author's older lecture already proves its affirmative consistency relative to \(0^\#\) plus local-model existence, and his other manuscript available through his university publication list gives the result as Theorem 5.10 and Corollary 5.11. It is prior work even though the 2023-uploaded preprint still asks that question.

Bounded literature search (29 December 2026): searched exact title and author, "Tzouvaras strongly critical model weakly compact", "strongly critical model V=L", "Tzouvaras Question 5.5", author publications and his earlier lecture. Retrieved the original question and earlier presentation of the question but no matching resolution of the strong-criticality/constructibility question. Six successful Hexagon works-API queries ("Tzouvaras strongly critical model", "local ZFC V=L critical", "local ZFC weakly compact", "strongly critical model question", "2303.15287", "10.1007/s00153-013-0364-5") all returned zero indexed works. A fresh repository tree query found no matching Tzouvaras/local-ZFC entry. The bounded searches do not certify worldwide priority. Importance approximately 4.2/5: a relative-consistency answer to a precise foundational large-model question concerning the role of the Tall Model Axiom. Paper proof only.


**Independent audit.** The exact source definitions and question, the two weak-compactness diagram constructions, external well-foundedness and collapse, extraction of the actual coding relation into the first target, critical ordinal argument, and internal satisfaction in H_{κ⁺} were checked separately. No unresolved mathematical dependency was identified. No Lean or external peer review has been completed. Q5.8 is not counted, since the author's earlier manuscript already answered it.
