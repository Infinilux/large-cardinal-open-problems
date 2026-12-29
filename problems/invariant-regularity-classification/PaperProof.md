# Regularity of invariant sets: exact perfect-set and hereditary-property criteria

**Source.** Clovis Hamel, Haim Horowitz and Saharon Shelah, *Turing invariant
sets and the perfect set property*, Mathematical Logic Quarterly 66(2) (2020), 247–250, DOI [10.1002/malq.202000005](https://doi.org/10.1002/malq.202000005),
[author-hosted published version, §4, Question
4.4, p.250](https://shelah.logic.at/files/133603/malq.202000005.pdf#page=4);
[arXiv:1912.12558](https://arxiv.org/abs/1912.12558).
The question asks which pairs of a Borel equivalence relation and a
regularity property allow one, in ZF+DC, to pass from the property for
all invariant sets to the property for all sets of reals. Our
results completely characterize the perfect set property branch,
even for arbitrary analytic equivalence relations, and give an
additional simultaneous exact characterization for every hereditary
regularity property defined below. We do not claim to resolve
every property in the open-ended question.

## 1. Notation and base theory

Work in ZF+DC, with the space of reals taken to be \(X=2^\omega\) as in
the source's main theorem. For an equivalence relation \(E\subseteq X^2\)
and \(A\subseteq X\), write
\[
[A]_E=\{y\in X:\exists x\in A\;(xEy)\}.
\]
A set is \(E\)-invariant if \([A]_E=A\). Say that a set has the perfect
set property (PSP) if it is at most countable or contains a nonempty
perfect subset. Define
\[
C_E=\{x\in X:[x]_E\text{ is at most countable}\}.
\]
This is a set by Separation, and is \(E\)-invariant. We make
no definability assumption on \(C_E\).

In ZF+DC a countable union of countable sets is countable. We use
the classical ZF+DC descriptive-set-theoretic results that analytic
sets have the property of Baire and the perfect set property, and
the Kuratowski--Ulam theorem for sets with the Baire property in
products of Polish spaces. In particular, when every vertical
section of a set with the Baire property is meager, the set itself
is meager. These are the usual countable-basis proofs: analytic
Baire regularity follows from closure of Baire-property sets
under the countable Souslin operation (with DC supplying
countable choices); Kuratowski--Ulam for a meager set follows by
applying the Baire category theorem to countably many open dense
sets and a countable basis. See, e.g., A. S. Kechris, *Classical
Descriptive Set Theory*, §§8, 21, 29. We supply the
particular perfect-set and fusion arguments needed below.

For clarity, the perfect set theorem for an analytic \(B\subseteq
2^\omega\) can be seen directly from its representation as the
projection of a closed \(T\subseteq 2^\omega\times\omega^\omega\).
Assume \(B\) uncountable. At any pair of finite cylinder
prefixes whose restriction of \(T\) still has an uncountable
projection, there are two incompatible extensions of the
first-coordinate prefix with uncountable projected parts.
Otherwise the first-coordinate prefixes with uncountable
projected parts would constitute a single chain: at most one
point lies on that chain and the remaining projected parts
are a countable union of countable sets, a contradiction.
Extend also the second-coordinate prefixes to a longer finite
length, retaining an uncountable projection in one of the
countably many cylinders for each first-coordinate choice.
Repeat along a binary tree with both lengths increasing to
infinity. The two limit coordinates along each binary branch
belong to the original closed set \(T\). Distinct binary branches
have distinct first-coordinate limits, and the map to these
limits is continuous. The compact image of \(2^\omega\) is a
nonempty perfect subset of \(B\). All selections are finite
or countable and DC suffices.

## 2. Exact classification of the perfect set property

**Theorem 1 (ZF+DC).** For every analytic equivalence relation \(E\)
on \(2^\omega\),
\[
\boxed{
 \bigl[\text{every }E\text{-invariant set has PSP}\bigr]
 \quad\Longleftrightarrow\quad
 \bigl[\text{every set of reals has PSP}\bigr]
 \ \lor\ \bigl[C_E\text{ is at most countable}\bigr].
}
\]

This is a model-wise equivalence. In particular, in a model in which
\(C_E\) is uncountable, invariant PSP and unrestricted PSP are
equivalent. In a model where unrestricted PSP fails, invariant
PSP holds exactly for those \(E\) whose countable classes together
have at most countably many points. Under DC, the latter is also
equivalent to saying that there are at most countably many
countable classes.

**Proof.** The direction from unrestricted PSP to invariant PSP is
immediate.

Suppose first \(C_E\) is at most countable. If \(A\) is invariant
and uncountable, choose \(x\in A\setminus C_E\). Its \(E\)-class
is uncountable, analytic (a section of \(E\)), and contained in
\(A\) by invariance. The analytic perfect set theorem gives a
perfect subset of this class, and hence of \(A\). Thus invariant
PSP holds in this case, with no further regularity assumptions.

It remains to prove that invariant PSP plus uncountability of
\(C_E\) implies unrestricted PSP. Because \(C_E\) is invariant,
it has a nonempty perfect subset \(P\). The relation
\[
R=E\cap(P\times P)
\]
is analytic on the perfect compact Polish space \(P\times P\).
Each vertical section \(R_x\) is countable, since \(P\subseteq C_E\),
and is therefore meager in \(P\). Analytic sets have the Baire
property; Kuratowski--Ulam implies \(R\) is meager in \(P^2\).

We next produce a perfect \(E\)-antichain \(Q\subseteq P\) by
the standard Mycielski fusion. Cover \(R\) by countably many
closed nowhere dense sets \(F_0,F_1,\dots\) in \(P^2\).
Starting with \(P\), inductively choose pairwise disjoint
nonempty relatively clopen pieces \(P_s\) for strings
\(s\in 2^n\), of diameter at most \(2^{-n}\), with
\(P_{s^\frown i}\subseteq P_s\) for \(i=0,1\). At each new level
shrink these pieces further so for all distinct \(s,t\in 2^n\),
\[
(P_s\times P_t)\cap\bigcup_{i<n}F_i=\varnothing.
\]
This is possible for each ordered pair because the forbidden
set is closed nowhere dense, and finitely many successive
shrinkings preserve earlier avoidance requirements. The pieces
stay nonempty and clopen in a perfect compact space; there are
always two disjoint further nonempty relatively clopen pieces
of sufficiently small diameter. DC allows the recursion,
and it could also be implemented with least choices of basis
codes where needed. Define
\[
Q=\bigcap_n\bigcup_{s\in 2^n}P_s .
\]
Each binary branch determines a unique point in \(Q\); this
gives a homeomorphism from \(2^\omega\) onto \(Q\).
Two distinct points eventually belong to distinct pieces
and their pair avoids every \(F_i\). Hence distinct elements
of \(Q\) are \(E\)-inequivalent.

Let \(B\subseteq Q\) be any uncountable subset, with no
definability requirement. Its saturation \([B]_E\) contains
\(B\), hence is uncountable, and is invariant. Choose a
nonempty perfect set \(K\subseteq[B]_E\) by invariant PSP.
Consider
\[
D=Q\cap[K]_E
  =\{x\in Q:\exists y\in K\;xEy\}.
\]
The set \(D\) is analytic, since it is the projection of
\(E\cap(Q\times K)\). The \(E\)-antichain property gives
\(D\subseteq B\): if \(x\in D\) and \(y\in K\) is an
\(E\)-related witness, then \(y\in[B]_E\) and hence
\(yEb\) for some \(b\in B\subseteq Q\). Consequently
\(xEb\), and both \(x,b\) are in \(Q\), so \(x=b\).

For each \(y\in K\), some \(b\in B\subseteq Q\) is
\(E\)-equivalent to \(y\), and that \(b\) lies in \(D\).
Thus
\[
K\subseteq\bigcup_{x\in D}[x]_E .
\]
If \(D\) were countable, the union on the right would be
countable by DC since every \(x\in D\subseteq P\subseteq C_E\)
has a countable \(E\)-class. This contradicts uncountability of
the nonempty perfect set \(K\). Hence \(D\) is an uncountable
analytic set. By the analytic perfect set theorem, \(D\)
contains a nonempty perfect subset, which is contained in \(B\).

We have shown PSP for every subset of \(Q\). Transfer it by
the homeomorphism \(2^\omega\to Q\); a perfect subset produced
in \(Q\) is compact, so its pullback is a perfect subset of
the corresponding arbitrary subset of \(2^\omega\). This is
unrestricted PSP and completes the proof. \(\square\)

**Scope and examples.** Hamel--Horowitz--Shelah Theorem 3.1
already proves the case that every class of the analytic
relation is countable (then \(C_E=X\)). We credit that theorem
and its proof to Liang Yu. The new classification includes
relations with arbitrary mixtures of countable and
uncountable classes and proves the exact converse alternative;
it does not count the source's countable-class theorem as
a new result.

For the equality relation \(E\), or any countable analytic
relation such as Turing equivalence, the uncountability
criterion holds. Conversely, consider the Borel equivalence
relation on \(2^\omega\times 2^\omega\) identifying two points
when their first coordinates are equal; transporting it to
\(2^\omega\) by the interleaving homeomorphism, it has continuum
many classes, all perfect and hence uncountable. Here \(C_E\)
is empty and invariant PSP is automatic, even in ZFC where
unrestricted PSP fails. More generally the criterion permits
even an uncountable set of uncountable classes together with
uncountably many countable ones: the latter, not the total
number of classes, control nontrivial PSP transfer.

## 3. Every continuous-embedding-hereditary regularity property

Call a regularity property \(\mathcal G\subseteq\mathcal P(2^\omega)\)
**embedding-hereditary** here if:

1. every Borel subset of \(2^\omega\) has \(\mathcal G\);
2. if \(A\) has \(\mathcal G\) and \(f:2^\omega\to2^\omega\)
   is a continuous injection, then \(f^{-1}[A]\) has
   \(\mathcal G\).

This definition concerns pullback to arbitrarily thin embedded Cantor
sets; ordinary Lebesgue measurability and the ordinary Baire property
do not satisfy condition 2.

**Theorem 2 (ZF+DC).** For every Borel equivalence relation \(E\) on
\(2^\omega\) and every embedding-hereditary \(\mathcal G\),
\[
\boxed{
 \bigl[\text{every }E\text{-invariant set has }\mathcal G\bigr]
 \Longleftrightarrow
 \bigl[\text{every subset of }2^\omega\text{ has }\mathcal G\bigr]
 \ \lor\ \bigl[2^\omega/E\text{ is at most countable}\bigr].
}
\]

**Proof.** If \(2^\omega/E\) is countable, every invariant set
is a union of countably many Borel classes, hence Borel. Here
DC allows us to choose representatives from the countably
many equivalence classes when necessary and to use the Borel
countable-union closure. Thus every invariant set has
\(\mathcal G\). Unrestricted \(\mathcal G\) clearly implies
invariant \(\mathcal G\).

Now suppose \(E\) has uncountably many classes. Silver's
classical dichotomy for coanalytic equivalence relations,
in its Borel special case, gives a continuous injection
\(f:2^\omega\to 2^\omega\) whose distinct range points
are \(E\)-inequivalent. To clarify the choice strength of
using this result, one can obtain the Borel dichotomy in
ZF+DC by applying the classical ZFC theorem inside
\(L[z]\), where the real \(z\) codes the Borel relation
\(E\). Existence of a Borel code follows in ZF+DC from
the usual countable Borel recursion; the code is interpreted
on the reals of \(L[z]\). The equivalence-relation laws
hold there because Borel membership on old reals is absolute.
A perfect antichain produced there, with its closed-set code,
remains an antichain when interpreted on the ambient reals:
failure would assert nonemptiness of the Borel set of
bad distinct pairs from that tree. Borel emptiness is
absolute, by the analytic tree representation of a Borel
set and well-foundedness of countable trees. Likewise a
countable list of representatives produced in \(L[z]\)
would remain a covering list in the ambient model, since
failure is nonemptiness of the Borel set
\(\{x:\forall n\;\neg(x E a_n)\}\), with its code in \(L[z]\).
Thus uncountability of the classes in the ambient model
forces the perfect-antichain alternative. This also notes
explicitly that the antichain concerns all ambient branches,
not just the old \(L[z]\) points. We credit Silver's
dichotomy for this standard step.

For any \(B\subseteq2^\omega\), consider the invariant set
\(A=[f[B]]_E\). Since \(f\) is an \(E\)-antichain embedding,
\[
f^{-1}[A]=B.
\]
By invariant \(\mathcal G\), \(A\) has \(\mathcal G\).
By property 2 of the definition of \(\mathcal G\), its
pullback \(B\) has \(\mathcal G\). Since \(B\) was arbitrary,
this proves unrestricted \(\mathcal G\). \(\square\)

**Examples of the simultaneous criterion.**

* Universal measurability: measurability for the completion
  of every Borel probability measure. Indeed if \(\nu\)
  is any such measure on the domain of \(f\), push it forward
  to \(\mu=f_*\nu\) on the codomain. The pullback of a Borel
  \(\mu\)-null set is Borel \(\nu\)-null, so \(\mu\)-completion
  measurability of \(A\) implies \(\nu\)-completion
  measurability of \(f^{-1}[A]\).
* Marczewski (Sacks) measurability: for each nonempty perfect
  \(P\subseteq 2^\omega\) some nonempty perfect \(Q\subseteq P\)
  is either contained in \(A\) or disjoint from \(A\). For
  any continuous injection \(f\), the image of \(P\) is compact
  perfect, so the perfect homogeneous set for \(A\) inside
  \(f[P]\) pulls back to the required one. Borel sets have
  this property, since their restriction to \(P\) has the
  Baire property and one side contains a dense \(G_\delta\)
  subset of some nonempty relatively open part of \(P\);
  a perfect homogeneous subset follows by countable fusion.
* Universal Baireness in the topological definition:
  preimages under continuous maps from compact Hausdorff
  spaces have the Baire property. Composition of continuous
  maps immediately proves condition 2, and Borel sets have
  this property.
* The property that the inverse image under every Cantor
  embedding has the Baire property is another example,
  independently of the stronger universally Baire definition.

The criterion is model-wise: for an embedding-hereditary
property that is not universal in a particular model,
invariant regularity holds precisely for the countable-class-number
relations. For a model where the property is universal both
sides of the implication trivially hold.

There is a genuine distinction between the criteria in Theorem 1
and Theorem 2. The former counts the points belonging to
countable classes; the latter counts all classes regardless
of their sizes. PSP need not be hereditary under embedded pullback:
a set with a perfect subset away from a given embedded perfect
set may have an arbitrary intersection with that embedded set.

Ordinary Baire property and ordinary Lebesgue measurability
are **not** included here: an arbitrary subset of a
closed nowhere dense null Cantor copy has both properties in
the ambient space, while its pullback by a homeomorphism onto
that copy can be any set of reals. In ZFC choose such a
pullback without the respective property. Thus the transfer
for these ordinary properties is not proved by our argument.
The open-ended source question also includes other notions
which may not satisfy our definition; we do not claim they
have been classified.

## 4. Novelty and precise scope audit (2026-12-29)

* Original published version checked in full: Theorem 3.1
  concerns countable analytic equivalence relations and
  Q4.4 asks about Borel equivalence relations and arbitrary
  regularity properties. Theorem 1 is an exact
  characterization for all analytic \(E\), strictly including
  relations with uncountable classes; Theorem 2 is simultaneous
  across all embedding-hereditary properties. Earlier
  countable-class result, Silver dichotomy, analytic perfect
  set/Baire regularity, and the Mycielski theorem are explicitly
  credited, not presented as new.
* Checked the [2019 originating MathOverflow
  discussion](https://mathoverflow.net/questions/337122/regularity-properties-of-turing-invariant-and-arbitrary-sets-of-reals);
  its displayed answer concerns only consistency of the
  Turing-invariant PSP version and does not give our
  classification. The originating paper's related
  [2021 post-publication discussion](https://mathoverflow.net/questions/392376/dependent-choices-dc-in-bf-hod-mathbbr-x-where-x-is-a-set-of-reals)
  questions the source's remark on elimination of DC. We
  deliberately retain DC exactly as stated in Q4.4 rather
  than rely on the disputed general assertion.
* Later [Hamel thesis abstract, BSL
  2024](https://doi.org/10.1017/bsl.2024.4) still specifies
  the countable analytic result. Exact-title/author/numbered
  question searches and searches for the combination of
  invariant PSP, analytic equivalence, countable classes,
  and hereditary regularity returned no directly matching
  later classification. The standard related Woodin and
  strong Turing determinacy results concern different
  assumptions and are not claimed here.
* Direct Hexagon search returned zero works for “Turing
  invariant sets”, “Hamel Horowitz Shelah”, “malq.202000005”,
  and “invariant perfect set property”. OpenAlex record
  W2997454689 reports three citing works; the subsequent
  citation-list request was rate-limited, so the citation
  search is not represented as exhaustive. The latest
  downloaded repository backlog and the earlier full-tree
  inspection contained no directly matching source or proof.
* Strict proposed count: one substantial answered branch
  under Hamel--Horowitz--Shelah Q4.4, with two exact related
  classifications as one paper record; not a claim that
  every branch of the original question, or Q4.1--Q4.3,
  has been resolved.

Status: candidate complete paper proof of the specified branches in ZF+DC, importance 4.3/5. Independent mathematical review passed on 29 December 2026, including the choice assumptions, analytic perfect-set and Mycielski arguments, and Silver dichotomy transfer by Borel emptiness absoluteness. Fresh main repository search at 18a73f4 found no corresponding Q4.4 project. External review and exhaustive citation checking are not claimed.

The related [Peng–Wu–Yu arXiv:2107.10470](https://arxiv.org/abs/2107.10470) result on strong Turing determinacy and regularity is a different hypothesis, not this mixed-equivalence-relation classification. The arXiv version labels this open-ended question Q6; use the published Q4.4 to identify the original source.
