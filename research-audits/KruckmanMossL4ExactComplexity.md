# The consequence problems for the two complement-based relational syllogistics

**Status:** complete paper proof, pending independent review.

**A paper proof answering the complexity question in §4.3 of Kruckman–Moss.** Both $\mathcal L_4$ and $\mathcal L_{4.5}$ have EXPTIME-complete finite-premise consequence. Hardness already holds with two fixed verb symbols, modal depth one in every term, only universal sentences, and a conclusion of the form `all q (not q)` with $q$ fresh. This is not a statement about a *fixed theory*.

Source: Alex Kruckman and Lawrence S. Moss, [*Exploring the Landscape of Relational Syllogistic Logics*](https://www.cambridge.org/core/journals/review-of-symbolic-logic/article/abs/exploring-the-landscape-of-relational-syllogistic-logics/7DC4F256137648C8DD056E1E9470204C), *Review of Symbolic Logic* 14 (2021), 728–765, [DOI](https://doi.org/10.1017/S1755020320000386). The accessible [author version, arXiv:1809.00656v2 §4.3](https://arxiv.org/html/1809.00656v2#S4.SS3), explicitly asks for the two exact complexities. Its §4.1 gives a 3-SAT lower bound, and §§1.5 and 5 give the EXPTIME upper bound by passage to the larger language.

## 1. The exact two source languages

A term is a noun $p$, the complement $\bar t$ of a term $t$, or a term $r\,\mathrm{all}\,t$, where $r$ is a verb. Nouns and terms denote subsets of the domain $W$. The latter term denotes the worlds $w$ with $r(w,v)$ for every $v\in t$. Interpret `all t u` by inclusion $t\subseteq u$; `some t u` means $t\cap u\ne\varnothing$. The first sentence-former alone gives $\mathcal L_4$; allowing both gives $\mathcal L_{4.5}$.

Let $R_r=(W\times W)\setminus r$. Then the abbreviation
$$
 [R_r]t := r\,\mathrm{all}\,\bar t
$$
has the usual Kripke semantics, and $\langle R_r\rangle t:=\overline{[R_r]\bar t}$. These are purely syntactic abbreviations for legal terms, not additional verbs or operations. Every independent choice of the $R_r$'s determines independent legal verb relations, by complementing them. In what follows an inclusion or equality denotes one or two occurrences of `all`, not a new sentence-former.

## 2. A global gadget for a three-literal clause

Let $U,V,Z$ be any three already-expressed terms. Fix a noun $T$ with the single constraint $\bar T\subseteq T$, so that $T=W$. For this particular clause pick a fresh noun $y$ and a fresh complement relation $S$, distinct from those for other clauses. Add the three inclusions
$$
 \bar U\subseteq[S]y,\qquad
 \bar V\subseteq[S]\bar y,\qquad
 \bar Z\subseteq\langle S\rangle T.                 \tag{1}
$$
Every world of a model of (1) satisfies at least one of $U,V,Z$: otherwise its required $S$-successor would belong to both $y$ and its complement.

Conversely, suppose $U\cup V\cup Z=W$ in a nonempty reduct. Work on $W\times\{0,1\}$, pulling back the old nouns and relations by projection (for a Kripke relation $R$, use $(w,i)R'(v,j)$ iff $wRv$). Induction gives identical truth for every old term at a world and either of its copies. Set $y=W\times\{1\}$. At any copy where $Z$ holds, put no outgoing $S$-edge. At a copy where $Z$ fails, at most one of $\bar U,\bar V$ holds; put one $S$-edge to a point of the required $y$-polarity, either polarity being allowed if neither constraint applies. Both exist. Do this independently for every clause; the same two copies suffice for all gadget nouns, but each gadget has a separate relation. Thus (1) is conservative at the level of satisfiability and preserves finite witnesses as well. The per-point incompatibility mechanism is the 3-SAT construction of Kruckman–Moss §4.1; the pullback and simultaneous expansion allow it to be used with an arbitrary modal input model instead of their one-point Boolean models.

## 3. EXPTIME lower bound

Use the standard EXPTIME-complete local-global satisfiability problem for unimodal $K$: a model must make $A$ true everywhere and $B$ true at some point. See Blackburn–van Benthem, [*Modal Logic: A Semantic Perspective*, Theorem 23](https://cs.stanford.edu/~epacuit/classes/lori-spr09/hml.pdf#page=32), which credits the universal-modality complexity results, and Spaan's [*Complexity of Modal Logics*](https://eprints.illc.uva.nl/id/eprint/1846/). It already suffices to use global SAT, but the pointed version fits the inclusion query directly.

Use one noun $p_F$ for each distinct subformula $F$ of $A$ or $B$, and one complement relation $R$ for the source box. Without loss the propositional primitives are negation and conjunction (take the usual fixed basis), and original letters can be their own names. All naming constraints are imposed at every point. Enforce
$$
 p_{\neg F}=\overline{p_F},\qquad
 p_{\Box F}=[R]p_F
$$
as mutual inclusions. For $H=F\land G$, impose $p_H\subseteq p_F,p_G$ and use (1) for $\overline{p_F}\vee\overline{p_G}\vee p_H$. If Boolean constants are used, impose $p_\top=T$ and $p_\bot=\bar T$. Force $p_A=W$ by $\bar p_A\subseteq p_A$. To demand a point satisfying $B$, take a fresh noun $q$ and include $q\subseteq p_B$. The query is $q\subseteq\bar q$; failing it says $q\ne\varnothing$.

If the syllogistic consequence fails, section 2 makes all Boolean constraints correct, the modal definitions are correct by the complement convention, and induction identifies $p_F$ with the corresponding formula truth set. A point of $q$ witnesses $B$. Conversely take a pointed source model satisfying $A$ globally, duplicate it once by projection, assign all $p_F$'s according to their truth sets, and expand independently by (1), interpreting $q$ as the copies of the witness. Hence
$$
 (A,B)\text{ is locally-globally satisfiable}
 \quad\Longleftrightarrow\quad
 \Gamma\not\models\mathrm{all}\,q\,\bar q.
$$
All premises use only `all`. There are linearly many instances and each is of bounded symbolic length aside from its identifiers. This gives EXPTIME-hardness of nonconsequence and therefore also of consequence, since deterministic EXPTIME is closed under complement.

## 4. Just two verb names; just depth one

The many relations used above can be reduced to two independently of the clauses. Suppose a finite instance has complement relations $R_0,\ldots,R_{m-1}$ for $m\ge1$. Introduce exactly two new complement relations $P,Q$. For a Roman-letter word, paths follow the relations from left to right; thus the word
$$
 \pi_i=Q^m P Q^i P
$$
gives the nested box $[Q]^m[P][Q]^i[P]$. Translate every old noun as itself, complement homomorphically, and the term $r_i\,\mathrm{all}\,t$ as $[\pi_i]\overline{t^*}$; translate the sentence-formers by their operand terms. The term translation never duplicates an operand.

For the forward model, take $W\times\{0,\ldots,m}$. Put a unique $Q$-edge $(w,k)\mapsto(w,\max(k-1,0))$. The $P$-edges out of $(w,0)$ go exactly to $(w,m)$; out of $(w,m-i)$ they go exactly to the $(v,0)$ for $wR_i v$. These are disjoint cases because $m-i\ge1$. Following $\pi_i$ from any copy of $w$ yields exactly the zero-level copies of its old $R_i$-successors. Pull the nouns back and induct to preserve all terms and inclusions, including the query. In the reverse direction on *any* two-verb model, interpret $R_i$ directly as the relation of the word $\pi_i$, and hence $r_i$ as its complement. Induction preserves every translated term on the same domain. The reduction preserves finite models in both directions.

To restore depth one, give a fresh noun $x_t$ to each non-atomic translated subterm $t$. Its definition is a pair of inclusions identifying it with the appropriate one-step term over the noun naming the immediate operand, or with the complement of that noun for a complementation step. Every interpretation expands to these definitions, and every expansion satisfies them only when these names have the asserted interpretations. Replace the terms of the translated premises by their names, leaving the unchanged depth-zero query `all q (not q)` as written. The two fixed verbs remain the only verbs; every defining premise has at most one verb operation in either term. Each word length is $O(m)$, so the translation and subsequent flattening are polynomial in the original instance size.

## 5. Upper bound

One may use the larger-fragment upper bound in the source. Here is also a direct bound. Given a finite set of premises and a query, take finitely many subformulas of their term translations into normal multimodal $K$, and both signs of each. A complete Boolean-consistent local type picks signs for all of them. Keep initially those types satisfying every universal premise. For each $[R]a$ false at a type $s$, require a remaining type $t$ with $a$ false and with all operands of the $[R]b$ boxes true at $s$ true at $t$. Iteratively remove types for which this is impossible until stationary.

Actual models' types survive every step. Conversely on the surviving types put an $R$-edge precisely when all operands of the positive $R$-boxes at its source are true at its target. These edges and the required witnesses prove the usual truth lemma by induction, so universal premises hold. Each existential premise needs one surviving type witnessing both its terms; the same canonical model contains all of these. A universal query fails exactly when this satisfiability check succeeds and a type witnesses its left term and refutes its right. An existential query fails exactly when the check succeeds with the additional universal premise forbidding its two terms to coexist. The empty-domain convention causes no difficulty: if there are no surviving types and no existential requirements, the canonical domain is empty; it witnesses falsity only of an existential query, not of a universal one. There are at most exponentially many types, and the deletion pass and tests take time polynomial in their number and the input length.

This proves the claimed exact bounds. The scope is the finite-premise consequence problems in §4.3, not validity without premises or the complexity of a fixed input vocabulary of nouns. The separate proof-system issue raised there is not used.
