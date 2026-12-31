# Second-order validity and the exact computational complexity of filter-extension stability

**Candidate paper result, 31 December 2026.** We give a computational characterization of the unrestricted first-order preservation problem in Goranko, [Filter and Ultrafilter Extensions of Structures: Universal algebraic and Logical Aspects, end of §8.1 and §9(3)](https://arxiv.org/html/2612.30836v1#S8.SS1). This is not a proposed first-order syntactic normal form. It proves a barrier to effective characterization stronger than the previously known failure of recursive enumerability.

## 1. Statement and conventions

Throughout, structures have nonempty universes, finitary signatures and actual logical equality; work in ZFC, with full second-order semantics. Let \(\mathrm{VAL}_2\) be the set of valid relational second-order sentences, across finite signatures. Let \(\mathrm{Stab}_T\) be the set of first-order sentences \(\varphi\) such that \(A\models\varphi\) implies \(T(A)\models\varphi\) for every structure in the signature of \(\varphi\).

**Theorem.** For each of the following extensions \(T\), the sets \(\mathrm{Stab}_T\) and \(\mathrm{VAL}_2\) are computably many-one equivalent:

1. The ultrafilter extension of Goranko Definitions 4 and 13 (weak relations and the ordered function extension (3.4)).
2. The strong ultrafilter extension, with iterated ultrafilter quantification for relations and functions, as in Saveliev–Shelah [2019, Definition 1.2](https://arxiv.org/abs/1712.06198v2).
3. Goranko's proper-filter extension and its restriction to proper principal filters.

For (1) and (2) the lower bound already holds in one fixed finite purely relational signature of arity at most two. For (3) one fixed finite signature with unary/binary predicates and one binary operation suffices. For (1), replacing the canonical selector for functions by universal quantification over all admissible selectors gives the same complexity (see §6).

In particular each stability set is outside every finite level of the analytical hierarchy. This addresses the full first-order computational problem, not merely atomic identities.

For a predicate \(R\subseteq A^r\), the weak ultrafilter extension holds at \(u_1,\ldots,u_r\) iff
\[
\forall X_i\in u_i\ \big(R\cap(X_1\times\cdots\times X_r)\ne\varnothing\big).
\tag{1}
\]
Indeed, Goranko (3.2) requires the coordinate projection of the relation with the other coordinates restricted to their selected sets to belong to the corresponding ultrafilter. This implies (1); if the projection were not in that ultrafilter, its complement would contradict (1). Thus (1) agrees exactly with Definition 4, not with the different condition that a rectangle be contained in \(R\). For proper filters in general use all the projection-membership conditions (3.2), not (1).

The strong relation extension is \((u_1 x_1)\cdots(u_r x_r)R(\bar x)\), where \((u x)\chi\) means that the set of \(x\) satisfying \(\chi\) belongs to \(u\). The canonical ultrafilter extension of a function is specified by
\[
B\in F^U(\bar u)\iff (u_1 x_1)\cdots(u_r x_r)[F(\bar x)\in B].
\tag{2}
\]
The proper-filter extension of a function satisfies
\[
B\in F^f(\bar p)\iff
\exists X_i\in p_i\ [F[X_1,\ldots,X_r]\subseteq B].
\tag{3}
\]
The first and third notions are respectively Definition 4 / (3.4), and Definitions 1, 6 / (3.3) of Goranko's paper.

## 2. Full relation codes from ultrafilter extensions

Given any second-order sentence \(\theta\) of relational signature \(\tau\), extend the signature by fresh binary \(R\), unary \(P\), and for each positive relation-variable arity \(n\) in \(\theta\), a unary code sort \(S_n\) and an \((n+1)\)-ary incidence predicate \(E_n(\bar a,s)\). Write \(I(x):=P(x)\land\neg R(x,x)\).

Let \(\alpha\) be the following finite first-order adequacy sentence:

* \(R\) contains every off-diagonal pair.
* \(I\) is nonempty.
* For each \(n\), there exists a code \(s\in S_n\) whose incidence over \(I^n\) is all of \(I^n\). For each code \(s\in S_n\) and tuple \(\bar a\in I^n\), there exists a code \(t\in S_n\) such that
\[
\forall\bar b\in I^n\quad E_n(\bar b,t)\leftrightarrow
(E_n(\bar b,s)\land\bar b\ne\bar a).
\tag{4}
\]
Thus every cofinite subset of \(I^n\) has a code; no extensionality of codes is required.

Suppose \(A\models\alpha\). In either ultrafilter extension, \(R^U\) contains every off-diagonal pair of ultrafilters, and every nonprincipal ultrafilter has an \(R^U\)-loop. For the weak extension, any two large sets for distinct ultrafilters contain some distinct pair of elements (otherwise both would be the same singleton), and so do any two large sets of a nonprincipal ultrafilter. For the strong extension, if the second ultrafilter is nonprincipal then for every first coordinate the co-singleton of that coordinate is large. If the second is principal at \(b\), the first must differ from it for off-diagonality, and then \(A\setminus\{b\}\) is large in the first. On principal ultrafilters the relation restricts exactly to \(R\). Since unary predicates lift by membership, \(I^{U(A)}\) is therefore exactly the principal image of \(I^A\), preserving its entire relational \(\tau\)-structure.

For principal arguments \(\bar i\) from \(I\) and an ultrafilter \(u\) containing \(S_n\), both relation extensions satisfy
\[
E_n^U(\bar i^{\rm pr},u)\iff
\{s:E_n(\bar i,s)\}\in u.
\tag{5}
\]
For (1) use the singleton rectangles in principal coordinates and the ultrafilter intersection property; for the strong extension the corresponding nested quantifiers reduce to evaluation on the principal arguments.

Every relation \(X\subseteq I^n\) is consequently represented by some such \(u\). Indeed, for each \(\bar i\in I^n\) require the fiber in (5) if \(\bar i\in X\) and its complement otherwise, also requiring \(S_n\). Any finite collection of these requirements is met by a cofinite code obtained by deleting just the finitely many forbidden tuples, using (4). Extend the family to an ultrafilter. Conversely every code ultrafilter defines some relation on \(I^n\). Thus \(U(A)\) satisfies (4) and the full-code axiom, and \(U(A)\models\alpha\).

Translate \(\theta\) into a first-order formula \(\theta^*\) in the enlarged signature: individuals are quantified over \(I\), each relation variable of arity \(n\) over \(S_n\), and its applications become incidence atoms. Use extensional equality of codes on \(I^n\) if relation equality occurs. The original vocabulary is evaluated on \(I\). By induction on formulas, fullness and the principal-image result give
\[
U(A)\models\theta^*\quad\Longleftrightarrow\quad
A\!\upharpoonright\!I\models_{\rm full}\theta.
\tag{6}
\]
No assertion of unique code representatives is needed, because the translation depends only on their incidence.

Set
\[
\varphi_\theta=\alpha\land
\big(\neg\exists x\ R(x,x)\ \lor\ \theta^*\big).
\tag{7}
\]
If \(\theta\) is full second-order valid, then any model of (7) has its ultrafilter extension satisfying \(\alpha\) and \(\theta^*\). Thus (7) is stable.

Conversely, if \(\theta\) fails in a nonempty structure \(M\), construct \(A\) as a disjoint union of its universe (the predicate \(P\)), sorts of codes for every cofinite relation of each required arity, and enough dummy points to make \(A\) infinite. Interpret \(\tau\) on \(M\) as given, incidence by actual membership, and take \(R\) to be literal disequality on \(A\). Then \(A\models\alpha\), has no \(R\)-loops, and satisfies (7). Its extension has a nonprincipal ultrafilter and hence an \(R^U\)-loop, whereas (6) says that \(\theta^*\) fails. This proves the lower reduction for both weak and strong ultrafilter extensions.

## 3. One fixed unary/binary signature suffices

We give an elementary preliminary reduction of full relational second-order validity to full monadic second-order validity in a fixed signature \(\{J,L,H,E\}\), with \(J\) unary and the other relations binary.

Impose that \(J\) is nonempty, that the first and second coordinate relations \(L(z,x),H(z,y)\) are functional in the second argument for fixed \(z\), and that every pair \((x,y)\) has exactly one such code \(z\). This yields an injective total pairing operation, and hence injective codes of ordered tuples of every fixed positive arity by iteration (the length-one code is the element itself). For a finite input signature \(\{R_1,\ldots,R_m\}\), universally quantify distinct first-order tags \(c_j\) and interpret \(R_j(\bar x)\) as \(E(c_j,\operatorname{code}_{n_j}(\bar x))\). All individual quantifiers of the input are relativized to \(J\). A quantified \(n\)-ary relation variable is now a unary second-order variable on the whole code universe, applied to \(\operatorname{code}_n(\bar x)\); injectivity guarantees that every relation on \(J^n\) occurs in this way. Relation equality can be eliminated in favor of pointwise equivalence. Nullary symbols, if allowed, can first be replaced by predicates of a dummy individual with the appropriate constancy condition.

The new monadic sentence is the implication from the pairing/tag adequacy to this translation, universally quantified over tags. Every adequate structure induces an original \(\tau\)-structure. Conversely every countermodel of the original sentence embeds as \(J\) in an infinite universe with an injective pairing operation and enough tags, with the \(E\)-rows chosen accordingly. Hence the new sentence is valid exactly when the old one is. All the interpretations just described are effective; functional notation for tuple codes is a definitional abbreviation for first-order quantification using the relational pairing axioms.

Apply §2 to this fixed monadic signature, needing only one unary code sort and a binary incidence predicate. This proves the claimed lower bound with a single fixed unary/binary relational vocabulary.

## 4. Proper-filter and proper principal-filter extensions

The off-diagonal condition used in §2 need not hold between distinct proper filters; we change the marker rather than transplant that argument. Add fresh unary predicates \(P,D\) and a binary operation \(m\). The marker axiom is now
\[
\forall x\forall y\ (x\ne y\to\neg P(m(x,y))),\qquad
I(x):=D(x)\land P(m(x,x)).
\tag{8}
\]
Use the remaining code axioms in \(\alpha\) unaltered, including the full-code and deletion conditions (4).

By (3) and (8), if \(P(m^f(p,q))\) then there exist nonempty sets \(X\in p,Y\in q\) all of whose cross-pairs have equal coordinates. Necessarily \(X=Y=\{a\}\), and properness gives \(p=q=a^{\rm pr}\). Thus (8) is preserved, and \(I^{f(A)}\) is exactly the principal image of \(I^A\). All other first-order symbols of the original relational signature restrict on principals to their original values.

With principal individual coordinates and any proper code filter \(p\), the exact analogue of (5) holds:
\[
E_n^f(\bar i^{\rm pr},p)\iff
\{s:E_n(\bar i,s)\}\in p.
\tag{9}
\]
The projection-membership condition for the code coordinate, with singleton individual sets, gives necessity. Conversely if the fiber is in \(p\), it meets every member of \(p\); choosing the indicated principal individuals and a witness from this intersection verifies each other coordinate's projection condition. The code-coordinate condition for arbitrary principal large sets follows by monotonicity.

For any \(X\subseteq I^n\), choose a nonempty collection \(K\subseteq S_n\) of codes of the co-singleton relations \(I^n\setminus\{t\}\) for \(t\notin X\), or a full code alone if \(X=I^n\). Their intersection is exactly \(X\). The proper principal filter generated by \(K\) contains an incidence fiber precisely when all its elements in \(K\) belong to that fiber. By (9) it represents exactly \(X\). This also proves fullness in the extension by all proper filters, since it includes principal filters. The adequacy axioms and (6) therefore hold in both extensions, with \(f\) replacing \(U\).

Use (7) with its disjunct \(\neg\exists x R(x,x)\) replaced by \(\forall x P(m(x,x))\), and the new adequacy sentence including (8). A valid \(\theta\) again yields a stable sentence. For a countermodel of \(\theta\), construct the set-coded structure as before, tag the original individuals by \(D\), make the universe contain at least two elements, and choose two distinguished elements \(b_+,b_-\) with \(P=\{b_+\}\), setting \(m(x,x)=b_+\) and \(m(x,y)=b_-\) for distinct arguments. The model satisfies the diagonal disjunct, but its proper principal-filter extension contains the filter generated by a two-element set. By the singleton argument following (8), that filter does not satisfy the diagonal condition. Since (6) fails, the sentence is not stable. The same witness works for the extension by all proper filters.

This establishes both lower bounds under exactly the proper-filter conventions of Goranko. We make no claim here about the optional improper-filter convention.

## 5. Uniform reduction in the other direction

Let \(\varphi\) be any first-order sentence. Use a second-order relational signature with disjoint sorts \(A,B\), a membership relation \(\epsilon\subseteq A\times B\), and the original signature on \(A\) (functions can be represented by their functional graphs). The power adequacy axioms require nonempty \(A\), extensionality on \(B\), and
\[
\forall X\subseteq A\ \exists b\in B\ \forall a\in A(\epsilon(a,b)\leftrightarrow X(a)).
\tag{10}
\]
Here the initial quantifier is full monadic second-order quantification. Therefore the membership structure identifies \(B\) exactly with \(\mathcal P(A)\). Add the ordinary totality and uniqueness axioms for the graph of each function symbol. Every original structure admits such an expansion.

An ultrafilter variable is represented by a monadic second-order predicate on \(B\) satisfying the elementary filter axioms: it contains the full set, excludes the empty set, is upward closed, closed under intersection, and contains every set or its complement. All set operations and inclusion on \(B\) are expressed via \(\epsilon\); a proper filter is obtained by dropping the last condition. A principal filter is obtained by requiring additionally that it consist exactly of supersets of a particular nonempty code. Hence the domains of the extensions are defined exactly, not merely by sufficient conditions.

For ultrafilters the weak relation condition (1) is translated directly by quantifying over codes \(b_i\) belonging to predicates \(U_i\) and over individual witnesses in their rectangle. The strong relation condition and (2) use nested quantification, translated recursively by
\[
(U a)\chi(a)\quad\rightsquigarrow\quad
\exists b\in B\ [U(b)\land
\forall a\in A(\epsilon(a,b)\leftrightarrow\chi(a))].
\tag{11}
\]
Existence and uniqueness of the code used here follow from (10) and extensionality, including when \(\chi\) contains second-order parameters. Formula (2) then specifies the membership of every code in the output ultrafilter. Constants specify principal filters.

For proper filters translate each coordinate condition (3.2) by its image membership condition, using (11)'s membership-of-a-definable-set principle with a filter predicate. Translate (3) literally: the output contains a code iff suitable input-member codes have their Cartesian image included in it. Principal filters are handled by the stated domain restriction. The interpreted operations are exactly the ones defined by the source.

An induction on terms expresses evaluation by an existential monadic predicate for the result satisfying its operation graph; such a result is unique and belongs to the interpreted domain, by the definitions of the extensions. Equality is extensional equality of monadic predicates. An induction on formulas, replacing individual quantification in the interpreted structure by monadic second-order quantification restricted to the corresponding filter or ultrafilter predicate, gives a second-order translation \(\varphi^{T}\) expressing truth in \(T(A)\). The ordinary base truth \(\varphi^A\) is first-order relativization to \(A\).

Thus \(\varphi\in\mathrm{Stab}_T\) holds exactly when
\[
(\text{power adequacy}\land\varphi^A)\to\varphi^T
\tag{12}
\]
is valid with full second-order semantics. This transformation is computable and uses only relation symbols after relationalization, proving the upper reduction.

## 6. Selector variants and complexity consequences

The lower reduction of §2 uses no function symbols and so is unaffected by choices of function extension. Goranko §3.2 proposes the canonical selector (3.4), while also discussing selecting any ultrafilter extending the filter-valued result (3.3). If one defines stability to quantify universally over all such admissible selectors, add a third sort coding \(\mathcal P(B)\), with another instance of (10). Ultrafilters can now be first-order objects in that sort. Represent each selector by an ordinary functional graph on the definable ultrafilter domain; impose that its graph values include the filter-valued result (3.3), and include the base constant requirements. Quantify over all resulting expansions by taking validity of the implication from these axioms and base truth to extended truth. Every admissible selection is represented, and every adequate expansion gives one. The same upper and lower bounds follow. This is a theorem for the specified universal selection notion, not for arbitrary unspecified external selection rules.

Since full second-order Peano axioms are categorical, truth of second-order arithmetic many-one reduces to \(\mathrm{VAL}_2\) by mapping a sentence to the implication from these axioms to that sentence. The truth set of all second-order arithmetic sentences is not definable by any single second-order arithmetic formula (the diagonal lemma applies to the effective syntax). In particular it belongs to no finite level of the analytical hierarchy. By our lower reduction, the same holds for the stability sets, including in the fixed signatures of §§3–4. For first-order formulas with free variables, interpreted on the original base assignment and its image under the principal embedding, the same upper reduction universally quantifies the tuple of base individuals and interprets each assigned extension individual as its principal filter or ultrafilter. The sentence lower bound still applies.

No effective list, nor any list defined at a fixed analytical hierarchy level and then closed under ordinary first-order equivalence, can exhaust these stable first-order sentences: equivalence of first-order sentences is recursively enumerable, and the resulting closure would still be analytical at a finite level.

## 7. Source comparison and scope

The prior [ten Cate (2004)](https://eprints.illc.uva.nl/id/document/340) establishes non-recursive enumerability of first-order sentences preserved by the ordinary modal/weak ultrafilter extension, via a finite-model/periodic-tiling reduction; the use of disequality loops there is explicitly credited. [Molnár's 2023 seminar announcement](https://lps.elte.hu/lps/2023-2024/November/) reports non-recursive enumerability for the model-theoretic type, answering a Saveliev 2012 question. We do not claim first non-enumerability. Saveliev–Shelah (2019) show failure of preservation of elementary equivalence, a different result. [Poliakov–Saveliev (2021)](https://arxiv.org/abs/1812.06248) distinguish the two types. The present reduction uses existing ultrafilter/filter machinery and principal markers, plus the finite/cofinite-code adequacy and full-semantics translation; its new claim is the exact two-way computability equivalence to full second-order validity, including proper/principal-filter extensions and fixed signatures. A bounded literature search on those formulations found no matching theorem. Molnár's [2024 dissertation](https://doi.org/10.15476/ELTE.2024.081) and the full text of Saveliev's older proceedings were not accessible in this search; priority remains to be checked more widely.

The conclusion is computational, not a positive first-order syntactic characterization of the entire stable fragment. It is independent of the atomic alignment criterion in the companion paper. We do not duplicate that equational result or claim to settle all modally-definable preservation questions.

**Provisional v1.3 assessment:** K=4.1, A=4.3, I=4.6, D=4.1, T=4.6, effective A=4.3, total 4.34. The amplitude reflects exact computational characterization rather than an all-formula first-order normal form; the increment compares with known non-enumerability; the downstream consequence excludes every finite analytical level and transfers full-SO hardness to both ultrafilter types and two filter extensions; the method is uniform for arbitrary signatures. This is an internal candidate assessment, not an independent rating or peer-reviewed finding.
