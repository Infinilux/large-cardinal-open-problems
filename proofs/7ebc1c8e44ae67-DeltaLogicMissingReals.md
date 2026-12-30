# Two nontrivial Delta-logic inner models which omit reals

**Question answered.** Jouko Väänänen and Ur Ya'ar, *Inner models from
extended logics and the Delta-operation*,
[arXiv:2508.07892v3](https://arxiv.org/pdf/2508.07892v3#page=15)
(3 March 2026), Question 34(3), p. 15, asks whether the inner models
\(C(\Delta(Q_1))\) and \(C(\Delta(Q_1,W))\) necessarily contain every real.
Here \(Q_1\) means "there are uncountably many" and \(W\) is the
well-ordering quantifier. The notation omits \(L\) in the arguments of
\(C\), as in the source.

The literal answer is negative in a Cohen extension of \(L\), by
the source's Fact 8. We prove the stronger consistency result below,
where both models are nontrivial at once. The proof combines the
source's own forcing construction with Laver's preservation theorem;
it is not a claim that either of the underlying forcing results is new.

## Theorem

Relative to ZFC, it is consistent that
\[
 L\subsetneq C(\Delta(Q_1))
 \subseteq C(\Delta(Q_1,W))
 \subsetneq V
\]
and that a single nonconstructible real belongs to both Delta-logic
inner models while a single other real belongs to neither.

No large cardinal assumption is used.

## 1. The HOD upper bound

By Definition 1 of the source, the sentences of a Delta-logic are pairs
of sentences of its original logic whose reduct classes are complementary
in the ambient universe. For \(L(Q_1)\) and \(L(Q_1,W)\), the finite
syntactic expressions and their satisfaction predicates are definable
in set theory without parameters. The test for a pair of such
expressions to be a Delta-sentence is also a parameter-free
set-theoretic predicate, although it need not be absolute between
universes. Additional vocabulary symbols in a finite expression can
always be renamed to a fixed finite canonical list. For the
constructible hierarchy, the base vocabulary consists of membership
and finitely many distinguished parameters. Thus the relevant
syntactic expression codes are hereditarily ordinal definable.
The source's Fact 8 (p. 4) applies:
\[
 C(\Delta(Q_1))\subseteq C(\Delta(Q_1,W))\subseteq \mathrm{HOD}.
 \tag{1}
\]
The first inclusion is monotonicity of the Delta-operation:
the two witnessing sentences for a Delta-definition in \(L(Q_1)\)
are also sentences of \(L(Q_1,W)\).

In any set-forcing extension \(M[G]\) by a weakly homogeneous forcing
\(\mathbb P\in M\), new ordinal-definable subsets of ordinals cannot
appear over \(M\). Indeed, a sentence of the forcing language with
only checked ordinal parameters cannot have two conditions forcing
opposite truth values: an automorphism witnessing weak homogeneity
preserves these checked names. If \(r\subseteq\omega\) is defined
uniquely from ordinals in \(M[G]\), then each assertion that \(n\)
belongs to the unique object so defined is decided by the top
condition, and \(r\) is recovered by Separation in \(M\) using the
forcing relation. In particular,
\[
 \mathbb R\cap\mathrm{HOD}^{M[G]}\subseteq M.       \tag{2}
\]
This real-valued consequence needs no definability assumption on
\(\mathbb P\) in \(M\).

Taking \(M=L\) and Cohen forcing, (1) and (2) already answer the
literal question. The following argument ensures that both models
are strictly larger than \(L\).

## 2. A universally valid Delta-definition for the coding trees

The Delta-syntax is evaluated on **all structures** in the given
vocabulary, not just on the transitive sets of a constructible
hierarchy. We include a guard so this point is explicit.

Work temporarily in a ZFC universe in which every \(\omega_1\)-Aronszajn
tree is special. Consider structures with interpreted sorts \(O,T\),
strict relations \(<_{O},<_{T}\), and a map \(h:T\to O\).
Let \(\Gamma\) be the following finite \(L(Q_1)\)-condition:

* \(O\) is a linear order, is uncountable, and every proper initial
  segment \(\{l\in O:l<_{O}l_0\}\) is countable;
* \(<_{T}\) is a strict partial order whose predecessor sets are linearly
  ordered;
* \(h\) is onto \(O\), its fibers are countable, and \(h(s)<_{O}h(t)\)
  whenever \(s<_{T}t\);
* for every \(t\in T\) and \(l<_{O}h(t)\), \(t\) has exactly one
  predecessor of level \(l\).

These conditions only involve ordinary first-order logic and
\(Q_1\) (for countability use the negation of \(Q_1\)).
We deliberately do not require the interpreted order \(O\) to be
well-ordered.

**Lemma.** In any structure satisfying \(\Gamma\), either \(T\) has
an uncountable chain, or \(T\) admits a map to a countable set which
takes different values on distinct comparable nodes, and these
alternatives are exclusive.

**Proof.** Any countable subset of \(O\) has a strict upper bound;
otherwise its downwards closure is all of \(O\), a countable union
of countable initial segments with endpoints. Recursively choose a
strictly increasing sequence \(\langle c_\alpha:\alpha<\omega_1\rangle\)
in \(O\). This is cofinal: an upper bound would have an uncountable
proper initial segment (if the sequence is not cofinal, there is
a strict upper bound). Thus set
\[
 i(t)=\min\{\alpha<\omega_1:h(t)\le_O c_\alpha\}.
\]
For \(\beta<i(t)\), let \(t_\beta\) be the unique predecessor of \(t\)
on level \(c_\beta\). The sequence
\[
 \sigma(t)=\langle t_\beta:\beta<i(t)\rangle
\]
is an increasing chain in \(T\). Define \(U=\{\sigma(t):t\in T\}\)
ordered by strict sequence extension.

If \(\beta<i(t)\), then \(i(t_\beta)=\beta\), and uniqueness of
predecessors gives
\(\sigma(t_\beta)=\sigma(t)\restriction\beta\). Hence \(U\) is
closed under taking proper initial segments. Its \(\alpha\)-th
level is countable: its members come from nodes \(t\) with
\(i(t)=\alpha\), so \(h(t)\le_O c_\alpha\); these are a countable
union of countable fibers. The height of \(U\) is \(\omega_1\) since
\(h\) is onto and the levels \(c_\alpha\) occur. If \(U\) has an
uncountable chain, its union is a coherent sequence of length
\(\omega_1\) of distinct, increasing nodes of \(T\). Thus if \(T\)
has no uncountable chain, \(U\) is an ordinary Aronszajn tree.

By the ambient hypothesis, fix a specializing function
\(d:U\to\omega\). For each \(\alpha<\omega_1\), choose an injection
\(e_\alpha:\{t:i(t)=\alpha\}\to\omega\); the sets are countable
as above. If \(s<_{T}t\) and \(i(s)<i(t)\), then
\(\sigma(s)\) is a proper initial segment of \(\sigma(t)\),
again by uniqueness of predecessors. If their indices agree,
\(e_{i(s)}(s)\ne e_{i(t)}(t)\).
Consequently
\[
 t\longmapsto (d(\sigma(t)),e_{i(t)}(t))
\]
is a specializing function into the countable set
\(\omega\times\omega\). Conversely a specializing function into
a countable set precludes an uncountable chain. This proves the
lemma. \(\square\)

We now have complementary \(\Sigma(L(Q_1))\)-definitions on the
class of **all** structures in the fixed vocabulary:

* positive: \(\Gamma\) holds and a new unary predicate names an
  uncountable chain in \(T\);
* negative: either \(\Gamma\) fails, or \(\Gamma\) holds and
  a new countable sort and function name a specializing function
  on \(T\).

The second condition uses the source's allowance of added sorts
(Definition 1, p. 2). Countability of this sort is expressed by
\(\neg Q_1\). The tree and chain assertions are first-order.
In the guard-failure case, the added symbols can be interpreted
arbitrarily. For a guarded structure, the lemma proves that
exactly one of the two reduct classes contains it. Therefore the
two witnessing sentences really form a legal \(\Delta(L(Q_1))\)
formula, denoted by \(\Phi\), in this ambient universe. In
particular, \(\Phi\) recognizes the existence of an uncountable
branch in every genuine \(\omega_1\)-tree with countable levels
and height \(\omega_1\).

The same construction works with the sorts and relations
interpreted by fixed first-order formulas in the vocabulary of
set theory with distinguished parameters. Substitute these
formulas for the guarded relations, relativize all quantifiers
including \(Q_1\) to the interpreted sorts, and require the
interpreted graph of \(h\) to be an actual function in \(\Gamma\).
For arbitrary possibly non-well-founded membership structures
the interpreted relations are still ordinary relations on
subsets of their domain, and the guard and the preceding lemma
still ensure complementarity. For actual transitive sets
containing the set codes for the tree, levels and relations, the
interpretation gives the literal sets and relations encoded.
One may also use an index constant to select a tree and its
level map from a fixed sequence. Add a guard for a valid index
and valid codes; all guard failures belong to the negative
class.

Here is the resulting coding observation. Suppose that
\(\vec T=\langle T_n:n<\omega\rangle\in L\) is a sequence of
ground-model \(\omega_1^L\)-trees, and that in a universe with
\(\omega_1^L=\omega_1\) each \(T_n\) still has countable levels and
height \(\omega_1\). The associated level maps and relations
are in \(L\). If every Aronszajn tree is special in the ambient
universe, then
\[
 \{n<\omega:T_n\text{ has an uncountable branch}\}
       \in C(\Delta(Q_1)).                         \tag{3}
\]
In fact, all the constructible codes just mentioned belong to
\(C(\Delta(Q_1))\). Take a transitive level of its hierarchy
containing these codes and \(\omega\). At that level the
formula \(\Phi\), with index as a free variable, computes the
set on the left side of (3). Its witnesses are evaluated
externally by the logic, not required to belong to the
transitive level. Restricting the definable subset of the
level to indices in \(\omega\) gives the displayed real in
the next level. This explicitly supplies the universal
syntax issue behind the source's Claim 19.

## 3. Constructing the nontrivial example

Start in \(L\). Use the construction in the proof of
Theorem 16 (including Lemma 18 and Claim 19, pp. 6--8) of
Väänänen--Ya'ar. In brief, choose the constructible independent
Suslin trees \(\langle T_n:n<\omega\rangle\) cited there from
Abraham--Shelah's Theorem 7.3. Add a Cohen real \(a\subseteq\omega\)
over \(L\); in the extension use the mixed finite-support
product to add a cofinal branch to \(T_n\) for \(n\in a\), and to
specialize \(T_n\) for \(n\notin a\).
The source proves that this forcing preserves \(\omega_1^L\).
Finally force Martin's axiom together with the failure of CH
by the usual ccc iteration, obtaining \(M\). We need only the
instance \(\mathrm{MA}_{\omega_1}\) in \(M\).
In particular \(\omega_1^M=\omega_1^L\), and
\[
 a=\{n<\omega:T_n\text{ has an uncountable branch in }M\}.
 \tag{4}
\]
The two witnesses for the truth and falsity of each bit,
respectively a cofinal branch and a specializing function,
are sets of \(M\).

Now force over \(M\) with the probability measure algebra of
Cantor space to add one random real \(b\); let \(V'=M[b]\).
It is ccc and thus preserves \(\omega_1\); the witnesses from
(4) persist, so the same equation holds in \(V'\).

The substantial preservation input is Laver's theorem:
if a ground model satisfies \(\mathrm{MA}_{\omega_1}\), its
random-real extension satisfies that every Aronszajn tree is
special. This concerns **every** Aronszajn tree in the
extension, including new trees. A published proof of the
general measure-algebra version is D. H. Fremlin, *Measure
Theory*, volume 5, Chapter 55,
[Proposition 553M](https://www1.essex.ac.uk/maths/people/fremlin/chap55.pdf#page=52),
with proof on printed pp. 52--54, explicitly attributed to
Laver (1987). Its assumption
\(\mathfrak m>\omega_1\) is \(\mathrm{MA}_{\omega_1}\), with the
notation defined in
[517O and 517B](https://www1.essex.ac.uk/maths/people/fremlin/chap51.ro.pdf#page=24).
The original reference is R. Laver, *Random reals and Souslin
trees*, Proceedings of the AMS **100** (1987), 531--534,
[DOI 10.1090/S0002-9939-1987-0891159-4](https://doi.org/10.1090/S0002-9939-1987-0891159-4).

Applying (3) in \(V'\) therefore yields
\[
 a\in C(\Delta(Q_1))^{V'}\subseteq C(\Delta(Q_1,W))^{V'}.
\]
Since \(a\) is Cohen generic over \(L\), \(a\notin L\).

On the other hand the random-real forcing is weakly homogeneous:
write its conditions as equivalence classes of positive-measure
Borel subsets of the compact group \(2^\omega\), with its
uniform probability measure \(\mu\).
Translations \(x\mapsto x+u\) preserve the measure algebra.
For positive-measure \(A,B\),
\[
 \int_{2^\omega}\mu((A+u)\cap B)\,d\mu(u)
    =\mu(A)\mu(B)>0.
\]
Thus some translation sends the first condition to a condition
compatible with the second. Equation (2) gives
\(\mathbb R\cap \mathrm{HOD}^{V'}\subseteq M\).
The new random real \(b\) is not in \(M\) (for any old real the
singleton is null), hence \(b\notin\mathrm{HOD}^{V'}\).
Equation (1) excludes \(b\) from both Delta-logic models.

This proves the theorem. \(\square\)

## Scope and source/priority checks

* This answers Question 34(3) of the source in both cases,
  including the stronger interpretation where the Delta inner
  models are required to differ from \(L\). It does not assert
  that the two Delta inner models are distinct or prove the
  universal AC or idempotence claims of Questions 34(1)--(2),
  35.
* The raw Fact 8 answer already follows from the authors'
  results; the strengthening uses their particular independent
  tree construction and the old Laver preservation theorem.
  Credit for the two forcing ingredients belongs to those
  results.
* The source arXiv v3 explicitly retains Question 34(3);
  the author's online bibliography lists the article as
  forthcoming in Israel Journal of Mathematics. Public
  title/author/number searches, including Hexagon and aiXiv
  web-index queries, and the available WRS answer/paper
  indexes, did not detect a matching answer to this question.
  The separate Hexagon catalogue search on 2026-12-27 for `2508.07892`, `Delta-operation`, `Delta logic`, `extended logics` and the original title returned no works; `Väänänen` found two unrelated number-theory works. Such checks are not a certification of priority. The
  AMS original Laver PDF was behind a verification page;
  Fremlin's complete public proof was inspected instead.
