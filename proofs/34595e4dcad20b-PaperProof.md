# An indiscernible predicate need not come from an indiscernible type

**Source question.** Ali Enayat, *Indiscernibles and satisfaction classes in arithmetic*, Archive for Mathematical Logic **63** (2024), 655–677, [DOI 10.1007/s00153-024-00915-8](https://doi.org/10.1007/s00153-024-00915-8), [published version, Question 7.2, p. 676](https://d-nb.info/1332800319/34#page=22). The question, suggested by the referee and motivated by Remark 3.4, asks whether a model of PAI can have its designated indiscernibles fail to realize an unbounded indiscernible type. The earlier arXiv:2212.08411v1 does not contain this numbered question; the source used here is the final journal version.

**Answer: yes, in ZFC.** In fact, there is a countable expansion $(M,I)\models\mathrm{PAI}$ of a model of true arithmetic in which **no** individual member of $I$ realizes an unbounded indiscernible type. This is stronger than simply showing that no single such type is shared by the whole predicate.

## 1. Definitions and the target distinction

Use the source's arithmetic language $L_A$. Its Definition 3.1 specifies PAI in $L_A(I)$ by ordinary arithmetic, full induction for all formulas of the expanded language, unboundedness of $I$, and the scheme of parameter-free arithmetic order indiscernibility for increasing tuples from $I$.

One must distinguish indiscernibility of a designated set in one model from the condition on a one-type in Definition 2.3.4. The latter includes the substantially stronger demand that, in **every** PA model, **every** set of realizations of the type be order indiscernible. By Theorem 2.3.5 of the source these unbounded indiscernible types are exactly the minimal types in Gaifman's sense.

Write $T=\operatorname{Th}(\mathbb N)$. We construct a complete parameter-free one-type $p(x)$ over $T$ and then make $I$ consist of realizations of $p$, while ensuring that additional realizations of that same type in the model violate order indiscernibility.

## 2. Construction of a cofinal type permitting incompatible pair patterns

For $k\in\omega$, put $D_k=[2^k,2^{k+1})\cap\mathbb N$. Let $\mathcal B$ be the Boolean algebra of parameter-free arithmetically definable subsets of $\mathbb N$, and let

$$
\mathcal J=\{A\in\mathcal B:\exists C\in\omega\ \forall k\in\omega\ |A\cap D_k|\le C\}.
$$

This is a proper ideal of $\mathcal B$. It is downward closed, closed under finite unions by adding the two bounds, contains every finite set, and excludes $\mathbb N$ since $|D_k|=2^k$. Extend its dual filter to an ultrafilter $\mathcal U$ on $\mathcal B$. Thus $\mathcal U\cap\mathcal J=\varnothing$. The Boolean algebra is countable, so this extension can also be obtained by successively deciding each element while preserving properness.

Define

$$
p(x)=\{\varphi(x)\in L_A:\{n\in\mathbb N:\mathbb N\models\varphi(n)\}\in\mathcal U\}.
$$

Only formulas with no free variables other than $x$, and with no additional parameters, occur. Finite intersections of members of $\mathcal U$ are nonempty, and the ultrafilter decides every formula or its negation. Therefore compactness makes $p$ a consistent complete one-type over $T$. Since every finite set lies in $\mathcal J$, it contains every standard lower bound $x>\bar n$. It is nonprincipal over $T$: an isolating consistent formula would have a standard realization in $\mathbb N$, incompatible with these lower bounds. Every parameter-free definable constant has a standard numeral as its value in $\mathbb N$, so there is also no constant Skolem-term upper bound in $p$.

For each finite $p_0\subseteq p$, write

$$
A=\{n\in\mathbb N:\mathbb N\models\bigwedge p_0(n)\}.
$$

Then $A\in\mathcal U$ and $A\notin\mathcal J$. In particular it is infinite and some dyadic interval contains at least two distinct members. Choose such members $a<b$. They are positive and satisfy

$$
0<a<b<2a,
$$

because $2^k\le a<b<2^{k+1}\le 2a$. Independently choose positive $c\in A$, and then choose $d\in A$ with $d>2c$, using unboundedness of the infinite set $A$ in the standard natural numbers.

Hence each finite fragment of the type admits both an increasing close pair and an increasing far pair, as measured by the same fixed parameter-free arithmetic formula $y< x+x$.

## 3. Preserve full induction and the designated indiscernibility

Add fresh individual constant symbols $a,b,c,d$, and consider the first-order theory

$$
\begin{split}
\Gamma={}&T\cup\mathrm{PAI}\\
 &\cup\{\forall x(I(x)\to\varphi(x)): \varphi\in p\}\\
 &\cup\{\varphi(a),\varphi(b),\varphi(c),\varphi(d):\varphi\in p\}\\
 &\cup\{0<a<b< a+a,\quad 0<c<d,\quad c+c<d\}.
\end{split}
$$

We verify finite satisfiability in the *standard* arithmetic structure. Given a finite fragment, collect every requirement from $p$ appearing anywhere in it, including requirements on the four constants. This gives a finite $p_0$. Construct the corresponding infinite set $A$ as in Section 2 and interpret the four constants by members of $A$ having the indicated two incompatible pair patterns.

There are only finitely many order-indiscernibility axioms in the fragment. For each arithmetic formula $\psi(x_1,\ldots,x_r)$ involved, color the increasing $r$-tuples from $A$ by its truth value in $\mathbb N$. Apply the ordinary infinite Ramsey theorem successively to thin $A$ to a single infinite subset $J$ homogeneous for all finitely many formulas. Interpret the designated predicate $I$ by $J$. It is unbounded in $\mathbb N$, satisfies all the required type constraints, and is order indiscernible for the finite list of formulas. The constants are **not** required to belong to $J$; the source does not require all realizations of a type to belong to the designated predicate.

Full expanded-language induction holds in $\mathbb N$ with any interpretation of the additional predicates and constants, since any subset of the standard natural numbers containing zero and closed under successor is all of $\mathbb N$. Thus every induction instance in the fragment holds, regardless of the chosen infinite homogeneous subset. Ordinary arithmetic and all sentences of $T$ hold as well.

This proves finite satisfiability of $\Gamma$. By first-order compactness and downward Löwenheim–Skolem, $\Gamma$ has a countable model $ (M,I,a,b,c,d)$. In its reduct $(M,I)\models\mathrm{PAI}$, every member of the unbounded and therefore nonempty predicate $I$ realizes $p$. In particular $M$ is necessarily nonstandard (the elements of $I$ satisfy every standard lower bound), and $M\models T$.

## 4. Why even one member of the predicate cannot realize a minimal type

All of $a,b,c,d$ realize $p$, but their two increasing pairs disagree on the arithmetic formula $y<x+x$:

$$
M\models b<a+a,\qquad M\models \neg(d<c+c).
$$

Consequently there is a set of realizations of $p$ in a single PA model that is not a set of order indiscernibles. This directly violates condition (2) of Definition 2.3.4. No alternative complete type can repair this: if $i\in I$, its complete parameter-free arithmetic type is exactly $p$. Even if the word “type” were read to permit partial types, every such type realized by $i$ is contained in $p$; the same four constants would realize it and again violate indiscernibility. Thus no member of $I$ realizes an unbounded indiscernible type.

This is the affirmative answer to Question 7.2. It neither strengthens nor weakens the actual indiscernibility axioms of PAI; the crucial distinction is between those axioms enforced on one named predicate and the universal property of a minimal type.

## 5. Scope and provenance

The Ramsey/compactness method for PAI is classical and is used in the source (notably Theorems 3.2 and 3.3). The specific additional step here is a type avoiding the dyadically uniformly bounded ideal, enabling the designation of an order-indiscernible predicate while incompatible realizations of its common type coexist elsewhere. No more than ZFC metatheory is assumed, and the full (not finitely restricted) PAI induction scheme survives in the compactness model. By the source's Theorem A, the arithmetic reduct also has an inductive partial satisfaction class; in the countable case it is recursively saturated. This last consequence uses the source's result, rather than asserting a new theorem about full satisfaction classes or any of Questions 7.1, 7.3–7.7.

The result is a candidate answer with a bounded prior-art review, not a claim of globally certified priority. Source numbering and definitions are from the final journal publication, not the earlier preprint.

### Bounded prior-art review

Checked the publisher's final 2024 article, the preprint (arXiv:2212.08411v1), the author's current public CV and publication list, and targeted scholarly-web searches for the problem number and the PAI/nonminimal-indiscernible-type combination. The published text contains the question; the earlier preprint predates it. Searches returned the source or broadly related literature, but no identified answer to this exact question. Three actual Hexagon queries ("Enayat indiscernibles satisfaction classes arithmetic Question 7.2", "PAI unbounded indiscernible type nonminimal Gaifman", "Indiscernibles satisfaction classes arithmetic designated type Ramsey compactness") each returned no matching work. The OpenAlex DOI record W4393270728 was found but a subsequent citing-work query was rate-limited (HTTP 429); no claim to have inspected those citing works is being made. The repository's untruncated main tree at a51af25106f536901c482f5abf5732e8b619ce10 was checked for duplicate titles and paths. No matching arithmetic Q7.2 entry was found.

**Independent mathematical audit (29 December 2026): passed.** Importance 4.2/5. The final journal Question 7.2 and definitions 2.3.4 and 3.1 were checked, including unbounded type vs one designated indiscernible predicate, and every expanded-language induction axiom. Three independent actual short Hexagon queries (2212.08411, Enayat PAI unbounded indiscernible type, and Enayat Question 7.2 nonminimal type) returned zero works; a longer query returned HTTP 400 and is not counted. No Lean verification or external peer review is claimed.
