# The downward-directedness threshold of the Rudin–Blass order

**Source.** Jakobian, [*How directed can Rudin-Blass order be?*](https://mathoverflow.net/questions/516729/how-directed-can-rudin-blass-order-be), MathOverflow 516729, November 2026.

**Results.** In ZFC the order is not $\mathfrak d^+$-downward-directed. Under NCF it is $\mathfrak d$-downward-directed but not $\mathfrak d^+$-downward-directed, so the least failure cardinal is exactly $\mathfrak d^+$. This answers the first question. For the second question, existence of lower and upper bounds for arbitrary families is not equivalent: both implications fail in ZFC. In fact, they are equivalent for families of size less than $\mathfrak b$, but there is a family of size at most $\mathfrak d$ with an upper bound and no lower bound, and a family of size $\mathfrak c^+$ with a lower bound and no upper bound. Under NCF the order is also $\mathfrak d$-upward-directed. We do not resolve whether $\mathfrak d^+$-upward-directedness can hold, so we do not claim to have answered the full directed-cardinal-equivalence part of the second question.

The nonexistence of Q-point predecessors for a suitable ultrafilter is the established Laflamme–Zhu theorem, not a new result of this note. The downward-threshold assertion is a consequence of its combination with a coinitial-family bound (also related to the bounding and dominating computations in their paper); the direct proof below supplies the details of the application to the posted questions.

## 1. Definitions and two published inputs

Write $f_*(p)=\{B\subseteq\omega:f^{-1}(B)\in p\}$, for an ultrafilter $p$. For free ultrafilters $p,q\in\omega^*$, $p\le_{RB}q$ means $p=f_*(q)$ for some finite-to-one function $f:\omega\to\omega$. We use the question's convention: an order is $\kappa$-downward-directed if every family of size **strictly less than** $\kappa$ has a lower bound, and $\kappa$-directed if every such family has an upper bound; here it is harmless that $\le_{RB}$ is a preorder rather than an antisymmetric order. As usual, $\mathfrak b$ and $\mathfrak d$ are the unbounding and dominating numbers of $(\omega^\omega,\le^*)$; $\mathfrak c=2^{\aleph_0}$.

We use two published results, both from the literature already cited in the question:

1. **Laflamme–Zhu:** there exists a free ultrafilter $p$ with no Q-point $\le_{RB}p$. This is explicitly stated in the abstract of C. Laflamme and J.-P. Zhu, *The Rudin-Blass ordering of ultrafilters*, J. Symbolic Logic 63 (1998), 584–592, [DOI 10.2307/2586852](https://doi.org/10.2307/2586852).
2. **Blass, Theorem 19(a):** NCF implies that every family of fewer than $\mathfrak d$ free ultrafilters has a common finite-to-one image (equivalently a common RB lower bound; conversely that directedness implies NCF). A. Blass, *Near coherence of filters, I: Cofinal equivalence of models of arithmetic*, Notre Dame J. Formal Logic 27 (1986), 579–591, [DOI 10.1305/ndjfl/1093636772](https://doi.org/10.1305/ndjfl/1093636772).

We give all auxiliary arguments for the deductions needed here, rather than assuming a result about the directedness of the whole preorder.

## 2. Q-points and minimal elements

Recall that a Q-point is a free ultrafilter $p$ such that every finite-to-one $f:\omega\to\omega$ is injective on some member of $p$.

A Q-point is RB-minimal, up to RB-equivalence. Indeed, if $q=f_*(p)$ and $f$ is finite-to-one, choose $A\in p$ on which $f$ is injective. Its inverse on $f[A]$ can be extended to a finite-to-one map $g$ on $\omega$ (define $g$ injectively on the remaining domain, allowing collisions with the already defined range). Then $(g\circ f)_*(p)=p$, hence $p\le_{RB}q$.

Conversely, if $p$ is RB-minimal, take any finite-to-one $f$ and write $q=f_*(p)$. Minimality gives a finite-to-one $g$ with $g_*(q)=p$, so $h=g\circ f$ satisfies $h_*(p)=p$. The standard fixed-point lemma for ultrafilters says that $\{n:h(n)=n\}\in p$. For completeness, the graph on $\omega$ having edges $\{n,h(n)\}$ whenever $h(n)\ne n$ has a proper 3-coloring: every finite induced subgraph has at most as many edges as vertices in each induced subset (each edge comes from the single outgoing arrow of at least one vertex), so each nonempty finite induced subgraph has a vertex of degree at most 2, allowing a 3-coloring by induction. The finite colorings extend to a coloring of the whole graph by compactness, or by König's lemma on the tree of finite proper colorings. The ultrafilter contains a color class $C$ and also $h^{-1}(C)$. Their intersection consists only of fixed points of $h$, proving the lemma. On the set of fixed points of $g\circ f$, the map $f$ is injective. Hence $p$ is a Q-point.

We have thus established the equivalence of Q-points and RB-minimal elements, including the effect of possible RB-equivalences.

## 3. Small coinitial families below a fixed ultrafilter

Write $f\le_p g$ when $\{n:f(n)\le g(n)\}\in p$. Let $D\subseteq\omega^\omega$ be cofinal for $\le_p$. We claim there is a coinitial family of size at most $|D|$ in the RB down-cone of $p$, namely every $q\le_{RB}p$ has some element of the family below it. One can take an ordinary $\le^*$-dominating family, since $p$ is free, in which case the bound is $\mathfrak d$.

For each $d\in D$, form a strictly increasing sequence $a^d_0=0<a^d_1<a^d_2<\cdots$ with

$$a^d_{k+1}>\max\big(\{a^d_k\}\cup\{d(i):i\le a^d_k\}\big).$$

Let $I^d_k=[a^d_k,a^d_{k+1})\cap\omega$, and $g_d(n)=k$ for $n\in I^d_k$. This is a finite-to-one function.

Given an arbitrary $q=f_*(p)$ with $f$ finite-to-one, define

$$H_f(n)=1+\max f^{-1}(f[\{0,\ldots,n\}]).$$

The inverse image is finite and nonempty, so this is defined. Choose $d\in D$ with $B=\{n:H_f(n)\le d(n)\}\in p$. The union of even-indexed blocks of $g_d$ and the union of its odd-indexed blocks partition $\omega$. Let $C$ be the one belonging to $p$, and let $S=B\cap C\in p$.

If $x<y$ are in $S$ and $f(x)=f(y)$, then $y<H_f(x)\le d(x)$. Writing $g_d(x)=k$, we have $x<a^d_{k+1}$ and hence $d(x)<a^d_{k+2}$. The block containing $y$ is therefore either $k$ or $k+1$. Since $x$ and $y$ belong to blocks of the same parity, their block indices must agree. Consequently $g_d$ is constant on each nonempty $f$-fiber restricted to $S$.

Define $\ell$ on $f[S]$ by $\ell(f(x))=g_d(x)$ for $x\in S$. This is well-defined and finite-to-one: for each $k$, the fiber of $\ell$ is contained in the finite set $f[I^d_k]$. Extend $\ell$ to all of $\omega$ by assigning distinct values on $\omega\setminus f[S]$; each former fiber grows by at most one point. The extension is still finite-to-one. Since $\ell\circ f$ agrees with $g_d$ on the $p$-large set $S$, their pushforwards of $p$ agree. Thus

$$g_{d*}(p)=\ell_*(f_*(p))=\ell_*(q)\le_{RB}q.$$

This proves the claimed coinitial-family statement, including the finite-to-one nature of the factor map. We will also use the following uniform observation: if a single $d$ satisfies $H_{f_i}\le_p d$ for every member of a family of finite-to-one maps $(f_i)$, the same $g_{d*}(p)$ is simultaneously below every $f_{i*}(p)$; the large set $S$ and factor $\ell$ may depend on $i$.

## 4. Exact downward-directedness threshold and the first counterexample

Use the Laflamme–Zhu theorem to fix $p\in\omega^*$ with no Q-point below it. Let $D$ be a usual dominating family of size $\mathfrak d$ and let

$$\mathcal F=\{g_{d*}(p):d\in D\}.$$

Every member lies below $p$, so $p$ is an upper bound. By §3 the family is coinitial in $p$'s RB down-cone. Suppose it had a common lower bound $r$. In particular $r\le_{RB}p$. For each $s\le_{RB}r$ we have $s\le_{RB}p$, so there is $a\in\mathcal F$ with $a\le_{RB}s$; then $r\le_{RB}a\le_{RB}s$. This proves that $r$ is RB-minimal, and so a Q-point by §2, contradicting the choice of $p$.

The family has size at most $\mathfrak d$, hence less than $\mathfrak d^+$. This proves unconditionally in ZFC that the RB order is not $\mathfrak d^+$-downward-directed. Under NCF, Blass's Theorem 19(a) supplies lower bounds for every family of size $<\mathfrak d$. The least cardinal at which downward-directedness fails is therefore exactly $\mathfrak d^+$, and in an NCF model the counterexample $\mathcal F$ above must have size exactly $\mathfrak d$. If NCF fails, two ultrafilters already lack a common lower bound, by definition.

This same construction gives the first counterexample to equivalence of upper and lower bounds for arbitrary subsets: $\mathcal F$ has an upper bound but no lower bound. It uses a family of size at most $\mathfrak d\le\mathfrak c$, not merely a cardinality larger than the continuum.

## 5. The opposite implication fails, even within one upward cone

Fix any free ultrafilter $p$ on $\omega$. We construct $2^{\mathfrak c}$ distinct members of its RB upward cone. Take the countably infinite underlying set

$$\Omega=\bigcup_{n\in\omega}\big(\{n\}\times 2^{2^n}\big),$$

where $2^{2^n}$ denotes the finite set of all functions $2^n\to\{0,1\}$, and let $\pi(n,s)=n$. For each $x\in2^\omega$ define the subset

$$A_x=\{(n,s):s(x\upharpoonright n)=1\}\subseteq\Omega.$$

Given a bit assignment $\epsilon:2^\omega\to\{0,1\}$, prescribe the pullbacks $\pi^{-1}(B)$ for all $B\in p$, and also prescribe $A_x$ if $\epsilon(x)=1$, and its complement if $\epsilon(x)=0$, for every $x\in2^\omega$.

These sets have the finite intersection property. Indeed, for finitely many distinct $x_1,\ldots,x_m$, their prefixes of length $n$ are distinct for all sufficiently large $n$. For each such $n$ the finite coordinates of a function $s:2^n\to\{0,1\}$ at those distinct prefixes can be prescribed independently. Therefore the finite collection of bit requirements can be met on every sufficiently large $\pi$-fiber. A finite intersection of members of the free ultrafilter $p$ contains infinitely many such $n$, so those requirements can be met together with any finite set of prescribed pullbacks.

Extend each resulting proper filter to an ultrafilter $q_\epsilon$ on $\Omega$. Its $\pi$-image is the ultrafilter $p$, by the pullback requirements; in particular $q_\epsilon$ is not principal. Distinct $\epsilon$ yield distinct extensions, as they make opposite decisions on some $A_x$. Since $\pi$ is finite-to-one, each of these ultrafilters is RB above $p$ after identifying $\Omega$ with $\omega$. Thus there are $2^{\mathfrak c}$ distinct ultrafilters above $p$.

Select any $\mathfrak c^+$ of them (possible by Cantor's theorem). They have the common lower bound $p$. But the RB down-cone of any fixed ultrafilter $q$ contains at most $\mathfrak c$ ultrafilters, because there are only $\mathfrak c$ functions $\omega\to\omega$. Therefore this selected family has no upper bound. This is the second counterexample, so neither direction of the equivalence asked for arbitrary subsets holds, in ZFC.

## 6. Small families and upward-directedness under NCF

The pairwise equivalence mentioned in the question extends to all families of size $<\mathfrak b$.

If $(p_i)_{i\in I}$ has common upper bound $q$, write $p_i=f_{i*}(q)$ with every $f_i$ finite-to-one. When $|I|<\mathfrak b$, the functions $H_{f_i}$ from §3 have a common ordinary eventual bound $d$. Hence each $H_{f_i}\le_q d$ and the uniform observation at the end of §3 produces the common lower bound $g_{d*}(q)$.

For the converse, suppose $p$ is a common lower bound, so $p=f_{i*}(p_i)$ with $f_i$ finite-to-one. We establish a more general sufficient condition: if $|I|\le\mathfrak c$ and the functions $s_i(n)=\max(1,|f_i^{-1}(\{n\})|)$ admit a common $\le_p$ bound, then the family has a common upper bound. In particular this sufficient condition holds for $|I|<\mathfrak b$ by ordinary eventual boundedness.

Choose a common bound $b:\omega\to\omega\setminus\{0\}$, so $s_i\le_p b$ for every $i$. Give the indices $i\in I$ distinct binary real labels $x_i\in2^\omega$. Construct a countably infinite underlying set

$$\Omega_b=\bigcup_{n\in\omega}\big(\{n\}\times (\{0,\ldots,b(n)-1\})^{2^n}\big).$$

For every $i$, define a map $h_i:\Omega_b\to\omega$ as follows. On a fiber with $1\le m=|f_i^{-1}(\{n\})|\le b(n)$, enumerate these $m$ elements in increasing order and send $(n,s)$ to its element with index $s(x_i\upharpoonright n)\bmod m$. On all other fibers define $h_i$ injectively on their union, arbitrarily. This entire map is finite-to-one: on its good fibers the preimage of $k$ is restricted to the single finite fiber at $n=f_i(k)$, and on bad fibers at most one additional point maps to $k$.

We claim that $\{h_i^{-1}(B):i\in I, B\in p_i\}$ has the finite intersection property. A finite subfamily can first be consolidated to one set $B_i\in p_i$ per participating index via finite intersections. Because $f_{i*}(p_i)=p$, the set $f_i[B_i]$ belongs to $p$. Also $\{n:s_i(n)\le b(n)\}\in p$ for each $i$. Their finite intersection is $p$-large; choose an $n$ from it sufficiently large that all participating $x_i\upharpoonright n$ are distinct. The $i$-th requisite good fiber contains a point $k_i\in B_i$ with $f_i(k_i)=n$; its index in the enumeration is less than $b(n)$. The values of $s$ can be chosen to realize all those indices simultaneously at the distinct prefixes. Then $(n,s)$ lies in the desired finite intersection. In fact this works for infinitely many $n$, so adding all cofinite sets to the prescribed sets preserves the finite intersection property.

Extend the prescriptions and cofinite sets to an ultrafilter $r$ on $\Omega_b$. It is free, and $h_{i*}(r)=p_i$ for every $i$, since it contains all pullbacks from $p_i$. With any fixed enumeration of $\Omega_b$, the maps $h_i$ give finite-to-one reductions from the same $r$. This proves the sufficient condition and therefore the equivalence for families of size $<\mathfrak b$, including countable ones.

Finally, under NCF, every $p$ has no Q-point below it. In fact, if a Q-point $q$ existed, take the ultrafilter $p_0$ from the Laflamme–Zhu theorem. NCF provides $s\le_{RB}q,p_0$. Minimality of $q$ implies $q\le_{RB}s\le_{RB}p_0$, contradiction. Now if $D$ were a $\le_p$-cofinal family of size $<\mathfrak d$, §3 would make a coinitial family of size $<\mathfrak d$ below $p$. Blass's Theorem 19(a) supplies it a common lower bound, which would be RB-minimal exactly as in §4, hence a Q-point. Contradiction. It follows that

$$\operatorname{cf}(\omega^\omega,\le_p)=\mathfrak d$$

for every free $p$ under NCF (the opposite bound follows from an ordinary dominating family). This argument uses a direct reduction to coinitiality rather than importing a further cardinal-invariant computation.

Given any $|I|<\mathfrak d$ under NCF, Blass supplies a common lower bound $p$ for the $p_i$. The functions $s_i$ above must be bounded in $\le_p$: this preorder is linear because $p$ is an ultrafilter, and an unbounded family would be cofinal, contradicting the fact that its size is smaller than the cofinality $\mathfrak d$. As $|I|<\mathfrak d\le\mathfrak c$, the finite-fiber construction then supplies a common upper bound. Thus NCF implies $\mathfrak d$-directedness as well as $\mathfrak d$-downward-directedness.

This does not show that upward-directedness first fails at $\mathfrak d^+$; neither of the witnesses in §§4–5 has the needed upper-failure size bound $\mathfrak d$. We leave that stronger global equivalence question open here.

## 7. Priority and scope

The MathOverflow source uses the strict inequality convention $|A|<\kappa$. Its only comment on inspection (2026-12-27) is the asker's request for references; no answers were displayed. The WRS catalogues, targeted searches of the question number/title, mathematical keywords and Hexagon/Aixiv/ProbXiv, and Left to Solve gave no matching earlier answer to this specific post. The foundational results used above are classical; in particular the no-Q-point result and the capacity below a fixed ultrafilter are closely related to the original Laflamme–Zhu analysis. The note is an application and explicit proof of the resulting statements for the posted global questions, not a priority claim for the classical results or for an exhaustive classification of RB directedness. All proofs apart from the two cited inputs are given on paper; no Lean formalization is claimed.

## Independent AI audit (2026-12-27)

Candidate paper proof, not Lean-verified or peer-reviewed. Review of the current original question confirms the strict-cardinality convention, the NCF premise, and the separate family-bound and global-directedness questions. The proof answers the downward threshold as the **least failure cardinal** under NCF (the largest cardinal of downward-directedness is d); the source's literal least-cardinal wording is ambiguous. The finite-to-one block factor and the independent coding of upper extensions were checked explicitly, including extension to all of omega, the p-large parity sets, and the finite-intersection argument in §6. The published Laflamme–Zhu abstract independently confirms the no-Q-point predecessor theorem; its full text was not available in the direct search, so the possibility of earlier overlapping deductions in that article is not excluded. The classical inputs and the source's own observation about the size of down-cones are not claimed as new. Direct Hexagon searches for `Rudin-Blass`, `516729`, `near coherence`, `Jakobian`, and `ultrafilter directedness` found no works. These are useful literature-based deductions, not a certified priority claim or a resolution of d+-upward-directedness.
