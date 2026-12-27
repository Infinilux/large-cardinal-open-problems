# A pseudointersection lower bound for the convex bounding cardinal

**Source and scope.** Taras Banakh, [*A convex version of the small uncountable cardinal $\mathfrak b$*](https://mathoverflow.net/questions/409415/a-convex-version-of-the-small-uncountable-cardinal-mathfrak-b), MathOverflow question 409415 (25 November 2021), defines $\mathfrak b'$ to be the least size of a linearly independent subset $B$ of a separable Banach space $X$ for which some countable $C\subseteq B$ has the property that $B\setminus C$ is not covered by countably many compact convex subsets of $X\setminus C$. Problem 1 asks if $\mathfrak b'=\mathfrak b$ in ZFC. Problem 2 asks whether $\omega_1<\mathfrak b'$ is consistent and, specifically, whether Martin's axiom implies $\mathfrak b'=\mathfrak c$.

We prove the ZFC inequality $\mathfrak p\le\mathfrak b'\le\mathfrak b$. Its immediate consequences settle both parts of Problem 2, since under Martin's axiom $\mathfrak p=\mathfrak b=\mathfrak c$. The upper bound was already stated in the question; we include its proof to keep the argument self-contained. The unrestricted comparison in Problem 1 when $\mathfrak p<\mathfrak b$ is not resolved here.

## 1. Definitions and theorem

For subsets $P,A\subseteq\omega$, write $P\subseteq^* A$ if $P\setminus A$ is finite. A family $\mathcal F$ of infinite subsets of $\omega$ has the strong finite intersection property when every finite intersection of members is infinite. Its pseudointersection is an infinite set $P\subseteq\omega$ with $P\subseteq^* F$ for every $F\in\mathcal F$. The pseudointersection cardinal $\mathfrak p$ is the least size of such a family without a pseudointersection.

Write $f\leq^*g$ for eventual pointwise domination of functions on $\omega$. The bounding cardinal $\mathfrak b$ is the least size of a family of functions in $\omega^\omega$ not eventually dominated by a single function.

**Theorem.** Let $X$ be a separable Banach space over $\mathbb R$ (or $\mathbb C$), let $B\subseteq X$ be linearly independent over the scalar field, and let $C\subseteq B$ be countable. If $|B|<\mathfrak p$, then $B\setminus C$ is contained in the union of countably many compact convex subsets of $X\setminus C$.

In fact the proof gives countably many subsets of $B\setminus C$ whose closed convex hulls are compact and disjoint from $C$. The countable sequence $C$ may be dense in $B$, and it need not be closed in $X$.

We recall the elementary inequality $\mathfrak p\le\mathfrak b$. For a family $\mathcal G\subseteq\omega^\omega$ of size less than $\mathfrak p$, replace each $f$ by its nondecreasing envelope $f^\uparrow(n)=\max_{i\le n}f(i)$. On $\omega\times\omega$ form the sets $A_f=\{(n,m):m\ge f^\uparrow(n)\}$ and $T_k=\{(n,m):n\ge k\}$ for $k\in\omega$. They have the strong finite intersection property and the collection has size less than $\mathfrak p$ (which is uncountable, by the elementary diagonal pseudointersection of a countable centered family). An infinite pseudointersection of all these sets has elements $(n_j,m_j)$ for a sequence of strictly increasing $n_j$ tending to infinity. For each $f$ all but finitely many such elements satisfy $m_j\ge f^\uparrow(n_j)$. For every $n$, choose the least $j$ with $n_j\ge n$ and set $g(n)=m_j$. For sufficiently large $n$ this gives $g(n)\ge f^\uparrow(n_j)\ge f(n)$. Thus $g$ eventually dominates the whole family, proving the recalled inequality.

## 2. Countably many usable separating functionals

The case $B\setminus C=\varnothing$ is immediate. The case $C=\varnothing$ follows directly from the compact-cover construction in §4 and the compactness of closed convex hulls of compact sets. So assume $C$ nonempty, and write it as a sequence $(c_n)_{n\in\omega}$, repeating elements when $C$ is finite.

Fix a countable weak-star dense set in the closed unit ball of the continuous dual $X^*$: the unit ball is weak-star compact by Banach–Alaoglu and weak-star metrizable because $X$ is separable. Multiplying this set by all positive integers gives a countable subset weak-star dense in the entire continuous dual. Enumerate it as $(\phi_j)_{j\in\omega}$ so that each member appears infinitely often. Weak-star density means that for any functional and any finite collection of evaluation conditions specified by open sets of scalars, some member of the countable subset meets all those conditions.

For each fixed $n$, define for $b\in B\setminus C$
$$
   A_{n,b}=\{j\in\omega:
       |\phi_j(b)|<1/4,\quad \operatorname{Re}\phi_j(c_n)>3/4\},
$$
and include also the set
$$
       A_{n,*}=\{j\in\omega:\operatorname{Re}\phi_j(c_n)>3/4\}.
$$
Here real part is just the value itself in a real Banach space.

The collection $\{A_{n,*}\}\cup\{A_{n,b}:b\in B\setminus C\}$ has the strong finite intersection property. Indeed, take any finite $F\subseteq B\setminus C$. Linear independence of $F\cup\{c_n\}$ yields a linear functional on its finite-dimensional span with value $0$ on $F$ and value $1$ on $c_n$. On a finite-dimensional normed space this functional is continuous; extend it to a member of $X^*$ by Hahn–Banach. Countable weak-star density supplies a functional satisfying the displayed strict inequalities on the finite set $F\cup\{c_n\}$, and its infinitely many occurrences give an infinite intersection.

Since the family has size less than $\mathfrak p$, it has an infinite pseudointersection $P_n\subseteq\omega$. Remove the finitely many points of $P_n\setminus A_{n,*}$ and enumerate the remaining infinite set in increasing order, say $(j_{n,k})_{k\in\omega}$. Define
$$
                   \psi_{n,k}=\phi_{j_{n,k}}.
$$
We have, simultaneously, the two important facts:
$$
 \operatorname{Re}\psi_{n,k}(c_n)>3/4
        \quad\text{for every }k,
$$
and for every $b\in B\setminus C$ there is an integer $h_b(n)$ with
$$
      |\psi_{n,k}(b)|<1/4
      \qquad\text{for every }k\ge h_b(n).
$$
No uniform norm bound for the functionals is claimed or needed.

## 3. A simultaneous countable grouping

Each $b\in B\setminus C$ now has a function $h_b:\omega\to\omega$, by taking for each $n$ the least threshold in the second assertion above. There are fewer than $\mathfrak p\le\mathfrak b$ such functions. Choose one $g:\omega\to\omega$ that eventually dominates all of them.

For any natural number $N$ and tuple $s\in\omega^N$, let
$$
 D_{N,s}=\{b\in B\setminus C:
       h_b(n)\le s(n)\ (n<N),\quad
       h_b(n)\le g(n)\ (n\ge N)\}.
$$
These form a countable family of subsets covering $B\setminus C$: for an individual $b$, choose $N$ after all failures of $h_b(n)\le g(n)$ and set $s=h_b|N$.

Fix a *single* class $D=D_{N,s}$. For every $n$ fix the one functional
$$
      \Psi_n=\begin{cases}
         \psi_{n,s(n)},&n<N,\\
         \psi_{n,g(n)},&n\ge N.
      \end{cases}
$$
The choice is independent of $b\in D$. By the preceding construction, every element of $D$ has real part under $\Psi_n$ less than $1/4$; the value at $c_n$ has real part greater than $3/4$. Hence by linearity, convexity and continuity,
$$
      \overline{\operatorname{conv}}(D)
        \subseteq\bigcap_{n\in\omega}
                   \{x\in X:\operatorname{Re}\Psi_n(x)\le 1/4\}
        \subseteq X\setminus C .
$$
The first inclusion is a continuous-functional half-space argument. In particular, the countably many different points of $C$ are all excluded from the *same* closed convex hull, not merely excluded individually by unrelated coverings.

These closed convex sets need not yet be compact. We next impose compactness without destroying the simultaneous separation.

## 4. Compactness and completion of the theorem

For completeness, any set $E$ of size less than $\mathfrak b$ in a separable completely metrizable space $X$ is covered by countably many compact sets. In our Banach space, let $(x_j)_{j\in\omega}$ be a countable norm-dense sequence, and for $e\in E$ choose $f_e(n)$ with $\|e-x_{f_e(n)}\|<2^{-n}$. Choose a single $g_0\in\omega^\omega$ eventually dominating every $f_e$. As in §3 there is a countable family of pointwise upper bounds $g'$ obtained by finite initial changes of $g_0$, so each $e$ has $f_e(n)\le g'(n)$ for all $n$ for at least one such $g'$. For each $g'$ set
$$
    K_{g'}=\bigcap_{n\in\omega}
                 \bigcup_{j\le g'(n)}
                    \{x\in X:\|x-x_j\|\le 2^{-n}\}.
$$
Each is closed, hence complete, and is totally bounded by the indicated finite covers with radii tending to zero, so it is compact. The countable union of these $K_{g'}$ contains $E$.

Apply this with $E=B\setminus C$, since $|E|<\mathfrak p\le\mathfrak b$, and write the compact cover as $(K_i)_{i\in\omega}$. For every class $D_{N,s}$ and each $i$ take
$$
     H_{N,s,i}=\overline{\operatorname{conv}}(D_{N,s}\cap K_i).
$$
This is compact: the closure of $D_{N,s}\cap K_i$ is a compact set. In a Banach space the closed convex hull of a compact set is compact. One direct proof uses a finite $\varepsilon$-net for the compact set; every finite convex combination of its points lies within $\varepsilon$ of the convex hull of the finite net, which is a compact subset of a finite-dimensional space. Thus its convex hull is totally bounded and its closure is complete. Empty intersections can simply be omitted.

The same simultaneous half-space inclusions from §3 apply, so $H_{N,s,i}$ is disjoint from $C$. These countably many compact convex sets cover $B\setminus C$, as required. This proves the theorem and gives the lower bound $\mathfrak b'\ge\mathfrak p$ directly in ZFC.

## 5. The upper bound and the forcing consequence

We include a concrete justification of the known upper bound $\mathfrak b'\le\mathfrak b$. In the separable Hilbert space $\ell^2(\omega^{<\omega})$, let $e_t$ denote the vector of the standard orthonormal basis at the finite sequence $t$. Define for $f\in\omega^\omega$
$$
            v_f=\sum_{n=1}^\infty 2^{-n}e_{f\restriction n}.
$$
The series converges in norm. The family $(v_f:f\in\omega^\omega)$ is linearly independent. Given finitely many distinct functions, choose for each of them a sufficiently long prefix not shared by any other function in that finite list; the corresponding coordinate in a linear dependence would be nonzero for just that vector, forcing its coefficient zero.

The map $f\mapsto v_f$ is a homeomorphism onto a *closed* subset of the Hilbert space. Agreement on a long prefix makes the norm difference small by the square-summable tail. Conversely, if two functions disagree on their prefix of length $n$, their vectors differ in coordinates of that length, giving a norm difference at least $2^{-n}$. Hence if vectors $v_{f_j}$ converge, their prefixes of each fixed length eventually stabilize. The consistent eventual prefixes define $f\in\omega^\omega$, and the vectors converge to $v_f$. This proves closedness and continuity of the inverse as well as continuity of the map itself.

Choose an eventually unbounded family $\mathcal F\subseteq\omega^\omega$ of cardinality $\mathfrak b$, and put $B=\{v_f:f\in\mathcal F\}$. If $B$ were covered by countably many compact subsets of the Hilbert space, intersect them with the closed image of $\omega^\omega$ and pull back by the homeomorphism. This would give a countable compact cover of $\mathcal F$ inside $\omega^\omega$. Each nonempty compact subset of $\omega^\omega$ is pointwise bounded by its coordinate maxima, since projection onto each discrete coordinate is continuous. A countable collection of such bounds has a common eventual bound: if they are $u_i$, take $u(n)=\max_{i\le n}u_i(n)$. This would eventually bound $\mathcal F$, a contradiction. Taking $C=\varnothing$ in Banakh's definition, or removing any countable subset and adding back countably many singletons if desired, shows that $\mathfrak b'\le\mathfrak b$.

We have proved the claimed ZFC sandwich
$$
                      \mathfrak p\ \le\ \mathfrak b'\ \le\ \mathfrak b .
$$

We recall why Martin's axiom implies $\mathfrak p=\mathfrak c$, to make the consistency implication explicit. Suppose $\mathcal F$ is a family of infinite subsets of $\omega$ with the strong finite intersection property and $|\mathcal F|<\mathfrak c$. Use the partial order of pairs $(s,F)$, where $s\subseteq\omega$ and $F\subseteq\mathcal F$ are finite, requiring stronger pairs $(t,H)$ to extend both finite sets and satisfy $t\setminus s\subseteq\bigcap F$. Conditions with the same finite $s$ are centered by taking the union of their finite families, so the partial order is sigma-centered and thus ccc. For each $A\in\mathcal F$, imposing $A\in F$ is dense. For each $m\in\omega$, imposing $|s|\ge m$ is dense by the strong finite intersection property. There are fewer than $\mathfrak c$ dense requirements, so Martin's axiom gives a filter meeting them all. The union of its finite first coordinates is infinite and differs from a subset of each $A\in\mathcal F$ by at most finitely many points: compare any chosen condition to one in the filter with $A\in F$, using a common stronger condition. Thus $\mathcal F$ has a pseudointersection. This proves $\mathfrak p=\mathfrak c$ under Martin's axiom.

Since $\mathfrak p\le\mathfrak b\le\mathfrak c$, the displayed sandwich now gives
$$
                   \boxed{\mathrm{MA}\ \Longrightarrow\
                   \mathfrak b'=\mathfrak b=\mathfrak p=\mathfrak c}.
$$
The classical relative consistency of $\mathrm{MA}+\neg\mathrm{CH}$ (Solovay and Tennenbaum, [*Iterated Cohen extensions and Souslin's problems*](https://annals.math.princeton.edu/1971/94-2/p01), Annals of Mathematics 94 (1971), 201–245) yields consistency of $\omega_1<\mathfrak b'$. This answers both questions in Problem 2 affirmatively. ∎

**Priority and status.** The original MathOverflow question has no answer or comment giving a solution as of our check. The WRS paper and answer indexes, targeted exact-title and mathematical-keyword searches, aiXiv/Hexagon and this repository were checked on 2026-12-27; no earlier solution of Problem 2 or this pseudointersection bound was located. The public Left to Solve record mo-409415 exists, but its formal target is the stronger unrestricted Problem 1 and currently has no accepted solution; its displayed reduction is unrelated to this pseudointersection argument. This is not a claim of guaranteed priority. The ZFC question $\mathfrak b'=\mathfrak b$ is left open here.
