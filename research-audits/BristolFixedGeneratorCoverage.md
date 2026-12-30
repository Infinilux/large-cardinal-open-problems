# Which sets of ordinals can occur in Bristol models inside one Cohen extension?

**Status: complete paper argument for the fixed-generator question, pending independent review.**

*Two presentations of the question are distinguished. The fixed-generator assertion has a counterexample; with the generator allowed to vary, the assertion is true for sets of ordinals.*

**Source.** Asaf Karagila, [*Approaching a Bristol model*](https://doi.org/10.1017/bsl.2025.10126), §10.1, Question 10.7. The question asks, for $x\in L[c]$, whether $L(x)=L[c]$ or some Bristol model contains $x$. The text of Question 10.7 does not explicitly say whether the new Bristol model must be built using the displayed generic $c$. The nearby Question 10.1 explicitly fixes the Cohen real when comparing Bristol sequences. We give precise conclusions under both readings for sets of ordinals; the variable-generator reading for arbitrary sets is not claimed here.

Let $c\in 2^\omega$ be Cohen generic over $L$. A *fixed-$c$ Bristol model* means a Bristol model obtained in the sense of the cited construction using $c$ and some allowed Bristol sequence from $L$. For $B\subseteq\omega$ in $L$, write $c_B=c\upharpoonright B$.

**Theorem.**

1. A set of ordinals $x\in L[c]$ belongs to some fixed-$c$ Bristol model if and only if $x\in L[c_B]$ for some $B\in L$ with $\omega\setminus B$ infinite.
2. There is a real $x\in L[c]$ for which $L(x)\ne L[c]$ but no fixed-$c$ Bristol model contains $x$, so Question 10.7 has a negative answer on the fixed-$c$ reading even for reals.
3. If $x$ is a set of ordinals with $L(x)\subsetneq L[c]$, then there is a Cohen real $c'$ over $L$ with $L[c']=L[c]$ and a Bristol model built from $c'$ containing $x$. The same is true of any $x$ whose transitive closure is well-orderable in $L(x)$. This part does not settle the unrestricted question for arbitrary $x$ with $L(x)\models\neg\mathsf{AC}$.

## 1. Coordinate localization

First fix an allowed initial permutable family $\mathcal A=\{A_\xi:\xi<\omega_1^L\}$ and a Bristol model $M$ built from $c$ starting with it. Its first symmetric stage is $M_1$. If $\mathcal B=\{B_\xi:\xi\in I\}$ is a disjoint approximation to a countable subfamily in the sense of Definition 2.10, then
\[
S_{\mathcal B}=\bigcup_{\xi\in I}B_\xi,\qquad
A_\eta\cap S_{\mathcal B}\text{ is finite for every }\eta\notin I.
\]
As $I$ does not exhaust $\omega_1^L$ and the $A_\eta$ are infinite, $S_{\mathcal B}$ is coinfinite. Proposition 3.2 reads every real of $M_1$ from some $c_{S_{\mathcal B}}$. The name for $c_{S_{\mathcal B}}$ is itself hereditarily symmetric at this stage: its conditions use only this support, the pointwise fixer of the support belongs to the filter by Definition 2.14, and its only subnames are check names. Hence $L[c_{S_{\mathcal B}}]\subseteq M_1$. Proposition 9.1 with $\alpha=0$ says that later stages add no sets of ordinals beyond $M_1$: in the paper's convention a $0$-set is a subset of an ordinal. The paragraph after Proposition 3.2 explicitly extends its support reading to all sets of ordinals at the first stage. Thus in fact
\[
M\cap\mathcal P(\operatorname{Ord})=
\bigcup_{\mathcal B}
\bigl(L[c_{S_{\mathcal B}}]\cap\mathcal P(\operatorname{Ord})\bigr).
\]
Alternatively, for a set of ordinals $x\in M$ one may use the intermediate model theorem to take a real $r$ such that $L[x]=L[r]$; then $r\in M_1$ and the real-localization form of Proposition 3.2 suffices.

This proves necessity in (1). For sufficiency, a finite $B$ adds nothing. Given an infinite coinfinite $B\in L$, take in $L$ a permutable family on $\omega\setminus B$ by transporting any such family on $\omega$ along an $L$-bijection. Adjoin $B$ itself as an additional member and index the resulting family by $\omega_1^L$. It remains permutable: for any countable subfamily, disjointify its members on $\omega\setminus B$ using the given family's Definition 2.10, and use $B$ unchanged if it is among the chosen members. This preserves exactly the required bounded-intersection test for all unchosen members, including $B$ when unchosen. This is a valid first family in a Bristol sequence in $L$; the remaining entries can be chosen as in the ordinary Bristol construction. The singleton $\{B\}$ is a disjoint approximation, so the first symmetric stage contains $c_B$ and hence all of $L[c_B]$. This also proves sufficiency for arbitrary $x$ that is constructible from such a coordinate restriction.

## 2. An everywhere-entangled Cohen real

Use addition modulo two and put
\[
x(n)=c(2n)+c(2n+1)\pmod 2,\qquad y(n)=c(2n).
\]
The blockwise map $c\mapsto(x,y)$ is a homeomorphism from $2^\omega$ to $2^\omega\times 2^\omega$ in $L$, with inverse $c(2n)=y(n)$, $c(2n+1)=x(n)+y(n)\pmod 2$. Equivalently, on the dense subposet deciding complete pairs it gives an isomorphism to the dense paired-coordinate subposet for product Cohen forcing. Hence $(x,y)$ is product Cohen generic, $L(x)=L[x]$ is proper in $L[c]=L[x,y]$, and $y$ is Cohen over $L[x]$.

Fix any coinfinite $B\subseteq\omega$ in $L$. In $L[c_B]$, the complementary bits are Cohen generic by the product factorization of Cohen forcing. The set
\[
I=\{n:\{2n,2n+1\}\not\subseteq B\}
\]
is infinite and belongs to $L$. For each candidate $t:I\to 2$ in $L[c_B]$, it is dense in the complementary Cohen forcing to make $x\upharpoonright I$ differ from $t$. Indeed, given finitely many assigned complementary bits, choose $n\in I$ whose pair avoids those finitely many assignments. At least one bit is available; assign both if both are available, or use the already known bit from $c_B$ if only one is available. Make the resulting parity differ from $t(n)$. Thus $x\upharpoonright I\notin L[c_B]$ and $x\notin L[c_B]$. Part (1) proves (2).

## 3. When changing the presentation is allowed

Let $x$ be a set of ordinals. For such $x$, $L(x)=L[x]$ is a transitive model of ZFC. If $L[x]=L$, any Bristol model suffices. Otherwise use the complete-subalgebra intermediate model theorem in the separable Cohen Boolean algebra of $L[c]$. The subalgebra describing $L[x]$ has a countable dense subset in $L$: project each element of a countable dense set in the original algebra to its least element of the complete subalgebra above it. Its quotient in $L[x]$ likewise has a countable dense subset, by projecting the original countable dense set to the quotient. For completeness, in any generic quotient $B/H$, each old nonzero class of a Boolean element $b$ is the join, in the regular-open completion of the quotient, of the positive images of members of the original dense set below $b$. To see density directly, if all those members were incompatible with the generic filter on the subalgebra, their subalgebra projections would form, below the projection of $b$, a predense collection of incompatible projections, contrary to genericity there. Thus both nontrivial actual forcing steps can be presented as Cohen forcing: a generic that meets an atom gives no extension, and otherwise enters the atomless part, whose countable dense suborder is forcing-equivalent to Cohen forcing.

So for some real $a$ Cohen over $L$ and some $b$ Cohen over $L[a]$,
\[
L[x]=L[a],\qquad L[c]=L[a][b].
\]
Interleave $a,b$ to form $c'$, a Cohen real over $L$ with $L[c']=L[c]$. Its restriction to the infinite coinfinite set of even positions generates $L[a]$. Apply (1) using $c'$ and the evens. This proves (3) for sets of ordinals.

Finally, if $x$ is arbitrary and its transitive closure is well-orderable in $L(x)$, a well-founded extensional membership code with a marked point for $x$ can be put on an ordinal in $L(x)$. The code is a set of ordinals $z$ in $L(x)$, and its Mostowski collapse recovers $x$ in $L[z]$. Thus $L(x)=L[z]$, so (3) applies. No such well-orderable code is assumed for a general set $x$.

These arguments use only the standard intermediate-model analysis of Cohen forcing and the explicitly cited Bristol support lemmas. They do not assume that the Bristol models from all presentations of the same $L[c]$ form the same family.
