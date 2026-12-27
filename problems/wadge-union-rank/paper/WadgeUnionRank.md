# Unions of equal coarse Wadge rank: the proposed additive bound fails

**Source.** MathOverflow [question 100595](https://mathoverflow.net/questions/100595/how-about-the-wadge-rank-of-a-union-b-when-a-and-b-are-wadge-equivalent), posted 25 June 2012. The author explicitly uses the **coarse** Wadge preorder, identifying a set with its complement, and clarifies in the comments that AD is assumed. They ask whether two sets of equal Wadge rank $\alpha$ must have a union of rank less than $\alpha+\omega_1$, and what happens for countable unions of sets of the same rank.

**Results.** The strict bound fails already for one $\boldsymbol\Sigma^0_2$-complete set and one $\boldsymbol\Pi^0_2$-complete set (of the same coarse rank). A countable union of sets at that same rank can be $\boldsymbol\Sigma^0_3$-complete. We also give exact maximum-rank bounds as operations on a representative of an arbitrary specified coarse degree. The argument is a direct continuous-reduction proof; it does not claim a new theorem about the standard Wadge sum operation or require computation of its ordinal arithmetic.

We work on Baire space, or an explicitly homeomorphic countable product of Baire spaces. Write $A\leq_W B$ for usual continuous reducibility, and
\[
 A\leq_{\pm}B\quad\Longleftrightarrow\quad
 A\leq_W B\text{ or } A\leq_W B^c.
\]
By AD the resulting coarse degrees are wellordered as in the source. We write $r(A)$ for the order type of the coarse degrees strictly below $A$. The Borel sets used below require no stronger determinacy; we use AD to speak of the full coarse rank, and its standard consequence countable choice for sets of reals for countably many reduction codes. This consequence follows by considering a game in which the first player chooses an integer $n$ and the second writes a real, winning precisely if it belongs to the prescribed nonempty $n$-th set of reals. The first player cannot have a winning strategy, so determinacy provides the choices. In particular $\omega_1$ has uncountable cofinality, as a countable sequence of countable ordinals could otherwise be coded by countably many reals and bounded by a countable ordinal.

## 1. A complete $F_\sigma$ set and the two operands

Fix the set $H$ of eventually-zero sequences in $\omega^\omega$. It is $F_\sigma$, not $G_\delta$ (it is countable and dense in the perfect Baire space), and complete for $\boldsymbol\Sigma^0_2$ under continuous reductions. For the latter statement, if $C=\bigcup_m C_m$ is an increasing union of closed sets in Baire space, let $j_n(x)$ be the least $m\leq n$ such that the cylinder $[x\upharpoonright n]$ meets $C_m$; if none exists put $j_n(x)=n+1$. This depends only on a finite prefix. For $x\in C$ the sequence eventually stabilizes at the least $m$ with $x\in C_m$ (all earlier closed sets are eventually missed). For $x\notin C$ it tends to infinity, since each fixed $C_m$ is eventually missed. Thus the continuous sequence whose $n$-th entry records whether $j_n(x)\neq j_{n+1}(x)$ is eventually zero exactly on $C$. This also proves completeness after replacing the ambient countable alphabet by any homeomorphic one.

In particular $H$ and $H^c$ are not reducible to one another, because continuous preimages preserve $F_\sigma$ and $G_\delta$. Their coarse rank is the same, say $\alpha=r(H)$.

Let $X$ denote Baire space and, on $X\times X\cong X$, put
\[
 A=H\times X,\qquad B=X\times H^c,\qquad U=A\cup B.
\]
Each cylinder is ordinarily Wadge equivalent to its displayed factor (projection in one direction, insertion of a fixed other coordinate in the other), so $r(A)=r(B)=\alpha$.

Any set on Baire space which is the union of one $F_\sigma$ set and one $G_\delta$ set continuously reduces to $U$: reduce its first operand to $H$ and its second to $H^c$, and take the product of the reductions. We will show that there are $\omega_1$ distinct coarse ranks strictly above $\alpha$ and at most $r(U)$.

## 2. The marker construction

Regard the alphabet $\Lambda=\omega\cup\{+,-\}$ as countable discrete. Its infinite product $Z=\Lambda^\omega$ is homeomorphic to Baire space. The closed no-marker subspace $Z_0=\omega^\omega\subseteq Z$ is itself Baire space. Use $H\subseteq Z$ to mean the same complete eventually-zero set on this alphabet; its degree is unchanged.

For $D\subseteq Z_0$, define $S(D)\subseteq Z$ by:
- a sequence with both markers absent belongs to $S(D)$ exactly when it belongs to $D$;
- if its first marker is $+$, it belongs exactly when the entire infinite tail after that marker is in $H$;
- if its first marker is $-$, it belongs exactly when that tail is in $H^c$.

Equivalently,
\[
 S(D)=D\;\cup\!\bigcup_{u\in\omega^{<\omega}}u^\frown+^\frown H
 \;\cup\!\bigcup_{u\in\omega^{<\omega}}u^\frown-^\frown H^c .
\]
Here $u$ is a marker-free finite prefix, and the tail may contain further marker symbols, which are simply letters of the alphabet of $H$.

If $D\in\boldsymbol\Delta^0_2(Z_0)$, then the first two portions taken together are $F_\sigma$ in $Z$: the no-marker subspace is closed, $D$ is relatively $F_\sigma$, and each positive-marker portion is $F_\sigma$ on a clopen cylinder. The final portion is $G_\delta$ in $Z$, **not just a countable union of $G_\delta$ sets**: its complement consists of the closed no-marker subspace, the open union of all positive-marker cylinders, and the countable union of the negative-marker cylinders whose remaining tails lie in $H$. These three sets are all $F_\sigma$. Thus
\[
 S(D)\leq_W U
 \qquad(D\in\boldsymbol\Delta^0_2).
\]

Every basic cylinder $[u]$ with $u\in\omega^{<\omega}$ contains continuous copies of both $H$ and $H^c$ as reductions to $S(D)$, via $z\mapsto u^\frown+^\frown z$ and $z\mapsto u^\frown-^\frown z$. In particular both $H$ and $H^c$ reduce to $S(D)$. If $S(D)\leq_{\pm} H$, one of them would reduce ordinarily to the other, contrary to §1. Therefore $r(S(D))>\alpha$.

## 3. Reflection of coarse reducibility

For any $D_1,D_2\subseteq Z_0$,
\[
 S(D_2)\leq_{\pm}S(D_1)\quad\Longrightarrow\quad
 D_2\leq_{\pm} D_1 .
\]
Indeed, suppose the left-hand reduction is witnessed by continuous $f:Z\to Z$, into either $S(D_1)$ or its complement.

We claim $f[Z_0]\subseteq Z_0$. Otherwise pick $x\in Z_0$ such that $f(x)$ has a first marker. There is a marker-free finite prefix $v$ and sign $\epsilon\in\{+,-\}$ such that $f(x)$ begins with $v^\frown\epsilon$. By continuity some marker-free basic cylinder $[u]$ around $x$ maps entirely into the target cylinder $[v^\frown\epsilon]$. On that cylinder the target membership test, including any complementation in the proposed reduction, is either $H$ or $H^c$ composed with the continuous operation of deleting the fixed prefix. But inside $[u]$ the input membership test has both $H$ and $H^c$ as reductions, as shown in §2. Composition would give ordinary reductions of both to a single one of $H,H^c$, an impossibility.

This proves the claim. Restrict $f$ to $Z_0$, using $S(D_i)\cap Z_0=D_i$. It then witnesses the displayed coarse reduction with the same choice of sign. In particular distinct coarse degrees of $D$ yield distinct coarse degrees of $S(D)$.

## 4. The uncountable rank interval, and failure of the proposed bound

We recall explicitly why there are $\omega_1$ many distinct coarse Wadge degrees among $\boldsymbol\Delta^0_2$ sets. This follows from the classical Hausdorff difference hierarchy and can also be seen directly as follows.

For a set $D$ in a Polish space and closed $F$, write
\[
 \partial_D(F)=\overline{F\cap D}\cap\overline{F\setminus D}.
\]
Iterate with the whole ambient space as $F_0$, using $F_{\xi+1}=\partial_D(F_\xi)$ and intersection at limit stages. Replace $D$ by its complement and the derivative does not change. If $D=f^{-1}(E)$ for continuous $f$, induction proves $F_\xi(D)\subseteq f^{-1}(F_\xi(E))$ at every stage, using continuity at successors. Hence the first stage at which the derivative is empty is monotone under coarse reducibility and equal for mutually coarsely reducible sets.

For a $\boldsymbol\Delta^0_2$ set this stage is a countable ordinal. No nonempty closed $F$ can satisfy $\partial_D(F)=F$: otherwise both $F\cap D$ and $F\setminus D$ are dense and relatively $F_\sigma$, so their closed pieces are nowhere dense in the complete space $F$, contradicting Baire. Since a strict decrease of closed sets can be witnessed by a basic open set meeting the earlier set and missing the later one, the wellordered sequence has at most countably many strict successor decreases (choose the least such basic open set, which cannot witness a later decrease). Thus it becomes empty before $\omega_1$.

These countable empty-stage ordinals are unbounded in $\omega_1$ even for sets in Baire space. To verify this, for each countable ordinal $\xi$ construct a countable compact $K_\xi\subseteq 2^\omega$ containing its designated root $p=0^\omega$, and a subset $A_\xi\subseteq K_\xi$, such that $p$ belongs to its $\xi$-th derivative computed relative to $K_\xi$. At stage zero take $K_0=\{p\}$ and color $p$ arbitrarily as belonging or not belonging to $A_0$. At a positive successor $\xi=\eta+1$ use $\eta_n=\eta$ for all $n$. At a nonzero countable limit $\xi$, choose $\eta_n<\xi$ with both the even and odd subsequences cofinal in $\xi$ (take a cofinal sequence and repeat each term twice). Set
\[
 K_\xi=\{p\}\cup\bigcup_{n\in\omega}0^n1{}^\frown K_{\eta_n}.
\]
This is countable and compact; the displayed clopen copies converge toward the root. Color each copy according to its earlier $A_{\eta_n}$, or its complement within that copy, in such a way that the copied root belongs for even $n$ and does not belong for odd $n$. Color $p$ arbitrarily. Derivatives within a clopen copy agree with the restriction of the ambient relative derivatives, by induction on the derivative stage. For every $\delta<\xi$, infinitely many copied roots of each color belong to the $\delta$-th derivative because $\eta_n\geq\delta$ for infinitely many even and odd $n$. Since these roots converge to $p$, the root is in the $(\delta+1)$-st derivative. At limits it remains in the intersection. This proves the recursive assertion.

Embed each $K_\xi$ as a closed subset of Baire space via the binary alphabet and use $D=A_\xi$ with no additional points outside $K_\xi$. It is countable and hence $F_\sigma$, while its complement is the open complement of $K_\xi$ union the countable set $K_\xi\setminus A_\xi$, hence also $F_\sigma$. Thus $D$ is $\boldsymbol\Delta^0_2$. Its ambient derivatives contain the relative derivatives on $K_\xi$ by induction under inclusion, so its empty-stage ordinal exceeds $\xi$. For each given countable $\xi$ this is an ordinary recursion along a countable wellorder; the required cofinal sequences can be obtained from a fixed enumeration of that wellorder.

Now suppose $r(U)<\alpha+\omega_1$. The interval of ranks $(\alpha,r(U)]$ would be countable. By §§2–3 each $S(D)$ for $D\in\boldsymbol\Delta^0_2$ has rank in this interval, and its rank determines a unique coarse degree of $D$ (two equal ranks give mutual coarse reductions and §3 applies). In particular the derivative empty-stage ordinal of $D$ is uniquely determined by that rank. Thus only countably many derivative empty-stage ordinals could arise, so they would be bounded below $\omega_1$. The preceding construction contradicts this. We conclude
\[
 \boxed{\ r(A)=r(B)=\alpha,\qquad r(A\cup B)\geq\alpha+\omega_1.\ }
\]
This answers the proposed strict-bound question negatively.

## 5. Countably many operands and exact degreewise bounds

For the same $H$ and $\alpha$, on $X^\omega\cong X$ take
\[
 B_n=\{(x_i)_{i\in\omega}:x_n\in H^c\}.
\]
Every $B_n$ has coarse rank $\alpha$, and $V=\bigcup_n B_n$ is $\boldsymbol\Sigma^0_3$-complete: a $\boldsymbol\Sigma^0_3$ set is a countable union of $G_\delta$ sets, each reducible to $H^c$, and the product of these continuous reductions gives a reduction to $V$.

The set $U$ from §1 is $\boldsymbol\Delta^0_3$ (both a finite union of $F_\sigma$ and $G_\delta$ sets, and its complement, belong to $\boldsymbol\Sigma^0_3$). Since $V$ is not $\boldsymbol\Delta^0_3$, it cannot reduce to either $U$ or $U^c$. Wellordering of the coarse degrees now gives $r(V)>r(U)\geq\alpha+\omega_1$. Hence the countable-union question also has a negative answer to the suggested additive bound, already even when all the operands are of the same ordinary nonselfdual degree.

More generally there are these exact, attained upper bounds for any specified coarse degree, stated in terms of continuous operations rather than a simple ordinal expression. Let $P\subseteq X$ be any nontrivial representative of that degree and write $P^+=P$, $P^-=P^c$. Define
\[
 U_{\epsilon,\delta}(P)
 =(P^\epsilon\times X)\cup (X\times P^\delta).
\]
Then the maximum coarse rank of a union of two sets of that degree is
\[
 \max\{r(U_{+,+}(P)),r(U_{+,-}(P)),r(U_{-,-}(P))\}.
\]
Indeed, each operand reduces to $P$ or $P^c$ by the definition of a coarse degree. Taking products of the two reducing maps reduces the union to one of the four signed unions, where interchanging the coordinates identifies the two mixed-sign cases. Conversely the displayed signed cylinders each belong to the prescribed coarse degree and realize every candidate in the maximum.

For countable unions of sets of that same nontrivial coarse degree the corresponding maximum is attained by
\[
 W_\omega(P)=\{(x_n)\in X^\omega:\exists n\ (x_{2n}\in P\text{ or }x_{2n+1}\notin P)\}.
\]
Every displayed individual cylinder has the prescribed coarse degree. For any countable sequence of operands choose a reduction code of each operand to $P$ or $P^c$; these countably many choices of reals are permitted by AD. Assign the reducing map of the $n$-th operand to coordinate $2n$ or $2n+1$ according to its sign, and fill the unused coordinate with a fixed point of $P^c$ for a positive slot and a fixed point of $P$ for a negative slot. The resulting product map is continuous and reduces the given countable union to $W_\omega(P)$. This proves attainment and maximality. For the trivial coarse degree represented by the empty set, all operands are empty or full and both maxima are simply the trivial rank.

## Provenance and prior work

The original source explicitly assumes AD and uses coarse ranks, so a statement formulated with arbitrary functions or just ordinary Wadge-equivalence of the two displayed operands would not address its question. The source was unanswered when checked on 27 December 2026; the comments mention Steel's pointclasses not closed under positive Boolean operations, without resolving the proposed numerical inequality. The [Left to Solve record](https://lefttosolve.com/p/mo-100595) explicitly flags its earlier Lean submission as a proof of a mis-stated version, not a solution of this problem.

The classical Wadge-sum operation is closely related to the marker construction in §2; compare J. Duparc, [Wadge hierarchy and Veblen hierarchy Part I: Borel sets of finite rank](https://doi.org/10.2307/2694911), JSL 66 (2001), 56–86. Classical results on that operation and the Borel Wadge hierarchy provide another way to obtain such rank bounds. Our proof above directly reflects coarse reducibility and does not require any choice of convention for ordinal arithmetic of the Wadge sum. It does not claim novelty for the marker operation, the difference hierarchy, or the general underlying Wadge theory.

Searches by source ID/title and mathematical keywords in the project, WRS paper and answer catalogs, public Hexagon/aixiv/ProbXiv/IsItSolved indices and general literature did not locate an answer to the source question. This limited search is not a guarantee of priority. The manuscript is a paper proof, not a claim of Lean formalization.

The separate Hexagon catalogue review on 2026-12-27 for `100595`, `Wadge rank union`, `Wadge sum`, `coarse Wadge` and `Wadge rank` returned no matching works. The exact coarse-degree definition and AD assumption in the original question were checked. This is a complete candidate direct proof, not a claim to novelty of classical Wadge hierarchy results.
