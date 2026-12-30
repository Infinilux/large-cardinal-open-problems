# Density of attacking-cop ratios on connected graphs

**Question answered.** Florian Brendle, Alice Lacaze-Masmonteil and Torsten Ueckerdt, [*The game of Cops and Attacking Robbers: when the cops need backup*, arXiv:2612.35905v1, Question 7.3, p. 29](https://arxiv.org/pdf/2612.35905v1#page=29), ask whether the ratios of attacking to ordinary cop numbers of connected graphs are dense in $[1,2]$.

**Theorem.** For finite simple connected undirected graphs, with the games defined in that paper,
\[
 \boxed{\displaystyle
 \overline{\{\operatorname{cc}(G)/c(G):G\text{ connected}\}}=[1,2].}
\]
In fact, we prove directly that for each $a\in[1,2]$ and each integer $m\ge2$ there is a connected graph whose ratio differs from $a$ by at most $3/m$.

## 1. Notation and two families

In the ordinary game, cops choose starting vertices and a robber then picks a starting vertex. All cops take turns (one simultaneous move, each cop may move along an edge or stay), alternating with robber turns; the robber likewise moves or stays. Cops win by occupying the robber's vertex. In the attacking variant, on the robber's own turn it can instead move onto the vertex of an adjacent cop and eliminate that cop. It can eliminate at most one cop per turn, and another cop remaining on that vertex immediately wins on the following cops' turn. The robber cannot start by eliminating a cop. We use exactly the rules of Section 1 of the source, not a geometric pursuit model. The least numbers of cops guaranteeing a win are denoted $c(G)$ and $\operatorname{cc}(G)$.

The elementary inequalities
\[
 c(G)\le\operatorname{cc}(G)\le2c(G)
 \tag{1}
\]
are Observation 1.1 of the source; one may double each cop in a winning ordinary strategy so that an attempted elimination is immediately met by its partner. In particular all ratios lie in $[1,2]$.

We use two families.

* The source itself proves in Theorem 3.8 that, for every $r\ge1$, there exists a finite connected graph $B_r$ with
  \[
  c(B_r)=r,\qquad\operatorname{cc}(B_r)=2r.
  \tag{2}
  \]
  We rely on its construction, not on an unproved conjecture.
* For every integer $m\ge2$, let $A_m=Q_{2m-2}$ be the ordinary binary hypercube on dimension $2m-2$. We have
  \[
  c(A_m)=\operatorname{cc}(A_m)=m.
  \tag{3}
  \]
  The upper bound for the attacking number is the known result of Sandip Das and Harmender Gahlawat, [*Variations of cops and robbers game on grids*, Discrete Applied Mathematics (2021), 340–349, Theorem 2(b)](https://doi.org/10.1016/j.dam.2020.02.004), stating $\operatorname{cc}(Q_d)\le\lceil d/2\rceil+1$. It gives $\operatorname{cc}(A_m)\le m$ as $d=2m-2$ is even.

For completeness, the ordinary lower bound in (3) has a short direct proof. Put $d=2m-2\ge2$. Suppose there are at most $k=d/2=m-1$ cops in $Q_d$. The robber can begin outside their closed neighborhoods because
\[
 k(d+1)\le \tfrac d2(d+1)<2^d.
\]
For even $d\ge2$ the strict inequality follows by induction, starting with $3<4$ at $d=2$ and using $(d+2)(d+3)<4d(d+1)$ when $d\ge2$. Maintain that after each robber turn its distance from every cop is at least two. No cop can capture it in the immediately following turn. Consider the cops' positions after that turn. If there is still no cop adjacent to the robber, the robber may pass. Otherwise some cop is at distance one. The closed neighborhood of a distance-one cop covers precisely one of the robber's $d$ neighbors (because the hypercube has no triangles). A distance-two cop covers precisely two of these neighbors, and a cop at larger distance covers none, by the binary coordinate description. Hence at most $2k-1<d$ neighbors are covered in total. The robber moves to an uncovered neighbor and restores its invariant. This strategy evades all $m-1$ cops; $c(A_m)\ge m$. Combining with (1) and the known attacking upper bound proves (3).

## 2. Joining graphs at a single vertex

We need controlled bounds for the graphs obtained by identifying one vertex of a connected graph $G$ with one of a disjoint connected graph $H$. Denote the resulting connected graph by $Z=G\vee H$ and the common vertex by $o$. There are no other shared vertices or edges between the two summands.

**Lemma.**
\[
\begin{split}
 \max\{c(G),c(H)\}&\le c(Z)\le\max\{c(G),c(H)\}+1,\\
 \max\{\operatorname{cc}(G),\operatorname{cc}(H)\}
 &\le\operatorname{cc}(Z)\le\max\{\operatorname{cc}(G),\operatorname{cc}(H)\}+2.
\end{split}
\tag{4}
\]

**Ordinary lower bound.** The projection $\pi_G:Z\to G$ is the identity on $G$ and sends every vertex of $H$ to $o$. Each edge of $Z$ projects to an edge or a repeated vertex. The robber may stay inside $G$ and use a winning strategy against the projected cops whenever there are fewer than $c(G)$ actual cops. Actual capture would require projected capture, so this is also a winning strategy in $Z$. Interchanging $G,H$ proves the lower bound.

**Attacking lower bound.** There is an additional detail: attacking a projected cop outside $G$ would not necessarily eliminate the actual cop. We show that this never occurs when a virtual winning strategy is used. Assume the number of cops is less than $\operatorname{cc}(G)$. The actual robber plays entirely in $G$ and follows a winning attacking-robber strategy in $G$ against the projections of all actual surviving cops. This virtual game exists because every projected move is legal, with a collapsed edge read as a pass.

In any play following the virtual winning strategy, immediately after each robber turn the robber is not on or adjacent to any surviving virtual cop; otherwise the next cops' move could win. The same is true of its chosen starting vertex, because the cops move first. Suppose that the strategy instructs the robber to eliminate a virtual cop currently at $o$, but the corresponding actual cop is outside $G$ (in $H\setminus\{o\}$). In that case the previous actual position of that cop was also in $H$ including possibly $o$, since the only point through which $H\setminus\{o\}$ is entered from $G$ is $o$. Its previous projected position was therefore already $o$. Yet at the beginning of the current cop turn the virtual robber was neither on nor adjacent to $o$, by the winning-strategy invariant. The robber does not move during the cop turn. It cannot now attack a cop at $o$, a contradiction.

Thus each virtual elimination is of a cop actually located at the attacked vertex of $G$. Perform the same elimination in the actual game. The virtual and actual surviving cop lists continue to correspond under projection; this argument applies inductively after any number of eliminations. Because actual capture inside $G$ would imply capture in the virtual game, the strategy avoids all actual cops indefinitely. This gives $\operatorname{cc}(Z)\ge\operatorname{cc}(G)$; the symmetric argument gives the other lower bound.

**Upper bounds.** Begin with all cops on $o$. Leave one guard there permanently. If the robber is adjacent to $o$ at the start of a cops' turn then this guard captures it. Otherwise, starting outside $o$ and its neighborhood, the robber cannot cross $o$ without first ending its own turn adjacent to the guard and thereby losing. In the attacking variant it also cannot eliminate this guard, since doing so would require being adjacent to $o$ immediately before its own turn, whereas at the cops' turn just before that the stationary guard would have captured it. If the robber starts at a neighbor of $o$, the guard immediately wins; it is forbidden to start by attacking. Therefore, except in plays already won by the guard, the robber is restricted to a single summand throughout the play.

For the ordinary upper bound, use $\max\{c(G),c(H)\}$ additional cops. Once the robber's summand is known, these cops may move to starting positions for a winning ordinary strategy in that graph (which is connected); any earlier encounter also wins. The guard keeps the robber in that summand, so its actual position after deployment is a valid starting robber position for the strategy. This costs at most $\max\{c(G),c(H)\}+1$.

For the attacking upper bound, deployment requires extra care. The source's Lemma 4.6 gives a spreading strategy with at most $\operatorname{cc}(K)+1$ cops from any given vertex of a connected graph $K$. Here is the brief argument in this setting. Let $s=\operatorname{cc}(K)$ for the robber's summand. Start $s+1$ active cops at $o$, in addition to the permanent guard. As a stack, visit the $s$ positions in a winning starting multiset and drop off one cop at each visit (including repeated positions). While moving or dropping off, the stack has at least two cops at its occupied vertex on the turn when it arrives at each designated position. An attack on a vertex with two cops is met by an immediate win by the other cop. Cops already dropped off remain stationary during deployment, and the robber cannot attack one by first becoming adjacent to it: that cop would capture it on the immediately following cops' turn. More explicitly, any putatively successful attack on a stationary cop would require being adjacent to it at the start of the preceding cop turn, in which case the strategy instead takes the winning capture. At the time the stack last moves away, its previously dropped-off cops retain this property. At completion there are $s$ cops in the chosen winning multiset, and potentially one extra cop elsewhere; the extra cop can thereafter be ignored. The permanent guard prevents departure from $K$. The cops in the multiset now execute a winning attacking strategy inside $K$.

With $\max\{\operatorname{cc}(G),\operatorname{cc}(H)\}+1$ active cops and one guard, the required stack is available regardless of the chosen summand. Additional cops, when not needed, can remain on $o$ or be ignored. This proves the last upper bound in (4), completing the lemma. The point of the additive bounds is that the correct strategy does not require choosing or guessing the robber's summand before it chooses its initial position.

## 3. Approximating every real ratio

Fix $a\in[1,2]$ and an integer $m\ge2$. Put
\[
 r=\lfloor am/2\rfloor.
\]
Because $1\le a\le2$ and $m\ge2$, we have $1\le r\le m$ and $am-2<2r\le am$. Form $Z_m=A_m\vee B_r$ by identifying any vertex from each of the families in (2) and (3). By (4),
\[
 m\le c(Z_m)\le m+1,
\quad
 \max\{m,2r\}\le\operatorname{cc}(Z_m)
           \le\max\{m,2r\}+2.
\]
Since $a\ge1$, the max on the right is at most $am$, and that on the left is greater than $am-2$. It follows that
\[
 \frac{am-2}{m+1}<\frac{\operatorname{cc}(Z_m)}{c(Z_m)}
 \le\frac{am+2}{m}.
\]
The lower deviation from $a$ is strictly less than $(a+2)/(m+1)\le 4/(m+1)$; the upper deviation is at most $2/m$. Choosing instead $r$ to be a nearest integer to $am/2$ (either closest integer at a tie), we still have $1\le r\le m$ and now $|2r-am|\le1$. With this choice the corresponding bounds are
\[
 \frac{am-1}{m+1}\le\frac{\operatorname{cc}(Z_m)}{c(Z_m)}
 \le\frac{am+3}{m}.
\]
Since $(a+1)/(m+1)\le 3/(m+1)<3/m$, this proves the stated $3/m$ approximation guarantee. In particular the ratios converge to $a$ as $m\to\infty$. Every $a\in[1,2]$ belongs to the closure, while (1) proves that nothing outside $[1,2]$ belongs to it. This answers Question 7.3 affirmatively.

## 4. Scope and provenance

The proof uses the published hypercube attacking upper bound of Das–Gahlawat, the source's proved family $B_r$, and its spreading deployment argument. The ordinary hypercube lower bound was supplied explicitly. The new deduction is the point-gluing comparison with the attacking projection detail checked, and the approximation using the two families with different ratios. Only density, and the quantitative approximation just given, is claimed; no exact-realizability assertion for every rational ratio or prescribed pair $(c,\operatorname{cc})$ is needed.

A search by the source's arXiv identifier, title, question, and the graph-game terminology, including the local World Research State index, found no prior answer to Question 7.3 in the material surveyed. The citations above account for the existing mathematical ingredients. This is a complete short paper proof relative to those published theorems, not a Lean verification or independent human peer review.
