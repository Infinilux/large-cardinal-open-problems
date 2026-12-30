# A rank-derived ultrapower with an internally captured large nonwellorderable range

**Candidate paper proof.** Two independent internal mathematical reviews passed. Not Lean-verified, externally peer-reviewed, or submitted.

## 0. Exact question and scope

Gabriel Goldberg, *Even ordinals and the Kunen inconsistency* ([author's manuscript, §3.4, printed p.16](https://math.berkeley.edu/~goldberg/Papers/EvenOrdinalsAndTheKunenInconsistency.pdf#page=16), also arXiv:2006.01084v3 (18 February 2021)), asks whether for the particular ultrafilter $U$ derived from a nontrivial elementary $j:V_{\epsilon+2}\to V_{\epsilon+2}$ with even $\epsilon$, using the seed $j[V_\epsilon]$, membership $j_U[S]\in M_U$ implies $S\preccurlyeq^* V_{\epsilon+1}$. The notation $\preccurlyeq^*$ means partial surjective image (Definition 2.4). The paragraph states the converse for arbitrary sets $S$, and separately singles out $S=\mathcal P(\epsilon^+)$. The preceding sentence about definability of embedding restrictions concerns transitive $S$.

We refute the literal general converse consistently relative to ZFC + $I_0$, even with the **whole universe ultrapower satisfying Łoś and having a transitive collapse**. The counterexample $A$ is not transitive. We make no assertion about transitive sets or the singled-out $\mathcal P(\epsilon^+)$ case. In particular, the theorem is not a refutation of a possible narrower reading that asks only for that special case. There is no DC assumption in the source general question, and we do not assert DC in the final model.

**Theorem.** Relative to ZFC + $I_0$, there is a model $W\models\mathrm{ZF}$, a limit cardinal $\lambda$, and a nontrivial elementary $k:V_{\lambda+2}^W\to V_{\lambda+2}^W$ with critical point $<\lambda$ such that, for
$$
X=V_{\lambda+1}^W,\qquad U=\{B\subseteq X:k[V_\lambda]\in k(B)\},
$$
the (Quine-pair-coded) rank-derived ultrafilter has a well-founded, elementary full ultrapower $i:W\to M_U$ and there exists a set $A\in W$ for which
$$
i[A]=i(A)\in M_U,\qquad A\not\preccurlyeq^* X.
$$
In fact $A$ is infinite, and every partial function from $X$ into $A$ has finite range. The notation in the displayed definition of $U$ is meaningful because $B\subseteq V_{\lambda+1}$ lies in $V_{\lambda+2}$, and the seed itself is an element of $V_{\lambda+1}$ since it is a subset of $V_\lambda$.

The mechanism is to place an unordered family of *orbits* of entire Cohen matrices above all low ranks, rather than an unordered family of single Cohen columns. The extra within-orbit symmetry ensures that selecting possible witnesses on a measure-one part of $X$ still reduces to the old model's Łoś property; it prevents a merely formal, potentially ill-founded counterexample to the converse.

## 1. Starting model and its presentation over choice

Start with an $I_0$ model of ZFC. Schlutzenberg, *On the consistency of ZF with an elementary embedding from $V_{\lambda+2}$ into $V_{\lambda+2}$*, [arXiv:2006.01077, Corollary 4.3, pp.24–25](https://arxiv.org/pdf/2006.01077#page=24), gives a ZF inner model
$$
N=L(X)[k],\qquad X=V_{\lambda+1}^{N},
$$
in which $k:V_{\lambda+2}^{N}\to V_{\lambda+2}^{N}$ is nontrivial elementary with critical point below the even limit cardinal $\lambda$. Its original $I_0$-witness can be taken proper. We need only this set embedding and the indicated constructible presentation; the existence of the global $I_0$ witness need not survive our final construction. One can also use Goldberg's Theorem 6.8 in the corresponding relative model.

Let $U\in N$ be the ultrafilter derived from $k$ using $k[V_\lambda]$. By Goldberg, [Lemma 6.7, printed pp.49–50](https://math.berkeley.edu/~goldberg/Papers/EvenOrdinalsAndTheKunenInconsistency.pdf#page=49), applied within $N=L(X)[k]$, its full $N$-ultrapower satisfies Łoś's theorem and is well-founded. In particular $N\models U\text{-}\mathrm{AC}_X$: whenever $F:X\to V$ is a family of nonempty sets, there is a function choosing a member of $F(x)$ for $U$-almost all $x$. This follows directly from the existential step of Łoś (or Spector's equivalence); the domain can be any member of $U$, by replacing values on the complement by a fixed singleton. The ultrafilter is countably complete by the well-founded elementary ultrapower just cited (a countable incompleteness would produce a nonstandard natural number there). It is nonprincipal: if the seed were $k(a)$ for $a\in X$, then its pullback under $k$ is all of $V_\lambda$, so $a=V_\lambda$; but $k(V_\lambda)=V_\lambda\ne k[V_\lambda]$ since the critical point is not in the range.

Every element of $N=L(X)[k]$ is ordinal definable with $k$ and finitely many members of $X$ as parameters. This is precisely the definability property used in Goldberg's Lemma 6.7. Finite tuples of members of $X=V_{\lambda+1}$ have uniform codes in $X$, by the rank-preserving pairing convention of the source §2.4 (or by the Quine–Rosser pairing stated there). Thus $N\models\mathrm{SVC}$: for a set $D$, one takes all codes consisting of a formula, finitely many $X$-parameters and ordinal parameters whose defining computations witness membership in $D$; by Replacement there is a bound on the least ordinal codes needed for elements of $D$, and hence a surjection from $X\times\eta$ onto $D$ for some ordinal $\eta$ (with the empty case trivial). The definition may use satisfaction of set-sized constructible levels, not a global truth predicate.

By Usuba, *Choiceless Löwenheim–Skolem property and uniform definability of grounds*, [arXiv:1904.00895v4, Proposition 2 and Corollary 12, final pages](https://arxiv.org/pdf/1904.00895v4), using Blass's SVC equivalence with forceability of choice, there is an extension of $N$ which is a set-generic extension $B[G]$ of a transitive ZFC model $B$, with $N$ a symmetric submodel of $B[G]$. Use this presentation, writing
$$
N=\mathrm{HS}_{\mathcal S_0}^{G},\qquad
\mathcal S_0=(Q,\mathscr G_0,\mathscr F_0)\in B,
$$
where $G\subseteq Q$ is $B$-generic. All subsequent forcing and automorphism selections below are over the choice model $B$; no use of AC in $N$ or in $W$ is made. This is an ordinary relative consistency construction (one may pass to the stated generic extension to obtain the presentation).

## 2. High forcing, two symmetry layers and orbit parameters

Work in $B$. Fix a sufficiently large regular uncountable cardinal $d$; the precise size requirement is given in §3. Take two index sets $I=J=d$, and
$$
P=\{p:p\text{ is a partial map }I\times J\times d\to 2,
                      \ |\operatorname{dom}p|<d\},
$$
ordered by reverse inclusion. It is $<d$-closed in $B$. Let $H\subseteq P$ be such that $G\times H$ is $B$-generic for $Q\times P$. We may analyze the product with $P$ first; $G$ is then $Q$-generic over $B[H]$.

For $i\in I$, the generic matrix at block $i$ is the total function
$$
g_i:J\times d\to 2,\quad g_i(u,\xi)=(\bigcup H)(i,u,\xi).
$$
Let $\Gamma=(\operatorname{Sym}(J))^B$, the ground permutations of the columns. Define the orbit
$$
E_i=\{\pi g_i:\pi\in\Gamma\},\qquad
A=\{E_i:i\in I\};
$$
the convention for the action is $(\pi g)(\pi(u),\xi)=g(u,\xi)$. In the full extension all columns of distinct indexed coordinates $(i,u)\ne(i',u')$ are different: for each pair the dense set assigning opposite bits at some unused coordinate is met. In particular the column sets of distinct blocks are disjoint, the $E_i$'s are pairwise distinct, and $A$ is infinite.

The automorphism group $\mathscr G_1$ of $P$ consists of arbitrary ground permutations of $I$, together with an arbitrary ground choice of a column permutation in $\Gamma$ in each block. Let $K_F$ for a finite $F\subset I$ be the subgroup fixing every block in $F$ **pointwise** (both its block index and its internal columns); outside $F$ both levels of permutations are allowed. These subgroups generate a normal filter. Take the product symmetric system over $B$ whose filter of groups is generated by $K_0\times K_F$ with $K_0\in\mathscr F_0$ and $F$ finite. Denote its symmetric model by $Z$.

Every $g_i$ has a hereditarily symmetric name with high support $\{i\}$. The name for $E_i$ uses all ground column permutations and is invariant under within-block permuting of columns; it too has support $\{i\}$. The name for $A$ is invariant under the whole high group. Consequently $A\in Z$, every matrix $g_i\in Z$, and $N\subseteq Z\models\mathrm{ZF}$ by the symmetric extension theorem. We use the possibly smaller actual universe
$$
W=L(X,k,A)
$$
in the full ambient extension. Here $L(X,k,A)$ is the relative constructible model obtained from the **transitive closure of the set of these parameters**, i.e. the least transitive ZF inner model with all ordinals containing the three sets. It is a ZF model including Replacement (the standard relative constructibility construction from a set of parameters, also denoted $L(T)$ for its transitive hull $T$); the construction does not require $T$ to be wellorderable. This is not $L[A]$ treating a nonwellorderable parameter merely as an externally supplied subset of ordinals. Since $N=L(X)[k]=L(X,k)$, $N\subseteq W\subseteq Z$. It follows in particular that $W$ contains every $g_i$, because $g_i\in E_i\in A$, and every finite tuple of such matrices. We do not give $W$ the entire indexed sequence of matrices.

We record the following forcing fact.

**Relocation lemma.** Let $F\subset I$ be finite, and let $i_0,\ldots,i_{n-1}$ be distinct indices outside $F$, and $b_0,\ldots,b_{n-1}$ distinct indices outside $F$. Given $p,q\in P$ with $q\le p$, there exists $\sigma\in K_F$ sending each $i_t$ to $b_t$, such that $q$ and $\sigma p$ are compatible.

Indeed extend the finite injective block assignment to a permutation of $I$ fixing $F$. In every nonfixed block choose a column permutation moving all columns used by the translated $p$-condition off the columns used by $q$ there. Both sets of columns have size $<d=|J|$; in $B\models\mathrm{ZFC}$ such permutations exist, and they can be chosen simultaneously. In the blocks of $F$ leave every coordinate fixed; $q\le p$ gives compatibility there. The union of the compatible partial functions is again a condition. This proves the lemma.

Consequently below any fixed product condition $r=(r_0,p)$, the conditions extending both $r$ (or a condition below $r$ under consideration) and some $(r_0,\sigma p)$, where $\sigma$ is as in the relocation lemma for the prescribed tuple, are dense below $r$. If $r\in G\times H$, there is such a $\sigma$ with $(r_0,\sigma p)\in G\times H$. This is an application of genericity to a ground dense set; it does not require finding one ground permutation that works for all source parameters at once.

## 3. Exact preservation of low rank and of ordinal-valued functions on $X$

Here are the relevant name bounds and preservation details. For the $Q$-system in $B$ let $C_\rho$ be the set of all hereditarily symmetric $Q$-names of name-rank at most $\rho$. Use the ordinary recursive name rank (the supremum of the subname ranks plus one) and also include the empty name. For a fixed ordinal bound $r>\lambda+10$, these bounded name sets are ground sets. Choose regular $d$ strictly larger than $|Q|, |\mathscr G_0|, |\mathscr F_0|$, the cardinalities of **all** (including nonsymmetric) $Q$-names of name-rank at most $r+10$, and the ordinal $r+10$. This is possible in $B\models\mathrm{ZFC}$; increasing $r$ at the outset causes no problem. As $P$ is $<d$-closed, it adds no sequences of ordinals of length $<d$ in $B[H]$. Thus it adds no subsets of any ground set of size $<d$, leaves the bounded $Q$-name hierarchy just described exactly unchanged, and leaves its ground automorphism and symmetry computations unchanged. The name-hierarchy assertion follows by induction through the bound, since at each step the next names are subsets of the relevant ground product with $Q$.

For clarity we justify how the bound applies to arbitrary names. If a hereditarily symmetric $Q$-name $\tau$ takes a value of rank $\le\rho$ in a particular generic extension, it has an equivalent-at-that-generic hereditarily symmetric name of name-rank $\le\rho$ (or use the harmless bound $\rho+1$). Induct on the rank of the value. Form the name listing all pairs $(q,\sigma)$ with $\sigma$ in the bounded lower-rank pool and $q\Vdash_Q\sigma\in\tau$ in the full forcing semantics. It evaluates to the same set: each member has a lower-rank symmetric name by the induction, and membership has a forcing condition by the ordinary truth lemma. It contains no spurious member. Its symmetry subgroup contains the stabilizer of $\tau$ because the whole lower-rank pool and the forcing relation are invariant under the automorphisms, and every subname used is hereditarily symmetric. This induction, with the union of lower pools at limit ranks, proves the bound without needing a choice of one name per member in a choiceless extension. We apply it in $B[H]$, which satisfies ZFC anyway.

If $\tau$ is a hereditarily symmetric $Q\times P$-name, partially interpreting its $P$-coordinate using $H$ gives a $Q$-name $\tau_H\in B[H]$, recursively retaining the pairs whose $P$-condition is in $H$. The first-coordinate automorphisms commute with this partial interpretation by induction on names. Every subname therefore retains a first-coordinate symmetry subgroup in $\mathscr F_0$; $\tau_H$ is hereditarily symmetric for the old system (computed in $B[H]$). Also $\tau^{G\times H}=\tau_H^G$.

Now if $z\in Z$ has rank below $r$, partially interpret a $Z$-name for $z$, then apply the preceding bounded-name construction. The bounded symmetric name belongs to $B$, since its entire bounded pool and all subsets of the relevant name sets are unchanged in $B[H]$. Its symmetry in $B[H]$ implies symmetry in $B$, by absoluteness of the action of the old group and filter. Its value belongs to $N$. Together with $N\subseteq W\subseteq Z$, this proves
$$
V_r^W=V_r^N.
\tag{1}
$$
In particular $V_{\lambda+2},X,k,k[V_\lambda],U$, $\mathcal P(X)$, and $\mathcal P(X\times X)$ are unchanged. The ordinal $\lambda$ remains a limit cardinal since any purported low-rank bijection is unchanged. The definition of $U$ using $k$ and the same seed is unchanged, $k$ is still elementary on the exact rank structure, and $U$ remains a countably complete nonprincipal ultrafilter because an $\omega$-sequence of its members and its intersection have bounded low rank.

We need a stronger fact for well-foundedness:
$$
\{f\in W:f:X\to\mathrm{Ord}\}=\{f\in N:f:X\to\mathrm{Ord}\}.
\tag{2}
$$
In fact the same holds with $Z$ on the left. Here is a proof not assuming any absoluteness of high ordinal names. Fix $f\in Z$ as on the left, a product symmetric name, and its partial $Q$-interpretation $\tau_H$. Fix a ground hereditarily symmetric $Q$-name $\dot X$ whose $G$-value is $X$. Choose the bounded pool $C_r$ above, which by its bounding property covers every possible actual $x\in X$ in $B[H][G]$ that is the value of a symmetric name. Within $B[H]$ form the relation of triples
$$
(q,\sigma,\alpha),\quad q\in Q,\ \sigma\in C_r,\ \alpha\in\mathrm{Ord},
$$
such that $q$ forces that $\tau_H$ is a function from $\dot X$ to ordinals, $\sigma\in\dot X$, and $\tau_H(\sigma)=\check\alpha$. For each fixed $(q,\sigma)$ there is at most one $\alpha$. This relation is a set by the forcing theorem and Replacement in $B[H]$; equivalently it is a partial ordinal-valued function on the ground set $Q\times C_r$ of size $<d$. It therefore belongs to $B$, since no sequences of ordinals of such length have been added. The graph name formed from these triples is hereditarily symmetric: a subgroup in $\mathscr F_0$ fixes both $\tau_H$ and $\dot X$, and hence the relation, and all subnames are old symmetric names or ordinal check names. Ground symmetry is absolute. At $G$ this graph is precisely $f$, by the ordinary truth lemma and the bounded-name coverage of $X$. Thus $f\in N$, proving (2).

Neither (1) nor (2) asserts that $P$ is closed over $B[G]$; we used it first over $B$, where it is closed, followed by the exact canonical $Q$-name arguments. This avoids any choice hypothesis on $N$.

## 4. The new family defeats the surjective bound

**Claim.** Every partial function $f:X\rightharpoonup A$ belonging to $Z$ has finite range.

Fix a product symmetric name $\dot f$ and a finite high support $F$ for it, meaning that the first-coordinate identity times $K_F$ fixes it. If $f(x)=E_i$ for $i\notin F$, use a ground $Q$-only name for $x\in X\subset N$. By the full forcing truth lemma a product condition $r=(r_0,p)\in G\times H$ forces functionality and this equality. Choose $i'\in I\setminus(F\cup\{i\}\cup\operatorname{supp}p)$. Such an index exists since $F$ is finite and $p$ involves fewer than $d$ blocks. Swap blocks $i$ and $i'$ without changing their column indices. This automorphism fixes $\dot f$, the name of $x$, and $A$, and carries $E_i$'s name to $E_{i'}$'s name. The conditions $r$ and its image are compatible because $p$ has nothing at $i'$. A common extension would force $f(x)=E_i=E_{i'}$, contrary to the distinctness of the orbits. Hence the range lies in ${E_i:i\in F}$, proving the claim. In particular
$$
A\not\preccurlyeq^* X
\tag{3}
$$
in $W$, since $W\subseteq Z$ and $A$ is infinite.

## 5. Preservation of the full Łoś property in $W$

This step is essential if one requires a well-founded elementary ultrapower rather than just the formal ultrapower membership relation.

### 5.1. The definability of witnesses in $W$

Every element of $W=L(X,k,A)$ is ordinal definable from the fixed parameters $X,k,A,\Gamma$, finitely many elements of $X$, and finitely many matrices $h_t\in E_{i_t}$ (with the indices $i_t$ not themselves used as labels in $W$). To see this, by relative constructibility every element is ordinal definable from the set parameters and finitely many elements of their transitive closures. Elements from the $X,k$-part belong to $N=L(X)[k]$ and have the old ordinal definability presentation from $X,k$. Elements from the $A$-part are either orbits, matrix functions in an orbit, or parts of such functions. If an orbit is among the parameters, choose one of its members $h$ and recover the orbit as $\Gamma h$; any lower member of the transitive closure of a matrix is definable from that matrix and ordinal coordinates (or is already an ordinal-coded finite tuple or bit). Thus the asserted finite-parameter form holds. Multiple matrices from one orbit can be obtained from one matrix there by finitely many ground column permutations in $\Gamma\subseteq N$; each such permutation itself has an old definition from $X,k$ and ordinals. The presentation can therefore use one matrix per distinct orbit. These are finite choices for a single parameter tuple, not a simultaneous selection from infinitely many orbits.

For rigor, the property of being defined with the indicated parameters is first-order over $W$: use a natural-number formula code, an ordinal bounding a relative constructible level or a reflecting rank $V_\xi^W$, and finitely many ordinal parameters. Satisfaction for such a set structure is definable over $W$. A definition over the relative hierarchy can be turned into a unique definition over a sufficiently large reflecting rank, by the ZF reflection theorem; no truth predicate for the whole universe is needed. Least ordinal-code choices below use the canonical wellorder of finite tuples of ordinals, formulas, and level indices (by bounded maximum, then length and lexicographic codes).

### 5.2. Uniformizing the number and location of block parameters

Let $F_0:X\to V$ be any family in $W$ of nonempty sets. We will construct a choice function on a member of $U$. Take a product symmetric name for $F_0$ with finite high support $F\subseteq I$ (since $W\subseteq Z$). The finite set $A_F=\{E_i:i\in F\}$ belongs to $W$.

For each $x\in X$, within $W$ let $n(x)\in\omega$ be the least number of distinct orbits **outside $A_F$** needed among the finitely many high matrix parameters in a unique definition of some member of $F_0(x)$ from the parameters of §5.1. Arbitrarily many of the finitely many orbits in $A_F$ are allowed. The existence and leastness are first-order by §5.1, so Replacement gives the function $n:X\to\omega$ in $W$. Countable completeness of $U$ gives some $n\in\omega$ and $D=\{x:n(x)=n\}\in U$. Fix a set $B_1\subseteq I\setminus F$ of size $n$, and in $W$ fix the finite tuple $b=\langle g_i:i\in F\cup B_1\rangle$ in any fixed finite ordering.

For each $x\in D$, there exists a member of $F_0(x)$ definable from $X,k,A,\Gamma,b$, finitely many $X$-parameters, and ordinals. We prove this assertion separately for an arbitrary $x\in D$, without making simultaneous choices:
choose a witnessing definition from §5.1 using matrices $h_t=\pi_t g_{i_t}$ in the indicated orbits and an $X$-parameter tuple; after the preceding compression there is at most one matrix per orbit. All $\pi_t\in\Gamma$ are in $B$. The property of this code defining uniquely a member of $F_0(x)$ in $W$ is a first-order assertion of the full ambient universe, because $W=L(X,k,A)$ is uniformly definable therein from the three sets and the satisfaction of its set ranks is definable. Choose a product condition $r=(r_0,p)\in G\times H$ forcing that assertion, using $Q$-only names for $x$ and the $X$-parameters and fixed ground formula/ordinal codes. The names for $X,k,\Gamma$ are $Q$-only; $A$'s name is high-invariant. Apply the relocation lemma to send the $n$ distinct unsupported blocks of the witnessing definition to the chosen $n$ blocks in $B_1$, fixing $F$ pointwise. By the density consequence following that lemma, some permitted ground automorphism $\sigma$ has $(r_0,\sigma p)\in G\times H$. It fixes all parameters just listed, including the name for $F_0$, and sends each unsupported matrix name to a matrix in one of the prescribed target orbits. The forcing symmetry lemma now gives another witnessing definition in the actual same $W$, with all its high matrix parameters in orbits indexed by $F\cup B_1$. Each such matrix is $\pi g_i$ for a $\pi\in\Gamma\subseteq N$. By the old definability of these permutations, absorb their finitely many $X$-parameters and ordinal codes into the original definition, using the fixed tuple $b$ in place of the moved matrix parameters. This proves the assertion. All definitions can be composed and expressed over a sufficiently large rank of $W$ by §5.1.

### 5.3. Reduce the remaining choices to the old model

Fix $P_0=(X,k,A,\Gamma,b,F_0)$ as a finite tuple of fixed parameters in $W$. Let
$$
R=\{(x,z)\in D\times X:\text{some member of }F_0(x)
 \text{ is uniquely definable over a set rank of }W
 \text{ from }P_0,x,z\text{ and ordinal parameters}\}.
$$
Here $z$ is allowed to code an arbitrary finite tuple of elements of $X$ by the rank-preserving coding fixed in §1. The preceding assertion says each row for $x\in D$ is nonempty. The relation is a set in $W$ by Separation, with the first-order definition of uniqueness from §5.1. Since $R\subseteq X\times X$, equation (1) implies $R\in N$. Also $D\in U\subseteq N$, so $N$ knows that all rows for $x\in D$ are nonempty (absolute, bounded assertion).

Use $N$'s $U$-choice property from §1 to select $z(x)$ in the row $R_x$ for $x$ in a member $D'\in U$ with $D'\subseteq D$. The selecting function belongs to $N\subseteq W$. In $W$, for each $x\in D'$ use the least formula-and-ordinal code witnessing membership in $R_x$ for this fixed $z(x)$. It defines a unique element $y_x\in F_0(x)$. The canonical least-code selection and Replacement give the actual partial choice function $x\mapsto y_x$ in $W$. Extend by a fixed value off $D'$ where needed for representative functions.

Thus $W\models U\text{-}\mathrm{AC}_X$. The ordinary induction proving Łoś in the presence of this ultrafilter-choice principle is valid in ZF: for an existential formula true on a set $D\in U$, for each $x\in D$ take the nonempty set of witnesses of least rank, which exists uniformly by Replacement, apply the principle to this family, and use the induction hypothesis. Boolean steps are the ultrafilter axioms. Consequently the full ultrapower of $W$ by $U$ is elementary; this is not merely an elementary embedding of the low-rank structure.

## 6. Well-foundedness and conclusion

Let $i_0:N\to M_0$ be the well-founded elementary ultrapower from §1. The ordinal-valued functions for the full $W$-ultrapower are precisely the $N$-functions by (2), and their equivalence and ordering modulo $U$ are unchanged. Their wellorder is consequently the same as the ordinal part of $M_0$. Notice that this does not assume external countable completeness of $U$ in the AC-restoring extension; that assumption could be false.

Every $W$-ultrapower class $[f]_U$ has an actual ordinal rank bound supplied by the old collapse: use the function $x\mapsto \operatorname{rank}(f(x))$ whose domain is $X$. It belongs to $W$, and then to $N$ by (2), so its old collapsed value is an ordinal. If $[g]_U\in_U[f]_U$, these rank bounds strictly decrease, since ranks decrease pointwise on a member of $U$. This assignment is definable in $W$ from the old model $N=L(X,k)$, $U$, and its well-founded collapse on ordinal functions, hence proves well-foundedness for every nonempty set of quotient elements in $W$. The old collapse is an actual definable class of $N$, and its computations of ordinal values are unchanged. One can use Scott representatives to avoid proper-class equivalence classes: for each individual $[f]_U$, all its predecessors can be represented by functions with values in $\bigcup\operatorname{ran}(f)\cup\{\varnothing\}$, by modifying a representative off a member of $U$, so the relation is set-like. Łoś also gives extensionality. Its Mostowski collapse therefore yields the transitive class $M_U$ and elementary $i:W\to M_U$.

Finally each member of $i(A)$ is represented by a total function $f:X\to A$ in $W$, after replacing values off a $U$-large set by any fixed $a\in A$. By §4 its range is finite. The ultrafilter therefore makes $f$ constant on a member of $U$. Conversely every constant $a\in A$ represents a member of $i(A)$. It follows that
$$
i[A]=i(A)\in M_U.
$$
Equation (3) says no partial surjection $X\to A$ exists in $W$. By (1), $X=V_{\lambda+1}^W$ and $U$ is literally the original seed-derived ultrafilter from the same actual rank embedding $k$. All conclusions of the theorem follow. The ordinal part of $i$ also agrees with $i_0$, so the nontrivial critical point of the rank-derived ultrapower is not a degenerate artefact of the construction.

## 7. Two structural consequences for the hypotheses of Goldberg's Lemmas 6.5–6.6

The construction separates the full Łoś and well-foundedness properties from both of the strong sufficient hypotheses used in the source's §6.2. This is an actual application to named source lemmas, not a claim that their conclusions are false.

### 7.1. The all-relations Collection hypothesis of Lemma 6.5 is not necessary for Łoś

Goldberg, [Lemma 6.5, printed p.48](https://math.berkeley.edu/~goldberg/Papers/EvenOrdinalsAndTheKunenInconsistency.pdf#page=48), assumes for the inner model in question that every relation $R\subseteq X\times V$ in the model has a subrelation $S\subseteq R$ with the **same whole domain** and $\operatorname{ran}(S)\preccurlyeq^*X$. From this and the rank embedding he proves Łoś, and when the measure is in the model he also proves closure under $X$-sequences. We show that this sufficient Collection hypothesis fails in our $W$ while its full ultrapower has Łoś and is well-founded.

First strengthen §4 as follows: every partial function $f:X\rightharpoonup[A]^{<\omega}$ in $Z$ has a range whose union is finite. Take a symmetric name with finite high block support $F$. Suppose the actual finite value $f(x)$ contains $E_i$ with $i\notin F$. By the ordinary forcing truth lemma choose a condition $r=(r_0,p)\in G\times H$ forcing that $f$ is a function, $|f(x)|=m$ for an actual natural number $m$, and $E_i\in f(x)$, using the $Q$-only name for $x\in X\subset N$. Choose $m+1$ distinct indices $i_0,\ldots,i_m$ outside $F\cup\{i\}\cup\operatorname{supp}p$. For each $t\le m$, swap blocks $i,i_t$ leaving their internal columns unchanged. The resulting automorphism $\sigma_t$ fixes the names of $f,x$ and carries $E_i$ to $E_{i_t}$. The finitely many image conditions $(r_0,\sigma_t p)$ are jointly compatible: outside the common source block $i$ and the fresh target blocks they are identical; all have empty domain in block $i$, and each copies the old $i$-block to a different previously unused block $i_t$. Their union is still a condition. It would force that $|f(x)|=m$ and $f(x)$ contains the $m+1$ pairwise distinct orbits $E_{i_0},\ldots,E_{i_m}$, a contradiction. Thus each value is contained in the fixed finite set $\{E_i:i\in F\}$, and the range union is finite.

In $W$ fix the surjection $m:X\to\omega$ given by $m(x)=x$ if $x\in\omega$, and zero otherwise; recall $\omega\subset X$. Consider the relation
$$
R=\{(x,s)\in X\times[A]^{<\omega}:|s|=m(x)\}.
$$
It belongs to $W$ and every row is nonempty, since an infinite set in ZF has finite subsets of every finite size, by finite induction. If $S\subseteq R$ in $W$ had full domain $X$ and $\operatorname{ran}(S)\preccurlyeq^*X$, then a partial surjection $X\rightharpoonup\operatorname{ran}(S)\subseteq[A]^{<\omega}$ would lie in $W\subseteq Z$. Its range union would be finite by the result just proved. Yet its range must contain sets of every finite cardinality, because $S$ has full domain and $m[X]=\omega$. Contradiction.

Thus the answer to the natural necessity question for Lemma 6.5's stronger all-domain Collection assumption, as an assumption for Łoś, is negative even for the genuine rank-derived $U$. We do not assert that the $X$-sequence closure conclusion fails; that is a separate assertion of the lemma. The reason this failure is compatible with §5 is visible in this very relation: a countably complete ultrafilter can discard all but one of the finite-size classes, whereas the stronger hypothesis requires keeping the whole domain.

### 7.2. The low-size elementary-hull hypothesis of Lemma 6.6 is not necessary for well-foundedness

The next lemma, [Goldberg Lemma 6.6, printed p.49](https://math.berkeley.edu/~goldberg/Papers/EvenOrdinalsAndTheKunenInconsistency.pdf#page=49), assumes every transitive set $T$ containing $X=V_{\epsilon+1}$ has an elementary substructure $H\prec(T,\in)$ containing $X$ with $H\preccurlyeq^*X$, and concludes that the rank-derived full ultrapower is well-founded.

In $W$, let $s=\{X,A\}$ and $T=\operatorname{tc}(\{s\})$, where the transitive closure includes $s$ as an element. The set $T$ is transitive, includes $X$ as an element and hence contains every member of $X$. Inside the set structure $(T,\in)$ its unique element which belongs to no element of $T$ is $s$, by Foundation and the definition of transitive closure. Therefore any elementary $H\prec(T,\in)$ contains $s$. Finiteness and elementarity imply that it contains both members $X,A$ of $s$. Since for each $n<\omega$ there are $n$ distinct elements of $A$ in the structure $T$, elementarity implies that $H\cap A$ is infinite. If $H\preccurlyeq^*X$, restrict the witnessing partial surjection to the preimage of $H\cap A$ to get a partial function from $X$ into $A$ with infinite range. This contradicts §4. Thus no such small elementary $H$ exists at all, even without asking $X\subseteq H$.

Consequently both source sufficient assumptions, the all-domain Collection and the small-hull assumption, can fail in the same model while $U$ has a well-founded elementary universe ultrapower. The separation arises from a finite-block, orbit-preserving symmetric construction rather than from assuming a merely formal ultrapower.

## 8. Prior work and scope of the increment

We explicitly rely on the cited Schlutzenberg consistency model, Goldberg's original ultrapower well-foundedness/Łoś lemma, Usuba's representation theorem, and the usual symmetric model/forcing symmetry lemmas. The finite-support range obstruction for an unordered family is a standard symmetric-model argument. What is substantive here is the combination with an **unchanged actual rank-derived measure** and the two-stage orbit symmetry proving the full ultrapower remains well-founded and elementary in the counterexample; obtaining such an ultrapower is not automatic in ZF. If one used an ordinary unordered Cohen family at high rank instead, that family can be partitioned by its low ordinal bit patterns and can easily destroy the original ultrafilter's choice property. The orbit construction and relocation with a fixed finite block reservoir address precisely this issue.

The exact original text is the unnumbered general converse in §3.4 of Goldberg's manuscript, immediately before Theorem 3.21. The latter proves the affirmative result for **ordinals**, which we do not contradict: $A$ is nonwellorderable and its transitive closure includes high ordinals. Our result gives no counterexample with an ordinal, a transitive set, or $\mathcal P(\lambda^+)$. No claim about the remaining special case or removing the extra Collection/DC assumptions from Goldberg's Theorem 4.12 is made.

Bounded prior search (30 December 2026): author's manuscript §3.4 and §§6.5–6.8, Schlutzenberg arXiv:2006.01077 Corollary 4.3, Usuba arXiv:1904.00895v4 Proposition 2, and later Goldberg/choiceless ultrapower search results were checked. Exact-title/phrase web queries for “supercompactness properties of ultrapowers”, “supercompactness sequences”, “Goldberg Even ordinals Kunen inconsistency symmetric”, and “ultrapower nonwellorderable set surjection” did not locate this rank-derived elementary-ultrapower counterexample. Repository origin/main at 9c5b14a was searched recursively for the §3.4 question and analogous proof; no matching prior in the project was located. The two valid direct Hexagon index queries “Goldberg supercompactness ultrapowers converse” and “supercompactness sequences choiceless ultrapower” both returned 0; two longer queries gave HTTP 400 and are not treated as negative evidence. These are bounded checks, not a guarantee of worldwide novelty.


---

# Strengthening: prescribed dependent choice and full small Collection

# The rank-derived counterexample with dependent choice and full small Collection

**Supplement to the finite-support construction above; two independent internal mathematical reviews passed.** This gives a second model of the same negative answer; it is not a new answer to a different original problem. In particular it does not address the transitive-set version or the distinguished $S=\mathcal P(\epsilon^+)$ case in Goldberg, *Even ordinals and the Kunen inconsistency*, §3.4, p.16 ([author manuscript](https://math.berkeley.edu/~goldberg/Papers/EvenOrdinalsAndTheKunenInconsistency.pdf#page=16), [arXiv:2006.01084](https://arxiv.org/abs/2006.01084)). The two countermodels to the necessity of the hypotheses of Lemmas 6.5 and 6.6 in the finite-support manuscript belong specifically to that earlier model; we do **not** reproduce those failures in this supplement.

## Theorem

Relative to ZFC + $I_0$, use the model $N$, limit cardinal $\lambda$, elementary $k:V_{\lambda+2}^N\to V_{\lambda+2}^N$, $X=V_{\lambda+1}^N$, and rank-derived ultrafilter $U$ of the finite-support manuscript. Write $\kappa=\operatorname{crit}(k)$. For each prescribed infinite limit ordinal $\nu<\kappa$, there is a model $W$ with the following properties:

1. $W\models\mathrm{ZF}+\nu\text{-}\mathrm{DC}$. In particular this yields a model of ZF + DC by taking $\nu=\omega$.
2. $N\subseteq W$, all ranks below a fixed $r>\lambda+10$ agree (hence the graph of $k$, the measure $U$, and all subsets of $X$ are unchanged), and the original $U$ is literally the same ultrafilter derived from the actual elementary self-embedding of $V_{\lambda+2}$ in $W$.
3. Every relation $R\subseteq X\times W$ which is a set of $W$ has a subrelation $S\subseteq R$ in $W$ with the same whole domain and $\operatorname{ran}(S)\preccurlyeq^* X$. This is exactly the Collection hypothesis of Goldberg's Lemma 6.5, p.48, not merely a $U$-almost-everywhere version.
4. The full ultrapower of $W$ by $U$ is elementary and well-founded, and its transitive collapse $M_U$ is closed under $X$-indexed sequences in $W$. Thus for $i:W\to M_U$ we use the ordinary full elementary ultrapower, not a formal quotient without Łoś or a collapse in a further forcing extension.
5. There is a nontransitive set $A$ with $i[A]=i(A)\in M_U$ yet $A\not\preccurlyeq^* X$. Every partial function from $X$ into $A$ has range admitting an enumeration of length at most $\nu$ in $W$, whereas $A$ has no such enumeration.

The models may depend on $\nu$. No assertion of one model satisfying $\nu$-DC simultaneously for every $\nu<\kappa$, or of $\kappa$-DC or $\lambda$-DC in the new $W$, is made.

## 1. Exact starting facts and high support

Retain §§1–3 of the finite-support manuscript up through the old-model symmetric presentation, with the following changes to the high symmetry filter only. The starting model is $N=L(X)[k]=L(X,k)$ from Schlutzenberg, [arXiv:2006.01077, Corollary 4.3(1), pp.24–25](https://arxiv.org/pdf/2006.01077#page=24). The initial ambient ZFC model contains $V_{\lambda+1}$ itself in $L(V_{\lambda+1})$ by construction; Corollary 4.3(2) therefore applies to the prescribed limit $\nu<\kappa<\lambda$, giving $\nu$-DC in $N$. Its hypothesis is $V_{\lambda+1}^{\mathcal L}=V_{\lambda+1}$ and $\eta\le\lambda$ a limit ordinal with $\eta$-DC in the ambient universe, satisfied here for $\eta=\nu$.

The old $N$-ultrapower $i_0:N\to M_0$ is elementary and well-founded by Goldberg Lemma 6.7 (pp.49–50). The identification of the low rank ultrapower with the original rank embedding (Corollary 3.12 and the explicit discussion after Proposition 3.15, p.13) gives $\operatorname{crit}(i_0)=\operatorname{crit}(k)=\kappa$. In particular $U$ is $\kappa$-complete in $N$: if $\delta<\kappa$ and $\langle D_\alpha:\alpha<\delta\rangle$ are members of $U$, then the usual ultrapower seed $[\mathrm{id}]_U$ belongs in $M_0$ to every $i_0(D_\alpha)$, hence to their intersection, which is $i_0(\bigcap_{\alpha<\delta}D_\alpha)$ because $i_0(\delta)=\delta$. This means precisely that the intersection belongs to $U$.

Use Usuba's SVC/forceable-choice presentation from the base manuscript: $N$ is the symmetric submodel of a set-forcing extension $B[G]$ of a transitive ZFC model $B$, with ground system $(Q,\mathscr G_0,\mathscr F_0)$; in particular $B\subseteq N$. Put $\mu=|\nu|^B$ (the initial ordinal in $B$). Thus $\mu\le\nu<\kappa$ and $\mu$ is an infinite wellorderable cardinal in $B$. We use bounds measured in $B$ for supports, not any assumption that its cardinal arithmetic agrees at $\nu$ with $N$.

Let $r>\lambda+10$, and choose the regular cardinal $d$ in $B$ larger than the exact size bounds in §3 of the base manuscript and than $\nu$. In $B$, let $I=J=d$, let $P$ consist of partial functions from $I\times J\times d$ to $2$ with domain of size $<d$, and take a $B$-generic $G\times H\subseteq Q\times P$. Work in this full extension when proving forcing facts. Keep the definitions
\[
g_i(u,\xi)=(\bigcup H)(i,u,\xi),\qquad \Gamma=\operatorname{Sym}(J)^B,\qquad E_i=\{\pi g_i:\pi\in\Gamma\},\qquad A=\{E_i:i\in I\}.
\]
All distinct indexed columns are different; hence the $E_i$ are pairwise distinct, exactly as in the base proof. Define the high group as before, allowing arbitrary ground permutations of the blocks and within-block ground column permutations. For $F\in[I]^{\le\mu}\cap B$, let $K_F$ fix every block in $F$ pointwise, both its block and column coordinates. The groups $K_F$ generate a normal filter: they are closed under finite intersections by finite unions of support sets and conjugated by the high group to the corresponding permuted support groups. The product filter is generated by $K_0\times K_F$ for $K_0\in\mathscr F_0$ and such $F$. Let $Z$ be its symmetric extension. Every element of $Z$ has a name fixed by $\{1_Q\}\times K_F$ for a ground support $F$ of size $\le\mu$. No completeness of the old symmetry filter is needed.

We require a set parameter which makes the permissible ground-coded matrix tuples available *without* putting their indexed family into the model. Define, in the full extension,
\[
\mathcal B=\left\{\langle \pi_\alpha g_{i_\alpha}:\alpha<\gamma\rangle:\gamma\le\nu,\ \langle(i_\alpha,\pi_\alpha):\alpha<\gamma\rangle\in B,\ i_\alpha\in I,\ \pi_\alpha\in\Gamma\right\}.
\]
Only the tuple of **matrix values** is a member of $\mathcal B$: the block indices and permutations are not appended to that value. This is a set (the collection of label tuples in $B$ is a set), with a canonical name invariant under the entire high group, since a ground high automorphism changes any ground label tuple to another such tuple. Each named member has ground support of size at most $\mu$ and all its subnames are hereditarily symmetric: each matrix name has its singleton block support, and the remaining tuple structure uses check ordinal names. Similarly $A$ and its elements are hereditarily symmetric as before. Thus $A,\mathcal B\in Z$. In the full ambient extension define
\[
W=L(X,k,A,\mathcal B).
\]
Here, as in the base proof, $L$ is relative constructibility starting with the transitive closure of the finite tuple of given set parameters. This is the least transitive ZF inner model with all ordinals containing them. In particular $N=L(X,k)\subseteq W\subseteq Z$, and $B\subseteq N$. We do not assert that the full indexed family or any map from $I$ into $A$ enumerating it is in $W$. The range argument in §3 will in fact preclude such an enumeration in $Z$.

## 2. The preserved facts about low ranks and ordinal functions

Both preservation proofs in §3 of the base manuscript apply verbatim. We recall precisely why the larger support bound has no effect on them.

First analyze $(Q\times P)$-forcing by performing $P$ over $B$ first. Since $P$ is $<d$-closed there and $B$ satisfies choice, $B[H]$ has no new ordinal sequences of length $<d$ and no new subsets of any ground set of size $<d$. The choice of $d$ preserves the entire bounded $Q$-name pools through $r+10$ and the old automorphism and normal-filter data. Partial interpretation of a product-hereditarily-symmetric name by $H$ gives a hereditarily symmetric $Q$-name over $B[H]$: each node retains its first-coordinate symmetry subgroup, since these automorphisms commute with that interpretation. This assertion used only the product filter generators, not their high support sizes.

If such a $Q$-name has a low-rank value in the actual $G$-extension, the canonical bounded-name induction from the base proof replaces it, at that generic, by the name of all pairs $(q,\sigma)$ with a lower bounded hereditarily symmetric subname and $q$ forcing $\sigma$ to be a member of the original name. This uses the ordinary full forcing relation in $B[H]$ and invariance of the whole bounded lower-name pool. The new bounded name is already in $B$, and its old symmetry is absolute; its $G$-value is thus in $N$. Consequently
\[
V_r^Z=V_r^W=V_r^N.\tag{1}
\]
In particular all ordinal-indexed sequences of length at most $\nu$ of subsets of $X$ belong to these unchanged ranks (ordinary ordered pairs increase ranks by only finitely many steps; $\nu<\lambda$). Thus the relevant $\kappa$-completeness of $U$ persists to $W$; specifically intersections of fewer than or equal to $\nu$ many members are in $U$. The ordinal $\lambda$ remains a limit cardinal and the elementary rank embedding $k$, its seed and derived $U$ are unchanged.

The stronger ordinal-function assertion is also unchanged:
\[
\{f\in Z:f:X\to\mathrm{Ord}\}=\{f\in W:f:X\to\mathrm{Ord}\}=\{f\in N:f:X\to\mathrm{Ord}\}.\tag{2}
\]
Indeed partially interpret an ordinal-function name, fix the old $Q$-name for $X$ and the bounded lower-name pool $C_r$, and use the graph of the partial function assigning $\alpha$ to $(q,\sigma)$ when $q$ forces the interpreted name to be a function on $\dot X$, $\sigma\in\dot X$, and its value at $\sigma$ to equal $\check\alpha$. Its domain is a subset of $Q\times C_r$, of ground size $<d$; uniqueness of $\alpha$ makes it a ground relation by the no-new-ordinal-sequences assertion. The graph name is old hereditarily symmetric by the first-coordinate stabilizers and bounded subname pool. The truth lemma and the bounded-name coverage show equality at $G$. This is the exact argument in §3 of the base proof and never asserts high forcing closure over $B[G]$.

## 3. The small ranges and the absence of a surjection onto $A$

Suppose that $f:X\rightharpoonup A$ is in $Z$. Choose a product symmetric name fixed by $\{1_Q\}\times K_F$, with $F\in[I]^{\le\mu}\cap B$. If $f(x)=E_i$ for $i\notin F$, take a $Q$-only name for $x$ by (1) and the full forcing truth lemma condition $(q,p)\in G\times H$ forcing functionality and $f(x)=E_i$. Choose $i'\notin F\cup\{i\}\cup\operatorname{supp}(p)$; these excluded sets together have size $<d$ in $B$. Swapping blocks $i$ and $i'$ without changing their internal columns fixes the name of $f$ and the name of $x$, and carries the name of $E_i$ to that of $E_{i'}$. The two product conditions are compatible because the original $p$ has no coordinate in block $i'$. A common extension would force $E_i=E_{i'}$, impossible. Thus
\[
\operatorname{ran}(f)\subseteq A_F:=\{E_i:i\in F\}.
\]
The set $A_F$ has in $W$ an enumeration by an ordinal $\le\nu$: choose an enumeration of $F$ in $B$ of length at most $\mu$, and the tuple of the corresponding $g_i$ with identity permutations belongs to $\mathcal B$; apply $h\mapsto\Gamma h$ coordinatewise. The empty set uses the empty tuple. A subset of an ordinal-enumerated set admits a partial enumeration by that ordinal, and a wellordering of its range by first occurrences, using no choice. The full ambient extension contains $d$ distinct $E_i$ and $d$ remains an uncountable cardinal above $\nu$: $P$ first preserves the regular cardinal $d$ and all smaller cardinals by $<d$-distributivity; forcing with the old $Q$ afterwards, of size $<d$, preserves $d$ and cannot turn a set of size $d$ into an ordinal image of $\nu<d$. Thus $A_F\ne A$ for each permissible $F$, already in the full extension. In particular $A$ has no enumeration of length at most $\nu$ in $W$, and $A\not\preccurlyeq^*X$ there.

## 4. Witness definability and relocation with larger supports

### 4.1 The parameter form

Every element of $W$ is ordinal definable from the fixed set parameters $X,k,A,\mathcal B,\Gamma$, finitely many elements of $X$, and finitely many **members of $\mathcal B$**, which may be tuples of length up to $\nu$. Indeed relative constructibility gives definitions using finitely many elements of the transitive closure of its base plus ordinals. Parameters from the $X,k$ part have the old defining presentation in $N=L(X)[k]$ using finitely many $X$-parameters and ordinal parameters. This presentation is usable in $W$ because $N=L(X,k)$ is definable there. An orbit $E_i$ is recovered from any of its matrix elements using $\Gamma$, and that matrix has a singleton tuple in $\mathcal B$. An element of the transitive closure of a member of $\mathcal B$ is either the tuple itself, a matrix occurring in it, or an element obtained by unpacking its tuple/matrix graph and at most finitely many ordinal-coordinate operations. Such elements are definable from the tuple, ordinal positions and fixed set parameters. In particular this argument does not require a wellordering of $A$, nor a choice of labels uniformly over $A$.

For any *particular finite list* of such tuple parameters, choose ground label sequences witnessing their membership in $\mathcal B$ (these exist by its definition). Their used block-index set is in $B$ of size at most $\mu$; finite unions preserve that bound. The indices are used externally for the forcing argument, not as labels supplied to $W$. The finitely many tuples need not be given one combined indexing inside $W$. Instead, for reconstruction from a fixed reservoir matrix tuple later, each is decoded coordinate-by-coordinate from that tuple and the corresponding ground sequence of positions and column permutations. All finitely many decoding sequences are a single finite tuple of ground sets in $B\subseteq N$ and hence can be ordinal defined in $N$ from a finite number of $X$-parameters. This is a crucial point: a sequence with up to $\nu$ distinct ground permutations is handled as *one old set parameter*, not by accumulating $\nu$ many unrelated $X$-parameters. The old parameter can then be eliminated from the definition in $W$ via the fixed definable class $N=L(X,k)$.

As in §5.1 of the base proof, these unique definitions can be coded by a formula number, a sufficiently large rank index of $W$, and a finite tuple of ordinal parameters. Satisfaction for such set ranks is uniformly first-order in $W$, and composition of the old and new definitions can be expressed by a single such code by reflection. Use the canonical set-like wellorder of these codes (first by an ordinal bound on all coordinates, next finite lengths and lexicographic orders) for subsequent least-code selections. Every nonempty collection of possible codes has a least one; no choice from a class of witnesses is being assumed.

### 4.2 Relocation for arbitrary ground small sets of blocks

Let $F,C,D\in B$ be subsets of $I$ of size at most $\mu$, with $C,D$ disjoint from $F$. Prescribe any ground injection $C\to D$ (so the injection can have unused target blocks). Given $q\le p$ in $P$, extend that injection in $B$ to a permutation of $I$ fixing $F$ pointwise. This is possible because each of the complements of $F\cup C$ and $F$ union the image has cardinality $d$ in $B$. After that block permutation, in every block outside $F$ choose a ground column permutation moving all columns used by the translated $p$ off the columns used by $q$. The two column sets have size $<d$, so this is possible, and the choices can be made simultaneously in $B\models\mathrm{ZFC}$. The resulting high automorphism $\sigma$ belongs to $K_F$, realizes the prescribed injection on blocks, and $\sigma(p)$ is compatible with $q$: in fixed blocks compatibility is provided by $q\le p$, and in the others the domains in column coordinates are disjoint. The union still has domain of size $<d$.

As a consequence for a product condition $r=(r_0,p)$ in the actual generic, the conditions extending some $(r_0,\sigma p)$ with the prescribed block assignment are dense below $r$. Therefore there is such a ground automorphism with $(r_0,\sigma p)\in G\times H$. This transfers a forced assertion from $r$ to an actual true assertion with the transformed witness parameters in the **same** $W$, not an assertion about a different generic extension. The names of $A,\mathcal B$ are invariant; $X,k,\Gamma$ and any old parameters use $Q$-only names.

### 4.3 The common-reservoir assertion

Let $P_0$ be any fixed finite tuple of additional parameters in $W$, with product names supported on a single ground $F$ of size at most $\mu$, and let $D_0\in B$ be a set of $\mu$ blocks disjoint from $F$. Choose in $B$ an enumeration without repetition of $F\cup D_0$ of length at most $\mu$, and let $b$ be the tuple of its identity-permutation matrices, so $b\in\mathcal B$. Suppose, for particular old parameters $a\in N$, that a first-order assertion in $W$ about these fixed parameters and $a$ has an existential witness $y$.

Take one of the defining codes of §4.1 for $y$, with its finite $X$-parameters and finitely many tuple parameters in $\mathcal B$. Choose their ground label sequences. The unsupported blocks in those sequences have size at most $\mu$ in $B$, so some ground injection sends all of them into $D_0$. By the ordinary forcing truth lemma take a condition in the actual product generic forcing the first-order assertion that this precise set-rank definition picks out a unique witness in $L(X,k,A,\mathcal B)$. This is a first-order assertion in the full generic extension, since that class and its set-rank satisfaction relation are uniformly definable. Apply §4.2. The fixed parameters, all old parameters and all base parameters remain fixed, while all unsupported tuple coordinates are moved inside $D_0$. The transformed code still uniquely defines a witness, and its tuple parameters are exactly recoverable from $b$ using the associated ground position/permutation sequences described in §4.1. Such decoding data belong to $B\subseteq N$ and therefore can be eliminated using finitely many additional $X$-parameters and ordinals. We have proved:

> If a witness exists for the given assertion with these fixed parameters, then one exists which is uniquely definable over a set rank of $W$ from the fixed parameters, $b$, finitely many elements of $X$, and ordinal parameters.

This assertion is established separately for any parameters in question, with no simultaneous external choice. A single fixed infinite reservoir of size $\mu$ absorbs **all** the possible support sizes $\le\mu$; unlike the finite support proof, no preliminary $U$-uniformization of the number of parameters is needed.

## 5. Full small Collection, Łoś, and $X$-sequence closure

Fix any set relation $R\subseteq X\times W$ in $W$. Choose its support $F$ and a reservoir tuple $b$ as in §4.3. Apply the common-reservoir assertion to each individual $x\in\operatorname{dom}(R)$, with fixed parameter $R$ and old parameter $x\in X\subseteq N$. Some witness of the row $R_x$ has a unique defining code from $R,x,b,X,k,A,\mathcal B,\Gamma$, finite low parameters, and ordinals.

Use a single $z\in X$ to code any finite tuple of low parameters by the rank-preserving coding of the base manuscript (the Quine pairing in Goldberg §2.4). In $W$, form the set $D\subseteq X\times X$ of pairs $(x,z)$ for which some such defining code yields a unique member of $R_x$, using only this fixed $z$ as the additional low parameter. The existence and uniqueness predicates are first-order by set-rank satisfaction. Every nonempty row of $R$ has some such $z$. For each $(x,z)\in D$ take the least code giving such a witness, and call its unique value $y(x,z)$. Replacement yields this actual function on all of $D$. Thus
\[
S=\{(x,y(x,z)):(x,z)\in D\}
\]
has $S\subseteq R$, the same whole domain as $R$, and $\operatorname{ran}(S)$ is the image of a subset of $X\times X$. Because $X\times X\preccurlyeq^*X$, it follows that $\operatorname{ran}(S)\preccurlyeq^* X$. This is exactly the required strong Collection scheme, proved without choosing a single $z$ in each row.

For clarity the full Łoś argument can be run directly as in the base manuscript: if $\operatorname{dom}(R)\in U$, then $D\subseteq X\times X$ is in the old $N$ by (1). The old full ultrapower's Łoś property gives a partial $U$-choice of $z$ from these nonempty rows on a member of $U$. Compose it with $y(x,z)$ to get the partial choice in $W$. The standard existential step, reducing an existential class of possible witnesses to least-rank sets, then gives the full Łoś theorem. Alternatively, once Collection is proved, apply Goldberg's [Lemma 6.5, p.48](https://math.berkeley.edu/~goldberg/Papers/EvenOrdinalsAndTheKunenInconsistency.pdf#page=48) within $W$: its exact hypotheses are a $\Sigma_1$-elementary rank self-embedding of $V_{\epsilon+2}$, its actual derived ultrafilter on $V_{\epsilon+1}$, and this very same whole-domain Collection property. Moreover, since $U\in W$, the second conclusion of that lemma gives closure of the full ultrapower under $X$-indexed sequences of its elements in $W$.

Well-foundedness, and not merely the Łoś clauses, follows from (2) exactly as in §6 of the base manuscript. Each ultrapower element represented by $f$ is assigned the old collapsed ordinal value of $x\mapsto\operatorname{rank}(f(x))$; this function belongs to $N$ by (2). On every membership step in the new ultrapower the assigned ordinal strictly decreases, and the ordinal assignment is well-defined, since the old ordinal-function equivalences and their order are unchanged. The assignment is definable in $W$ from its definable old inner model $N$ and $U$. Quotient classes may be represented by Scott representatives, and predecessors of a class represented by $f$ have representatives with values in $\bigcup\operatorname{ran}(f)\cup\{\varnothing\}$; hence the relation is set-like. Łoś gives extensionality, so the Mostowski collapse $M_U$ exists as a transitive class. The old and new ordinal ultrapowers, including their constant representatives, agree, and the $X$-sequence closure conclusion of Lemma 6.5 transfers to the collapse.

## 6. Dependent choice up to the prescribed length

Work in $W$. Fix a nonempty set $Y$ and a serial dependent-choice rule $R\subseteq Y^{<\nu}\times Y$, so for every history $s\in Y^{<\nu}$ some $y$ satisfies $(s,y)\in R$. It suffices to construct a function $y:\nu\to Y$ such that $(y\upharpoonright\beta,y(\beta))\in R$ for all $\beta<\nu$. One may include any prescribed initial element in the fixed data, or use the singleton first-row rule; the proof is the same. This is the usual dependent-choice tree formulation: a tree of height at most $\nu$ has a maximal branch, or equivalently a serial rule on histories can be iterated through $\nu$; we use the maximal-branch formulation for the old $N$, exactly as in the proof of Schlutzenberg Corollary 4.3(2), pp.25–26.

Fix product names for $Y,R$ (and any prescribed initial data) and let $F\in B$ of size at most $\mu$ support all of them. In $B$ choose pairwise disjoint reservoirs $D_\beta$ for $\beta<\nu$, each of size $\mu$, lying outside $F$. Their union, together with $F$, has size $\mu$ in $B$. Choose a single ground enumeration of this union of length at most $\mu$, and let $b$ be the corresponding matrix tuple in $\mathcal B$. For each $\beta<\nu$ set
\[
F_\beta=F\cup\bigcup_{\xi<\beta}D_\xi,
\qquad
b_\beta=\text{the subtuple of }b\text{ at positions in }F_\beta\cup D_\beta,
\]
using the original enumeration's order. The ground positional data determining all these subtuples are in $B\subseteq N\subseteq W$, so the sequence $\langle b_\beta:\beta<\nu\rangle$ is a set of $W$. The name for each $b_\beta$ is also exactly the ground-label tuple name and is supported on $F_\beta\cup D_\beta$. The name for $\langle b_\xi:\xi<\beta\rangle$ is supported on $F_\beta$. **Only the latter initial part is used when defining a history of length $\beta$; the full tuple $b$ is never a parameter of an individual stage definition.** This ensures the automorphisms used at the next stage really preserve the earlier history.

In $W$ define a tree $T\subseteq X^{<\nu}$ of low-parameter sequences, using the fixed base parameters and $\langle b_\beta:\beta<\nu\rangle$. For a candidate $s=\langle z_\beta:\beta<\gamma\rangle$ with $\gamma<\nu$, recursively try to reconstruct a sequence $y_s$ of length $\gamma$. At stage $\beta<\gamma$, use the fixed base parameters $X,k,A,\mathcal B,\Gamma$, the fixed data $Y,R$, the previous reconstructed history, the tuple $b_\beta$, and the single $X$-parameter $z_\beta$. Take the least formula-and-ordinal code which uniquely defines over a set rank of $W$ an element $v\in Y$ with $(y_s\upharpoonright\beta,v)\in R$. Set $y_s(\beta)=v$. If there is no code, the candidate is not in $T$. Otherwise the reconstruction succeeds through all stages and $s\in T$.

This gives a first-order definition of the set $T$ using the set-rank satisfaction relation of §4.1. Equivalently one can require existence of the witnessing sequence of values and their uniquely selected least codes satisfying the indicated recursion; uniqueness gives coherence and no choice is used. Two successful reconstructions agree on common initial segments, since every step is determined by its already reconstructed history and the specified $z_\beta$. At a limit of successive successful prefixes, their union is the successful reconstruction, by transfinite recursion and Replacement in ZF. In particular $T$ is closed under unions of increasing chains of prefix length $<\nu$ whenever the union still has length $<\nu$.

Every node $s\in T$ of length $\beta<\nu$ has a one-step extension in $T$. To prove this, take the already reconstructed history $y_s$. The rule $R$ has a successor for it. The actual $s$ belongs to $N$ by (1): sequences of length $<\nu$ of elements of $X$ have rank below $r$. Choose its $Q$-only name. The history is obtained by a first-order deterministic recursion from $s$, the base and fixed data, and the initial sequence $\langle b_\xi:\xi<\beta\rangle$, which has support $F_\beta$. Take a defining code for one actual successor as in §4.1. In the full ambient forcing language, say that the deterministic reconstruction on this prefix succeeds and that the code uniquely defines a successor of its reconstructed history. A condition in the actual generic forces this assertion. Now apply §4.2 with fixed support $F_\beta$ and target reservoir $D_\beta$. Both are ground sets of the allowable sizes; the unsupported blocks of the successor's defining parameter tuples form a ground set of size at most $\mu$. The resulting automorphism preserves every parameter of the reconstruction statement, in particular the earlier subtuple sequence, the fixed data $R,Y$, and the $Q$-only prefix $s$. It therefore preserves the uniquely reconstructed actual history in the same $W$. The moved successor's tuples are all recoverable from $b_\beta$ and ground decoding data. By §4.1 replace those data by finitely many low parameters and ordinals, packaging the finite low tuple as a single $z\in X$. The moved successor consequently witnesses that a least-code selection exists at the next stage for this $z$. The extension $s^\frown\langle z\rangle$ lies in $T$. This argument at a possibly infinite stage $\beta$ used a *fixed old name for the entire low prefix* and a *ground name for the entire earlier subtuple sequence*, not a newly chosen enumeration of prior high parameters.

All the nodes and the set $T$ itself have rank below $r$ (an ordinal-indexed tuple of length $<\nu<\lambda$ of elements of $X$ and another power-set step raises rank only finitely above $\lambda$). Hence $T\in N$ by (1); $N$ and $W$ have the same such nodes, candidate extensions and low-rank chains, so the empty node, one-step extension property, and closure at permissible limits established in $W$ hold in $N$. Use $\nu$-DC in $N$ to obtain a maximal branch in this tree of height at most $\nu$. Its union must have length $\nu$, since otherwise the limit-closure and extension properties give a further node. Equivalently, apply the pruned-tree dependent-choice principle to choose low parameters along the tree. The resulting branch, viewed as a function $s:\nu\to X$, lies in $N\subseteq W$.

Finally perform in $W$ the same deterministic least-code reconstruction along that one branch for all $\beta<\nu$. Each initial segment has its successful reconstruction, these are coherent, and by transfinite recursion in $W$ the sequence of actual values of length $\nu$ exists and obeys $R$. This proves $\nu$-DC in $W$. In particular we have not inferred dependent choice from completeness of a symmetry filter (the old filter need not have such completeness), nor assumed that a countable tuple in the full generic extension always has a ground label sequence.

## 7. Conclusion and scope

Every member of $i(A)$ is represented by an actual function into $A$ in $W$ (alter an arbitrary representative outside the $U$-large set on which it takes values there by one fixed element of $A$). By §3 its range is covered by the set of orbits of a ground support of size at most $\mu$, a set with an enumeration of length at most $\nu$ in $W$. Since $U$ is complete for intersections of at most $\nu<\kappa$ members, one fiber of the function belongs to $U$: otherwise intersect the complements of the enumerated fibers to obtain the empty set in $U$. Thus the representative is constant modulo $U$. All constants with values in $A$ conversely represent elements of $i(A)$, and so
\[
i[A]=i(A)\in M_U,\qquad A\not\preccurlyeq^*X.
\]
This is the claimed strengthened counterexample. It holds while Goldberg Lemma 6.5's complete Collection assumption and its $X$-sequence closure conclusion are both satisfied. Indeed in the new model even the small elementary-hull assumption of Lemma 6.6 follows from the just-proved DC and Collection: inside any transitive set structure containing $X$ take an initial $X$-surjectively-enumerated set of parameters (including every member of $X$); for formulas and finite tuples of its elements, use its enumeration and $X$'s finite tuple coding to reduce all existential witness selections to a set relation with domain included in $X$. Collection supplies an $X$-surjectively-enumerated covering witness set and one witnessing partial surjection, so there is a serial next-stage rule on such enumerated sets. DC chooses countably many such successive stages and their enumerations. The union contains $X$, is elementary by Tarski–Vaught, and is still a partial surjective image of $X$, since the chosen enumeration sequence is a set and $\omega\times X\preccurlyeq^*X$. This last observation is just a verification of that hypothesis, not an alternative derivation of the original open problem.

### The precise dependent-choice boundary for the stronger equality

There is a general obstruction at $\kappa$-DC for the specific stronger equality $i(A)=i[A]$ which our examples realize. Suppose a model of ZF + $\kappa$-DC has a well-founded full elementary ultrapower $i:W\to M$ by $U$ on $X$, with critical point $\kappa$, where $X$ contains every ordinal below $\kappa$. If $i(A)=i[A]$, then $A\preccurlyeq^*X$.

Indeed $\kappa\in i(\kappa)$ has an ultrapower representative. By Łoś, it may be modified off a member of $U$ to a total function $h:X\to\kappa$. This is not constant modulo $U$: all constants $\alpha<\kappa$ represent $i(\alpha)=\alpha$, not $\kappa$. If $e:\kappa\to A$ were injective, $e\circ h$ would represent a member of $i(A)$. By the equality this would equal a constant representative with value $a\in A$. On a nonempty member of $U$ the equality $e(h(x))=a$ holds; injectivity therefore makes $h$ constant on that member, a contradiction. Thus there is no injection of $\kappa$ into $A$.

For nonempty $A$, apply $\kappa$-DC to the serial rule on histories from $A\cup\{m\}$, where $m\notin A$ is a fixed marker: at every stage choose a not-yet-enumerated member of $A$ if there is one, otherwise choose $m$. This is a serial rule by separation and excluded middle. If the resulting sequence of length $\kappa$ never uses $m$, its entries constitute an injection of $\kappa$ into $A$, just ruled out. At the first occurrence of $m$, say at $\beta<\kappa$, the earlier entries enumerate all of $A$. Since $\beta\subseteq X$, finish by restricting to this partial enumeration domain in $X$. The empty $A$ has the empty partial-surjection witness. This proves the obstruction.

Consequently the dependent-choice strength of the present *equality* examples reaches every prescribed limit length strictly below the critical point, in separate models, and cannot reach the critical point itself. This does **not** prove the original weaker general converse from $\kappa$-DC: knowing only $i[A]\in M$ permits $i[A]$ to be a proper subset of $i(A)$, so the constant-representative argument would no longer apply.

The finite-support manuscript's failure of the two sufficient hypotheses is valid separately there. Here the opposite stronger assumptions can hold and still do not recover the arbitrary-set surjectivity converse of §3.4. The source's specifically emphasized $\mathcal P(\lambda^+)$ question and the version requiring $A$ transitive remain untouched. The novelty claim is restricted to this proof and its exact extension of the companion construction, relative to the bounded prior check recorded there; no exhaustive priority claim or additional independent original question count is made.
