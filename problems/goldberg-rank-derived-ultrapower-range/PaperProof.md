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
