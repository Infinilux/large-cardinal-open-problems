# A negative answer to Iovino–Tall's problem (2): realized local types can be countable without finite-instance definitions

**Source and scope.** José Iovino and Franklin D. Tall, *Local Stability in Infinitary Real-Valued Logic*, [arXiv:2612.14132v2](https://arxiv.org/abs/2612.14132v2), 13 December 2026, [§10, problem (2)](https://arxiv.org/html/2612.14132v2#S10). The authors' [current manuscript page](https://utsa-quantum-math.github.io/resources/local-stability-infinitary-logic/) links a newer PDF dated **26 December 2026**, with the same question on p. 29 and the same cited definitions and approximation proposition. The problem asks whether, for their fixed countable fragment and countable model, the generic double-limit condition plus separability of the space of realized local φ-types in the uniform metric entails uniform approximation of every realized φ-type by finite combinations of instances on the original model, in the sense of their Proposition 7.1. We give a counterexample, in the authors' real-valued infinitary language and with an atomic formula. The realized φ-types will in fact form a countable set compact in the pointwise topology. The proof concerns precisely problem (2), not the separate problem (1) over varying models. It requires no new descriptive-set-theoretic or set-theoretic hypothesis.

The paper is the source of the question and the definitions; the construction below is a proposed self-contained counterexample for independent mathematical review. The 26 December author manuscript still explicitly presents this implication as open; searches for the exact arXiv identifier and problem statements in the available literature/problem indexes yielded no earlier answer. This does not establish priority over work not found in the checked sources.

## 1. The two structures

Let \(K=[0,\omega^\omega]\) have the ordinal order topology and write \(\infty=\omega^\omega\). This is a countable compact zero-dimensional metrizable space. Its Boolean algebra \(\mathcal B\) of clopen subsets is countably infinite: it has a countable clopen base, and compactness expresses each clopen set as a finite union of basic clopens. Fix a bijective enumeration \(\mathcal B=\{C_j:j\in\mathbb N\}\). All natural numbers below include 0.

We use two sorts \(x,y\). In a countable structure \(N_0\) the \(y\)-sort is \(\mathbb N\). The \(x\)-sort is a disjoint union of ordinary points \(p\in K\), marker points \(s_j\) for \(j\in\mathbb N\), and a zero point \(s_*\). The substructure \(M\) is obtained from \(N_0\) by deleting just the ordinary point \(\infty\). Its \(y\)-sort is unchanged.

The vocabulary has a binary predicate \(P(x,y)\) and unary predicates \(I_j(y),B_j(x)\) for each \(j\in\mathbb N\). All predicate bounds are 1. Their values in \(N_0\) and \(M\) are +1 or −1, with the following interpretations:

\[
\begin{aligned}
P(p,j)&=2\mathbf 1_{p\in C_j}-1  &&(p\in K),\\
P(s_i,j)&=2\mathbf 1_{i=j}-1,\\
P(s_*,j)&=-1,\\
I_i(j)&=2\mathbf 1_{i=j}-1,\\
B_j(a)&=P(a,j).
\end{aligned}
\]

There is no equality symbol in this real-valued language. Equality may be used in the ordinary Boolean-valued first-order expansion in the intermediate elementary-substructure argument, which is a stronger assertion than needed. Our chosen local formula is the atomic \(\varphi(x,y)=P(x,y)\), of syntactic bound 1.

The marker points make the actual columns detectable in the product topology. The ordinary points make it possible for the missing row \(\infty\) to be elementary over all finitely many clopen predicates while remaining nondefinable by finitely many rows.

## 2. Finite-fragment elementarity

We first prove \(M\prec N_0\) as classical first-order structures, where each predicate is viewed as the relation on which its value is +1 (and where equality is allowed). The proof is useful to ensure that the omitted ordinary point is genuinely realizable, not merely a pointwise limit of rows.

### 2.1. Ordinal-space facts

A point of finite Cantor–Bendixson rank \(h\) means a point that belongs to the \(h\)-th derivative of \(K\) but is not in its \((h+1)\)-st derivative. All points other than \(\infty\) have finite rank, and \(\infty\) has rank \(\omega\). For each finite rank \(h\) point, arbitrarily small clopen neighborhoods are homeomorphic to a standard rank-\(h\) block: a singleton for \(h=0\), or \([0,\omega^h]\) for \(h\ge1\), with the given point the unique point of rank \(h\) in the block. Indeed a nonzero finite-rank ordinal has the form \(\gamma+\omega^h\) by Cantor normal form, and sufficiently small left-hand intervals ending at it give these blocks; rank 0 points are isolated. The derivatives of the displayed ordinal intervals also show that every neighborhood of a point of rank at least \(r\ge 1\) contains infinitely many distinct points of each rank \(h<r\). For \(\infty\), the same follows from the cofinal occurrence of arbitrarily high finite-rank blocks below \(\omega^\omega\). These lower-rank points are present in both structures.

A clopen compact subset of \(K\) whose points all have rank less than a finite \(r\) is a finite disjoint union of standard blocks of ranks less than \(r\). To see this, if nonempty, the subset has a maximum rank \(h<r\); its \(h\)-th derivative is compact discrete, hence finite. Around its finitely many rank-\(h\) points take disjoint clopen standard neighborhoods inside the subset. The compact clopen remainder has lower maximum rank, so induction gives the claim. More generally, one can first reserve a disjoint standard clopen neighborhood of each of finitely many specified points, with no other specified point inside; then apply the preceding decomposition to the complement. Homeomorphisms between two standard blocks of rank \(h\) necessarily match their unique rank-\(h\) points (including the singleton case). These facts use ambient ranks, which agree with the corresponding relative ranks in any clopen neighborhood.

### 2.2. Back-and-forth invariant

Fix an arbitrary finite relational sublanguage and arbitrary finite tuple of parameters from \(M\). We give Duplicator a strategy for any finite number of further rounds. Distinguish and pair identically the finitely many columns whose unary predicates \(I_j\) or \(B_j\) occur in the sublanguage, all column parameters, and all columns associated with marker parameters. Pair ordinary point parameters identically; pair the zero point with itself; pair marker parameters identically. These distinguished columns generate a finite clopen partition of \(K\) on each side. Later we similarly distinguish the columns that have been chosen or associated with any chosen marker point. Both partitions are partitions of the full auxiliary topological space \(K\), even on the \(M\)-side; the missing ordinary point is not a legal point move on that side.

The paired columns need not have equal original indices during the game, except for the initially distinguished columns, but all paired columns are paired bijectively. A corresponding pair of partition cells is indexed by its membership pattern in these paired columns. Maintain that such cells are empty simultaneously and that selected ordinary points belong to corresponding cells, with equalities preserved. With \(r\) moves remaining maintain more precisely that every pair of nonempty corresponding cells is of one of two kinds:

- **Exact:** neither full cell contains \(\infty\); they admit a homeomorphism carrying all already selected ordinary points to their specified partners.
- **Large:** both full cells contain a point of ambient Cantor–Bendixson rank at least \(r\). For each already selected ordinary point in the cells, either its two ranks are equal and less than \(r\), or both ranks are at least \(r\).

Initially use the identity on each cell not containing \(\infty\), hence exact. The one cell containing \(\infty\) is large for every finite \(r\); every paired ordinary parameter has equal rank. This verifies the initial invariant for any finite number of rounds.

Suppose \(r\ge1\). For an ordinary point move in an exact cell use its homeomorphism. For an ordinary point move in a large cell, if the point is repeated, use its existing partner. Otherwise, if it has rank less than \(r-1\), choose a fresh point of the same rank in the partner cell; if it has rank at least \(r-1\), choose a fresh point there of rank exactly \(r-1\). Such points exist by §2.1, since the cell contains a rank-at-least-\(r\) point. In particular they exist even if the target is \(M\) and the auxiliary high-rank point witnessing largeness is \(\infty\). The new ordinary pair satisfies the invariant at threshold \(r-1\); old pairs do also. A zero point move matches the zero point and merely decreases the threshold.

It remains to describe a column move. It cuts each full source cell by a clopen set and its complement, thereby prescribing which side contains each already selected ordinary point. We respond by a clopen cut of each full corresponding target cell. Exact cells are cut by the matching homeomorphism. On each source large cell, at least one of the two new subcells has a point of rank at least \(r\), since the old cell did. Classify a new subcell as high if it contains a point of rank at least \(r-1\), and low otherwise; thus both cannot be low.

If both are high, reserve two distinct fresh target points of rank exactly \(r-1\) and assign them to opposite sides. There are infinitely many choices by §2.1. The prescribed side assignments of the finitely many already selected distinct ordinary target points, together with the two fresh reserves, are separated by a clopen cut. This follows from zero-dimensionality and Hausdorffness: finite disjoint specified sets can be separated by a finite union of clopen neighborhoods. Each resulting target subcell is high; both new pairs are large at threshold \(r-1\), and prior ranks still satisfy the threshold condition.

If one source subcell is low, call it \(L\). It excludes \(\infty\). The case \(L=\varnothing\) is answered by an empty target subcell. Otherwise its points have ranks below \(r-1\); by the old rank invariant each selected ordinary point in \(L\) has a counterpart in the target of exactly its rank. Reserve a point of rank at least \(r\) in the old target cell; it cannot be any target point assigned to the low subcell. Decompose \(L\), as in §2.1, into disjoint clopen standard neighborhoods of its selected points (one point per block, centered at that point), followed by finitely many standard blocks decomposing the remaining compact clopen part. Around the selected target points that must belong to the low side choose corresponding standard neighborhoods of the same ranks, disjoint within the old target cell, and avoiding every other selected target point and the reserved point. These are available by §2.1. Next choose disjoint target standard blocks of the required ranks to match the finitely many other blocks. At each choice the complement of the blocks already chosen remains clopen and contains the reserved point; thus it supplies infinitely many fresh points of each required rank below \(r-1\), from which we can choose the required center outside the finitely many selected points. Choose a sufficiently small standard clopen neighborhood of that center, avoiding all excluded points and blocks. Their finite union \(L'\) is clopen, has a homeomorphism from \(L\) matching all selected points in it, and does not contain \(\infty\) because its blocks have finite ranks less than \(r-1\). This gives the exact pair for low subcells. The target complement contains the reserved rank-at-least-\(r\) point, giving a large pair for high subcells. All selected points lie on their prescribed side and retain the rank invariant at the new threshold.

A finite union over the old target cells produces a single clopen set of \(K\); choose its unique column index. The simultaneous emptiness pattern of all new full cells ensures that equality of the new column with every already distinguished column is preserved in both directions: two clopens in \(K\) are equal exactly when both directions of their symmetric difference are empty. This keeps column pairing bijective. A marker move \(s_j\) is handled by exactly the same operation with its associated column \(C_j\), or by using an already paired column if it was previously distinguished; return the marker for the corresponding target column. This preserves the marker pairing bijectively and distinguishes any newly associated columns, while consuming just one move. An already distinguished column move is handled by its paired column and needs no new cut. All assertions are symmetric in the two structures.

At threshold 0 the invariant still matches membership in every paired distinguished column, and preserves all equalities. It follows that the paired chosen elements form a partial isomorphism in the fixed finite sublanguage. For ordinary rows, \(P\) and the occurring \(B_j\) are determined by membership patterns. For marker rows, \(P\) and \(B_j\) are determined by equality with the associated column; the marker's column was distinguished precisely to preserve that equality. The zero row is identically −1; \(I_j\) is equality to its initially distinguished column. Ordinary, marker and zero points are matched with their own kinds. Thus all occurring predicates and equalities agree. By the finite Ehrenfeucht–Fraïssé criterion with parameters, the structures agree on every ordinary first-order formula in the finite sublanguage. Since each finitary formula uses only finitely many predicates, this proves the claimed classical elementarity.

## 3. A particular countable fragment

Let \(\mathscr A\subseteq\{-1,+1\}^{\mathbb N}\) be the set of all entire row patterns of \(N_0\) on the common column sort. It is countable and closed: the patterns of ordinary points are the continuous image of compact \(K\), hence compact, while the set of singleton-positive marker patterns together with the all-negative pattern is also closed (it consists of patterns with at most one positive coordinate). Let \(T\) be the tree of finite initial segments of patterns in \(\mathscr A\). Then its infinite paths are exactly \(\mathscr A\), by closedness. Importantly, this is a countable collection of finite binary strings rather than a quantification over arbitrary row patterns in the original language.

We use the source's exact fragment formation rules (§1): atomic formulas and unity, subformulas, finitary connectives (rational multiplications, addition, max/min), variable suprema and substitutions of variables with capture avoided. Countable joins and meets are allowed individual formulas when syntactically bounded; the fragment need not contain arbitrary new countable joins. Define \(\mathcal F\) to be the fragment generated by the following two extra unary formulas and all the finitary formulas in the vocabulary:

\[
U(y)=\bigvee_{j\in\mathbb N} I_j(y),\qquad
W(x)=\bigwedge_{s\in\{-1,+1\}^{<\mathbb N}\setminus T}
          \bigvee_{i<|s|}(-s(i))B_i(x).
\]

Each join or meet displayed has bound 1, and only nonempty strings can be outside \(T\). This defines a legitimate countable fragment (the generators and their subformulas are countable and the closure operations are finitary). In both \(M\) and \(N_0\), \(U\) and \(W\) are identically +1. This holds because every column is an actual labeled column and every row pattern belongs to \(\mathscr A\). If the countable meet is written as negated countable join, its internal join is likewise a constant (−1).

The substructure \(M\subseteq N_0\) is elementary for \(\mathcal F\) in the precise real-valued sense: every fragment formula and every tuple of parameters from \(M\) have the same value. Indeed the only infinitary connective occurrences introduced by the generators or their subformulas, including variable renamings, are the displayed ones (or their negated form). In these two models they may be replaced by their constant values. After replacement every member of the generated fragment agrees, in both models on all assignments, with a finitary real-valued formula. Each finitary formula takes values in a finite set of rational numbers in the two structures: start with ±1 and unity, use the finitary connective rules, and note that a supremum over a nonempty sort of values from a fixed finite set is a maximum. For every value in this finite set the exact value level is definable by a classical first-order formula, by induction on formation. In the supremum step use existence of that value and absence of any larger possible value. The classical elementarity from §2 now proves equality of all finitary values on parameters from \(M\), hence also for all of \(\mathcal F\). This proves \(M\preceq_{\mathcal F}N_0\) as required by the source's definition. In particular the missing row \(p_\infty\), the pattern of \(\infty\), is a realized \(\varphi\)-type over \(M\).

## 4. Realized types in *all* elementary extensions

By the source's Definition 2.1, the realized local row types \(R_x\) consist of the functions \(b\mapsto P^N(a,b)\) on \(M_y\) for \(a\in N_x\) in *any* \(\mathcal F\)-elementary extension \(N\) of \(M\); similarly \(R_y\) consists of column functions \(a\mapsto P^N(a,b)\) on \(M_x\) for \(b\in N_y\). They need not jointly realize their types and \(N\) need not be \(N_0\). We determine these two sets exactly, rather than taking them as arbitrarily selected admissible limits.

The following sentences all belong to \(\mathcal F\) and have value +1 in \(M\):

- Each predicate is two-valued: the infimum over its variables of its absolute value is 1. Here absolute value is the allowed max of a formula and its negation. All atomic bounds are 1.
- For any distinct \(i,j\), \(\inf_y \max(-I_i(y),-I_j(y))=1\).
- For each \(j\), the sentence
  \[
  \inf_{x,y}\max\bigl(-I_j(y),\min(P(x,y),B_j(x)),
                            \min(-P(x,y),-B_j(x))\bigr)=1.
  \]
  Given two-valuedness this expresses that a column with \(I_j=+1\) has \(P(x,y)=B_j(x)\) for every row.
- \(\inf_y U(y)=1\) and \(\inf_x W(x)=1\).

Consequently these sentences continue to hold in any \(\mathcal F\)-elementary extension \(N\) of \(M\). For any \(b\in N_y\), the first, second and fourth assertions show that exactly one \(I_j(b)\) equals +1: the supremum of two-valued predicates can be +1 only if one equals +1. If its label is \(j\), compatibility implies
\[
P^N(a,b)=B_j^N(a)=P^M(a,j)\quad(a\in M_x).
\]
The last equality holds since \(M\) is a substructure. Thus every realized dual type is the actual column \(\kappa_j\), and every actual column occurs already in \(M\). This proves \(R_y=\{\kappa_j:j\in\mathbb N\}\).

For any \(a\in N_x\), the equality \(I_j(j)=+1\) on the actual column \(j\in M_y\) and the compatibility sentence give \(P^N(a,j)=B_j^N(a)\). This is a two-valued sequence. The sentence about \(W\) makes it disagree with every forbidden finite initial segment \(s\notin T\), so the sequence belongs to \([T]=\mathscr A\). Conversely every pattern of \(\mathscr A\) is realized in \(N_0\), the elementary extension constructed in §3. Hence
\[
 R_x=\mathscr A,\qquad R_y=\{\kappa_j:j\in\mathbb N\}.
\]
In particular \(R_x\) is separable for the source's uniform metric \(\delta_X(p,p')=\sup_{b\in M_y}|p(b)-p'(b)|\), indeed countable and discrete (distinct patterns have distance 2).

## 5. Generic double limit, in the exact source sense

In the notation of Definitions 4.2 and 5.1 of the source, let \((a_m)\) be any sequence from \(M_x\), \((b_n)\) any sequence from \(M_y=\mathbb N\), and \(\mathcal U,\mathcal V\) any ultrafilters on \(\mathbb N\). Suppose their pointwise type limits \(p=\lim_{m\to\mathcal U}\rho_{a_m}\) and \(q=\lim_{n\to\mathcal V}\kappa_{b_n}\) belong to \(R_x\) and \(R_y\), respectively. Here \(\rho_a(b)=P^M(a,b)\) and \(\kappa_b(a)=P^M(a,b)\). By §4, \(q=\kappa_j\) for some \(j\in\mathbb N\). Evaluate its ultrafilter limit at the marker row \(s_j\in M_x\):
\[
  +1=q(s_j)=\lim_{n\to\mathcal V}P^M(s_j,b_n).
\]
But the latter sequence is +1 precisely when \(b_n=j\). Thus \(\{n:b_n=j\}\in\mathcal V\). It follows that
\[
\lim_{m\to\mathcal U}q(a_m)
 =\lim_{m\to\mathcal U}P^M(a_m,j)
 =p(j)
 =\lim_{n\to\mathcal V}p(b_n).
\]
This verifies the required exchange for *all* the source's sequences and ultrafilters subject to the realized-type premises. It even holds for arbitrary row limits as long as the dual limit is realized. Hence \(\varphi\) satisfies the authors' generic double-limit condition over \(M\), not necessarily the ordinary double-limit condition for unrealized column limits.

## 6. Failure of finite-instance definability for a realized type

Take the realized type \(p_\infty(j)=2\mathbf1_{\infty\in C_j}-1\) given by \(N_0\). Consider an arbitrary finite list \(a_1,\ldots,a_k\) of actual rows in \(M_x\), and an arbitrary function of their instances. In particular this includes the source's finite combinations \(h(\kappa_j)=g(P(a_1,j),\ldots,P(a_k,j))\), where \(g\) is built from coordinates, rational constants, addition, rational scalar multiplications, max and min (Proposition 7.1). Let \(L\subseteq K\setminus\{\infty\}\) be the finite set of ordinary points in the list, and \(J\subseteq\mathbb N\) the finite set of indices of marker rows in the list.

There are infinitely many distinct clopen neighborhoods of \(\infty\) disjoint from \(L\), for example tails \((\gamma,\omega^\omega]\) for sufficiently large \(\gamma<\omega^\omega\). Choose one \(C_{j_+}\) with \(j_+\notin J\). There are infinitely many singleton clopen sets at isolated points below \(\omega^\omega\) outside \(L\); choose one \(C_{j_-}\) with \(j_-\notin J\). This latter clopen does not contain \(\infty\). Every selected actual ordinary row has value −1 at both columns, every selected marker has value −1 at both, and the zero point has value −1 at both. Therefore the finite combination takes the same real value at the two columns. On the other hand
\[
 p_\infty(j_+)=+1,\qquad p_\infty(j_-)=-1.
\]
By the triangle inequality the maximum of the two absolute approximation errors is at least 1. In particular no finite combination of instances approximates \(p_\infty\) uniformly to error \(1/2\) on \(M_y\).

Combining §§3–6 yields precisely the negation of the implication in the authors' problem (2): the realized row types are countable and the generic double-limit condition holds over the countable base, but one realized row admits no uniform approximation by finite combinations of instances. The proof is complete on paper; no Lean verification is asserted.
