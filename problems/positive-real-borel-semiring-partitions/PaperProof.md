# A small Borel partition of the positive real semiring

**Complete relative-consistency candidate for Elekes–Keleti Question 4.6.** In the iterated perfect-set model with continuum aleph_2, the positive reals admit a partition into exactly aleph_1 nonempty F_sigma sets, each closed under both addition and multiplication. Thus the proposed dichotomy 1 or continuum is not provable in ZFC (relative to consistency of ZFC). This combines the prism lemma of Ciesielski–Pawlikowski with a countable family of coordinate derivations. Neither of those existing ingredients is claimed as new. No Lean or external review claimed.

## 1. Sources and statement

M. Elekes and T. Keleti, *Decomposing the real line into Borel sets closed under addition*, MLQ 61 (2015), 466–473, [arXiv:1406.0701v2, Question 4.6, p. 8](https://arxiv.org/pdf/1406.0701v2#page=8), asks whether a partition of (0,infinity) into nonempty Borel sets closed under both operations must have 1 or continuum pieces. Their Lemma 2.3 implies that a nontrivial Borel additive partition of the positive reals consists of null meager sets. They give a countable-orbit construction with continuum pieces.

We use K. Ciesielski and J. Pawlikowski, *Nice Hamel bases under the Covering Property Axiom*, Acta Mathematica Hungarica 105 (2004), 197–213, [author manuscript, pp. 5 and 13–17](https://community.wvu.edu/~kciesiel/ProfessionalStuff/prepF/92HamelBase/92HamelBase.pdf). The axiom CPA_prism^game holds in the iterated perfect-set model, includes continuum=aleph_2, and asserts that Player II has no winning strategy in the length-omega_1 prism covering game. We invoke their general closed-relation subprism lemma, Lemma 4.2, only for countable families. This is stronger than just the Hamel-basis conclusion. The use of derivations to construct invariant sets without the Borel requirement is already present in G. Kiss, G. Somlai and T. Terpai, *Decompositions of the positive real numbers into disjoint sets closed under addition and multiplication*, Journal of Algebra (2025), [DOI 10.1016/j.jalgebra.2024.10.044](https://doi.org/10.1016/j.jalgebra.2024.10.044), [author manuscript](https://users.renyi.hu/~kigergo/Publications/DAM.pdf). The new step below ensures all pieces are F_sigma and gives the intermediate cardinal.

## 2. A compact-piece transcendence basis under CPA_prism^game

Write acl(A) for the real numbers algebraic over Q(A). This is the real-algebraic field closure, a finitary pregeometry.

**Lemma 1.** In CPA_prism^game there is a transcendence basis H of R over Q written as a disjoint union of at most omega_1 compact sets H_alpha (empty sets allowed).

Proof. We spell out the algebraic relation family needed for the general prism lemma. Merely taking every polynomial zero relation and then permitting arbitrary repeated/specialized parameters in its closure would be unsafe: a specialization might be the zero polynomial.

For a nonzero polynomial p in n variables with rational coefficients, express it in each coordinate X_i as sum_k c_{i,k}(X_except_i) X_i^k. For m>=1 consider the closed relation on R^n requiring:
- p(t)=0;
- distinct coordinates are separated by at least 1/m;
- for every coordinate i, max_k |c_{i,k}(t_except_i)| >= 1/m.

Symmetrize by taking the finite union of permutations of that relation. Let F be the countable family of these closed symmetric finitary relations (including n=1). Every tuple in such a relation has distinct coordinates, and every coordinate is algebraic over the others. Conversely every finite dependent set has a minimal dependent subset; any nonzero polynomial vanishing on an ordered enumeration of this subset gives nonzero specialized coefficient lists in every variable, because all proper subsets are algebraically independent. For sufficiently large m the tuple meets the requirements. Thus F-independence (no distinct tuple satisfying a relation) is exactly algebraic independence. Also every F-closure operation preserves acl of the input: each coordinate newly adjoined by a relation is algebraic over the other coordinates. Unary relations add only algebraic numbers.

Suppose M is a sigma-compact independent set, M=union_n K_n with K_n compact increasing. Make a countable closed symmetric family G_M as follows:
1. include unary relations K_n, to prohibit selecting any member of M;
2. include F and all relations on k>=1 displayed coordinates obtained by existentially filling the other coordinates of any relation of F with a tuple from K_n, for every n (and symmetrize if necessary).

The projections are closed because the witnesses range over a compact power of K_n. A G_M-independent R is disjoint from M, and M union R is algebraically independent: any minimal dependent tuple would have a nonempty part in R, and its finitely many M-points lie in one K_n. Moreover cl_{G_M}(R) is contained in acl(M union R), by the coordinatewise nonzero-specialization property; the compact unary relations only add members of M. This follows by induction over the finite iterations of the relation closure.

Given a nontrivial prism P in R, apply the countable closed-relation version of Ciesielski–Pawlikowski Lemma 4.2 to G_M. It supplies a subprism Q of P and a compact G_M-independent R contained in P with Q contained in cl_{G_M}(R). Hence M union R is algebraically independent and Q contained in acl(M union R). For a singleton prism P={x}, instead take R={x} when x is not in acl(M), and R=empty otherwise; take Q=P. No assumption that Q itself is independent is used. The compact unary relations and nondegenerate polynomial conditions ensure the closure implication, irrespective of other possible relation closures.

Define II's strategy in the prism game: at step alpha use M=union_{beta<alpha} R_beta, which is sigma-compact because alpha is countable, and respond by the Q just constructed, storing its R. Choose a fixed response for each admissible (M,P) using AC. Independence is maintained at all stages, including limits by finite character. By the axiom, some play obeying this strategy has union_alpha Q_alpha=R. In that play H=union_alpha R_alpha is algebraically independent, and every real belongs to acl(H). The R_alpha are pairwise disjoint compact sets by construction. This proves Lemma 1. There is no need for a perfect-piece refinement of the compact sets.

## 3. Ordered derivative coordinates

Fix H=disjoint union H_alpha as in Lemma 1. Every nonempty compact H_alpha is zero-dimensional: it contains no interval (an interval contains rational numbers), and in a compact subspace of the real line with no interval the relative clopen intervals with endpoints off the set form a base. Fix a countable clopen base (C_{alpha,k}:k<omega) in H_alpha, repeating entries if necessary. It separates each element from any finite set of other elements. Empty H_alpha contributes no pieces.

Put F_alpha=acl(union_{beta<=alpha}H_beta), F_{<alpha}=acl(union_{beta<alpha}H_beta). These are fields, and their union is R. Let F_alg=acl(empty). For each alpha,k, define the derivation d_{alpha,k}:R->R by assigning value 1 to the members of C_{alpha,k}, and 0 to every other member of the transcendence basis H, then extending to the rational function field Q(H) and its algebraic extension R. Existence and uniqueness follow by the quotient/product rule on rational functions and separability in characteristic zero. In particular each d vanishes on F_alg.

**Lemma 2.** If x belongs to F_alpha but not F_{<alpha}, then some d_{alpha,k}(x) is nonzero.

Proof. Choose a finite tuple T of distinct basis elements among stages <=alpha over which x is algebraic. For each t in T let partial_t be the derivation sending t to 1 and all other basis elements to 0. For t outside T its value on x is 0 by separability. Suppose all partial_t(x)=0 for t in T intersect H_alpha. For the monic minimal polynomial of x over Q(T), differentiation with respect to each such t gives a polynomial of smaller degree vanishing at x; its coefficients must vanish. A rational function over Q with zero partial derivative in a variable in characteristic zero is independent of that variable (write it as a reduced fraction in that variable and compare the numerator/denominator with their derivatives). Therefore the coefficients belong to Q(T minus H_alpha). This gives x in F_{<alpha}, contrary to hypothesis. So at least one relevant partial_t(x) is nonzero. Choose a clopen basic C_{alpha,k} containing that t and no other element of T intersect H_alpha. On Q(T), d_{alpha,k} equals partial_t, hence they agree on x by separability. The lemma follows.

Define the pieces
- A_alg=F_alg intersect (0,infinity);
- A_{alpha,k,+}={x>0: x in F_alpha, d_{alpha,j}(x)=0 for all j<k, d_{alpha,k}(x)>0};
- A_{alpha,k,-} with d_{alpha,k}(x)<0 instead.

Discard empty pieces. Every positive algebraic real belongs to A_alg. Every other positive real has a least stage alpha in whose field it belongs; finite algebraic character implies it is not in F_{<alpha}, so Lemma 2 chooses a first nonzero derivative at that stage. Conversely each nonzero derivative at alpha precludes membership in F_{<alpha}, because the derivation annihilates all earlier basis elements and their algebraic closure. The pieces are consequently disjoint and exhaustive.

The algebraic piece is closed under addition and multiplication. In each signed piece, the earlier derivatives remain zero under both operations. At the designated derivative, the sum of two strictly positive (respectively negative) values has the same sign. For multiplication use
d(xy)=x d(y)+y d(x).
Since x,y are positive, this again has the same strict sign. Both operations preserve F_alpha and positivity. Thus every piece is a semiring without any requirement to contain 0 or 1.

## 4. All pieces are F_sigma in the ordinary topology

It is essential not to claim the global derivations are Borel. Only their restriction to F_alpha is used. Fix alpha,k and the finitely many d_j=d_{alpha,j}, j<=k.

The union of H_beta for beta<=alpha is sigma-compact, with countably many designated compact pieces (since alpha is countable). Refine H_alpha into the finitely many clopen atoms of C_{alpha,0},...,C_{alpha,k}. For every other compact piece all relevant basis derivative values are 0, and on each compact clopen atom they are fixed binary constants. Consequently, for any finite tuple of basis parameters we may use a countable catalogue of compact product domains on which every d_j(t_i) is a fixed number epsilon_{j,i} in {0,1}.

For each n and rational polynomial p(T_1,...,T_n,X), each such compact product K, and each integer m>=1, consider the compact set of (t,x) with t in K, 1/m<=x<=m, p(t,x)=0 and |p_X(t,x)|>=1/m. On it,
d_j(x)=-sum_i p_{T_i}(t,x) epsilon_{j,i}/p_X(t,x).
This identity is simply differentiation of the polynomial equation, holds even when the given polynomial is not minimal, and is continuous on that domain. Intersect with the closed equations d_j(x)=0 for j<k and the closed inequality d_k(x)>=1/r (or <=-1/r), for r a positive integer. Project the resulting compact set onto x, which is compact. The countable union of these projections is exactly A_{alpha,k,+} (respectively A_{alpha,k,-}). For inclusion from a parameter tuple we have a nonzero specialization because p_X is nonzero, so x is algebraic over those parameters and thus in F_alpha. For the reverse inclusion use a finite basis tuple witnessing x in F_alpha and clear denominators in the monic minimal polynomial over Q(T). By separability p_X(t,x) is nonzero. Choose m,r sufficiently large and the appropriate compact product from the catalogue. All derivative equations and sign constraints are then met. The algebraic piece itself is countable and hence F_sigma. This proves all descriptive claims.

## 5. Cardinality and conclusion

There are at most 1+2|omega_1 times omega|=aleph_1 nonempty pieces. The decomposition is nontrivial: A_alg contains 1, while any positive transcendental is outside it and must belong to a signed piece. By Elekes–Keleti Lemma 2.3, every piece of a nontrivial Borel additive partition of the positive reals is null and meager. A countable family of such sets cannot cover the positive reals. Therefore the number of nonempty pieces is exactly aleph_1. Under CPA_prism^game, continuum=aleph_2.

This answers Question 4.6 negatively by relative consistency, even for F_sigma pieces. In models with cov(meager)=continuum, Lemma 2.3 forces the original dichotomy. Thus over ZFC the dichotomy is independent, assuming consistency of ZFC. A partition of the same size closed under both operations is strictly stronger than the additive partition in the original paper.

Priority check on 2026-12-30: searched the problem number, author names, Borel semiring decompositions, compact-piece transcendence bases, CPA and derivations, and publicly indexed Hexagon/aiXiv/WRS results. The 2004 general prism lemma and 2025 non-Borel derivation constructions are credited explicitly. No identical intermediate-cardinal Borel result was located in the accessible searches; this is not an exhaustive priority claim. Other Elekes–Keleti questions (4.1, 4.2, 4.3, 4.4, 4.5) are not claimed here.

中文摘要：在迭代完美集模型中把一般的闭关系棱柱引理用于非退化代数依赖关系，得到按 omega_1 个紧集分块的超越基。每块利用可数 clopen 测试定义导子，以最高有效块、第一个非零导数及符号分割正实数。正系数乘积法则确保加法乘法闭合，有限参数隐式微分与紧集投影确保全部 F_sigma。原问题4.6得到相对一致性反例，且可与 c=aleph_2 同时成立。此为纸面候选，不是同行评审或 Lean 结果。
