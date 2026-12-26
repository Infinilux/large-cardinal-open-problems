# Fixed-point enumeration reduction for the second inequality

**Status: proved conditional reduction only.** This does not prove that the second inequality holds for the pair in Dimonte's Theorem 3.6. It identifies a concrete additional condition that suffices, and a necessary obstruction to equality.

Use the notation and bounded ordinal application justified in [FirstInequality.md](FirstInequality.md). In the setting of [Dimonte, LD-algebras beyond I0, Theorem 3.6 and §4](https://arxiv.org/pdf/1701.01343#page=9), let M = L(E^0_alpha), theta = Theta^M; let j be proper, k weakly proper but not proper, with j|V_lambda = k|V_lambda. Let b be the supremum of the fixed ordinals of k below theta, so b < theta and k(b) > b.

## 1. Transport of bounded fixed-point enumerations

For any weakly proper elementary embedding h, write F_h for the external set of ordinals below theta fixed by h. For each beta < theta, the actual graph h|beta belongs to M by the bounded-fragment argument in the preceding note. Therefore the increasing enumeration e_{h,beta} of F_h intersect beta is an actual set of M. If a is another weakly proper embedding, elementarity and bounded ordinal application give

    a(e_{h,beta}) = e_{a·h,a(beta)}.

Indeed the definition of the enumeration only involves the fixed points of the actual bounded graph, and the image graph equals (a·h)|a(beta).

Let e_h be the external increasing enumeration of F_h. For every index i in its domain, choose beta with e_h(i) < beta < theta. Evaluating the displayed equality at a(i) gives

    e_{a·h}(a(i)) = a(e_h(i)).                         (1)

There is no application of a to the entire external enumeration: this is proved one index at a time from bounded internal sets.

## 2. Necessary condition for equality

Suppose j·j = k·j. Let A = {i < theta : j(i) = k(i)}. If i is in A and in the domain of e_j, using (1) twice yields

    j(e_j(i)) = e_{j·j}(j(i))
              = e_{k·j}(k(i)) = k(e_j(i)).

As e_j(i) is fixed by j, it is also fixed by k. Thus

    i ∈ A ∩ dom(e_j) implies e_j(i) ∈ Fix(k) ⊆ b.     (2)

In particular the fixed-point enumeration of j sends common agreement indices to ordinals that are themselves common fixed points of j and k. Equality is therefore impossible as soon as one common agreement index enumerates a j-fixed point at or beyond b.

There is also a next-fixed-point version: for x < theta let s_j(x) be the least j-fixed ordinal strictly above x. It exists by properness, and its computation is internal using j|beta for any beta > s_j(x). Transport under a yields s_{a·j}(a(x)) = a(s_j(x)). Under equality of applications, j(x) = k(x) implies k(s_j(x)) = s_j(x). Therefore s_j maps agreement indices into Fix(k), and iterating this closure gives additional necessary conditions.

## 3. A concrete sufficient condition

The embeddings agree on every ordinal i < lambda^+, where lambda^+ is computed in the ambient choice model. To see this, choose a wellorder on a subset of lambda of order type i. Its relation is coded as an element of V_(lambda+1), so both embeddings send the relation to the same relation by their shared restriction to V_lambda and the canonical extension to V_(lambda+1). They also agree on its field. The order type of that same image relation is respectively j(i) and k(i). This proves agreement without requiring that the wellorder be definable or chosen uniformly in i. For this argument, all such relation codes are in M because V_(lambda+1) is contained in M.

Consequently a sufficient condition for separation is:

    There exists i < lambda^+ in dom(e_j) with e_j(i) ≥ b.

This contradicts (2) because k has no fixed ordinal at or above b. In particular, if the order type of F_j is at most lambda^+ then j·j ≠ k·j, since F_j is cofinal in theta. Even when the full order type is larger, the same conclusion follows if the first lambda^+ fixed ordinals of j already reach or cross b.

Equivalently, under equality of applications, all the first lambda^+ fixed ordinals of j (if this many exist) must lie strictly below the non-proper cutoff b; fewer than lambda^+ fixed ordinals is impossible.

## 4. Remaining mathematical task

The source theorem supplies properness, non-properness, and agreement on V_lambda. It does not immediately supply the new cutoff-crossing condition. Neither cofinality of F_j nor boundedness of Fix(k) alone ensures that F_j reaches b in fewer than lambda^+ indices. Therefore the condition in §3 must be independently proved for some pair, for example by controlling the proper embedding construction, or replaced by a different argument.

Do not count this reduction as a solution of the second inequality or of the freeness question. Full set-theoretic Lean formalization remains open.

## 中文

第二条不等式有一个明确的充分条件：只要 j 的前 lambda^+ 个不动点中，有一个达到或超过 k 的不动点截止界 b，就有 j·j ≠ k·j。证明依赖有界片段中的不动点枚举，不把外部完整枚举当作内模型集合。当前仍缺原文条件下保证上述越界的构造，所以第二条未解决。
