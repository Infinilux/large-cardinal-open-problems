# Fixed-point cutoff separation in Dimonte's LD-algebra

**Status:** paper proof of the first small inequality preceding Question 4.2, with the ordinal application explicitly defined by bounded internal fragments. This is not a proof that the full two-generated algebra is free. The complete set-theoretic argument is not Lean-formalized or independently peer-reviewed.

## Statement and sources

Work in the setting of Dimonte's [LD-algebras beyond I0, Sections 3–4](https://arxiv.org/pdf/1701.01343#page=7), published in NDJFL 60 (2019). Let M = L(E^0_alpha), where Theta = Theta^M, and take two weakly proper elementary self-embeddings j,k of M with critical points below lambda, where j is proper and k is not proper. In particular, the case with j and k identical on V_lambda supplied by his Theorem 3.6 is included.

The construction of application is used with bounded fragments, as explained in [Dimonte's 2018 lecture, slide 20](https://www.sambuz.com/doc/left-distributive-algebras-beyond-i0-ppt-presentation-830988). We prove

$$j\mathbin{\cdot}k\ne k\mathbin{\cdot}k.$$

The dot denotes application, **not** ordinary composition. The proof uses only its restriction to ordinals below Theta. We state explicitly the expected restriction, and independently establish its bounded-graph definition below. Thus there is no requirement that a whole weakly proper embedding or its restriction to all of E^0_alpha belong to M.

The key published fixed-point characterization is Dimonte's [*A partially non-proper ordinal beyond L(V_(lambda+1))* (2012), Lemmas 2.12 and 4.12](https://doi.org/10.1016/j.apal.2012.02.003): at the partially non-proper stage in question, properness is equivalent to the fixed ordinals being cofinal below Theta. In particular Fix(j) is cofinal in Theta and Fix(k) is bounded there. All embeddings act monotonically on ordinals, fix omega and lambda, and fix Theta by its definition in M.

## 1. Actual bounded ordinal graphs belong to the inner model

Let h be any of the embeddings under consideration. The graph h restricted to V_lambda can be coded as a subset of V_lambda, since lambda is a limit of inaccessible cardinals. V_(lambda+1) is contained in M, so this graph belongs to M. Every A in V_(lambda+1) is a subset of V_lambda. Elementarity and the cofinality of h[lambda] in lambda give

$$h(A)=\bigcup_{\xi<\lambda} h(A\cap V_\xi).$$

The right side is computed using h restricted to V_lambda; Replacement in M therefore gives the actual restriction h|V_(lambda+1) as a set of M.

For each ordinal 0 < beta < Theta, choose once a surjection p : V_(lambda+1) -> beta in M, by the definition of Theta. Then h(p) belongs to M. The set

$$\{(p(x),h(p)(h(x))):x\in V_{\lambda+1}\}$$

belongs to M by Replacement and is exactly the graph h|beta, by elementarity. The value at a given p(x) is independent of the representative. This is an existence proof for each beta separately, not a choice of representatives simultaneously for all beta. The restriction at beta = 0 is empty.

## 2. Ordinal application and cutoff transport

For a,h as above, define the bounded ordinal application by

$$(a\star h)|\Theta=\bigcup_{\beta<\Theta}a(h|\beta).$$

Every argument on the right is an actual set in M by Section 1. Each image is an increasing function with domain a(beta), its restriction to the domain of each earlier image agrees with that earlier image, and the domains cover Theta since a fixes Theta and a(beta) >= beta. Hence the union is an actual increasing ordinal map on Theta. The bounded-hull application of the original paper has this restriction: its pieces have domain containing beta, apply a to the h-restriction, and the final transitive collapse is the identity on all ordinals below Theta. Restricting the piece to beta before application gives exactly the displayed bounded graph. Thus the argument does not depend on applying an embedding to an unbounded external graph. In particular for xi < Theta,

$$((a\star h)|\Theta)(a(\xi))=a(h(\xi)).\tag{1}$$

For a map h whose fixed ordinals in Theta are bounded, set

$$b(h)=\sup\{\xi<\Theta:h(\xi)=\xi\}.$$

The fixed ordinals have no greatest member: if gamma is fixed, gamma+1 < Theta is also fixed. Thus b(h)<Theta and h(b(h))>b(h). For every beta > b(h), the supremum of the fixed ordinals in the domain of h|beta equals b(h). This is a first-order assertion about the bounded graph and ordinals of M, with no external predicate for h. Applying a, the supremum of the fixed ordinals of the image graph a(h|beta) equals a(b(h)). The domains a(beta) are cofinal in Theta, and all image graphs agree on overlaps. Consequently the full ordinal application has bounded fixed points and

$$b(a\star h)=a(b(h)).\tag{2}$$

Here the left-hand b is defined from the bounded ordinal application just constructed. Both (1) and (2) are direct consequences of genuine elementary images of bounded internal graphs.

## 3. The non-proper cutoff has a cofinal orbit

Write b=b(k). Let b_n=k^n(b), ordinary n-fold composition, with b_0=b. All terms are below Theta, and k(b)>b.

Suppose this increasing sequence is bounded strictly below Theta. Choose an ordinal beta<Theta exceeding every b_n. By Section 1 the true graph k|beta is a set of M. Recursion on omega, using this bounded graph and b, constructs the entire sequence (b_n) in M; it agrees with the external sequence by finite induction. It is therefore legitimate to apply k to this sequence. Since k fixes omega, k maps the sequence to its one-step shift, and maps its supremum sigma to the same sigma. But sigma<Theta and sigma>=b, so sigma is a fixed ordinal at or above the end of the fixed ordinals of k, contradiction. Hence

$$\sup_{n<\omega} k^n(b)=\Theta.\tag{3}$$

This step is the reason bounded amenability is required; simply applying k to the external countable orbit would not be legitimate.

## 4. Separation

Assume for contradiction that j·k=k·k. Their ordinal restrictions are then the same function l on Theta. From (2),

$$j(b)=b(l)=k(b).$$

From (1), for any xi<Theta,

$$l(j(\xi))=j(k(\xi)),\qquad l(k(\xi))=k(k(\xi)).$$

Hence by induction on n, starting with equality at b, we obtain

$$j(k^n(b))=k(k^n(b))\quad(n<\omega).$$

Another elementary induction therefore gives j^n(b)=k^n(b) for all n.

By properness of j choose a fixed ordinal c with b<c<Theta. Since j is strictly increasing, j^n(b)<c for every n. This contradicts (3). Therefore the two ordinal applications differ, and in particular j·k≠k·k.

## 5. Scope and remaining problems

The theorem in Section 4 does not require agreement on V_lambda. It applies in particular to Dimonte's special pair with this agreement. The bounded-graph identity is made explicit because the preprint's unbounded hull notation should not be interpreted as asserting the whole external restriction belongs to M.

The second inequality j·j ≠ k·j is not proved here. The right operand is proper in that case, so its fixed points are cofinal and the cutoff argument cannot simply be reused. Nor does the first inequality alone prove that the special two-generated LD-algebra is free.

The companion Lean file formalizes the abstract final contradiction assuming the fixed-point/cofinality and transport hypotheses; it does not formalize the construction of E^0_alpha, the ultrapower embeddings or the bounded-graph theorem. Record compile/audit status separately.

## Chinese summary

第一条小不等式的纸面证明：非 proper 的 k 在 Theta 以下的不动点有界，设截止界 b。其普通迭代轨道从 b 出发必共尾于 Theta。若 j·k=k·k，则有界序数片段的应用运算把不动点截止界变换到同一个点，迫使 j(b)=k(b)。再由应用交换公式，归纳得到 j^n(b)=k^n(b)。然而 proper 的 j 在 b 上方有不动点，故 j 的迭代轨道有界，矛盾。

第二条及完整自由性仍开放；不得把本结果夸大为整个 Question 4.2 的解答。
