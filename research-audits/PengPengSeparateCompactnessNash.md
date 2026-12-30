# Mixed Nash equilibrium with separately asserted compactness

**Status:** Complete paper proof for the stated separate-witness conventions, pending independent external review.

## Scope and result

Weiguang Peng and NingNing Peng, [*The Reverse Mathematics of Mixed Nash Equilibria in Continuous Games*, arXiv:2611.41274v1](https://arxiv.org/html/2611.41274v1), §2.1, leave the strength of mixed Nash equilibrium existence for an internally finite number of players unresolved when the action-space compactness witnesses are only asserted separately. Their Theorem 1.1 classifies the jointly presented convention as WKL₀, and their Corollary 2.3 shows the separate convention (with finitely many players) does not imply ACA₀. The result below identifies exactly the extra collection principle; it is not an identification with WKL₀ + BΣ⁰₂.

Use the source's metric/continuous-map convention with jointly given metrics, payoff codes and moduli, but only \(\forall i<n\,\exists W_i\,\mathrm{Net}(A_i,W_i)\); retain a jointly coded output profile of positive normalized probability functionals and the source's pure-deviation inequalities. The evaluation code of a marginal supplies its value on named basic metric functions (hence on their rational algebra). A finite-net sequence can always use the named dense points, by choosing a finer net and approximating any completion point used as a centre. The required radius at stage \(k\) is \(2^{-k}\). No full measure on Borel sets or support information is used.

Define **finite net collection** to say that a jointly coded family of complete separable metric spaces indexed by an internally finite \(n\), each separately having a finite-net sequence, has a joint code for all those sequences. Equivalently it supplies one function of \((i,k)\) coding finite lists of dense-point indices. Define **finite monotone-limit collection** to say that, for a joint rational array \((r_{i,k,s})_{i<n,k,s\in\omega}\) in \([0,1]\) nondecreasing in \(s\), if for each \(i<n\) all the sequences \((r_{i,k,s})_{s}\) have a joint sequence of real limit codes as \(k\) varies, then there is one joint sequence of real limit codes for all \((i,k)\).

**Theorem (over RCA₀).** Mixed Nash equilibrium existence with separate action-space compactness and an internally finite number of players is equivalent to WKL₀ plus finite net collection, and also to WKL₀ plus finite monotone-limit collection. This is strictly stronger than WKL₀ and strictly weaker than ACA₀ in provability. For the separately compact **countably many** players version with the remaining coding assumptions of the source's §5, the strength is exactly ACA₀.

## 1. An equilibrium extracts all the nets

Fix an internally finite family \(A_i\) with separate compactness witnesses and dense points \(a_{i,j}\) for \(j\in\omega\). Replace each metric by its truncation at 1 and adjoin an isolated point \(*\) at distance 1 from every original point, giving \(A_i^+\). Use the positive weights \(w_k=2^{-k-1}\) for all the countable action-space products below. Put \(\epsilon_k=2^{-k-1}\).

For every \(i\) create two players in a zero-sum block, with no interaction between different blocks. The first uses \(L^\omega\), where \(L\) consists of \(0\), the isolated points \(c_m=1/(m+1)\) for \(m\ge1\), and a further isolated point \(*\) at distance 1 from the entire displayed compact subset of \([0,1]\). The second uses \((A_i^+)^\omega\). Each product uses the weighted sum of its bounded factor distances. These action-space metric codes and dense lists (finite prefixes followed by a fixed default tail) are joint. The \(L^\omega\) net sequence is uniform, using the explicit finite nets of the convergent sequence and cutting off a small tail. For a fixed \(i\), precisely the single assumed witness \(W_i\), with the addition of \(*\), gives a net sequence of \((A_i^+)^\omega\) by the same finite-product construction. Canonical names for all the actions and payoffs below are independent of \(W_i\). In particular one has not collected the witnesses through this reduction.

For \(t\in A_i^+\) and \(m\ge1\) set
\[
 D_{i,m}(t)=
 \begin{cases}
   \min_{j<m}\min(1,d_i(t,a_{i,j})),&t\in A_i,\\
   0,&t=*.
 \end{cases}
\]
Define the stage payoff
\[
 H_{i,k}(z,t)=
 \begin{cases}
   (\epsilon_k-D_{i,m}(t))_+/(m+1),&z=c_m,\quad m\ge1,\\
   0,&z=0\text{ or }z=*.
 \end{cases}
\]
The row payoff on a pair of product actions \((z,t)\) is
\[
 H_i(z,t)=\sum_{k\ge0} w_k H_{i,k}(z_k,t_k),
\]
and the column payoff is its negative.

### Uniform codes without norm or net collection

Both the ordinary continuous-map codes, including moduli, and all the finite tensor approximations used in evaluating these payoffs are available in RCA₀ directly from the metric inputs.

Here is one way to verify that claim using even just the usual basic metric functions. In either action product \(Y\), take two named dense points \(p_{k,a},p_{k,*}\) with identical default tails and all coordinates equal except the \(k\)th. They have coordinate \(a\) and \(*\), respectively, where \(a\) is a non-joker named point of the factor. For an input \(v\in Y\), the expression
\[
  1+\frac{d_Y(v,p_{k,a})-d_Y(v,p_{k,*})}{w_k}
\]
is the bounded \(k\)-coordinate distance to \(a\) for \(v_k\ne *\), and is 2 for \(v_k=*\). Thus applying \(r\mapsto \max(0,\min(r,2-r))\) gives the needed partial distance on the test space, extended by 0 on the joker. On the row space, applying a triangular bump of height 1 at 0 of radius smaller than the gap around \(c_m\) gives exactly the cylinder indicator of \(z_k=c_m\). Such a positive rational radius is computable in \(m\); one may use half the smaller of the adjacent gaps, including the gap down to \(c_{m+1}\). The joker then has value zero. The full product metric is bounded by 1. If the chosen basic list gives tent distance functions instead of the distance itself, \(d_Y(-,p)\) is the effective uniform limit of one minus the tent with outer radius 1 and inner radius tending to 0.

Cut off the sum at a finite \(K\), and, within each retained stage, keep only \(m\le M\). The first error is at most \(\sum_{k>K}w_k\); the second is at most \(1/(M+1)\), since at most one cutoff contributes at any fixed coordinate. The resulting summands are finite products of a row-space function and a column-space function. Each factor is an explicitly bounded combination of distances and piecewise linear functions with known moduli. These can be replaced, to any assigned rational error, by rational polynomials in the basic metric functions. For example the elementary Bernstein approximation of a bounded Lipschitz function on a rational compact interval has error bounded by its Lipschitz constant times the interval length divided by \(\sqrt{N}\); this is obtained from the binomial second moment. Applying this to \(|r|\) on the required interval also gives explicit approximations for min, max and positive part; in a finite expression distribute errors using its explicit intermediate bounds. The same procedure applies if a single coordinate is replaced by a constant. These are finite uniform computations, with tail estimates explicit above. They use no unspecified sup norm, no sequence of witnesses \(W_i\), and no choice among \(i\)'s. They also give effective moduli on the whole player profile: each payoff depends only on the two named players, whose coordinate maps in a finite product or the §5 weighted product have known moduli.

For the special payoffs this means that every scalar expectation used below can be read uniformly from the profile code. For any finite tensor sum, use the products of the two marginal values; for the payoff and its slices use their given fast uniform approximations. Positivity and normalization of the marginals give contraction under each integration, so the uniform errors give the same error for expectations. In particular no uniform presentation of the full spaces \(C(A_i)\) is used in the reversal.

### Extracting a net at each stage

Let \(\mu_i,\nu_i\) be the equilibrium marginals in block \(i\). Let \(v_{i,k}\) denote the expectation of \(H_{i,k}(z_k,t_k)\) under those two marginals; as just proved these reals have joint codes.

Fix \(i,k\). Consider replacing only the row action's \(k\)th coordinate by \(c_m\). The equilibrium inequality for each pure row action applies in particular to each such modified action. Integrate that inequality over the original row action with its marginal \(\mu_i\); the modified payoff as a function of the original action has the same explicit tensor approximations. The unmodified-coordinate summands cancel exactly, and \(w_k>0\). A replacement of just the column action's \(k\)th coordinate by a fixed \(a\in A_i^+\) gives the opposite inequality by the same argument. Thus
\[
 \int H_{i,k}(c_m,t_k)\,d\nu_i(t)
 \ \le v_{i,k}\ \le
 \int H_{i,k}(z_k,a)\,d\mu_i(z)
 \qquad(m\ge1,\ a\in A_i^+).
\]
This argument needs only the pure-deviation inequalities and marginal positivity, not a general mixed-strategy deviation theorem for the separate presentation.

One of the finite initial segments \(\{a_{i,j}:j<m\}\) is an \(\epsilon_k/2\)-net by the assumed compactness of \(A_i\); this uses just the single witness for \(i\). This cutoff yields payoff at least \(\epsilon_k/(2(m+1))\) against every test point, including the joker. Hence \(v_{i,k}>0\). Find effectively from its real code \(M\ge1\) with \(\epsilon_k/(M+1)<v_{i,k}\). If a real action \(a\in A_i\) is at distance at least \(\epsilon_k\) from every \(a_{i,j}\) for \(j<M\), then all cutoffs \(m\le M\) give zero against \(a\), while every \(m>M\) gives payoff at most \(\epsilon_k/(M+1)\). The column inequality then contradicts the choice of \(M\). Therefore the first \(M\) points furnish an \(\epsilon_k\)-net, and hence a \(2^{-k}\)-net in the original metric, since \(\epsilon_k<1\). Testing on dense points alone would also suffice, since the radius was chosen with slack.

The searches for \(M\) are recursive numerical searches in the joint code of the \(v_{i,k}\); termination was proved for each \((i,k)\) separately. RCA₀ therefore supplies their joint graph. This extracts net witnesses for the original family. The construction handles internally arbitrary \(n\) by the explicit index map \(i\mapsto(2i,2i+1)\). No induction collecting set witnesses occurred; the only finite iterations in the code are ordinary effective finite loops.

## 2. The finite reverse-mathematical equivalence

Separate-witness equilibrium existence implies WKL₀ already on the single, canonically compact Cantor space, by the source's Theorem 1.1(3). It implies finite net collection by §1. In the other direction, finite net collection supplies exactly the input missing from the jointly presented convention. The source's Theorem 1.1, or Proposition 3.2 for one game, then gives equilibrium under WKL₀. The input moduli are the source's supplied moduli; recovering the norm and tensor codes from the joint nets uses the uniform construction in its §2.1, not an extra principle.

Finite net collection implies BΣ⁰₂ via the finite-union-of-finite-sets characterization noted by the source in §2.1: equip a coded nonempty bounded subset of \(\omega\) with the discrete metric. Each separate bound gives a net witness. A joint \(1/4\)-net must list every member of each set, and the maximum of the resulting finite lists bounds the union. Nonempty dense lists are coded uniformly from the coded finite family by using the first member as default. Since WKL₀ does not imply this first-order bounding scheme, the new exact equilibrium principle is strictly stronger than WKL₀. ACA₀ implies net collection by arithmetic comprehension, choosing an initial segment satisfying the dense-point net test (at a finer radius if necessary). It is strictly stronger than our finite equilibrium principle by the source's Corollary 2.3: in an \(\omega\)-model, internally finite means externally finite, and a finite join of existing witnesses already belongs to a Turing ideal. This yields the asserted strict upper and lower comparisons, not any claimed identification with BΣ⁰₂ alone.

## 3. Arithmetic normal form

First assume finite net collection and a rational array for finite monotone-limit collection. For each \(i\), put the stage vectors
\[
 b_{i,s}=(2^{-s-1},r_{i,0,s},r_{i,1,s},\ldots)
\]
in a fixed weighted Hilbert cube with its usual summable \(\ell^1\) metric, and take the completion of their listed dense metric space. The first coordinate tag makes the stage names distinct. Their pairwise distances have joint codes by a geometric tail estimate. A joint sequence of limit codes for the one row \(i\) gives a convergence modulus for \(b_{i,s}\): for a prescribed accuracy ignore a small weighted tail and search until each of the finitely many retained increasing coordinates is within its prescribed tolerance of its named limit from below. The tag also has a prescribed convergence rate. Thus finitely many initial stage vectors form a net at each radius, letting the separate row witness yield an individual compact presentation.

Use finite net collection now. Each coordinate projection is Lipschitz with a known constant, the reciprocal of its weight. Its supremum on the stage vectors is approximated to within that constant times the net radius by taking the maximum of its value on the finite named net centres. This gives joint real codes (select radii according to the coordinate) for the row limits, because an increasing bounded sequence with a supremum converges to it. This proves finite monotone-limit collection.

Conversely assume finite monotone-limit collection and a family \(A_i\) for finite net collection. For \(m\ge1\), put \(g_{i,m}(a)=\min(1,\min_{j<m}d_i(a,a_{i,j}))\). It is uniformly 1-Lipschitz. The running maximum of stage-\(s\) rational lower approximations to its values on the first \(s\) named points, also retaining previous maxima, is a jointly coded nondecreasing rational sequence in \([0,1]\). Take the approximations from below with error tending to zero, clamping negative approximations at 0. For each fixed \(i\), its separate net code gives joint real suprema of all \(g_{i,m}\) by finite-max approximation, and these are exactly the limits of those rational sequences. Finite monotone-limit collection therefore gives all real suprema jointly. For each \((i,k)\) search for an \(m\) with supremum \(<2^{-k}\). One exists by the separate compactness witness at a finer radius. The first \(m\) points form the required net, and the successful search gives a joint code by recursive comprehension. In both directions all finite maxima, precision shifts, and completed-space density steps are uniform RCA₀ constructions.

## 4. Distinct countably many players convention

Replace finite \(n\) everywhere by \(\omega\), and use the §5 product metric, jointly coded payoff moduli and jointly coded output marginals, but assert action-space compactness only separately. The zero-sum block construction and the extraction proof of §1 use two interacting players per block and no others, so they go through with countably many blocks. The analytic product integral for these particular payoffs is just the explicitly approximated integral of the two named marginals; the other unit factors are harmless. The arithmetic equivalence of §3 holds verbatim for countably many rows. In particular it supplies the ranges of injections: take \(r_{i,0,s}\) to be the indicator that \(i\) occurs among the first \(s\) values of the given injection, and take all other \(k\) constant 0. Each individual row's limit codes exist by ordinary excluded middle on one integer arithmetic predicate, while a joint limit array codes the range by testing whether the \(k=0\) limit exceeds \(1/2\). Thus this countable convention implies ACA₀.

In ACA₀ one can uniformly collect the compactness data even for countably many players: for each \((i,k)\), find an initial dense segment satisfying the arithmetic dense-point covering test at prescribed radius \(2^{-k-1}\). An individual compactness witness supplies existence, and arithmetic comprehension chooses the least segment satisfying the test. With these joint codes the source's Theorem 5.3 applies. Hence the countable separate-witness version is exactly ACA₀, unlike its jointly presented version.
