# The least Tukey-spectrum point can be strictly below the bounding number even for normal measures

## Exact question and theorem

In Benhamou–Cummings–Goldberg–Hayut–Poveda, *Isomorphism Classes of Generating Sets*, [arXiv:2504.18381v2](https://arxiv.org/abs/2504.18381v2), Question 6.6(1), p. 25, asks whether a $\kappa$-complete simple $P_D$-point over a measurable cardinal must satisfy

$$\mathfrak b_\kappa=\min Sp_T(D).$$

The following gives a negative relative-consistency answer **even for normal measures with well-founded $\kappa^+$-directed generating orders**. The meanings of simple $P_D$-point and $Sp_T(D)$ are from Definitions 1.2 and 5.3: the reverse-almost-inclusion generating-set isomorphism type and the set of regular cardinals Tukey-reducible to it, respectively. They are the same definitions as in the companion proof of Questions 6.5 and 6.6(2)–(3).

**Theorem.** Relative to a supercompact cardinal, it is consistent that $\kappa$ remains supercompact and every normal ultrafilter $U$ on $\kappa$ has a well-founded $\kappa^+$-directed generating order $D$ with

$$\min Sp_T(D)=\kappa^+<\mathfrak b_\kappa.$$

The forcing below adapts Ömer Faruk Bağ and Vera Fischer, *Strongly unfoldable, splitting and bounding*, [DOI 10.1002/malq.202200003](https://doi.org/10.1002/malq.202200003), [public author manuscript](https://www.logic.univie.ac.at/~vfischer/sufsb_r04.pdf), Theorem 14 and Claims 15–16, pp. 7–9. Their proof separates the generalized splitting and bounding numbers starting from a strongly unfoldable cardinal. Replace their preparation by the Laver preparation in the stronger large-cardinal setting needed here; the subsequent forcing is directed closed, so supercompactness is retained. We spell out this adaptation and the deduction about normal measures, not claim a new splitting-number construction.

## 1. Splitting/bounding separation with supercompactness retained

Start with a supercompact cardinal $\kappa$ and make $\kappa$ indestructibly supercompact under $<\kappa$-directed closed forcing by Laver's preparation. Work in this prepared model $V$. In particular $\kappa^{<\kappa}=\kappa$. If one wants to retain exactly the original theorem's optional cardinal arithmetic hypothesis $2^\kappa=\kappa^+$, first collapse the old cardinal $2^\kappa$ to $\kappa^+$ by partial maps from $\kappa^+$ of size $<\kappa^+$, as in the companion proof. This adds no sequences of length $\leq\kappa$, preserves $\kappa^+$ and preserves the Laver-prepared supercompactness. It is not necessary for the specific inequalities proved below. Choose a regular $\lambda>\kappa^+$ (e.g. $\kappa^{++}$).

Use the forcing from the proof of Bağ–Fischer Theorem 14:

1. Force with $C=\operatorname{Add}(\kappa,\kappa^+)$, partial binary functions on $\kappa^+\times\kappa$ of size $<\kappa$, adding Cohen subsets $y_\gamma\subseteq\kappa$ for $\gamma<\kappa^+$.
2. In that extension perform the $<\kappa$-support iteration $P_\lambda$ of club-Mathias forcing of length $\lambda$.

Here club-Mathias conditions have a stem $s\in[\kappa]^{<\kappa}$ and a club $C_s\subseteq\kappa$. A strengthening extends the stem, shrinks the club, and adds new stem points only from the old club; one may require end-extension of stems. This is the standard club-Mathias forcing of the cited proof.

Both iterands are $<\kappa$-directed closed, not merely $<\kappa$-closed. For Cohen conditions take unions. For a directed family of fewer than $\kappa$ club-Mathias conditions, take the union of the stems and intersection of the clubs. Regularity of $\kappa$ makes the union size $<\kappa$ and the intersection a club. If a point of the union is outside the stem of a given condition, a common strengthening of that condition and a condition containing the point witnesses that the point lies in the given condition's club. With end-extension, compatible stems are comparable by end-extension. Thus this union/intersection really is a common strengthening. The usual $<\kappa$-support iteration of $<\kappa$-directed closed posets is again $<\kappa$-directed closed: union the supports and construct a lower bound coordinate by coordinate, using that the combined initial segment forces the family of names to be directed. Therefore the two-step forcing $C*\dot P_\lambda$ is $<\kappa$-directed closed and preserves the Laver-prepared supercompactness.

This forcing is $\kappa^+$-cc; this is the chain-condition calculation used in Bağ–Fischer's Theorem 14, item (1). Briefly, Cohen forcing satisfies the generalized $\Delta$-system argument since $\kappa^{<\kappa}=\kappa$. In the iteration conditions with all stems decided are dense by closure and a recursion of length $<\kappa$. A $\Delta$-system of supports and agreement on their common stem sequence yields compatibility by intersecting club names coordinatewise. The same applies to the two-step forcing. No new sequences of ordinals of length $<\kappa$ are added, and $\kappa^+$ and $\lambda$ are preserved. We use only this chain condition and closure, not the precise final value of $2^\kappa$ from the cited theorem.

### 1.1 The bounding number is at least $\lambda$

Let $\mathcal F\subseteq\kappa^\kappa$ have cardinality $<\lambda$ in the final extension. By the $\kappa^+$-cc and regularity of $\lambda$, its function names can altogether be supported in an earlier stage. Explicitly, take a name for a sequence enumerating $\mathcal F$, and for each function name and each of its $\kappa$ ordinal values choose a maximal antichain deciding that value. Each antichain has size at most $\kappa$ and each condition has iteration support of size $<\kappa$. The union of these supports is bounded below $\lambda$.

In the intermediate extension, for every $f\in\mathcal F$ the set

$$C_f=\{\delta<\kappa:f[\delta]\subseteq\delta\}$$

is a club. The next club-Mathias generic adds an unbounded set $X$ with $X\subseteq^* C_f$ for every such $f$; once an old club is entered into a condition's club part, all subsequent stem points lie in it. The function

$$g(\xi)=\min(X\setminus(\xi+1))$$

eventually strictly dominates each $f\in\mathcal F$, since eventually $g(\xi)\in C_f$ and $\xi<g(\xi)$. This remains true in the final extension. Hence $\mathfrak b_\kappa\ge\lambda>\kappa^+$.

### 1.2 The original Cohen family remains splitting

Recall the splitting-preservation argument of Bağ–Fischer, Claims 15–16, which itself does not use strong unfoldability. Let $\vec y$ be the original Cohen sequence and suppose $X\subseteq\kappa$ is unbounded in the final extension. In $V[\vec y]$, choose a nice $P_\lambda$-name $\dot X$ for $X$, with the names for clubs in its conditions themselves chosen nice and stems decided.

The essential hereditary code of this name uses at most $\kappa$ ordinal labels: there are at most $\kappa$ conditions in each antichain, $\kappa$ antichains for a subset of $\kappa$, and each condition has fewer than $\kappa$ coordinates. For the club names at these coordinates, choose nice names recursively from the earlier stages. Recursing through these names uses at most $\kappa$ nodes, since each node has at most $\kappa$ immediate subnames at strictly smaller stages, and the countable union of all finite-depth levels of this dependency tree still has size at most $\kappa$. Regard stage ordinals and stem entries as ordinal labels; no assertion about the cardinality of the actual transitive closure of a large ordinal is needed. This is Claim 15 in the form useful for the support argument.

Since Cohen forcing is $\kappa^+$-cc, a $\kappa$-sized sequence of ordinal labels in its extension has a name supported on at most $\kappa$ Cohen coordinates (each ordinal decision requires an antichain of at most $\kappa$ conditions). Thus choose a $\gamma<\kappa^+$ outside that code's support. The formal name $\dot X$ is already present in

$$V^\dagger=V[\langle y_\alpha:\alpha<\kappa^+,\ \alpha\ne\gamma\rangle].$$

It suffices that this syntactic name is unchanged if one replaces $y_\gamma$ by another Cohen real giving the same extension. It need not be a forcing name valid in the iteration as computed in $V^\dagger$ before adding that real.

Suppose towards contradiction that $y=y_\gamma$ does not split $X$. Regard the forcing over $V^\dagger$ as single-coordinate Cohen forcing followed by the club-Mathias iteration in the Cohen extension. By the forcing theorem, some condition $(p,\dot q)$ forces that $\dot X$ evaluates to an unbounded set and either $\dot X\setminus\epsilon\subseteq y$ or $\dot X\cap y\subseteq\epsilon$, for some $\epsilon<\kappa$. Strengthen it so that the support and stem sequence of $\dot q$ are decided in $V^\dagger$; this is possible by density of decided stems in the iteration and $<\kappa$-closure of the single-coordinate Cohen forcing for the less-than-$\kappa$-sized code of those stems and their support. Decide $\epsilon$ as well.

Choose a single-coordinate generic $y$ containing $p$, and flip every bit outside $\operatorname{dom}(p)$ to obtain $y'$. This is the usual Cohen automorphism fixing $p$; hence $y'$ is also generic containing $p$ and $V^\dagger[y']=V^\dagger[y]$. The formal name $\dot X$ is unchanged. In the common model the evaluated iteration conditions $\dot q[y]$ and $\dot q[y']$ have the identical previously decided support and stem sequence. They are compatible, by taking the same stems and intersecting the club names at each coordinate, forming a common strengthening coordinatewise. A generic iteration containing that strengthening must satisfy the two asserted almost-inclusions using $y$ and $y'$. In the first case $X$ is almost included in both $y$ and $y'$; in the second case $X$ is almost included in both complements. But $y\cap y'$ and $(\kappa\setminus y)\cap(\kappa\setminus y')$ are each contained in $\operatorname{dom}(p)$, a bounded set. This contradicts the forced unboundedness of $X$.

Every unbounded $X$ is thus split by an original Cohen subset. Consequently $\mathcal S=\{y_\gamma:\gamma<\kappa^+\}$ is a splitting family. Here $S$ splits $X\in[\kappa]^\kappa$ if both $S\cap X$ and $X\setminus S$ have size $\kappa$, equivalently are unbounded.

The original proof's strongly-unfoldable-cardinal preservation at its end is used to obtain the lower bound on the splitting number. The splitting upper bound in Claim 16 and the bounding lower bound used only the forcing computations just reviewed. Replacing its preparation by Laver's is valid because the forcing is $<\kappa$-directed closed, and the final model therefore still has a normal measure. Our argument recovers the required splitting lower bound directly from normality. Neither equality $\mathfrak b_\kappa=\lambda$ nor $2^\kappa=\lambda$ is needed.

## 2. Normal measures and the smallest spectrum point

In the final extension let $U$ be **any** normal measure on $\kappa$. Set

$$P_U=(U/={}^{*},\supseteq^*)$$

as in the companion proof, a directed partial order after identifying subsets modulo bounded symmetric difference.

From the splitting family $\mathcal S$ of size at most $\kappa^+$, choose for each $S\in\mathcal S$ the unique side $A_S\in\{S,\kappa\setminus S\}$ which belongs to $U$. The family $\{[A_S]:S\in\mathcal S\}$ is unbounded in $P_U$. Otherwise a single $B\in U$ would be almost included in every chosen side $A_S$. But $B$ is unbounded, and some $S\in\mathcal S$ splits $B$, so neither side of that splitter almost contains $B$.

Normality makes $P_U$ $\kappa^+$-directed: every at-most-$\kappa$-sized family of sets in $U$ is almost intersected by an element of $U$, its diagonal intersection (index by $\kappa$, padding if necessary). Hence the unbounded family has size exactly $\kappa^+$ and none of the regular cardinals at most $\kappa$ is in $Sp_T(P_U)$.

Enumerate this unbounded family as $(a_\alpha:\alpha<\kappa^+)$. Recursively choose $d_\alpha\in P_U$ an upper bound for $a_\alpha$ and the previously chosen points $d_\beta$ with $\beta<\alpha$. At every step this is a family of size at most $\kappa$, so a bound exists by normality. The sequence $(d_\alpha)$ is increasing and unbounded. Every set of $\kappa^+$ indices is cofinal in the regular cardinal $\kappa^+$, so the corresponding subsequence cannot be bounded either. This is a Tukey reduction $\kappa^+\to P_U$, proving

$$\min Sp_T(P_U)=\kappa^+<\mathfrak b_\kappa.$$

Finally, take a well-founded cofinal subset $D$ of $P_U$ by scanning a fixed well-order of it and inserting a point only if it is not below a previously inserted point. Any strict decrease among inserted points would strictly decrease their ordinal selection indices, and every omitted point is below an inserted point. The subset is still $\kappa^+$-directed by cofinality, and representatives for its classes in $U$ form a $\subseteq^*$-generating set of order exactly $D$. Thus $U$ is a simple $P_D$-point in the sense of Definition 1.2. Cofinal suborders have the same Tukey type, so

$$\boxed{\min Sp_T(D)=\kappa^+<\mathfrak b_\kappa.}$$

This answers Question 6.6(1) negatively under normality as well as under the stated hypothesis. Together with the companion count-and-collapse argument for Questions 6.5 and 6.6(2)–(3), all three equalities in Question 6.6 have countermodels relative to a supercompact cardinal, even for normal measures. The countermodels for the first equality and for the latter two equalities need not coincide.


Independent audit: the original Bağ–Fischer Theorem 14 pp. 7–9 explicitly identifies the two-step Cohen/club-Mathias forcing, the dense decided-stem conditions, Claims 15–16 (local name and flip argument), and uses strong unfoldability to obtain the splitting lower bound; the actual splitting preservation is the same forcing computation. The optional preliminary collapse ensures the original continuum hypothesis if desired. The new argument needs only bκ≥λ, not an exact final continuum, and Laver indestructibility applies to the <κ-directed closed composite forcing. In the final model normality gives bounds for families of size ≤κ, and a splitter choice family is unbounded, producing an increasing unbounded κ⁺-sequence. Thus the least regular Tukey spectrum point is κ⁺. Direct Hexagon checks for the source title/identifier and Tukey normal-measure keywords in the companion audit found no relevant work. This is an application and adaptation of the cited forcing, not a new splitting-number construction or priority guarantee. See [companion result](NormalMeasureDifferentCharacters.md).
