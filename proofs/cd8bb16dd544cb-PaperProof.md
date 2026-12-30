# A measurable `aleph_(omega+1)` in hereditary definability from all subsets of `aleph_omega`

**Question.** Poveda--Thei, *Combinatorics in Higher Solovay Models*, arXiv:2509.18991v4 (3 June 2026), Question 5, p. 22, first clause. They ask whether an ambient ZFC model can have `HOD_(P(aleph_omega))` satisfy that `aleph_(omega+1)` is measurable. Their second clause replaces relative HOD by the minimal model `L(P(aleph_omega))`. The latter is not answered here.

**Theorem.** Suppose `V` is a model of ZFC+GCH in which `kappa<lambda`, `kappa` is `2^lambda`-supercompact, and `lambda` is the least measurable cardinal above `kappa`. There is a set-forcing extension `W'` of `V` satisfying ZFC such that, writing `kappa=aleph_omega` and `lambda=aleph_(omega+1)` as computed in `W'`,

    HOD_(P(kappa))^(W') |= "lambda is measurable".

The two alephs in this assertion have the same values in the ambient model and in its indicated inner model. In fact there is a normal measure on `lambda` in the inner model. The hypothesis is an explicit relative consistency upper bound, not an optimal-strength assertion. One supercompact with a measurable above it and GCH is more than enough.

Throughout, for a transitive model `B`, its relative class `HOD_(P(kappa))^B` consists of sets hereditarily definable in `B` using ordinals and finitely many elements of `P(kappa)^B`. One can also allow the whole set `P(kappa)^B` as a parameter: it is ordinal definable in `B`. This is the relative HOD model containing all subsets of `kappa`, not HOD computed individually from just one fixed subset.

## 1. The old symmetric construction

We use the Apter--Magidor construction [AM95], as described also in [A06, pp. 62--64]. The input is the `2^lambda`-supercompactness of `kappa` with a least measurable `lambda` above it (the latter hypothesis is explicitly the situation used in [A06, p. 62]). Fix a normal ground-model measure `U` on `lambda`. There are a set forcing `P in V`, a generic `G` over `V`, and a symmetric model

    V subseteq N subseteq V[G]

such that:

* `N |= ZF + DC_(aleph_omega)`;
* in `N`, `kappa=aleph_omega` and `lambda=kappa^+=aleph_(omega+1)`;
* the following set, computed in `N`, is a normal measure on `lambda`:

      U_N = { A in P(lambda)^N : exists B in U (B subseteq A) }.

See [A06, p. 64, immediately before Lemma 2.2], which states these properties as consequences of [AM95, Lemmas 1--7]. We use no claim that the entire forcing extension `V[G]` has the same `lambda` or the same subsets of `kappa` as `N`. It need not.

The published abstract of [AM95] expresses the choice conclusion as `DC_(aleph_n)` for each finite `n`. This implies `DC_kappa` in `N`: dependent choice at all smaller cardinals implies dependent choice at the singular cardinal `kappa` (Jech [J73, Theorem 8.1(d)]). Concretely, choose a cofinal sequence of infinite cardinals `kappa_n` in `kappa`. DC at each `kappa_n` extends any partial branch by a block of that length, and DC at omega assembles an increasing sequence of these blocks. Their union provides a branch of length `kappa`. Thus we have precisely the choice principle needed below, not DC at `lambda`.

Also, `lambda` is regular in `N`. Indeed, the nonprincipal `lambda`-complete ultrafilter `U_N` contains the complements of all bounded sets; if a sequence of length less than `lambda` were cofinal in `lambda`, the corresponding bounded initial segments would cover `lambda`, contradicting completeness. The claims about cardinal and cofinality preservation at and above `lambda` in [A06, Lemma 2.3] give this as well.

## 2. Restoring AC without changing P(kappa)

Use the standard small-violation-of-choice principle SVC for symmetric models of ZFC. In particular, there exists in `N` a nonempty set `X` such that for every set `Y in N` there are an ordinal `alpha` and an `N`-surjection from `X x alpha` onto `Y`. This is Blass's theorem [B79], also stated as Theorem 3 and its following paragraph in [Usu20]. [A06, Theorems 1 and 2, and the construction pp. 62--64] explicitly describe the Apter--Magidor model as a symmetric submodel. The explicit construction on p. 63 also presents `N` as a ramified symmetric model generated over `V` by the bounded-rank truncated sequences. We only need SVC, not an explicit choice of the SVC seed.

In `N`, let `Q` be the poset of sequences `s:alpha -> X` of arbitrary ordinal length `alpha<lambda`, ordered by end-extension (larger sequences stronger). It is `<lambda`-closed in `N`: the union of a decreasing chain in `N` of length less than `lambda` is a function with ordinal domain still below `lambda`, by regularity. Since `N` has `DC_kappa` and `lambda=kappa^+`, `Q` adds no functions from an ordinal less than `lambda` to the ordinals. Here is the argument in ZF. Given a condition, a name for such a function of domain `eta<lambda`, and the dense open sets deciding each value, enumerate those dense sets by the well-ordered cardinal `|eta| <= kappa`, and use `DC_(|eta|)` to choose a successively stronger condition meeting each dense set in that enumeration. All unions at limit stages are conditions because the lengths stay below `lambda`. Taking the union at the end gives a single condition deciding the entire function as a ground-model function. For finite domains ordinary finite induction suffices. Thus the intersection of every `<lambda` sequence of dense open subsets of `Q` is dense. This reasoning is internal to `N`; it does not assume that `N`'s poset is closed as computed in `V[G]`.

Choose `F subseteq Q` generic over the entire ZFC extension `V[G]`, so in particular over `N`. We use the same letter for the union of the filter, a map `lambda -> X`; the filter and map recover each other. Density of extending the length, and density of placing any fixed element of `X` somewhere in a sequence, show that it is surjective. Consequently every set belonging to `N` becomes well-orderable in `N[F]`: compose the surjection from the ordinal `lambda` onto `X` with an SVC witness, and well-order the product of two ordinals using choice-free ordinal arithmetic. Every set in `N[F]` is itself well-orderable too. Given a set name from `N`, its set of immediate subnames is in `N` and is now well-orderable; evaluation by the generic and restricting to subnames having a condition in the generic gives a surjection onto the interpreted set. Thus

    W := N[F] |= ZFC.

Moreover, because `Q` adds no ordinal sequences of length less than `lambda`, it preserves every cardinal and cofinality at or below `lambda` and adds no subsets of `kappa`. In particular,

    (aleph_omega)^W = kappa,
    (aleph_(omega+1))^W = lambda,
    P(kappa)^W = P(kappa)^N.

The poset `Q` has isomorphic cones below suitable extensions of any two conditions. Indeed, given `s,t`, extend the shorter (using a fixed member of `X` for padding) to make them the same ordinal length `alpha`. The map from extensions of the first to extensions of the second which replaces just the length-`alpha` prefix and keeps the common remaining tail is an order isomorphism. Its inverse is the opposite prefix replacement. Thus `Q` is cone homogeneous over `N`. The important consequence will be that ordinal-and-old-parameter definitions in the final product extension cannot pick out new hereditary objects.

## 3. Make the old normal measure OD using high, homogeneous coding

A priori `U`, although in `N` and `W`, might not be ordinal definable in `W`. We address this without coding into any subsets of `kappa` and without asking the initial large cardinals to survive an extra forcing.

The fixed poset `Q` belongs to the full ZFC extension `V[G]` since `Q in N subseteq V[G]`; fix a `P`-name for this particular poset (replacing it, if necessary, by a name forced to be a poset below the appropriate condition; one can start with the corresponding restriction of `P`). Let

    P' = P * dot Q in V.

This is a set forcing, and `V[G][F]` is a `P'`-extension of `V`. Notice `W` is an intermediate ZFC model with `V subseteq W subseteq V[G][F]`.

In `V`, choose an ordinal code `c subseteq mu` for the transitive closure of `{U}` with its membership relation and a distinguished element for `U`. More explicitly, choose a bijection from some ordinal `nu` onto the transitive closure of `{U}`, encode the well-founded extensional membership relation using an ordinal pairing of `nu` into some cardinal `mu`, and use a distinguished ordinal `u<nu` for `U`. The ordinals `mu,nu,u` are allowed in later definitions. Recovering `c` suffices to recover `U` by Mostowski collapse. The coding is entirely in the ZFC ground `V`, not a choice of an enumeration of any new measure in `N`.

Pick a regular cardinal `theta` of `V` strictly greater than `lambda`, `mu`, and `|P'|^V`. At the successive regular coding points

    rho_i = theta^(+(3*i+1))    (i<mu),

where the superscript denotes iterated cardinal successor and the displayed index is ordinal arithmetic, prescribe

    2^(rho_i) = rho_i^++    if i in c,
    2^(rho_i) = rho_i^+     if i notin c.

Start from GCH in `V`, and use the standard set-sized Easton-support product `R` of Cohen forcings for the non-GCH bits above `theta`: equivalently the Easton function at all regular cardinals in this bounded interval takes the ordinary successor value away from bits in `c` and the double-successor value at each `rho_i` with `i in c`. The function is nondecreasing and its value at each regular `rho` has cofinality greater than `rho`: successive chosen coding points are separated by at least two successor steps. At the immediately following successor of a double-value point the ordinary successor value equals the preceding prescribed value, so there is no monotonicity violation. The bounded set version of Easton's theorem [E70] gives a forcing preserving all cardinals and cofinalities of `V` and realizing the displayed pattern. Concretely one may include factors with the ordinary successor value as well; nothing below `theta` is forced. The poset is `<theta`-closed in `V`, because the union of `<theta` compatible descending conditions is a condition at every active regular coordinate, and the union of fewer than `theta` many supports remains Easton at all relevant regular cardinals. It is weakly homogeneous: coordinatewise flips of the Cohen bits on the overlaps of two conditions carry one condition to one compatible with the other, and preserve Easton supports. All these witnessing flips are elements of `V`. In particular the same forcing `R`, as a fixed set and order, is weakly homogeneous inside `N` even though its internal closure in `N` need not be considered.

Let `H` be `R`-generic over `V[G][F]`. Since `P'` and `R` are independent factors belonging to `V`,

    V[G][F][H] = V[H][G][F]

is their product extension. By Easton's lemma (the product of `theta`-c.c. forcing and `<theta`-closed forcing makes the latter `<theta`-distributive), `R` is `<theta`-distributive over the full ZFC extension `V[G][F]`, since `|P'|^V<theta`. It follows that `R` is also `<theta`-distributive over `W=N[F]`. Indeed any sequence in `W` of fewer than `theta` dense open subsets of the fixed poset `R` is such a sequence in `V[G][F]`; denseness of its intersection there is absolute to `W`, as denseness quantifies only over elements of the same set `R`. The intersection exists already in `W`. This explicitly avoids assuming that the ground definition of `R` is still closed after the earlier generics.

Set

    W' = W[H] = N[F][H].

This is a model of ZFC. Since it is an intermediate ZFC model between `V` and its set-forcing extension `V[G][F][H]`, the ordinary intermediate model theorem shows that `W'` is itself a set-forcing extension of `V`. It has the same subsets of `kappa` and the same cardinals at or below `lambda` as `W`, hence the same as `N`, and lies between `V[H]` and `V[H][G][F]`. The upper model is obtained from `V[H]` via the ground forcing `P'`, still of size less than `theta`. Such forcing cannot change high cardinals or the values of the continuum function on cardinals at least `theta`: the cardinals are preserved by its `theta`-c.c., and each subset of a high cardinal `rho` has a name coded by a subset of `rho x P'`; there are at most `2^rho` such names in `V[H]`. Thus the continuum pattern at every `rho_i` agrees in the lower and upper ZFC models `V[H]` and `V[H][G][F]`, and therefore agrees in their intermediate ZFC model `W'` as well (both the relevant cardinals and the upper/lower cardinal bounds for the powersets agree). The sequence of coding cardinals is recovered in `W'` from the ordinal parameters `theta,mu` by the iterated-successor definition; high cardinals were preserved. Consequently `W'` defines the set `c` just from ordinals by reading this pattern, and defines `U` from `c` and the remaining ordinal parameters by the collapse of its coded membership relation. In fact `U in HOD^(W')`: the entire labelled membership relation has been coded above. Each object in its transitive closure is the collapse image of an ordinal node of the code, hence individually OD. Only ordinal definability of `U` is actually used.

For clarity, no assertion is made that `R` is ordinal definable in `N`. Homogeneity in the next step works with the fixed set `R in N` as a ground parameter in the forcing relation, and does not need ordinal definability of that forcing.

## 4. Relative HOD remains inside the old symmetric model

The pair `F x H` is `N`-generic for the product `Q x R`, since `Q` and `R` are ground posets as seen from `N`, and `H` is generic over the larger `V[G][F]`. Their product over `N` is cone homogeneous: pad the `Q` sequences to equal lengths, replace their prefixes, and use the ground-map bit flips to make the `R` coordinates compatible; restrict the latter to isomorphic cones if needed. Thus no two conditions in this product can force opposite truth values for any first-order sentence with parameters from `N` (using canonical check names). The argument is the standard symmetry lemma for isomorphic forcing cones: below suitable extensions the cone isomorphisms act on names, fixing every old checked object. It follows from the forcing theorem that the top condition decides each such sentence.

Let

    M = HOD_(P(kappa))^(W').

All allowed parameters of an OD_(P(kappa)) definition in `W'` belong to `N`, since we proved `P(kappa)^(W')=P(kappa)^N`; ordinals are common. The class `M` is definable in `W'` and is a transitive ZF inner model. We prove `M subseteq N` by induction on rank. Suppose `x in M` has rank `alpha`. Its elements belong to `M`, hence by induction to `N`. Thus externally `x subseteq V_alpha^N`. Fix one defining formula with old parameters that uniquely defines `x` in `W'`. For each `y in V_alpha^N`, the sentence that `y` belongs to the unique object defined by that formula with the same parameters is decided by the top condition of the product, since all these parameters including `y` belong to `N`. Using Separation in `N` applied to the definable forcing relation of the fixed product poset, we obtain exactly the set of such `y` for which the top condition forces membership. It equals `x`. Hence `x in N`, proving the induction.

All subsets of `kappa` in `W'` belong to `M`: a subset of `kappa` may serve as its own relative parameter, and all its members are ordinals. Therefore

    P(kappa)^M = P(kappa)^N = P(kappa)^(W').

Since `W'`, `N` have the same cardinals at and below `lambda` and `M` contains the full `P(kappa)`, the ordinal values of all those cardinals agree in `M` as well. Explicitly, every ordinal `beta<lambda` has a wellordering of a subset of `kappa` of order type `beta` in `W'`. Its field and relation can be coded by a subset of `kappa` (using the canonical cardinal pairing of `kappa x kappa` into `kappa`). This code is in `M`, and order type is absolute, so `M` sees `|beta| <= kappa`. The same argument transports injections, surjections and bijections witnessing the cardinal structure at and below `kappa`. A collapse of a cardinal in the smaller model would also be a collapse in `W'`, which is impossible. In particular

    (aleph_omega)^M = kappa,    (aleph_(omega+1))^M = lambda.

## 5. The trace measure belongs to relative HOD

In the final ZFC model define

    U_M = { A subseteq lambda : A in M and exists B in U (B subseteq A) }.

This set is ordinal definable in `W'` because `U` is ordinal definable, the relative HOD class is uniformly definable from `kappa`, and `lambda` is an ordinal. Every member of `U_M` is in `M`; all members of its transitive closure are therefore hereditarily OD using allowed parameters. Since `U_M` itself is OD, `U_M in M`. This is the membership point that a mere downward restriction to a smaller model would not automatically provide.

As `M subseteq N` and we know the exact formula for the Apter--Magidor measure, we have externally

    U_M = U_N intersect P(lambda)^M.

Hence `U_M` is a nonprincipal ultrafilter on `lambda` as computed in `M`: for every subset of `lambda` in `M`, its complement also belongs to `M`, and exactly one lies in the normal measure `U_N`. Upward closure and finite intersections are immediate. It is `lambda`-complete in `M`: a sequence in `M` of length less than `lambda` of its members is also a sequence in `N`, where its intersection is in `U_N`; the intersection belongs to `M` by its ZF axioms and transitivity, and so is in `U_M`. The same reasoning with length-`lambda` sequences and diagonal intersections proves normality (or use the regressive-function definition of normality in `M` and `N`). Thus `M` has a normal measure on its `aleph_(omega+1)`. QED.

## Significance and scope

* This addresses exactly the first clause of the current Question 5. Relative HOD contains *all* subsets of `aleph_omega` of our final ZFC universe, not just an individually chosen parameter. A prior measurability result for ordinary HOD, or separately for each individual parameter, does not by itself give this statement.
* The key difference from extending the supercompact extender-based Prikry forcing by interleaved collapses is the use of an old symmetric model already having the required two alephs and the normal measure. Choice is restored by a high-closure cone homogeneous forcing at precisely the available dependent-choice length. Ground ordinal coding then makes the measure trace *belong* to relative HOD without altering that model's small parameters.
* The upper bound is stated explicitly; no optimization of the large-cardinal hypothesis is asserted. Also, we do not assert that the measure belongs to `L(P(aleph_omega))`. Its ordinal definition uses the high continuum pattern in the ambient universe. The independent second clause of Question 5 is not resolved.
* We credit the original Apter--Magidor symmetric consistency construction, Blass's SVC theorem, the standard intermediate-model and forcing theorems, Easton's forcing theorem, and the earlier continuum coding technique (including [PT26, Remark 3.13 and footnote 8]). The new argument is the combination of choice restoration at `kappa^+`, preserved full `P(kappa)`, the homogeneous product containment, and the ordinal-definable trace at the first singular aleph.

## Bounded literature audit

The exact question is the first clause of the latest arXiv v4 (3 June 2026); the author's current publications page still lists that version as submitted (https://alejandropovedaruzafa.com/publications/). The earlier results cited by [PT26, Remark 3.13(2)] establish relative-HOD measurability at a general singular cardinal, not the identification with the first singular aleph. [PT26, Theorem 3.14] instead supplies a measure in the parameter-expanded constructible model `L(P(kappa),U)`. Marwan Salam Mohammd's thesis, *Contributions to the Theory of Large Cardinals Beyond Choice*, Chapter 4, Theorem 4.1.1 and Section 4.2 (https://diposit.ub.edu/server/api/core/bitstreams/22b0024a-9b18-4d69-8fda-edca4e80ff5c/content), explicitly distinguishes its ordinary-HOD result at the first singular aleph from the unresolved stronger relative-definability problem. Its obstruction to aligning extender projections with interleaved collapses is not needed here.

A bounded search of the current author's papers, arXiv/web results and MathOverflow for the precise Poveda--Thei relative-HOD measurable successor question and Apter--Magidor choice restoration did not locate the above answer. Four Hexagon index queries (`Poveda Thei`, `higher Solovay`, `HOD measurable`, `Apter Magidor`) each returned zero items; that index coverage is limited, so this is not proof of global priority. The current repository tree contained the separate higher-Solovay parameterized-partition work but no matching solution of this clause. The present manuscript is a candidate paper proof, not an assertion of absolute novelty or of external peer review.

## References

* [PT26] A. Poveda and S. Thei, *Combinatorics in Higher Solovay Models*, arXiv:2509.18991v4 (3 June 2026), Question 5 p. 22, Theorem 3.14 and Remark 3.13 on pp. 19--20. https://arxiv.org/pdf/2509.18991v4
* [AM95] A. W. Apter and M. Magidor, *Instances of dependent choice and the measurability of aleph_(omega+1)*, Ann. Pure Appl. Logic 74 (1995), 203--219. DOI 10.1016/0168-0072(94)00039-6. https://doi.org/10.1016/0168-0072(94)00039-6
* [A06] A. W. Apter, *How many normal measures can aleph_(omega+1) carry?*, Fund. Math. 191 (2006), 57--66. DOI 10.4064/fm191-1-4. In particular pp. 62--64 and Lemmas 2.2--2.3. https://www.impan.pl/shop/publication/transaction/download/product/88767
* [B79] A. Blass, *Injectivity, projectivity, and the axiom of choice*, Trans. Amer. Math. Soc. 255 (1979), 31--59 (SVC theorem; see exact formulation and attribution also in [Usu20]).
* [Usu20] T. Usuba, *Choiceless Lowenheim--Skolem property and uniform definability of grounds*, arXiv:1904.00895v4. Theorem 3 and subsequent paragraph (Blass's result), Definition 2, Theorem 10, and Theorem 17. https://arxiv.org/pdf/1904.00895v4
* [J73] T. Jech, *The Axiom of Choice*, North-Holland (1973), Theorem 8.1(d).
* [E70] W. B. Easton, *Powers of regular cardinals*, Ann. Math. Logic 1 (1970), 139--178. DOI 10.1016/0003-4843(70)90012-4.

