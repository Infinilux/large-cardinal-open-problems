# A strong-limit first gap in the spectrum of uniform ultrafilters

**Status:** affirmative relative-consistency answer, from ZFC alone, to Usuba's Question 4.7.

**Source.** Toshimichi Usuba, *A note on uniform ultrafilters in a choiceless context*, [arXiv:2401.04871v1, Question 4.7, PDF p. 7](https://arxiv.org/pdf/2401.04871v1#page=7); also published in RIMS Kôkyûroku 2290 (2024), 107–116, [Question 4.7, PDF p. 7](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/2290-08.pdf#page=7). Let U be the class of infinite initial cardinals carrying a uniform ultrafilter, where an ultrafilter is uniform if all its members have cardinality that initial cardinal. Usuba already proves that aleph_omega can be the least cardinal omitted from U, but his construction makes it not strong limit. He asks whether it can be strong limit while still being the least omitted cardinal. In this question his exact ZF definition of strong limit is:

    For every ordinal alpha<kappa there is no surjection P(alpha) -> kappa.

We prove that, over a ground satisfying ZFC+V=L, a cardinal-preserving symmetric extension satisfies this strong-limit condition at aleph_omega, carries a uniform ultrafilter on every aleph_n for n<omega, and has no uniform ultrafilter on aleph_omega. In fact P(aleph_n) is well-orderable and contains at most aleph_{n+1} elements in the extension. No large-cardinal consistency assumption is used: any model of ZFC has a constructible inner model of ZFC.

## 1. The forcing and its full extension

Work in V=L. Put kappa_n=aleph_n for n<omega and kappa=aleph_omega, as computed in V. GCH holds in V. For every n let

    Q_n = Fn(kappa_n,2,<kappa_n),

the partial functions from kappa_n into {0,1} of cardinality less than kappa_n, ordered by reverse inclusion. For n=0 these are the finite conditions of the ordinary Cohen forcing. Use the full support product, formed in V,

    P = product_{n<omega} Q_n.

For n<omega let P_<n=product_{m<n} Q_m and P_>=n=product_{m>=n} Q_m. The empty product P_<0 is trivial. Write G for a V-generic filter on P, and G_n for its projection to P_<n. Thus V[G_n] is a ZFC forcing extension of V and V[G_0]=V. We first check that the full forcing V[G] has the cardinal structure required below.

**Finite factors preserve all cardinals and cofinalities.** In V each Q_n has size kappa_n by GCH, and is <kappa_n-closed (that is, every descending chain of length strictly less than kappa_n has a lower bound). Hence P_<n has size at most kappa_{n-1} when n>0. It has the kappa_n-chain condition. Easton's lemma applied to P_<n and the ground Q_n shows that in V[G_n] the latter is <kappa_n-distributive, so adds no sequences of ordinals of length less than kappa_n. Also, its ground size kappa_n bounds its size in V[G_n]. Inductively the finite stages preserve all cardinals and cofinalities: at stage n, the distributivity preserves cardinals and cofinalities <=kappa_n and the kappa_n^+-chain condition preserves those >=kappa_n^+.

**Every smaller power set stabilizes.** In V the full tail P_>=n+1 is <kappa_{n+1}-closed by coordinatewise union. P_<n+1 has size kappa_n, hence has the kappa_{n+1}-chain condition. By Easton's lemma again the tail, over V[G_{n+1}], is <kappa_{n+1}-distributive. Consequently, for every alpha<kappa_{n+1},

    P(alpha)^{V[G]} = P(alpha)^{V[G_{n+1}]}.

The same argument preserves all cardinals and cofinalities <=kappa_{n+1} from V. Varying n, every kappa_n retains its cardinality and regularity, and kappa itself remains the cardinal aleph_omega of cofinality omega. The latter follows because the original increasing sequence (kappa_n:n<omega) remains cofinal, and any collapse of kappa to a smaller cardinal would collapse some kappa_n.

For completeness, the forcing preserves all higher cardinals and cofinalities too. Each condition can be coded by a subset of omega times kappa times 2, so by GCH the poset has size at most 2^kappa=kappa^+. Thus P has the kappa^{++}-chain condition and preserves all cardinals and cofinalities at least kappa^{++}. The only remaining regular cardinal to check is the old kappa^+. If its cofinality were reduced, the new cofinality would be a regular cardinal strictly below the ordinal (kappa^+)^V. Any ordinal in [kappa,(kappa^+)^V) already has a V-bijection with kappa; as kappa is still singular of cofinality omega, that reduced regular cofinality must be strictly less than kappa. Choose n with kappa_{n+1} larger than that cofinality. The hypothetical cofinal sequence into (kappa^+)^V would belong to V[G_{n+1}] by the stated tail distributivity, contradicting preservation of regularity by the finite stage. Therefore the old kappa^+ remains regular, hence a cardinal. Preservation of regular cofinalities as just proved is sufficient for all cofinalities, by taking and composing ground cofinal maps.

Here Easton's lemma is the same standard result explicitly stated in Usuba's source Lemma 4.1, PDF p. 6. We use the formulation that a rho-c.c. forcing followed by a ground <rho-closed forcing makes the latter <rho-distributive.

## 2. The symmetric extension

For a sequence A=(A_m:m<omega) in V with each A_m subset kappa_m, let pi_A be the automorphism of P that keeps all domains fixed and flips the values of p(m) precisely on A_m intersect dom(p(m)). Let the group Gcal consist of all these bit-flip automorphisms, and define

    fix(n) = {pi_A : A_m is empty for every m<n}.

The normal filter of subgroups is generated by the fix(n), n<omega. Normality follows since the bit-flip group is abelian and fix(n+1) is a subgroup of fix(n). Let N be the symmetric model obtained from the hereditarily symmetric names of this system evaluated by G. By the standard symmetric extension theorem,

    V subset N subset V[G],

N is transitive, contains all ordinals, and satisfies ZF. Moreover V[G_n] is a submodel of N for every n: names that depend only on the first n factors can be lifted to full-product names with trivial tail, are fixed by fix(n), and their constituent names have the same property. This is the same support construction used in the source Usuba §4, with the different product of posets specified in Section 1 above.

In particular the cardinals and cofinalities of interest in N agree with V (and indeed all ordinal cardinals and cofinalities agree): every old bijection and every old cofinal map belongs to N, whereas no new collapse or smaller cofinality occurs even in V[G]. Thus we may refer to the kappa_n as N's aleph_n and to kappa as N's aleph_omega.

For each n, define the generic subset

    X_n = {xi<kappa_n : some p in G has p(n)(xi)=1}.

The canonical name for X_n is supported by the first n+1 factors, so X_n belongs to N. Totality of the generic bit function on kappa_n follows from the density of conditions deciding each coordinate.

## 3. Strong-limit property and the smaller uniform ultrafilters

Fix an ordinal alpha<kappa and n with alpha<=kappa_n. By Section 1 and the inclusions of Section 2,

    P(alpha)^N = P(alpha)^{V[G]} = P(alpha)^{V[G_{n+1}]}.

The finite forcing P_<n+1 has size kappa_n. Its nice names for subsets of alpha are coded by subsets of alpha times this poset. In V=L their number is at most 2^{kappa_n}=kappa_{n+1}. Consequently in V[G_{n+1}] the power set P(alpha) is well-orderable of cardinality at most kappa_{n+1}. This well-order and an injection into kappa_{n+1}, after restricting an enumeration to its first occurrences if necessary, belong to V[G_{n+1}] and hence N. Since kappa_{n+1}<kappa with both cardinals preserved, there is no surjection from P(alpha)^N onto kappa even in the full ZFC extension. This is the exact strong-limit assertion in Usuba's question.

For each n, in V[G_{n+1}] choose any uniform ultrafilter U_n over kappa_n, using Choice inside that finite-stage model. Since this model and N have exactly the same subsets of kappa_n, and the ultrafilter and all its elements belong to N, U_n remains an ultrafilter in N. Its uniformity also holds there, since each member has a bijection with kappa_n in V[G_{n+1}], hence in N. This proves

    kappa_n belongs to U^N for all n<omega.

No single sequence (U_n:n<omega) in N is asserted by these separate existence statements.

## 4. A finite-support ultrafilter would have an old regular decomposition

Assume towards a contradiction that N contains a uniform ultrafilter W over kappa. Choose a hereditarily symmetric P-name W-dot for W and n<omega with fix(n) subset sym(W-dot).

The restriction

    W_0 = W intersect P(kappa)^{V[G_n]}

is a set in V[G_n], not merely a class defined in the final extension. Here are the details. Regard a P_<n-name sigma as a P-name by adding the trivial tail to each condition, so every pi in fix(n) fixes sigma. For any p in P,

    if p forces sigma in W-dot, then p|n forces sigma in W-dot,

where p|n has all coordinates >=n trivial. If this failed, choose q<=p|n forcing its negation. At each coordinate m>=n flip exactly the values on dom(p(m)) intersect dom(q(m)) where the two conditions disagree. This gives a ground automorphism pi in fix(n) with pi(q) compatible with p, while pi fixes sigma and W-dot. The ordinary forcing automorphism lemma gives a contradiction. The same argument applies to negative membership statements.

Take the ground set of all nice P_<n-names sigma for subsets of kappa. Using the ordinary P-forcing relation in V, form the P_<n-name consisting of pairs (sigma,r), where r in P_<n and the condition r with trivial tail forces sigma in W-dot. Its evaluation in V[G_n] is exactly W_0. To see this, the ordinary forcing truth lemma applied to the atomic membership statement in V[G] says that any sigma[G_n] in W is forced to belong by some p in G; by the preceding homogeneity property its initial restriction r suffices and belongs to G_n. The converse follows directly from the forcing relation. This proves the claim. This argument concerns ordinary atomic membership, not a claim that the full model V[G] views W as an ultrafilter on its whole power set.

Because V[G_n] is a submodel of N, W_0 is a uniform ultrafilter on kappa in the ZFC model V[G_n]. In detail, for every subset of kappa in that model, W decides it or its complement, and W_0 inherits the filter properties. A member of W_0 of cardinality less than kappa in V[G_n] would have the same small-cardinality witness in N, contrary to the uniformity of W there.

Fix an integer m>n, so kappa_m is a regular uncountable cardinal below kappa in V[G_n]. There is a function

    f:kappa -> kappa_m in V[G_n]

such that f_*(W_0) is uniform in V[G_n].

For this inference we use precisely the nonregular-ultrafilter theorem invoked in the source's own consistency-strength discussion: Hans-Dieter Donder, *Regularity of ultrafilters and the core model*, Israel J. Math. 63 (1988), 289–322. Usuba states it in Theorem 6.2 and derives, in ZFC, Proposition 6.5 (PDF p. 9): if a cardinal lambda carries a mu-indecomposable uniform ultrafilter for some smaller cardinal mu, then there is an inner model with a measurable cardinal. Here lambda=kappa, mu=kappa_m. The ZFC model V[G_n] has no inner model with a measurable cardinal. Indeed, V=L, and its finite Cohen-product forcing is weakly homogeneous by the same bit-flip argument (on the first n coordinates). Such forcing adds no ordinal-definable subsets of ordinals: an ordinal-defined set has each membership statement decided by the maximum condition, since otherwise two contrary conditions can be made compatible by an automorphism. In particular it cannot add 0#, the canonical ordinal-definable real if it exists. The constructible universe L has no 0#, and the existence of an inner model with a measurable cardinal implies existence of 0# by the standard Scott/Silver theorem. Therefore Donder's conclusion is impossible in V[G_n]. Applied to W_0 it shows that W_0 is kappa_m-decomposable, giving f as claimed.

Equivalently one may directly use Donder's (omega,kappa_m)-regularity conclusion. If (B_xi:xi<kappa_m) is a family in W_0 every infinite subfamily of which has empty intersection, define

    f(x) = sup{xi+1 : x belongs to B_xi}

for x<kappa. The set in braces is finite, so f(x)<kappa_m. For each beta<kappa_m, B_beta is contained in {x:f(x)>beta}, which is consequently in W_0. Regularity of kappa_m then ensures that the pushforward ultrafilter is uniform. This is the explicit decomposition underlying Proposition 6.5.

## 5. An unused coordinate makes this decomposition impossible

In N define the pushforward of W along this old f by

    D = {A subset kappa_m : f^(-1)[A] belongs to W}.

All parameters are in N, so D is a set in N and is an ultrafilter there. It is uniform in N. Indeed for each beta<kappa_m, the set f^(-1)[beta] belongs to V[G_n] and is not in W_0 by the uniformity of f_*(W_0); thus it is not in W. Every subset A of kappa_m of cardinality less than kappa_m in N is bounded there, because kappa_m is regular there. Choosing a bound beta gives f^(-1)[A] subset f^(-1)[beta] and hence A notin D.

The function f has a canonical name supported by the first n coordinates (it is in V[G_n]). Thus both W-dot and a chosen name for f are fixed by every bit-flip supported on coordinate m>n.

Consider X_m in N, the generic subset of kappa_m supplied by the m-th Cohen factor. Since D is an ultrafilter, exactly one of X_m and its complement belongs to D; equivalently exactly one of their inverse images under f belongs to W. We give the argument for X_m, the other case being identical with all bits interchanged. By the ordinary truth lemma choose p in G such that

    p forces f^(-1)[X_m] belongs to W-dot.

Let pi be the ground automorphism flipping the m-th coordinate at every xi outside dom(p(m)), with all other coordinates untouched. It belongs to fix(n), fixes p, and fixes the names for W and f. The ordinary automorphism lemma therefore also yields

    p forces f^(-1)[pi(X_m-dot)] belongs to W-dot.

Since p is in the actual generic G, both corresponding membership statements hold in V[G], and thus hold in N for the interpreted subsets. The interpretation of pi(X_m-dot) belongs to N, since automorphisms preserve hereditarily symmetric names (and concretely the name has support in the first m+1 coordinates). By construction the two subsets of kappa_m are disjoint outside dom(p(m)):

    X_m intersect (pi(X_m-dot))^G subset dom(p(m)).

Consequently, since both subsets belong to D, their intersection belongs to D and upward closure implies dom(p(m)) belongs to D. But dom(p(m)) is a ground set of cardinality less than the regular kappa_m, hence bounded in kappa_m and not in the uniform ultrafilter D. This is a contradiction. In the complement case the same automorphism sends the complement name to the complement of the flipped name, and the same intersection bound applies.

This rules out every uniform W over kappa in N, proving

    kappa does not belong to U^N.

Together with Section 3, kappa=aleph_omega is strong limit and the least infinite cardinal with no uniform ultrafilter. This affirmatively resolves Question 4.7 at the consistency strength of ZFC alone.

## 6. Relation to the original construction and prior work

The essential modification is to add the m-th generic subset only to aleph_m, rather than to aleph_omega as in Usuba's Theorem 1.4. This keeps the power sets of bounded cardinals small and stable. A hypothetical uniform ultrafilter on aleph_omega may then ignore each bounded Cohen subset directly. The new ingredient is to restrict its finite-support name to a genuine ZFC stage, use the absence of an inner measurable to obtain an old decomposition onto the cardinal of a still-unused coordinate, and only then apply the bit-flip contradiction there. Both the bit-flip method and finite-stage restriction argument are explicitly credited to the source's Lemmas 3.3, 3.8 and §4, as is its use of Donder's theorem (Theorem 6.2/Proposition 6.5).

The result does not answer Usuba's separate Question 5.2 about aleph_omega being the unique omitted cardinal. Indeed the present model has no inner model with a measurable (even the full forcing is homogeneous, so no 0# is added from L), and the source's Theorem 1.7 implies that once a cardinal has no uniform ultrafilter, no greater cardinal can carry one in such a model.

We checked Eilon Bilinsky and Moti Gitik, *On ultrafilters in ZF models and indecomposable ultrafilters*, Arch. Math. Logic 65 (2026), 99–108, DOI [10.1007/s00153-025-00983-4](https://doi.org/10.1007/s00153-025-00983-4), [arXiv:2403.09329](https://arxiv.org/pdf/2403.09329). That work answers the Hayut–Karagila question about a gap followed by a nonmeasurable cardinal and establishes optimality of Usuba's measurable lower bound for a gap followed by a larger uniform cardinal. It does not treat the strong-limit first gap in Q4.7. A targeted current literature search of Q4.7 and the strong-limit formulation found no matching published resolution. This is a bounded prior-art check, not a claim of worldwide priority.

## Independent audit

An independent mathematical reviewer checked the exact arXiv v1 and RIMS source question and definition, Easton's lemma and cardinal preservation at finite and limit stages, atomic support-restriction argument, Donder's theorem as recorded in source Proposition 6.5, old decomposition and uniformity after pushforward, and the final coordinate flip. No mathematical gaps were found. Direct Hexagon queries for arXiv 2401.04871, strong limit uniform ultrafilter, least cardinal not in U, aleph omega strong limit uniform ultrafilter, Question 4.7 Usuba and shortened title fragments returned no matching records. This is a bounded novelty check. The proof is a complete candidate relative consistency answer, not a Lean verification or peer review.

## Further extension

[AllLimitCardinals.md](paper/AllLimitCardinals.md) extends the strong-limit first gap to every uncountable limit cardinal of L, using an Easton support product instead of the countable full-support product. This is a strengthening of Q4.7, not an additional original-question count. [Main commit f1919bb](https://github.com/Infinilux/xiaoti-kuangzuo/commit/f1919bb473bc8e7002aab5f1bfb9f7d68c3e8eed).
