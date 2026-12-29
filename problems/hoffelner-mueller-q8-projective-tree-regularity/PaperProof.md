# Adjacent projective regularity for Mathias, Silver and Laver forcing over the canonical finite-Woodin mice

**Candidate complete paper proof.** This answers the three explicitly named cases in Question 8 of S. Hoffelner and S. Müller, *On a local variant of the 12th Delfino problem – the Σ-side*, arXiv:2606.13199v1, §14, p. 68. We prove them simultaneously and in fact obtain the seven regularities discussed in their §12. The construction uses the exact coding and absolute-tree theorems in Hoffelner's revised companion paper, *On a local variant of the 12th Delfino problem – the Π-side*, arXiv:2606.13210v2 (24 November 2026). It is not a claim to prove the other Delfino questions or to preserve the Σ-side paper's uniformization conclusions.

## 1. Statement

**Theorem.** Assume that the canonical $M_n$ of the papers exists, for $1\le n<\omega$. There is a cardinal-preserving set-generic extension $V^*$ of $M_n$, preserving its $n$ Woodin cardinals and satisfying CH, such that every boldface $\Sigma^1_{n+2}$ set is Mathias-, Silver- and Laver-measurable, while some lightface $\Delta^1_{n+3}$ set is not measurable for any of these three forcings. Moreover we can arrange the same adjacent-level positive/negative pattern for random, Cohen, Sacks and Miller measurability in that one extension.

Taking $n=1$ gives the affirmative answer to the three named alternatives of Question 8. We use Mathias-measurability on $[\omega]^\omega$ in the complete Ramsey sense: every basic Ellentuck neighborhood $[s,A]=\{s\cup B:B\in[A]^\omega\}$ has a homogeneous refinement, where $s\in[\omega]^{<\omega}$ and $A$ is infinite with $\max s<\min A$. The construction even produces a refinement with the same finite stem. For Silver and Laver we use the usual homogeneous-subcondition definition for their tree bodies.

## 2. The two inputs from the revised companion

Put $M=M_n$ and $\kappa=\omega_1^M$. We use the following theorems from arXiv:2606.13210v2, with the cited version essential (the older version has been superseded).

(a) Section 3, Lemma 3.1: there are an ordinal $\lambda$ and a tree $T\in M$ on $\omega\times\lambda$ representing a universal $\Sigma^1_{n+2}$ predicate $U(e,a,z)$ uniformly in **every** small $M$-generic extension, where small means a set forcing preserving $\kappa$ with a dense subset of size at most $\kappa$ in $M$. Write $T_{e,a,z}$ for its ordinal-tree section. In these extensions,
$$
U(e,a,z)\quad\Longleftrightarrow\quad [T_{e,a,z}]\ne\varnothing.
$$
The lemma invokes the tree representation of its [9, Proposition 3.5]. The current author-hosted revision renumbers it as Proposition 2.5 and Remark 2.7 of [Separating Π¹ₙ₊₂ and Σ¹ₙ₊₂ maximal almost disjoint families](https://stefanhoffelner.github.io/papers/separating-pi1nplus2-sigma1nplus2-mad-families.pdf), explicitly with ρ=(κ⁺)^M and dense size ≤κ. It claims no homogeneity of the final projected T. The well-foundedness or ill-foundedness of any given set tree of height $\omega$ in a transitive ZFC model is absolute to any larger transitive ZFC model with the same ordinals: a branch, or a rank function for the reverse-extension ordering, persists. Thus the above equivalence can be applied in the final small $M$-generic extension, while the assertion about the tree section can be decided in a smaller transitive inner model containing the tree. We do not need that smaller inner model itself be a forcing extension of $M$.

(b) Sections 4.1 and 4.3, Lemmas 4.1, 4.3 and 4.4: there is an initial extension $W$ of $M$ by a ground forcing denoted $\mathbb B$ in that paper, followed by a coding iteration of length $\le\kappa$. Its ground-based independent Suslin-tree system and decoding formula give a parameter-free $\Sigma^1_{n+3}$ predicate $\Phi_n(u)$ such that in the final extension
$$
\Phi_n(u)\quad\Longleftrightarrow\quad u\text{ was actually coded at a coding stage}.
\tag{1}
$$
The iterations use the countable-support product, computed in $M$, of Cohen subsets of $\kappa$ followed by a finite-support iteration of the stage factors. Coding stages can code *any* prescribed real in the preceding model; additional neutral factors in the revised paper are Cohen, trivial and the measure/category amoebas of §4.2. Lemma 4.3 gives complete initial-segment embeddings, cardinal preservation, CH, a dense subset of the combined forcing over $M$ of cardinality $\le\kappa$, and (for length $\kappa$)
$$
\mathbb R^{V^*}=\bigcup_{\alpha<\kappa}\mathbb R^{V_\alpha}.
\tag{2}
$$

For clarity, we will add one more neutral factor type. We verify all the conditions used by the proofs of Lemmas 4.3 and 4.4; we do not cite those lemmas unconditionally for an altered iteration. We need no separation requirements, no allowability recursion of §§5–6, and no definable wellorder of the final reals. The exact coding lemma precedes all that machinery.

## 3. The absolute inner model for a Mathias task

In $M$, choose one set $K\subseteq\operatorname{Ord}$ coding the transitive closure of $\{H_{\kappa^+}^M,T\}$, with marked entries for these two sets. Such a code is obtained using a wellordering in $M$ and coding the membership relation and designated entries as a set of ordinals. The collapse of this well-founded extensional set relation is absolute. The set $K$ is fixed once and for all, not added by any generic, and in particular contains no newly added Suslin-tree branches.

A **Mathias task** is a real $b$ coding $(e,a,s,A)$, where $a\in2^\omega$, $e\in\omega$, and $(s,A)$ is an ordinary Mathias condition. Use a fixed recursive tuple coding. For this parameter put
$$
N_b=L[K,b].
$$
Here the two sets of ordinals may equivalently be combined into one predicate by a fixed pairing. This is a transitive ZFC inner model containing $H_{\kappa^+}^M$ (with all its elements), $T$ and $b$, and has the canonical constructible wellorder from the predicates $K,b$. It is computed identically in all transitive comparison models with the same ordinals containing $K,b$.

**Lemma 3.1.** Whenever $V$ is a cardinal-preserving CH extension of $M$ and $b\in V$, $N_b$ satisfies CH and has the same $\omega_1,\omega_2$ as $V$ and $M$.

**Proof.** All ground witnesses to countability of ordinals below $\kappa$, and all ground bijections of ordinals below $\kappa^+$ with ordinals of cardinality at most $\kappa$, belong to $H_{\kappa^+}^M\subseteq N_b$. Hence $\omega_1^{N_b}\ge\kappa$ cannot be strict, because $\kappa$ is uncountable in $V$. Likewise $\omega_2^{N_b}=\kappa^+$: every ordinal below $\kappa^+$ has size at most $\kappa$ in $N_b$, and $\kappa^+$ cannot be collapsed there because it is a cardinal of $V$. If $N_b$ failed CH, it would have an injection $\kappa^+\to\mathbb R^{N_b}$, still an injection into $\mathbb R^V$, contradicting CH in $V$. $\square$

In $N_b$ choose a selective nonprincipal ultrafilter $\mathcal U_b$ containing $A$, canonically using the constructible wellorder of $N_b$. This is possible by CH. One standard construction enumerates the colorings of $[\omega]^2$ into two colors in order type $\omega_1$, constructs an almost-decreasing tower of infinite sets starting below $A$, takes infinite pseudointersections at countable limits, and uses Ramsey's theorem at successor steps. The generated filter is selective and an ultrafilter, since the colorings arising from single subsets force the decision of each subset.

Let
$$
P_b=\{(t,C):t\in[\omega]^{<\omega},\ C\in\mathcal U_b,\ \max t<\min C\}
$$
be ultrafilter Mathias forcing as computed in $N_b$. Its order is end-extension of stems using the previous reservoir, together with reduction of reservoirs. In $N_b$, choose the least reservoir $C_b\in\mathcal U_b$ with $C_b\subseteq A$ such that $q_b=(s,C_b)$ decides the sentence
$$
[T_{e,a,\dot x}]\ne\varnothing
\tag{3}
$$
in $P_b$, where $\dot x$ is the canonical name for the infinite generic set (as a characteristic real). Existence with the same stem is the classical pure-decision property of selective-ultrafilter Mathias forcing: Mathias, *Happy families*, Ann. Math. Logic 12 (1977), Proposition 2.9, p. 74; see also A. W. Miller, *Infinite combinatorics and definability*, Ann. Pure Appl. Logic 41 (1989), Lemma 2.3. All choices and the forcing relation used here are internal to the one fixed $N_b$, not to the ambient stage model. Define the new neutral factor
$$
Q_b=P_b\restriction q_b.
$$

Remark: ordinary decision with a possibly longer stem would already suffice for complete Ramsey measurability. Pure decision gives the stronger same-stem conclusion.

**Lemma 3.2.** The factor $Q_b$, as a partial order (including the distinguished condition $q_b$) and with its canonical ordinal enumeration, depends only on $K,b$, and has at most $\kappa$ conditions in the ambient CH models. It is absolutely $\sigma$-centered in any transitive model containing it, even if $\mathcal U_b$ is no longer an ultrafilter on all the ambient reals.

**Proof.** All definitions are evaluated in the absolute $N_b$. Every condition is coded by a real of $N_b$; its cardinality bound follows from Lemma 3.1 (or directly from ambient CH). Enumerate conditions in the canonical constructible wellorder of $N_b$. The pieces consisting of all conditions with a fixed stem are centered: finitely many reservoirs in the old ultrafilter have an intersection still in that same ultrafilter and in $N_b$. This is a common stronger condition. This argument concerns only finitely many old objects and therefore persists in the larger model. Restriction below $q_b$ preserves centeredness. $\square$

## 4. Adding Mathias tasks to the exact coding iteration

Use precisely the foundation and coding-stage definition of [Π-side v2, §4.1, Def. 4.2], retaining its measure/category amoeba, Cohen and trivial stage types, and add the neutral type $Q_b$ computed as above from one real parameter $b$. Invalid task codes can be interpreted as trivial stages.

We check the extension of the coding lemmas.

* For Lemma 4.3, its proof lists three hypotheses on extra factors: their order and conditions are determined by the fixed stage-parameter evaluations; conditions have ground ordinal denotations and only $\kappa$ many possible denotations per stage; the factors are ccc. Lemma 3.2 verifies the first and third. In the canonical enumeration of $Q_b$, the index set has ordinal type $<\kappa^+$ in each preceding cardinal-preserving CH model. Inductively the preceding forcing has dense subset of size at most $\kappa$ and hence is $\kappa^+$-cc. By taking a maximal antichain deciding a bound on the ordinal type, all possible indices for this particular stage's name lie below one ground ordinal $\theta_i<\kappa^+$ (regularity of $\kappa^+$ in the ground). This is exactly the index-bound argument in the proof of Lemma 4.3 for the amoeba stages. The dense suborder is still the same kind of pair: a condition in the ground Cohen product and a finite function on stages with values given by the ground denotations. The countable-support Cohen product has size $\kappa$ as computed in $M$; the remaining finite functions have at most $\kappa$ possibilities. All translations of stage parameters and restrictions in the source proof preserve this denotation because $K$ is fixed in $M$ and the definition in $L[K,b]$ is absolute. After the Cohen product the iterands are ccc, and CH and cardinals are preserved by this finite-support construction of density $\kappa$. Thus the proof of Lemma 4.3 applies, in particular giving (2) and the required size bound over $M$. There is no increase in the size of the forcing merely because the fixed set $K$ may be large: the dense order has ground ordinal condition indices, not an independent coordinate for each member of $K$.

* For Lemma 4.4, its proof localizes a putative extra code and its witness to countably many stages closed under the dependencies of their parameter names. The countable parameter names and the forcing-condition denotations at our new stages have exactly the same form as the amoeba names there, so the localization argument is unchanged. In the truncated comparison, one unused Suslin-tree branch is omitted; the source proof obtains the same values of the localized real parameters. In particular its $b$ is the same, and the fixed ordinal code $K$ still belongs to the original ground $M$. Thus the truncated iteration uses literally the same $Q_b$ and the same ordinal enumeration as the full iteration at that stage. It does not use the omitted branch to compute the factor from $b$. This is the direct replacement of the $L[T,a]$ calculation in the source proof for amoeba stages. All restricted coding factors are $\sigma$-centered or $\sigma$-linked as in that proof; the new factors are $\sigma$-centered by Lemma 3.2. Each therefore preserves the omitted Suslin tree (the product of a $\sigma$-linked poset with a ccc partial order is ccc, and its finite-support iteration has the same Suslin-tree preservation used in the source). The contradiction from an unintended code giving a branch through that omitted tree is unchanged. Genuine coding stages still yield genuine codes by Lemma 4.1. Hence (1) holds for this augmented iteration.

Neither step changes the decoding formula $\Phi_n$, which was already parameter-free. The set of ordinals $K$ is a parameter used in *defining forcing names*; it is not a parameter of the final projective formula. Also no assumption on allowed continuations or elimination of separation tests is being used: the exact coding and structural lemmas are established before the source's separate allowability rules.

By this argument every stage and the final extension satisfy the definition of small $M_n$-generic extension in §3 of the companion. Therefore its Lemma 3.1 applies to the *modified* final forcing, including all additional $Q_b$ stages. The dense subset of size $\le\kappa$ may be replaced by a forcing on an ordinal of that size in $M$, so it is genuinely small even if the original definition used a large parameter $K$.

## 5. Bookkeeping and a simultaneously nonmeasurable lightface set

For length $\kappa$, use a standard cofinal schedule, making sure that every real-coded task in every preceding stage will be executed. Here are explicit details. At stage $\alpha<\kappa$ choose a name for an enumeration of the reals of $V_\alpha$ of length $\kappa$, by CH and the forcing theorem. In $W$ fix a schedule of length $\kappa$ enumerating all pairs $(\alpha,i)$ together with one of finitely many task-type tags, each occurring unboundedly often at ordinals above $\alpha$. Such a schedule exists by partition of $\kappa$ into $\kappa$ subsets of size $\kappa$. At a scheduled task start, decode the $i$-th real of the $\alpha$-stage enumeration, if present; the possible task inputs are recursive codes for:

1. a Mathias task $(e,a,s,A)$, to be treated by $Q_b$;
2. each of the two original measure/category amoeba tasks for a real parameter, if these two extra regularities are wanted;
3. a real $x\in2^\omega$, to be assigned a color if it does not yet have one;
4. a nonempty perfect tree $S\subseteq2^{<\omega}$, to be given two branches of opposite colors.

Carry a partial two-coloring of the reals along the iteration. At every stage $\alpha<\kappa$ its domain is countable in $V_\alpha$, because only finitely many colors per preceding task were assigned and $\alpha$ is countable. At a perfect-tree task, choose distinct $x_0,x_1\in[S]^{V_\alpha}$ not in the domain already assigned. Such branches exist because $S$ is perfect in $V_\alpha$ (the finite splitting condition is absolute) and it has $\kappa$ many branches there. Assign the two colors,
$$
c(x_0)=0,\qquad c(x_1)=1.
$$
At a single-real task, choose color 0 if not already assigned. No assignment is ever changed.

Use a recursive injection $(x,i)\mapsto d_i(x)\in2^\omega$, with disjoint ranges for $i=0,1$, for example $d_i(x)=i^\frown x$. At each *new* color assignment $c(x)=i$, perform an actual coding stage for the real $d_i(x)$, and perform no other coding stages. The unused slots in the schedule are trivial stages. Each task can be given exactly two successive iteration slots: a perfect-tree task uses two genuine coding stages on the already chosen branches, a single-real task uses at most one, and a Mathias or amoeba task uses one neutral stage. The countable ordinals $2\cdot\xi$ and $2\cdot\xi+1$ for $\xi<\kappa$ give fixed slots with supremum $\kappa$; make each scheduled $\alpha$ smaller than the slot where the associated task is run. The selected reals and the color updates are names in their preceding stage model, so the standard iteration recursion in $W$ is a single set forcing, not a separate choice of forcings after obtaining a final extension. One can choose names on maximal antichains and mix them using the forcing theorem, as in the construction paragraph of [Π-side v2, §6]. No new coding type is required: $d_i(x)$ is simply the real parameter of an ordinary coding stage.

By (2), every real, every perfect-tree code, and every Mathias condition together with its pointclass parameter appears at a bounded stage. The schedule therefore colors every final real exactly once, gives two opposite-color branches to every perfect tree in the final extension, and runs every Mathias task and each requested amoeba task.

Define in the final extension
$$
B=\{x\in2^\omega:\Phi_n(d_1(x))\}.
$$
By (1) and totality of the assignments,
$$
x\in B\ \Longleftrightarrow\ \neg\Phi_n(d_0(x)).
$$
Thus $B$ has both a parameter-free $\Sigma^1_{n+3}$ and a parameter-free $\Pi^1_{n+3}$ definition, since the maps $d_i$ are recursive. No ordinal parameter $K$, definable choice of a least witness in the final model, or good wellorder is invoked in this definition. Every perfect subset of $2^\omega$ contains a point of $B$ and a point outside $B$. This gives a lightface Bernstein set.

In particular $B$ is not Mathias- or Silver-measurable: every such condition body contains a compact perfect subset of $2^\omega$ (for Mathias, fix an infinite subset of the reservoir to be present and leave another infinite subset free; for Silver the body is itself perfect). For Laver or Miller on $\omega^\omega$, transfer $B$ by a fixed recursive continuous embedding $h:\omega^\omega\to2^\omega$ (for example the block coding by gaps between successive ones). Every Laver/Miller body contains a compact perfect subset by binary splitting, whose $h$-image is again compact and perfect. Thus $h^{-1}(B)$ is lightface $\Delta^1_{n+3}$ and meets both colors in every condition body. It is therefore neither Laver- nor Miller-measurable. The same argument covers Sacks measurability. A Bernstein set in Cantor space is neither Lebesgue measurable nor has the Baire property: a measurable positive subset, or a comeager subset of a nonempty open set, contains a perfect subset; if one color were null or meager its complement would contain such a subset instead. These facts give the negative assertions without a transfinite recursion whose projective complexity would have to be proved from a wellorder.

## 6. Mathias regularity at the lower projective level

We first record explicitly the permanence needed for future extensions, so that genericity is not asserted merely for those subsets already present when a Mathias real is added.

**Lemma 6.1.** Let $N$ be a transitive ZFC model, $\mathcal U$ a selective ultrafilter of $N$, and $x$ the generic real for $P_{\mathcal U}^N$ over $N$. In any larger transitive ZFC model containing $N[x]$ and with the same ordinals, every infinite subset of $x$ is still $P_{\mathcal U}^N$-generic over $N$.

**Proof.** Mathias's hereditary genericity theorem for selective-ultrafilter Mathias forcing gives this in $N[x]$ (Mathias, *Happy families*, Corollary 2.5, p. 73; see Miller, *Infinite combinatorics and definability*, Lemma 2.4). To check permanence, for a dense open $D\subseteq P_{\mathcal U}^N$ belonging to $N$ choose a maximal antichain $E_D\subseteq D$ in $N$. It is countable in $N$, since the forcing is $\sigma$-centered there. Construct from an enumeration of $E_D$ in $N$ the Borel code for
$$
O_D=\bigcup_{(t,C)\in E_D}[t,C].
$$
In $N[x]$ every infinite subset of $x$ belongs to this Borel set by hereditary genericity. The statement that some infinite subset of $x$ fails to belong to $O_D$ is analytic (indeed existential over a real with a Borel-coded matrix, which can be represented by a tree on $\omega$). Its falsity persists to every such larger model, by the branch/rank-function criterion for analytic nonemptiness. Hence every future infinite $y\subseteq x$ meets $D$. The filter corresponding to $y$ is the set of conditions $(t,C)$ with $y\in[t,C]$; it is directed since two compatible stems are comparable and the intersection of finitely many reservoirs belongs to the old ultrafilter. Meeting all dense sets gives genericity over $N$. $\square$

Now work in $V^*$, take any boldface $\Sigma^1_{n+2}$ set $A_0\subseteq[\omega]^\omega$ and a Mathias condition $(s,A)$. Choose $e,a$ for the universal predicate representing $A_0$ on characteristic reals. The real task $b=(e,a,s,A)$ was processed. Let $x$ be the generic set added at its $Q_b$ stage; it is also $P_b$-generic over $N_b$ and belongs to $[s,C_b]$. Let
$$
Y=x\setminus s.
$$
Then $Y\subseteq A$ is infinite and $[s,Y]$ refines $[s,A]$ with exactly the original stem.

For any final $y\in[s,Y]$, $y$ is an infinite subset of $x$ and $q_b=(s,C_b)$ belongs to its generic filter. The $Q_b$ generic over the ambient stage meets every dense subset in $N_b$; hence $N_b[x]$ is a transitive forcing model inside the final extension. Lemma 6.1 ensures that the assertion for $y$ remains true even if $y$ appears only at a later stage. The condition $q_b$ decides (3) in the same direction for all these $N_b[y]$.

The actual section $T_{e,a,y}$ is in $N_b[y]$, because the full ordinal tree $T$ was included in $K$. Its branch existence or nonexistence is absolute from $N_b[y]$ to $V^*$. By the uniform tree representation of §2(a) in $V^*$, that truth value is exactly $U(e,a,y)$ in $V^*$, i.e. $y\in A_0$. Thus all $y\in[s,Y]$ are on the same side of $A_0$. This proves boldface $\Sigma^1_{n+2}$ Mathias-measurability, with same-stem refinements.

This step requires no generic absoluteness assertion about arbitrary projective formulas in $L[K,b]$, no claim that the latter is a mouse, and no hypothesis that its ultrafilter remains an ultrafilter on new subsets. The only facts transferred out of $N_b[y]$ are about an actual set tree and its rank or branch.

## 7. The Silver and Laver reductions

For a boldface projective class $\Gamma$, which is closed under continuous (indeed Borel) preimages between the relevant Polish spaces, complete Ramsey measurability of all $\Gamma$-sets gives both other asserted regularities. Here are the maps, including their parameter usage.

**Silver.** A Silver condition is a partial binary assignment $p$ on $\omega$ whose free coordinates are infinite. Enumerate them increasingly as $e:\omega\to\omega\setminus\operatorname{dom}p$. Define a continuous injection $F:2^\omega\to2^\omega$ by setting the fixed coordinates according to $p$ and $F(X)(e(j))=1$ iff $j\in X$. For a target $\Gamma$-set $A$, apply Mathias-measurability to $F^{-1}(A)\cap[\omega]^\omega$ starting with $[\varnothing,\omega]$. Obtain a homogeneous $[s,Y]$. Partition $Y=Y_0\sqcup Y_1$ into two infinite sets. Strengthen $p$ by fixing $e[s\cup Y_0]$ to one and every remaining free coordinate outside $e[s\cup Y]$ to zero, leaving $e[Y_1]$ free. Each branch preimage lies in $[s,Y]$, thanks to the fixed infinite set $Y_0$. The strengthened Silver condition is homogeneous. The map depends on a real code of $p$, permitted by boldface $\Gamma$.

**Laver.** Let $S\subseteq\omega^{<\omega}$ be a Laver tree, with stem $t_*$ and infinitely many immediate successors at every node extending the stem. At each such node $u$, enumerate the distinct permitted next entries in increasing order as $v_u(j)$, $j<\omega$. For an infinite subset $X=\{x_0<x_1<\cdots\}$ of $\omega$, map it continuously to the branch $F_S(X)\in[S]$ by beginning at the stem and at the $i$-th step choosing the next entry $v_u(x_i)$. Pulling the target $\Gamma$-set back under this continuous map yields a boldface $\Gamma$-set on $[\omega]^\omega$ (the domain is a Borel subspace of Cantor space), with the code of $S$ as an allowed parameter.

Choose a homogeneous $[s,Y]$ by Mathias-measurability. Extend the stem of $S$ by the choices indexed by the increasing enumeration of $s$. Above this new stem, allow at each node precisely the choices indexed by elements of $Y$ strictly greater than the last previously chosen index. Each such node determines its previous index sequence uniquely (the enumeration $v_u$ is injective); its allowed successor set is infinite. This defines a Laver subtree $S'$ whose body is **exactly** $F_S([s,Y])$. Indeed a branch decodes its unique increasing sequence of indices in $s\cup Y$, and each allowed increasing sequence gives a branch. Hence the entire body is homogeneous. This proves the Laver assertion, not merely existence of a Miller refinement.

Taking $\Gamma=\boldsymbol\Sigma^1_{n+2}$ completes the positive Mathias, Silver and Laver branches simultaneously.

## 8. Remaining four regularities and large-cardinal preservation

For the optional all-seven formulation, retain the source's two amoeba families at the scheduled tasks. The proof of Proposition 7.3 in [Π-side v2] only requires that a corresponding stage be run for each real parameter, the uniform tree representation, and the small-extension property. All of these were proved above for the augmented iteration; its argument does not use the separation requirements. Thus its proof applies without change to yield Lebesgue measurability and the Baire property of every boldface $\Sigma^1_{n+2}$ set. Specifically, the respective amoeba covers all null/meager Borel sets coded in $L[T,a]$, so every real outside the cover is random/Cohen generic over that inner model. Membership in a section projection of $T$ is decided by a Boolean value represented by a Borel set there. The branch/rank-function argument transfers that membership to $V^*$ and yields equality with a Borel set modulo the null/meager cover.

Every Miller tree has a Laver-like splitting system but immediate successors may be separated by nonsplitting stretches. We do not assume every Miller tree contains a Laver subtree. Rather use the usual implications $\Gamma(\mathbb L)\Rightarrow\Gamma(\mathbb M)\Rightarrow\Gamma(\mathbb S)$ for pointclasses closed under continuous preimages, credited in the source Σ-side §12 to Brendle–Löwe (or the $\Gamma(\mathbb C)\Rightarrow\Gamma(\mathbb M)$ and $\Gamma(\mathbb B)\Rightarrow\Gamma(\mathbb S)$ implications cited there). Hence all seven positive assertions follow. The common Bernstein set and its fixed Baire-space pullback already give all seven negative assertions in §5.

By the extended Lemma 4.3 of §4, $\mathbb B*\dot P_\kappa$ has a dense subset in $M_n$ of size at most $\kappa$, preserving all cardinals. All its Woodin cardinals are strictly above $\kappa$. Classical preservation of the Woodin property by forcing smaller than the Woodin cardinal applies to the isomorphic dense partial order in $M_n$: equivalently one can use the $\lambda$-strong-for-predicate characterization of a Woodin cardinal, code a name for the new predicate and its forcing relation as one ground predicate, choose the witnessing critical point above the size of the small forcing, and lift the corresponding ground strongness embeddings through the unchanged forcing. This yields preservation of each of the original $n$ Woodin cardinals. No assertion about preservation in a larger ambient universe is needed. The final $V^*$ is precisely the required set-generic extension over $M_n$. $\square$

## References and scope

- S. Hoffelner and S. Müller, *On a local variant of the 12th Delfino problem – the Σ-side*, [arXiv:2606.13199v1](https://arxiv.org/pdf/2606.13199v1#page=68), 11 June 2026. Question 8 on printed p. 68 explicitly asks about Laver, Silver and Mathias; §12, pp. 58–59, records only random, Cohen, Sacks and Miller as treated.
- S. Hoffelner, *On a local variant of the 12th Delfino problem – the Π-side*, [arXiv:2606.13210v2](https://arxiv.org/pdf/2606.13210v2), 24 November 2026. The uniform tree representation (Lemmas 3.1–3.2), exact coding (Lemmas 4.1 and 4.4), ground Cohen-product and ordinal-condition presentation (Def. 4.2 and Lemma 4.3), and the two original amoeba forcings (§4.2 and Prop. 7.3) are credited inputs. The proofs in §4 above verify why the additional factor meets the source's arguments; we do not assert that its original unmodified theorem already includes Mathias.
- A. R. D. Mathias, *Happy families*, Annals of Mathematical Logic 12 (1977), 59–111, Cor. 2.5 and Prop. 2.9 (hereditary genericity and pure decision). A. W. Miller, [*Infinite combinatorics and definability*](https://people.math.wisc.edu/~awmille1/res/infcomb.pdf), Annals of Pure and Applied Logic 41 (1989), 179–203, Lemmas 2.3–2.4 explicitly restate those results for a Ramsey ultrafilter and its Mathias forcing.
- V. Fischer, S. D. Friedman and Y. Khomskii, *Cichoń's diagram, regularity properties and $\Delta^1_3$ sets of reals*, Archive for Mathematical Logic 53 (2014), 695–729, for the regularity diagram. We use the two explicit reductions of §7 rather than assuming an unverified diagram implication.
- This proof uses the November **v2** Π-side representation and coding results as cited preprint inputs. These are not claimed to have been independently formalized or verified; our new construction is conditional on their stated theorems. It does not rely on the superseded v1 claims of Π-uniformization, nor on treating the original Σ-side's larger, $c=\omega_2$ iteration as CH. It answers the three named branches of Question 8 and covers all seven regularities identified in §12. It does not establish other prescriptions of independent regularities, nor Σ- or Π-uniformization or separation in this particular new extension.

Priority check, 29 December 2026: searches of the repository Infinilux/xiaoti-kuangzuo for “2606.13199”, “2606.13210”, “Hoffelner Müller Delfino Mathias” and “Laver Silver Mathias projective Woodin” found no existing entry. Searches of the public web/arXiv DOI and title, the authors’ listings, terms “Delfino Mathias Silver Laver”, WRS and the publicly indexed Hexagon pages found the original question, its cited background, and unrelated occurrences but no exact subsequent solution encountered. The direct live search URLs for Hexagon/WRS were unavailable through the research search interface, so the search is not exhaustive and no certified priority claim is made.


Status: AI-assisted full paper-proof candidate for the three explicitly named Q8 cases. The added-factor argument, exact-code Bernstein construction, and Mathias/Silver/Laver reductions have been internally checked against the cited primary-source statements and proof mechanisms; independent human review and Lean verification remain outstanding.
