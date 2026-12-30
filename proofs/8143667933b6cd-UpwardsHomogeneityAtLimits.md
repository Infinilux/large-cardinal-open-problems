# Successor upwards homogeneity does not prevent new sets at a finite-support limit

**Source.** Calliope Ryan-Smith, Jonathan Schilhan and Yujun Wei, *Upwards homogeneity in iterated symmetric extensions*, [arXiv:2405.08639v2](https://arxiv.org/abs/2405.08639), accepted version 4 October 2025; [Journal of Symbolic Logic, DOI 10.1017/jsl.2025.10148](https://doi.org/10.1017/jsl.2025.10148), Definition 3.1, §4.4.1 (finite-support iteration), §5 Question 5.3.

**Scope.** Question 5.3 asks for information about the limit-stage model of a finite-support iteration in which successive extensions are upwards homogeneous. It is an open-ended question, not one specific conjectured equivalence. The following gives a negative answer to a natural preservation assertion in the precise framework of the paper: even upwards homogeneity of every finite tail factorization cannot guarantee that the first limit preserves the ground-model sets of ordinals. The example can have atomless underlying forcings, nontrivial automorphism groups and proper normal subgroup filters throughout. No answer is claimed to every possible interpretation of Question 5.3, or to a version imposing the stronger, global compatibility condition of Fact 4.4 in the authors' particular Bristol construction.

## Theorem

Let \(V\models\mathrm{ZFC}\). For every infinite ordinal \(\lambda\), there is a finite-support iteration of symmetric systems of length \(\lambda\) with the following properties.

1. Each iterand has an atomless forcing, a nontrivial automorphism group and a proper normal filter of subgroups.
2. Each successor symmetric extension is equal to its immediate predecessor. Every factorization whose tail has finite length is upwards homogeneous in the sense of Definition 3.1 of the source.
3. If \(M_\alpha\) denotes the symmetric model at stage \(\alpha\leq\lambda\), then
   \[
        M_\alpha=V[c\restriction\alpha],
   \]
   where \(c\) is \(\operatorname{Fn}(\lambda,2,{<}\omega)\)-generic (finite conditions). In particular every finite \(M_n=V\), yet \(M_\omega\) contains a Cohen real over \(V\).

The same phenomenon with atomic iterands and trivial groups follows immediately by deleting the auxiliary Cohen coordinate below.

## 1. The symmetric system

Let \(A=\{1,a_0,a_1\}\) be the forcing with two incompatible atoms \(a_0,a_1\) below its top \(1\). Let \(C=\operatorname{Fn}(\omega,2,{<}\omega)\). Put \(Q=A\times C\). Thus \(Q\) is atomless: every condition has two incompatible refinements obtained by deciding a fresh coordinate of its \(C\)-part.

Let \(G\) consist of the finite bit-flips of \(C\), acting trivially on \(A\). For a finite \(d\subseteq\omega\), the flip \(\pi_d\) sends a condition \(s\in C\) to the function with the same domain and with values \(s(k)+1\bmod 2\) at \(k\in d\cap\operatorname{dom}s\), and leaves all other values unchanged. Set \(\mathcal F=\{G\}\). This is a proper normal filter of subgroups (it does not contain the trivial subgroup). The system \(\mathcal S=(Q,G,\mathcal F)\) is therefore one of the systems allowed by §2 of the source.

An important elementary property is that if \(q,r\in Q\) have compatible \(A\)-parts, a finite bit-flip sends \(q\) to a condition compatible with \(r\). Indeed flip exactly the coordinates at which their \(C\)-parts disagree on their common domain. In contrast, the group cannot move between the two incompatible atoms of \(A\).

Iterate the **constant** system \(\check{\mathcal S}\) with finite supports, as in §4.4.1 of the source. The iterands have canonical ground-model names fixed by all earlier automorphisms. There is a dense suborder of the underlying forcing at stage \(\alpha\) consisting of the finite-support product \(\prod_{\gamma<\alpha}^{\mathrm{fin}}Q\), using only check names at nontrivial coordinates. For completeness, this follows by induction: for a condition with last nontrivial coordinate \(\gamma\), strengthen the initial \(\gamma\)-condition to decide the \(Q\)-valued name at \(\gamma\), then use density of the check-product in that initial iteration. At a limit, each condition has finite support and hence belongs to a bounded initial stage. The same argument uses the symmetric forcing relation when the iteration is presented with hereditarily symmetric coordinate names, because the forced values belong to the fixed ground set \(Q\).

Write a condition in this dense product as \((b,s)\), where \(b\in\operatorname{Fn}(\alpha,2,{<}\omega)\) records every atom selected in an \(A\)-coordinate, and \(s\in\operatorname{Fn}(\alpha\times\omega,2,{<}\omega)\) records the auxiliary Cohen coordinates. Ordering is coordinatewise extension of these finite partial functions.

At every stage the iterated subgroup filter has only the full iterated group as its generating subgroup: the component filter \(\mathcal F\) has only its full group. In particular, hereditarily symmetric names are fixed by all finite-support tuples of constant bit-flips. The iterated group may also involve allowed names for flips depending on earlier coordinates. We only need two facts about the full group:
- it contains every finite-support tuple of constant bit-flips;
- it preserves the Boolean assertions that a given \(A\)-coordinate has selected \(a_i\), for \(i\in\{0,1\}\).

The second holds since the action at a given coordinate fixes its \(A\)-component and actions at earlier coordinates fix all the ground check names. This can also be verified immediately from the recursive action in §4.4.1.

Let \(c_\alpha:\alpha\to2\) be the union of the first components of the dense-product generic filter. It is the restriction of a \(\operatorname{Fn}(\lambda,2,{<}\omega)\)-generic function. The name for the subset \(\{\gamma<\alpha:c_\alpha(\gamma)=1\}\), taken in the full iteration using all conditions which force that assertion at \(\gamma\) and the subname \(\check\gamma\), is fixed by the full iterated group. Its subnames are check names. Thus it is hereditarily symmetric, and \(c_\alpha\in M_\alpha\). Using all deciding conditions ensures this conclusion also for the name-dependent automorphisms, not merely the constant flips on the dense product.

## 2. Identification of the symmetric models

We prove \(M_\alpha=V[c_\alpha]\) for every stage \(\alpha\).

The inclusion \(V[c_\alpha]\subseteq M_\alpha\) follows from \(V\subseteq M_\alpha\), transitivity and \(c_\alpha\in M_\alpha\): the ground forcing filter on \(\operatorname{Fn}(\alpha,2,{<}\omega)\) is recovered as the set of conditions contained in \(c_\alpha\), and evaluation of every ground forcing name by that filter is available in \(M_\alpha\).

For the reverse inclusion, first consider any \(X\in M_\alpha\) which is a subset of an ordinal \(\theta\). Choose an HS name \(\dot X\in V\) for it. One can compute \(X\) from \(c_\alpha\) in \(V[c_\alpha]\) by
\[
X=\{\xi<\theta:\exists(b,s)\text{ in the dense product },\
 b\subseteq c_\alpha\text{ and }(b,s)\Vdash\check\xi\in\dot X\}.
\tag{1}
\]
Here \(\Vdash\) is ordinary forcing for atomic membership, equivalently the symmetric forcing relation on this atomic statement. The definition on the right uses a ground-set relation on dense-product conditions and ordinals; no truth predicate for \(V\) is needed.

To verify (1), a true membership in the actual generic extension is forced by some dense-product condition in its generic filter, which gives the inclusion from left to right. For a false membership choose such a condition \((b_0,s_0)\) forcing nonmembership. If there were a witness \((b_1,s_1)\) for the right side, \(b_0\) and \(b_1\) would be compatible since both are contained in \(c_\alpha\). There is a finite-support tuple of constant bit-flips carrying \(s_1\) to a function compatible with \(s_0\): modify exactly the finitely many conflicting coordinates of \(\alpha\times\omega\). It fixes the \(b\)-part and \(\dot X,\check\xi\), since the subgroup filter consists of the full group. The symmetry lemma gives two compatible conditions forcing opposite statements, a contradiction.

Consequently \(M_\alpha\) and \(V[c_\alpha]\) have the same sets of ordinals. Since \(V[c_\alpha]\) is a ZFC model, this implies equality. A direct proof of this last fact uses rank induction: assuming that all sets of \(M_\alpha\) of rank below \(\beta\) belong to \(V[c_\alpha]\), a set \(x\in M_\alpha\) of rank \(\beta\) is a subset of \(V_\beta^{V[c_\alpha]}\). Pick in \(V[c_\alpha]\) an ordinal-indexed bijection onto this latter set. It lies in \(M_\alpha\); the index set of the elements of \(x\) is a set of ordinals of \(M_\alpha\), hence belongs to \(V[c_\alpha]\). Recover \(x\) in \(V[c_\alpha]\). This proves the induction.

For each \(\alpha<\lambda\), the one bit \(c(\alpha)\) is in \(V\). Therefore \(V[c_{\alpha+1}]=V[c_\alpha]\), so successive symmetric models are equal. But at \(\omega\), the bit sequence is a Cohen real: for every ground \(r:\omega\to2\), conditions whose bit part disagrees with \(r\) at some coordinate form a dense set. Thus \(c_\omega\notin V\).

## 3. Verification of upwards homogeneity, including every finite tail

We verify the local compatibility condition of Definition 3.1 rather than relying on an informal interpretation of successor preservation.

Factor the iteration at any initial stage \(\alpha\), leaving a tail of \(m<\omega\) coordinates. For \(m=0\) the claim is immediate. For \(m>0\) a dense collection of conditions can be chosen in which every \(A\)-component of the finite tail is decided: first refine to a check-product condition on the tail, then select the remaining atoms. Write the resulting condition as \((p^\circ,\dot q^\circ)\) with a constant tail \(\dot q^\circ\).

In the notation of Definition 3.1, let \((p,\dot q)\) and \((p,\dot q')\) be extensions with common first coordinate of such a condition. Strengthen \(p\) to \(p'\) which decides constant tail refinements \(t,t'\) of \(\dot q,\dot q'\) in the dense product of the \(m\) tail iterands. This is possible by density of the product and the fact that its conditions belong to a fixed ground set; the forcing theorem supplies a value after strengthening. Since both refine the atom selections in \(q^\circ\), their \(A\)-parts agree at all \(m\) coordinates. A tuple of constant finite bit-flips sends \(t\) to a condition compatible with \(t'\). The automorphism of the entire factorization with identity on the first \(\alpha\) coordinates and these flips on the tail therefore takes \((p',t)\) to a condition compatible with \((p',t')\). Since these refined the original conditions, the required compatibility holds for the original pair.

The automorphism belongs to every required filter element: the full-group filter at each component gives the full-group filter for the factored iteration. The decided-tail conditions form a dense, and hence predense, collection exactly as allowed in Definition 3.1.

In particular all adjacent factorizations are upwards homogeneous, and so are all of the finite partial factorizations relevant to Question 5.3.

## 4. What fails at the limit

Already at the \(\omega\)-stage, factor over any finite initial stage \(n\). No condition in the tail has decided every invariant bit, since the support remains finite. Extend the same condition in two ways, selecting opposite atoms at a fresh tail coordinate. Every automorphism preserves that selected bit, so the two conditions can never be rendered compatible by the iterated group. This excludes the unqualified upwards-homogeneity condition for the whole infinite tail. It identifies exactly why the dense local conditions sufficient at finite stages cannot be assembled into a single condition at the limit.

The example proves that no-new-subsets preservation at a limit does not follow merely from successor upwards homogeneity, even if every finite tail factorization enjoys the property. It is not a counterexample to stronger hypotheses such as the authors' fully global compatibility Fact 4.4 at each iterand, nor does it say what all genuinely nontrivial successive choiceless extensions look like.

## Priority and references

- Original precise definitions and open question: the source cited above, §2.1.1, Definition 3.1, §4.4.1, and §5 Q5.3.
- The underlying atomic forcing observation and homogeneous-cone arguments are elementary standard forcing facts. The contribution here is their explicit application to the limit question, including an atomless, proper-filter version. This should not be advertised as resolution of the whole open-ended question.
- Targeted searches of the original paper's accepted version, its phrase and arXiv identifier, later indexed work, WRS paper and answer indexes, the repository backlog, and public indexed Hexagon searches did not locate the same specific example offered in response to Question 5.3. These checks do not constitute a comprehensive proof of priority.

**Independent review (28 December 2026).** Checked Definition 3.1 and the finite-support recursive action in §4.4.1. The constant product system fixes atomic bit decisions, while the auxiliary finite flips make the quotient homogeneous. The full-group filter, rank induction and all finite-tail compatibility establish the claimed examples. Hexagon catalogue searches `2405.08639`, `upwards homogeneity`, and `symmetric iterations finite support limit` yielded no matching works. This is an explicitly limited counterexample for the open-ended Q5.3, not a full solution or a new nontrivial choiceless iteration. It is not counted among full independent questions.
