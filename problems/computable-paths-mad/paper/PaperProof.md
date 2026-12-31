# An effectively closed class whose computable members are maximal almost disjoint

**Candidate complete paper proof, 31 December 2026.** We answer affirmatively [Nies, Problem 2.3 of the Tianyuan Workshop, arXiv:2608.26628v2](https://arxiv.org/html/2608.26628v2#S2), and the independently printed [Question 5.3 of *Maximal Eventually Different Families of Computable Functions*, arXiv:2607.17512v1](https://arxiv.org/html/2607.17512v1#S5.SS1). These are the same question and count as one result.

**Theorem.** There exists a nonempty effectively closed class \(C\subseteq2^\omega\) such that \(C\cap\mathrm{Rec}\) is an infinite family of infinite recursive sets, every two distinct members have finite intersection, and every infinite recursive set has infinite intersection with some member. In particular, \(C\cap\mathrm{Rec}\) is maximally almost disjoint among the infinite recursive sets.

The construction uniformly relativizes to any oracle (with effectively closed and recursive interpreted relative to that oracle). There will be exactly two recursive members in each of infinitely many pairwise disjoint, effectively specified clopen regions. The nonrecursive members are not required to be almost disjoint, in accordance with the question.

## 1. A coding lemma for finite truth decisions

Fix a nonempty effectively closed class \(P\subseteq2^\omega\) with no recursive point, for example the binary diagonally nonrecursive class. Write \(P=\bigcap_s P_s\) for a computable nested sequence of nonempty clopen sets. Also fix an infinite computable prefix-closed binary tree \(T\) with no recursive path. Such a tree follows from the same class: a stage-bounded tree for a c.e. enumeration of forbidden cylinders has precisely the original paths.

We use the following tagging convention. Uniformly construct prefix-free tags \(\tau_0,\tau_1,\ldots\) of strictly increasing lengths, each a minimal exit from \(T\) (outside \(T\), with every proper prefix inside \(T\)). Given the previous lengths, find a node of \(T\) longer than all of them, and search for an extension outside \(T\). The search terminates: otherwise the initial node followed by an infinite string of zeros would provide a recursive path. Use the first prefix of this extension outside \(T\). Distinct minimal exits are incomparable, and increasing lengths make the set of selected tags decidable.

For any uniformly effectively closed sequence of classes \(U_i\subseteq 2^\omega\), the set
\[
[T]\ \cup\ \bigcup_i \tau_i{}^\smallfrown U_i
\tag{1}
\]
is effectively closed. Indeed, enumerate every cylinder of a minimal exit not on the selected list, and inside a selected tag enumerate its prescribed forbidden cylinders. Every path either remains on \(T\) or has a unique first exit. The contribution \([T]\) contains no recursive points, so the recursive members of (1) occur exactly in the specified tagged classes.

**Lemma 1.** Uniformly in the index of a partial computable function \(M:\omega\rightharpoonup\omega\), there are effectively closed classes \(V_1(M),V_0(M)\) with the following properties:

* If \(M\) is total, \(V_1(M)\) has exactly one recursive member and \(V_0(M)\) has none.
* If \(M\) is not total, \(V_0(M)\) has exactly one recursive member and \(V_1(M)\) has none.

**Proof.** For each input \(k\), make a row class \(H_k(M)\) by imposing the exclusions defining \(P_s\) at successive stages while \(M(k)\) has not halted. If it halts at stage \(s\), choose a canonical eventually-zero point in \(P_s\) (decidable finite search in a nonempty clopen set). From then on impose precisely the additional exclusions defining that singleton. The constraints already imposed are respected and are never withdrawn. Thus \(H_k(M)\) is uniformly effectively closed, is a computable singleton if \(M(k)\downarrow\), and equals \(P\) otherwise.

Represent a countable product of Cantor spaces by a fixed computable coordinate pairing. Set \(V_1(M)=\prod_k H_k(M)\). If \(M\) is total, this product is a singleton and its point is recursive: to compute a row, simulate until halting and compute the chosen point. If some computation fails to halt, that row has no recursive point; projection of a recursive product point would be recursive, so none exists.

For \(V_0(M)\), in the tag indexed by \(k\) place the finite product of the row classes \(H_j(M)\) for \(j<k\), with an additional factor initially equal to the singleton \(0^\omega\), deleted entirely if \(M(k)\) ever halts. Form the effectively closed union with \([T]\) as in (1). If \(M(k)\downarrow\), its tagged class is empty. If \(M(k)\uparrow\) and an earlier computation also diverges, its product contains a row with no recursive point. Only the actual least divergent input, when there is one, gives a recursive point, and the product in its tag is a recursive singleton. This proves the lemma. \(\square\)

As a consequence, suppose for each \(h\le e\) and bit string \(\sigma\in2^h\) we have a uniformly partial computable function \(M_h^\sigma\). There is a unique true decision sequence \(\eta_0,\ldots,\eta_e\), defined inductively by
\[
\eta_h=1\iff M_h^{\eta\upharpoonright h}\text{ is total}.
\tag{2}
\]
There is a uniformly effectively closed class \(V_e\) with exactly one recursive point, whose first \(e+1\) bits are this sequence. In the cylinder for a proposed \(\sigma\in2^{e+1}\), let the remainder of the real code the finite product
\[
\prod_{h\le e}V_{\sigma_h}(M_h^{\sigma\upharpoonright h}).
\tag{3}
\]
This is a finite effectively closed union. In the true cylinder each factor has exactly one recursive point, giving exactly one recursive product point. In a false cylinder the factor at the first wrong decision has no recursive member. This construction does not require a computable way to determine the true decisions.

## 2. Transversal witnesses for maximality

Partition \(\omega\) uniformly computably into pairwise disjoint infinite sets \(S_0,S_1,\ldots\), and write \(r(n)\) for the unique reserve index of \(n\). Let \(\varphi_e\) be the standard enumeration of partial computable functions on the natural numbers, with total binary-valued functions interpreted as characteristic functions of recursive sets \(R_e\).

For every finite prior-decision string \(\sigma\in2^e\) define a partial computable increasing enumeration \(g_e^\sigma\) by the following greedy procedure. Given the elements already selected, search the natural numbers in increasing order above the last selected element (or from zero at the first selection). Select the first element \(n\) satisfying:

* \(\varphi_e(n)=1\);
* \(r(n)>e\) and this reserve has not been used by the preceding selections;
* \(n\) belongs to none of the ranges of \(g_j^{\sigma\upharpoonright j}\) with \(j<e\) and \(\sigma_j=1\).

To test membership in one of the preceding ranges, run its increasing enumeration until it produces a number at least \(n\). For a total infinite enumeration this decides membership. With an arbitrary false guess the procedure is allowed to be partial; all definitions are effective by induction on the finite index \(e\). A divergent characteristic-function computation is also allowed to block the search. Define \(M_e^\sigma(k)\) to check that \(\varphi_e(0),\ldots,\varphi_e(k)\) halt with binary values and then compute the \(k\)-th greedy selection. An invalid nonbinary value causes divergence. Define the actual statuses \(\eta_e\) by (2).

Call \(e\) active when \(\eta_e=1\), and for active \(e\) put
\[
B_e=\operatorname{ran}(g_e^{\eta\upharpoonright e}).
\tag{4}
\]
By induction every active \(e\) has a total binary characteristic function and its greedy enumeration is infinite and strictly increasing, so \(B_e\) is an infinite recursive set. It is a subset of \(R_e\), meets each reserve in at most one point, and is disjoint from every earlier active \(B_j\). On any fixed correct finite decision sequence the membership algorithm in each active range is an ordinary recursive algorithm with finitely many constants.

For an infinite recursive \(R_e\), if it meets every reserve finitely and meets every preceding active \(B_j\) finitely, then
\[
R_e\setminus\bigcup_{j<e,\ \eta_j=1}B_j
\]
is infinite and meets each reserve finitely. After ignoring finitely many reserves or a finite initial interval, infinitely many eligible elements remain. After any finite number of greedy selections, infinitely many previously unused reserves still contain eligible elements. All tests are total under the true prior statuses. Hence the greedy procedure produces infinitely many elements, \(M_e^{\eta\upharpoonright e}\) is total, and \(e\) is active. This is the key maximality alternative.

## 3. The effective closed class of sets

Apply the coding lemma and (3) to the \(M_h^\sigma\) just defined. Let \(v_e\) denote the unique recursive member of \(V_e\), whose first \(e+1\) bits are the true decisions through \(e\).

Use the tags of (1), assigning two successive tags \(\tau_{e,0},\tau_{e,1}\) to each \(e\). Set a common cutoff \(c_e\geq\max(|\tau_{e,0}|,|\tau_{e,1}|)\). In the island with tag \(\tau_{e,b}\) impose the following constraints on the characteristic function \(w\) of a set:

1. Positions from the end of the tag through \(c_e-1\) are zero.
2. Enumerate the tail of \(S_e\) at positions \(\geq c_e\) in increasing order, as \(s_0,s_1,\ldots\), and group them in pairs \((s_{2k},s_{2k+1})\). Exactly one bit in each pair is one. Interpret the choice as a code bit, with opposite conventions in the two islands (e.g. require \(w(s_{2k})=v(k)\) in the first and \(w(s_{2k})=1-v(k)\) in the second), and require that the resulting code \(v\) belongs to \(V_e\).
3. In the second island (\(b=1\)), all positions \(n\geq c_e\) outside \(S_e\) are zero. In the first island (\(b=0\)), read the finite initial code bits \(\sigma\in2^{e+1}\). If \(\sigma_e=0\), require the same zeros. If \(\sigma_e=1\), on each such position \(n\) require the bit to equal the outcome of the membership procedure for \(\operatorname{ran}(g_e^{\sigma\upharpoonright e})\), whenever that procedure halts.

These are uniformly effectively closed conditions. Exactly-one constraints and finite prefixes are clopen; code membership is the inverse image of \(V_e\) under a computable coordinate extraction (and the second orientation is computably inverted). For the last condition, dovetail the partial membership computations for every finite guess and position: when one gives an answer, enumerate all violating basic cylinders conditional on the corresponding finite decoded prefix. No constraints are ever removed if a computation diverges.

Let \(C\) be the union of these islands with \([T]\). By (1), \(C\) is effectively closed.

**Lemma 2.** The recursive members of \(C\) are exactly two sets \(A_{e,0},A_{e,1}\) in each pair of islands, with the following properties:

* on the tail of \(S_e\) above \(c_e\) they are complementary and each contains precisely one element of every coding pair;
* outside \(S_e\) above \(c_e\), \(A_{e,1}\) is empty, and \(A_{e,0}\) equals \(B_e\) there if \(e\) is active and is empty there otherwise.

**Proof.** No recursive set is a path in \([T]\). A recursive set in an island determines its recursive code by the computable extraction from the fixed reserve \(S_e\), regardless of whether any guessed target computation is partial. The code must therefore equal \(v_e\), so its decision bits are the true decisions. If active, the actual membership procedure of (4) is total and every outside-reserve bit beyond the cutoff is fixed; otherwise those bits are zero. In the companion island they are always zero. All the other bits are fixed by the tag, padding and oriented pairs.

Conversely these prescriptions give recursive sets, since the code is recursive and the actual active range, when used, is recursive. They satisfy all constraints and the two tags are incompatible. The common cutoff is essential for the two coding conventions to be genuinely complementary. This proves the lemma. \(\square\)

Both sets in each pair are infinite because the coding pairs are infinite. Distinct reserves give disjoint reserve parts; for the two sets on the same reserve the tail parts are complementary. Every active \(B_e\) meets every reserve in at most one point, and the active ranges are pairwise disjoint. All the finite tag and cutoff parts can affect intersections only finitely. Consequently the infinitely many distinct recursive members are pairwise almost disjoint.

Finally take any infinite recursive set \(R\). If \(R\cap S_j\) is infinite for some \(j\), then at least one of \(A_{j,0},A_{j,1}\) meets \(R\) infinitely, since together they cover all but finitely many elements of \(S_j\). Otherwise choose an index \(e\) of its total characteristic function. If \(R\) meets an earlier active range \(B_j\) infinitely, its intersection with \(A_{j,0}\) is infinite (since \(B_j\) avoids \(S_j\) and only a finite initial segment is lost). If no earlier active range has infinite intersection, the maximality alternative of §2 makes \(e\) active, and \(B_e\subseteq R\) is infinite. Its primary island member contains all but finitely many points of \(B_e\), again giving infinite intersection. This proves the theorem.

The proof works relative to any fixed oracle by using its relative partial computations and a nonempty relative effectively closed class without relative computable points. The use of a reserve with two split members permits the verification code to occupy infinitely many positions without interfering with the transversal construction. In particular no recursive path arising from a wrong or incomplete decision is silently counted as a valid almost-disjoint witness.

## 4. Scope and prior work

Nies's Tianyuan question explicitly imposes almost disjointness and maximality only on the computable members, not on all members. The same question is printed in §5.1, Question 5.3 of *Maximal Eventually Different Families of Computable Functions* (July 2026), whose Theorem 4.14 handles the related but different maximal eventually different family of computable functions. The present result is for arbitrary infinite recursive sets, including those whose elements lie in arbitrarily sparse reserve sections. It does not follow by simply coding graphs of total eventually different functions. In contrast to the unrestricted descriptive-set-theoretic impossibility of an analytic MAD family, no almost-disjointness assertion is made for the nonrecursive points of \(C\).

The ordinary constructions of effectively closed classes without recursive paths, effective products, and disjoint-reserve coding are standard ingredients; the new assertion is their combination yielding recursive maximality and exactly two recursive witnesses per coded pair of regions. A bounded search on the explicit Tianyuan problem, recursive members of effectively closed MAD families, and the 2026 MED paper found these two explicit problem formulations but no matching theorem. Related work on encodings of computable MAD families as mass problems (Lempp–Miller–Nies–Soskova and successors) does not by itself provide this effectively closed class of individual sets. Publication priority remains unverified externally.

**Provisional v1.3 assessment:** K=4.0, A=5.0, I=4.3, D=3.7, T=4.3, effective A=5.0, total 4.26. The full question is answered as stated; the particular advance is the effectively closed presentation of maximality among recursive sets, while the source's related MED result does not settle it. Downstream contributions include the relative version and the precise finite-clopen-region coding corollary, not a claim to solve an unrelated classical MAD conjecture. This is an internal candidate assessment, pending independent verification.
