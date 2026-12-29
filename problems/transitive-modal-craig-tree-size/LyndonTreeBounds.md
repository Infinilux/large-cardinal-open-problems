# Tree bounds with polarity restrictions and simultaneous elimination

**Paper proof for review.** This continues the [Craig construction](PaperProof.md). It also uses the separation of witness requirements from coverage in the earlier [Grz and GL note, §§2–3 and 6](https://github.com/Infinilux/xiaoti-kuangzuo/blob/e98c6bfb3feadc6d016fcca6f8a78c087cb5bd8a/research-audits/TenCateKuijerWolterGrzUniformSize.md) (see also the [GL fixed-point argument](https://github.com/Infinilux/xiaoti-kuangzuo/blob/43fe736f65a918576ec6a26e4fdfa556aec5ac8e/research-audits/TenCateKuijerWolterGLUniformSize.md)). Those notes already give single-exponential DAG size for ordinary uniform interpolation here, and the former gives a \(2^{O(n^2)}\) unfolding. The changes below concern **tree size, simultaneous polarity restrictions, and depth**. The shared subject of the Craig bounds is the last question in [ten Cate, Kuijer and Wolter, LICS 2026, §7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/html/LIPIcs.LICS.2026.26/LIPIcs.LICS.2026.26.html#sec-7) ([extended version, §§2–3 and 7](https://arxiv.org/pdf/2511.04577v2#page=24)).

Write \(v^+(\chi),v^-(\chi)\) for atoms occurring with the respective signs in \(\chi\), computed by switching signs under negation, or at the antecedent of implication. We use a bounded-arity Boolean basis with constants and box as the sole primitive modality. Conjunction, disjunction, implication and diamond have expansions in \(\top,\neg,\wedge,\Box\) using each argument once. Counts below use that basis. In particular every occurrence of a repeated subtree is charged.

**Theorem.** There is an absolute constant \(C\) with the following properties.

1. For K4, S4, GL and Grz, any valid implication \(\varphi\to\psi\) has a Lyndon interpolant of depth at most \(m\) and tree size \(O(2^r C^m m!)\). Here \(m\) is the sum of the numbers of distinct boxed subformulas on the two sides. The allowed signs are \(R^\pm=v^\pm(\varphi)\cap v^\pm(\psi)\), and \(r=|R^+\cup R^-|\).
2. For **GL and Grz** one can choose a single interpolant for **every** consequent with the allowed overlap. More precisely, fix \(R^\pm\subseteq v^\pm(\varphi)\). Now count \(m\) on the left alone and put \(r=|R^+\cup R^-|\). There is a formula \(U\) of tree size \(O(2^r C^m m!)\) and modal depth at most \(\max(0,2m-1)\) such that
   \[
   v^\pm(U)\subseteq R^\pm,\qquad
   \models_L\varphi\to U,\qquad
   \models_L U\to\psi
   \]
   whenever \(\models_L\varphi\to\psi\) and \(v^\pm(\varphi)\cap v^\pm(\psi)\subseteq R^\pm\) for both signs. In particular take \(R^+=v^+(\varphi)\setminus P\), \(R^-=v^-(\varphi)\setminus Q\) for simultaneous positive and negative elimination. This includes arbitrary fresh letters in the consequent.

Both estimates are \(2^{O(n\log(n+1))}\) for \(n\) distinct input subformulas. Part 2 also permits DAG size \(2^{O(n)}\). Neither estimate identifies the exact worst-case **tree** exponent.

Existence of these interpolants is known. For definitions and depth comparison see [Kurahashi, *Uniform Lyndon interpolation property in propositional modal logics*, v3, Definitions 2.5, 2.7, Theorems 5.2–5.3 and Problem 5.4](https://arxiv.org/pdf/1809.00943v3#page=17). His \(n(\varphi)\) is our \(m\) in part 2. [Version 1](https://arxiv.org/pdf/1809.00943v1#page=22) listed \(2m+2\), [v2](https://arxiv.org/pdf/1809.00943v2#page=19) and [v3](https://arxiv.org/pdf/1809.00943v3#page=19) give \(3m+3\). Part 2 shows that the latter numerical bound is not optimal. The linear **order** is necessary, as checked below.

## 1. Local projection and the two-sided argument

For assignments \(a,b\) write \(a\preceq b\) if \(a(p)\le b(p)\) for \(p\in R^+\) and \(a(p)\ge b(p)\) for \(p\in R^-\). An atom in both sets requires equality. There are no other constraints. Given any finite local test on \(a\), the Boolean predicate on \(b\) that **some** passing \(a\preceq b\) exists has an allowed-sign formula of tree size \(O(2^r)\). Indeed the predicate is increasing on positive-only coordinates and decreasing on negative-only coordinates. For restrictions \(f_0,f_1\) at a coordinate \(p\), use
\[
 f_0\vee(p\wedge f_1),\qquad
 f_1\vee(\neg p\wedge f_0),\qquad
 (\neg p\wedge f_0)\vee(p\wedge f_1)
\]
in the positive-only, negative-only and two-sign cases, respectively. The remaining coordinates keep their monotonicity after restriction, so the binary recursion ends at constants with the stated cost.

Here is the compatibility argument used twice below. On one frame let \(\varphi\) hold in valuation \(a\) and \(\neg\psi\) in valuation \(b\), with \(a\preceq b\) pointwise. If the signs shared by \(\varphi,\psi\) are allowed, one can give the frame a **single** valuation preserving both truths. At each point keep every true literal of a sign used by \(\varphi\) from \(a\) and every true literal of a sign used by \(\neg\psi\) from \(b\). A conflict would give a shared positive sign with \(a(p)=1,b(p)=0\), or a shared negative sign with \(a(p)=0,b(p)=1\). Both are forbidden. Fill unused values arbitrarily. Structural induction in negation normal form preserves the two truths. This use of normal form is semantic only.

For part 1 run [§§1–4 of the Craig proof](PaperProof.md#1-local-tests-and-the-separator-to-be-built) with joint models now carrying the two valuations on one frame and satisfying \(\preceq\) at every point. Joint impossibility at the root follows from the preceding paragraph. Each side's demands, boxes and any guards are evaluated in its **own** valuation. The passing test at the root of a proposed joint model and each K4 or S4 local witness test now use a pair of assignments related by \(\preceq\). On failure of the joint local test use the local projection of the left test above. It holds on every passing left assignment by reflexivity of \(\preceq\), and on no passing right assignment.

For clarity, the model construction for a passing pair retains the two valuations of each generated copy, uses that pair at the new root, and uses one passing pair at each point of the auxiliary cluster. The relation holds everywhere. In the original subformula induction every true box sees its content in each copy and at each accessible new point, by the corresponding side test. Each false box has its own witness in a copy or the cluster, or at the Grz root for an old guard with a missing box. The guard test and inherited guard contents suffice on their own side. In particular no polarity preservation is assumed for a guard. Thus the same failing child exists. The row and column argument and the lifting by box or diamond are one-sided semantic assertions and use only positive operations on the child interpolants. All terminal signs are preserved.

A cell at depth \(d\) determines \(d+1\) increasing exact sets, including **its own**. Conversely these sets determine the cell since each preceding entry selected at most one child. Each tagged box needs only its first index or a never-entered mark. The number of cells is at most \(\sum_{d=0}^m(d+2)^m=O((m+2)^m)\). For \(m\ge1\) compare consecutive terms backwards with a geometric series of ratio at most \(\exp(-m/(m+2))\). Boolean assembly costs linear size in the number of cells. Since \(m!\ge(m/e)^m\), the local bound proves part 1, including \(m=0\) by the propositional case.

## 2. A one-sided projection for GL and Grz

For the rest of the proof work on **finite** strict partial orders for GL and their reflexive counterparts for Grz, using finite-frame completeness as in [Kurahashi, §5](https://arxiv.org/pdf/1809.00943v3#page=14). Write \(v>w\) for the strict order in either case and \(wRv\) for modal accessibility. The cone includes its base even in GL.

For a target model at \(w\) with assignment \(b\) varying over its worlds, a *cover* is a finite rooted model of the same frame class with a map \(f\) sending the root to \(w\), such that

* an edge maps to an edge,
* for each node \(x\) and \(f(x)Rv\) some \(y\) with \(xRy\) maps to \(v\),
* the source assignment \(a_x\) satisfies \(a_x\preceq b_{f(x)}\).

We will express the existence of a cover satisfying the input at its root. The input and its subformulas use this same basis throughout. Boxes below refer to the current input \(\chi\), initially \(\varphi\). Recursive calls on smaller inputs **keep the original relation** \(\preceq\).

Let \(D\) index the distinct boxes \(\Box A_i\) of \(\chi\). For \(X\subseteq D\) put \(\alpha_X=\bigwedge_{i\in X}A_i\). A local test reads a box with index \(i\) as the bit \(i\in X\), using the same bits inside any separately tested contents. Let \(L_X(F)\) be the projection of this local test for \(F\) as in §1, in Grz also testing \(\alpha_X\). Here \(F\) can be a Boolean combination of the current formula, its contents, and constants. Thus \(L_X(F)\) has no modalities. Its size bound is independent of the number of assignments projected away.

We use three expressions, built in descending order of \(|X|\). First define the witness test \(W_X\) by the rules below. Then put
\[
 \begin{split}
 E_X&=(L_X(\alpha_X)\wedge W_X)
       \ \vee\ \bigvee_{Z\supsetneq X}P_Z(\alpha_X),\\
 P_X(F)&=L_X(F)\wedge W_X\wedge\Box E_X .
 \end{split}                                                   \tag{1}
\]
The box in (1) will cover **all** target successors. The separate test \(W_X\) supplies actual counterexamples for missing boxes. Write
\[
 W_X=\bigwedge_{c\notin X}\Diamond
             \bigvee_{B\supseteq X\cup\{c\}} K_{X,c,B}.           \tag{2}
\]
Empty conjunctions and disjunctions denote truth and falsity.

In **GL** use
\[
 K_{X,c,B}=P_B(\alpha_X\wedge\neg A_c).                         \tag{3}
\]
In particular, only the old contents \(\alpha_X\) are required there, since a new true box need not have true content at its own point.

In **Grz** distinguish the true boxes \(Y\) at a witness from the indices \(B\) whose contents hold at every **strictly** higher point. Use
\[
 \begin{split}
 M_{Y,B}&=L_Y\left(\bigwedge_{i\in B\setminus Y}\neg A_i\right)\wedge W_B,\\
 K_{X,c,B}&=\bigvee_{X\subseteq Y\subseteq B\setminus\{c\}}
       \left(M_{Y,B}\wedge\Box(M_{Y,B}\vee E_B)\right).
 \end{split}                                                   \tag{4}
\]
Only \(B\supsetneq X\) occurs on the right of (2). The second \(M_{Y,B}\) in (4) handles reflexivity. In the reverse construction we can move to a maximal point still satisfying \(M_{Y,B}\), because (4) occurs under a diamond. Above that point only \(E_B\) remains. This is how a strict-successor requirement can be used without a strict modality in Grz.

## 3. Correctness of the tests

In the forward direction fix a cover. When discussing truth of \(W,E,P,L\) at a source node, we mean their truth **at its image**. Truth of the input boxes and contents is evaluated in the source. For each \(X\), in descending order of size, prove the following assertions in order.

1. If all strict successors of a node satisfy \(\alpha_X\), and for every \(c\notin X\) it has an accessible falsifier of \(A_c\) satisfying \(\alpha_X\), then \(W_X\) holds.
2. If \(\alpha_X\) holds throughout the cone, then \(E_X\) holds.
3. If the actual true boxes are exactly \(X\) and \(F\) holds, then \(P_X(F)\) holds.

For 1, choose for each \(c\) a maximal accessible falsifier \(y\) of \(A_c\) satisfying \(\alpha_X\). Every point strictly above it also satisfies \(\alpha_X\), so all such points satisfy \(A_c\). Let \(B\) comprise the contents true everywhere strictly above \(y\), indexed by their boxes. It includes \(X\cup\{c\}\). In GL the true boxes at \(y\) are exactly \(B\) and \(y\) is strict, so 3 for \(B\) gives (3). In Grz let \(Y\) be the actual true boxes at \(y\). Thus \(X\subseteq Y\subseteq B\setminus\{c\}\), and every \(i\in B\setminus Y\) has \(A_i\) false at \(y\). Each \(d\notin B\) has a strict falsifier above \(y\), which satisfies \(\alpha_B\). Thus 1 for \(B\) gives \(W_B\) at the image of \(y\), and the valuation at \(y\) passes the local test for \(M_{Y,B}\). Each successor of the image lifts to \(y\) itself or a strict successor. In the latter case its entire cone satisfies \(\alpha_B\), giving \(E_B\) by 2 for \(B\). This proves (4) and (2).

For 2 the actual true boxes \(Z\) include \(X\). If \(Z=X\), use 1 and the local test. Otherwise use 3 for \(Z\) with \(F=\alpha_X\). For 3 the local test and 1 hold, and each accessible image point lifts to a source successor with \(\alpha_X\) on its entire cone. Assertion 2 gives \(\Box E_X\) as required.

For the reverse direction we describe the gluing operation explicitly. Below a fresh root over \(w\) take disjoint rooted covers over accessible target points, put an edge to every point of every copy and include the root loop exactly in Grz. Use the specified maps on the copies. Edges are preserved by transitivity. If there is a copy for each strict target successor, the back requirement holds at the root as well, using the root itself in the reflexive case. Extra copies are permitted, including ones over \(w\) in Grz. All frames remain finite orders of the required kind, since each added copy is strictly above the new root even if its image is unchanged.

To realize box bits \(X\) at this root it suffices that every copy satisfies \(\alpha_X\) throughout, that each missing box has a falsifying content in a copy or at the root itself when reflexive, and that the selected local assignment passes the reflexive content tests when applicable. For falsification at the root we mean a false local content test. Induction on original subformulas gives exactly the prescribed evaluation. In the box step the induction hypothesis is used at the root for any self-test, and truth in the older copies is unchanged. This also proves any additional local demand \(F\).

Prove the following, again in descending order of \(|X|\).

1. If \(W_X\) holds at \(w\), for each \(c\notin X\) there is a cover over an accessible point, satisfying \(\alpha_X\) throughout and \(\neg A_c\) at its root.
2. If \(E_X\wedge\Box E_X\) holds at \(w\), a cover over \(w\) exists with \(\alpha_X\) throughout.
3. If \(P_X(F)\) holds at \(w\), a cover over \(w\) exists with true boxes exactly \(X\) and with \(F\) at its root.

For 1 choose the point and disjunct in (2). In GL use 3 for \(B\) on (3). The witness root satisfies \(\alpha_X\), and its strict successors do so by the true boxes \(B\). In Grz choose \(Y\) in (4) and let \(v\) be the point supplied by the diamond. Choose \(u\ge v\) maximal with \(M_{Y,B}\). Then \(wRu\), and for every \(z>u\) the entire cone of \(z\) satisfies \(E_B\), by the box at \(v\) and maximality. Use 2 for \(B\) to cover every such \(z\) with \(\alpha_B\) throughout. At \(u\) use \(W_B\) and 1 for \(B\) to supply extra copies for each \(d\notin B\), again with \(\alpha_B\) throughout. Glue over \(u\) with the assignment from \(M_{Y,B}\). The true boxes are precisely \(Y\). Those in \(B\setminus Y\), including \(c\), fail by their contents at the new root, and the others outside \(B\) have the extra witnesses. Since \(X\subseteq Y\), this proves 1.

For 2 induct additionally on the strict height of the target point. A larger disjunct of \(E_X\) uses 3 for \(Z\supsetneq X\), with \(\alpha_X\) at its root and hence, by \(Z\), throughout. For the first disjunct each strict target successor satisfies \(E_X\wedge\Box E_X\) by transitivity. Use the height induction to cover each one, add the copies of 1, and glue with the local assignment from \(L_X(\alpha_X)\). This yields the required cone. For 3, each strict target successor again satisfies \(E_X\wedge\Box E_X\) and now 2 is available. Glue exactly as before with \(L_X(F)\). This finishes the two inductions.

## 4. The root and the uniform conclusion

For \(D=\varnothing\) use \(U(\chi)=L_\varnothing(\chi)\). A passing root assignment can be completed with copies of the target's strict successor cones with identical valuations. Otherwise use
\[
 U(\chi)=
   \bigvee_{\varnothing\ne X\subseteq D}P_X(\chi)
   \ \vee\
   \left(L_\varnothing(\chi)\wedge
           \bigwedge_{c\in D}\Diamond U(\neg A_c)\right).        \tag{5}
\]
Every smaller call has at most \(m-1\) boxes when the current call has \(m\). It uses its own subformulas with the original \(R^\pm\). For the nonempty disjuncts the assertions numbered 3 in §3 give the exact cover interpretation. If no box is true at the root, restrict a witnessing cover to the cone of an accessible falsifier for each content. Such a restriction still has both edge properties. This gives the last disjunct by induction. Conversely, glue the covers from these diamonds to the chosen empty-type root. Add identity copies over all strict target successors. There are no positive boxes to constrain them. The local truth induction gives \(\chi\). This proves the cover interpretation of (5), also when a Grz falsifier projects to the starting point.

Take \(U=U(\varphi)\). The identity map yields \(\varphi\to U\). If \(U\to\psi\) fails, take a finite countermodel and a cover from (5). On its source we have \(\varphi\) under the chosen assignment and \(\neg\psi\) under the pullback of the entire target valuation, by the two edge properties. This includes letters absent from \(\varphi\). Compatibility from §1 contradicts validity of \(\varphi\to\psi\). Every projection uses only allowed signs, and (1)–(5) combine the projected formulas positively. This proves the uniform Lyndon assertion.

## 5. Occurrence counts and depth

With \(k=m-|X|\) both \(W_X,E_X\) have depth at most \(2k\). For \(k=0\) they are propositional. Each witness step adds at most two modal operators over \(W_B,E_B\), with \(|B|>|X|\), including the box and diamond of (4) and (2). The larger disjuncts of \(E_X\) add at most one over the corresponding tests. Thus \(P_X(F)\) has depth at most \(2k+1\). For nonempty \(X\) this is at most \(2m-1\). The last disjunct of (5) also fits by induction, starting with depth zero for \(m=0\).

Count all occurrences in (1)–(4). Let \(T_k\) bound the sum of the sizes of \(W_X,E_X,P_X(F)\) including any one local demand at this level. If \(j=|B\setminus X|\), there are \(\binom{k}{j}\) choices of \(B\), at most \(j\) choices of \(c\) for that \(B\), and at most \(2^{j-1}\) choices of \(Y\) in (4). Both copies of \(M\) are charged. The remaining larger disjuncts in (1) cost one list indexed by supersets. Including Boolean assembly and all local tests, for an absolute \(a\) the size is therefore bounded recursively by
\[
 T_k\le a2^r+a\sum_{j=1}^k\binom{k}{j}(j+1)2^j T_{k-j}.
\]
One may take these bounds at least \(2^r\) to absorb local costs on every list. Choose \(C\) large enough that \(a\sum_{j\ge1}(j+1)(2/C)^j/j!\le 1/2\). Substitution gives \(T_k\le 2a2^r C^k k!\). The first disjunction in (5) obeys the same estimate up to an absolute factor by summing over \(|X|\). The at most \(m\) smaller calls contribute at most \(m\) times the induction bound at \(m-1\), so enlarging \(C\) and the external constant proves the claimed tree estimate. For a DAG, smaller calls use only the initial input and negated contents, and local tests and list entries are specified by a bounded number of subsets and indices per call. Tabulating them and their Boolean projections gives \(2^{O(n)}\) gates.

Finally the depth order cannot be sublinear, even when eliminating nothing. For GL compare finite strict chains of heights \(m-1,m\) with constant valuations. Their roots agree to depth \(m-1\) but differ on \(\Diamond^m\top\). For Grz take reflexive chains on \(0,\ldots,h\) with accessibility towards smaller indices and \(p\) true at even indices. Compare the points \(m-1,m+1\). Points of the same parity with indices at least \(k\) agree to depth \(k\) in the letter \(p\). Inductively match successors of index below \(k-1\) identically and larger ones by one of \(k-1,k\) of the right parity. With \(m\) nested diamonds require alternating literals starting opposite the root color. This needs \(m\) strict moves and distinguishes the two roots. Each example uses exactly \(m\) distinct boxes after expanding diamonds. Without elimination, the interpolant must be equivalent to its input. This lower bound leaves the best linear coefficient open.
