# Tight DAG-size bounds for uniform interpolants in GL

**Status:** complete paper proof, pending independent review.

## Source and result

Balder ten Cate, Louwe Kuijer and Frank Wolter, [*The Size of Interpolants in Modal Logics*](https://doi.org/10.4230/LIPIcs.LICS.2026.26), LICS 2026, §7, explicitly leave tight bounds for the size of **uniform** interpolants in \({\sf GL}\) and \({\sf Grz}\) open. We answer the \({\sf GL}\) part: an input with \(m\) distinct subformulas has a uniform interpolant of DAG-size \(2^{O(m)}\), constructible as a shared DAG. There are size-\(O(n)\) inputs whose uniform interpolants need at least \(2^n-1\) distinct subformulas. The lower-bound argument specializes the source's missing-type construction (Theorem 6.1); the upper bound is the main result here. The claim is about **DAG-size**, not occurrence/tree size. The \({\sf Grz}\) question is not addressed.

Uniform interpolation for \({\sf GL}\) itself is known. In particular, Taishi Kurahashi, [*Uniform Lyndon interpolation property in propositional modal logics*](https://arxiv.org/abs/1809.00943), Theorem 5.2, supplies a bound on the modal depth of uniform Lyndon interpolants, not a singly exponential bound on their DAG-size. The singly exponential **Craig** interpolant bounds discussed in LICS Theorem 1.6 likewise do not give this uniform bound.

Write \(S\) for the input formula's finite subformula set, and fix the retained signature \(\sigma\subseteq\operatorname{sig}(\varphi)\). We construct \(U\) over \(\sigma\) such that \({\sf GL}\vdash\varphi\to U\), and \({\sf GL}\vdash\varphi\to\eta\) implies \({\sf GL}\vdash U\to\eta\) for every \(\eta\) over \(\sigma\). We use the standard completeness of \({\sf GL}\) for all finite transitive irreflexive Kripke frames. One may regard binary \(\to,\wedge,\vee\), negation, and constants as Boolean primitives, and use \(\Diamond A:=\neg\Box\neg A\) with only constant overhead per node.

## 1. A bounded cost for a simultaneous GL fixed point

In all finite transitive irreflexive frames one has the following fixed-point identity, for any modal formula \(D(x,\vec z)\):
\[
E=\Box D(\top,\vec z)\quad\Longrightarrow\quad E\ \leftrightarrow\ \Box D(E,\vec z).
\tag{1}
\]
Here the implication is metalinguistic: the two formulas are equivalent when \(E\) denotes the displayed formula. If \(E\) holds at a world \(w\), transitivity shows it holds at every world in the generated submodel above any immediate \(R\)-successor \(v\) of \(w\), including \(v\). Thus \(D(E,\vec z)\) and \(D(\top,\vec z)\) have the same truth at \(v\), as can be checked by induction on \(D\). This gives one implication. If \(E\) is false at \(w\), take an \(R\)-maximal successor \(v\) of \(w\) at which \(D(\top,\vec z)\) is false. Finiteness and strict transitivity provide such a maximal element; all its successors satisfy \(D(\top,\vec z)\). Hence \(E\) is true at \(v\) and, by transitivity, throughout its generated submodel. Therefore \(D(E,\vec z)\) is false at \(v\), giving the converse. The proof works equally after substituting any formulas for parameter letters \(\vec z\).

Consider \(r\) equations \(x_i=\Box D_i(x_1,\ldots,x_r,\vec z)\). Suppose their joint DAG has \(s\) nodes when every previously built parameter formula is counted as an opaque leaf. One can solve the equations by formulas containing only the parameters:
- Eliminate the last remaining variable \(x_j\) by constructing \(E_j=\Box D_j(x_1,\ldots,x_{j-1},\top,\vec z)\) from that stage's equation and substituting \(E_j\) into all remaining equations. Save \(E_j\) for back substitution.
- When all have been eliminated, recover closed-in-the-\(x_i\) solutions \(F_1,\ldots,F_r\) in that order by taking \(E_j\) and substituting the already recovered \(F_i\) for \(x_i\), \(i<j\). Identity (1) gives the eliminated equation at its own stage for any assignment of the remaining variables by formulas. It therefore proves, inductively on the successive recovery steps, that all the original equations hold for the recovered formulas.

Here is the DAG cost. In any one forward step, create \(E_j\) with at most one new copy of each node in the current DAG, plugging \(\top\) at references to \(x_j\). Update all other equations by **one joint** DAG substitution with at most one additional copy per old node, plugging the same pointer to \(E_j\) at every \(x_j\)-leaf. Reuse unchanged parts and do not traverse the inserted DAG when replacing leaves. Retaining the old definitions, the total number of stored local nodes thus grows by a factor at most \(3\), up to a fixed number of constant nodes. After \(r\) steps it is \(O(3^r(s+1))\). Each back substitution takes one copy of at most this many nodes from the saved definition and points to the already closed \(F_i\)'s, never copying those \(F_i\)'s. The total bound is \(O((r+1)3^r(s+1))\). All these are acyclic DAG operations. In particular, the formal parameter leaves \(\vec z\), which may later point to large already constructed formulas, are never expanded during elimination.

## 2. The projection construction

Take all Boolean-coherent \(0/1\)-assignments \(t\) on \(S\), satisfying the ordinary truth tables at Boolean connectives; treat boxed subformulas independently at this stage. There are at most \(2^m\) such types. Write
\[
B(t)=\{\Box A\in S:t(\Box A)=1\},
\qquad
c_t=\bigwedge_{p\in\sigma}
 \begin{cases}
 p&\text{if }t(p)=1,\\
 \neg p&\text{if }t(p)=0 .
 \end{cases}
\]
For a subset \(B\) of boxed subformulas, say \(t'\) is compatible with \(B\) if \(B\subseteq B(t')\) and \(t'(A)=1\) for every \(\Box A\in B\). The inclusion of the boxes themselves guarantees propagation down paths that will be closed transitively.

We seek formulas \(G_B\) over \(\sigma\), one for each \(B\). For a type \(t\) define the candidate realization condition \(P_t=c_t\wedge G_{B(t)}\). The desired equations on finite GL frames are
\[
G_B
=\Box\bigvee_{t'\ \mathrm{compatible\ with}\ B} P_{t'}
\quad\wedge\quad
\bigwedge_{\Box A\in S\setminus B\ {\rm boxed}}
 \Diamond\bigvee_{\substack{t'\ \mathrm{compatible\ with}\ B\\ t'(A)=0}} P_{t'}.
\tag{2}
\]
As usual the empty disjunction is \(\bot\) and the empty conjunction is \(\top\). Every right-side \(G_{B(t')}\) has \(B(t')\supseteq B\). We solve the equations by decreasing size of \(B\), using the formulas for strict supersets as already built **shared constants**. In one equation (2), replace \(G_B\) on the right by \(x\), occurrences under \(\Diamond\) being written using \(\neg\Box\neg\). The right side is a Boolean combination \(C(u_1,\ldots,u_r)\) of \(r\le m+1\) components \(\Box A_i(x)\). Solve the simultaneous boxed equations
\[
u_i=\Box A_i\big(C(u_1,\ldots,u_r)\big)\qquad(1\le i\le r)
\]
by §1, and define \(G_B=C(F_1,\ldots,F_r)\). These solved equations imply precisely (2) for that \(B\).

For one \(B\), the joint DAG before elimination has \(O((m+1)^2 2^m)\) local nodes: there are at most \(m+1\) disjunctions over at most \(2^m\) types each, with \(O(m+1)\) nodes sufficient per attached color and conjunction even if one does not share color pieces. Every strict-superset formula \(G_{B'}\) is opaque for this calculation. Using §1 gives \(2^{O(m)}\) new nodes for that \(B\). In the actual global DAG those opaque leaves are just pointers into the previously built DAG, never copies of their subgraphs; the decreasing size of \(B\) makes these inter-group pointers acyclic. With at most \(2^m\) groups, the entire collection of formulas has \(2^{O(m)}\) nodes. This estimate also bounds the final extra cost of constructing
\[
U=\bigvee_{t:\,t(\varphi)=1}P_t.
\tag{3}
\]
The DAG-size of the unfolded formula, counted as distinct subformulas, is at most the number of nodes of this shared construction.

## 3. Why the formulas realize precisely the needed bisimulation extension

We verify two statements for finite transitive irreflexive Kripke models.

**From a realizing model to a test.** Suppose \((N,u)\) has type \(t\) on \(S\), and is \(\sigma\)-bisimilar to \((M,w)\). Then \(M,w\models P_t\). Prove this simultaneously for all such pairs by induction on the finite \(R\)-height of \(w\) in \(M\). The atomic colors agree. For every successor \(v\) of \(w\), bisimulation supplies a successor \(u'\) of \(u\) bisimilar to \(v\). The type \(t'\) of \(u'\) is compatible with \(B(t)\): every positive box at \(u\) has a true operand at \(u'\), and transitivity ensures that same box holds at \(u'\). The induction hypothesis gives \(P_{t'}\) at \(v\). For every false box at \(u\), choose its counterexample successor \(u'\), and use bisimulation in the other direction to find a corresponding \(v\). Its type \(t'\) is compatible and falsifies the required operand. Induction verifies the second part of (2) at \(w\). Thus (2) gives \(G_{B(t)}\) there, finishing the induction.

**From a test to a realizing model.** Suppose \(M,w\models P_t\). Construct a finite choice tree with root labeled \((w,t)\). At a node labeled \((v,s)\), use (2) as follows. For every successor \(v'\) of \(v\), choose a compatible \(s'\) with \(M,v'\models P_{s'}\), and add a child labeled \((v',s')\). Also for each false box \(\Box A\) of \(s\), choose an additional such child whose type falsifies \(A\), as allowed by the diamond conjunct. Copies can be different even when their first-coordinate labels agree. Repeat recursively. The tree is finite because \(M\) is finite and every child reduces the \(R\)-height of the first-coordinate label.

Take **strict transitive closure** of the choice-tree edges for the accessibility in \(N\). Assign propositional atoms at each node from its second-coordinate type. The first-coordinate label map \(\pi\) is a bounded morphism onto the rooted submodel of \(M\) generated by \(w\): every ancestor–descendant pair projects along a nonempty \(R\)-path in \(M\), and hence to an \(R\)-edge by transitivity; for each \(R\)-edge out of a projected node the construction supplied a child projecting to that successor. All retained atoms agree because the appropriate \(c_s\) held at every first-coordinate value. Thus the map gives a \(\sigma\)-bisimulation. Truth at \(w\) of formulas in the chosen variables agrees with that in the generated submodel, since it contains all successors of every one of its worlds.

All types in \(N\) are correct on \(S\), by structural induction on subformulas simultaneously at all nodes. The Boolean steps use coherence. For a positive box of a given node, its membership in \(B\) propagates along every intermediate edge of a choice-tree path, and its operand is true in the type at the final node. Hence the box survives adding all the ancestor–descendant edges. A false box has its designated immediate child and thus a counterexample along the resulting accessibility. The root consequently realizes \(t\).

Now (3) shows that at a finite rooted model \(U\) holds exactly when a \(\sigma\)-bisimilar finite GL model has a point satisfying \(\varphi\). The first assertion applied with the identity bisimulation gives \(\varphi\to U\) on all finite GL frames. If \(\varphi\to\eta\) is valid and \(U\) held at a finite counterexample to \(\eta\), the second assertion would give a finite model of \(\varphi\) preserving the failure of \(\eta\) by bisimulation invariance, a contradiction. The same implication holds if $\eta$ also uses fresh atoms not occurring in $\varphi$: on the realizing model from the second assertion, assign those atoms by pulling their valuations back along $\pi$. This preserves $\varphi$ and makes $\pi$ a bounded morphism for all atoms used in $\eta$. Finite-frame completeness of \({\sf GL}\) gives the two required provability assertions.

## 4. A linear-size specialization of the known lower-bound construction

For \(n\ge1\), use distinct retained atoms \(p_1,\ldots,p_n\) and forgotten atoms \(q_1,\ldots,q_n\). Let
\[
D_n=\bigvee_{i=1}^n\neg(p_i\leftrightarrow q_i),\qquad
\varphi_n=D_n\wedge\Box D_n\wedge
 \bigwedge_{i=1}^n\big((q_i\to\Box q_i)\wedge(\neg q_i\to\Box\neg q_i)\big).
\]
This has DAG-size \(O(n)\). At the root and all successors the \(p\)-valuation must differ from the single \(q\)-valuation at the root, which is constant on that part of the model. Consequently a uniform interpolant forgetting the \(q_i\)'s is the formula
\[
V_n=\bigvee_{\tau\in 2^n}(\neg\theta_\tau\wedge\Box\neg\theta_\tau),\qquad
\theta_\tau=\bigwedge_{i=1}^n p_i^{\tau(i)}\quad(p_i^1=p_i,\ p_i^0=\neg p_i).
\]
Indeed \(\varphi_n\to V_n\) holds, and any model of \(V_n\) can be expanded on the same frame by assigning one omitted pattern constantly to the \(q_i\)'s. All choices are compatible with any consequence over the \(p_i\)'s. Thus every uniform interpolant \(I\) for this input is GL-equivalent to \(V_n\).

The negation of \(V_n\) is satisfiable at the root of a finite strict transitive linear chain, by assigning all \(2^n\) distinct \(p\)-patterns on it. Every pointed model satisfying that negation has at least \(2^n\) worlds. On the other hand, if a formula holds at the root of a finite strict transitive linear chain, it still holds on a subchain keeping the root and at most one world for every boxed subformula \(\Box A\): retain the last world of the original chain where \(A\) is false, if there is one. A false box at any retained world saw some later false operand, so the last such world still witnesses it. True boxes stay true by restricting successors; using induction on subformulas yields exact truth preservation at every retained world. Apply this to \(\neg I\). Some chain satisfies it by equivalence, so a chain of size at most \(1+\#\{\text{boxed subformulas of }I\}\) satisfies it, and thus also \(\neg V_n\). This forces at least \(2^n-1\) distinct boxed subformulas in \(I\). Together with the upper bound this gives the tight exponent order \(2^{\Theta(m)}\) for worst-case uniform-interpolant DAG-size in \({\sf GL}\).
