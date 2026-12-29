# Tight single-exponential DAG size for uniform interpolants in Grz

**Status:** complete paper proof, pending independent review.

## Scope and result

The conclusion of ten Cate, Kuijer and Wolter, [*The Size of Interpolants in Modal Logics*, LICS 2026, §7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/html/LIPIcs.LICS.2026.26/LIPIcs.LICS.2026.26.html#sec-7), DOI [10.4230/LIPIcs.LICS.2026.26](https://doi.org/10.4230/LIPIcs.LICS.2026.26), and the [extended version, arXiv:2511.04577v2, §7](https://arxiv.org/html/2511.04577v2#S7), leave tight bounds for GL and Grz **uniform** interpolants as an open problem. Their default size (LICS §3) is the number of distinct subformulas, or binary-connective DAG size. We settle the Grz part: the optimal worst-case DAG size is \(2^{\Theta(m)}\), where \(m\) is the input DAG size. The construction uses the ordinary Grz box, Boolean connectives and retained variables only.

Visser's [*Uniform Interpolation and Layered Bisimulation*](https://doi.org/10.1017/9781316716939.010) and Bílková's [*Uniform Interpolation in Provability Logics*](https://arxiv.org/abs/2211.02591) already establish Grz uniform interpolation. Kurahashi [arXiv:1809.00943v3, Theorem 5.3](https://arxiv.org/html/1809.00943v3#S5) obtains a uniform **Lyndon** interpolant depth bound and uses the progress formula \(\Box(A\to\Box A)\); the same progress device is used below. The new ingredient is an explicit DAG that ranks types by positive box information and shares one propagation test across all types of the same rank profile. The lower-bound example specializes the missing-type construction of LICS Theorem 6.1.

## 1. Types and progress profiles

Grz is sound and complete for finite partial orders with the **reflexive** relation \(\leq\) (see also Kurahashi §5). All models used below are on such orders. In particular \(x\models\Box A\) means that every \(y\geq x\), including \(x\), satisfies \(A\). We may replace diamonds by \(\neg\Box\neg\) in the input with constant-factor DAG overhead. Work over a fixed bounded-arity Boolean basis. Let \(\varphi\) have distinct subformula set \(S\) of size \(m\), and let \(\sigma\subseteq\operatorname{sig}(\varphi)\) be the retained variables. For every \(b=\Box A\in S\) introduce a separate, formal marker \(d_b\), whose intended positive value in an original model is truth of \(\delta_b=\Box(A\to\Box A)\). Markers are indices in the construction, not variables or operators in the output.

A type \(t\) gives a Boolean-coherent truth assignment on \(S\) and a value on every marker. Require the following local constraints for each \(b=\Box A\):
\[
 t(b)=1\ \Longrightarrow\ t(A)=1,\qquad
 t(d_b)=1\ \text{and}\ t(A)=1\ \Longrightarrow\ t(b)=1.
\]
Both hold for the type read off from an actual finite partial-order model, by reflexivity. Put \(B_t=\{b:t(b)=1\}\cup\{d_b:t(d_b)=1\}\), a subset of a disjoint union of the original box indices and marker indices. Put \(c_t=\bigwedge_{p\in\sigma}p^{t(p)}\), where \(p^1=p\) and \(p^0=\neg p\).

Two simple facts are used about actual models. First, \(x\leq y\) entails \(B_{t_x}\subseteq B_{t_y}\): every index in a profile comes from a positive box. Second, if \(x\models A\land\neg\Box A\), choose a maximal \(y\geq x\) falsifying \(A\). At \(y\) the implication \(A\to\Box A\) holds vacuously. Each \(z>y\) satisfies \(A\) and \(\Box A\), since every point above \(z\) is strictly above \(y\) and \(y\) was a maximal falsifier. Thus \(y\models\delta_b\). At \(x\), \(\delta_b\) fails, since \(x\models A\land\neg\Box A\) and the box sees \(x\). Hence \(B_{t_y}\supsetneq B_{t_x}\), and the newly acquired index is \(d_b\).

## 2. Formula construction

Construct the expressions by decreasing cardinality of \(B\), sharing all previously constructed subformulas. For each type \(t\) of profile \(B\), put
\[
 L_t=c_t\land
 \bigwedge_{\substack{b=\Box A\in S\\t(b)=0,\ t(A)=1}}
 \Diamond\!\bigvee_{\substack{s:\ B_s\supsetneq B\\d_b\in B_s,\ s(A)=0}}P_s .
\]
Then put
\[
 F_B=\bigvee_{s:B_s\supsetneq B}P_s,\quad
 H_B=\bigvee_{s:B_s=B}L_s,\quad
 G_B=\Box(F_B\lor H_B),\quad
 P_t=L_t\land G_{B_t}.
\]
Empty disjunctions are false and empty conjunctions true. Thus \(L_t\) only refers to previously constructed \(P_s\) in higher profiles, and the single \(G_B\) is shared within the whole group. In particular this is an acyclic ordinary modal formula construction. The key is that \(G_B\), being a box, propagates from any base point to every successor of that point. Consequently when an accessible point satisfies \(H_B\), its same-profile local type can immediately reuse the same propagation test.

## 3. Exact finite-model characterization

For every finite partial-order model \(M\), point \(w\), and type \(t\), the following claims hold:
1. If a finite partial-order model \((N,x)\) is \(\sigma\)-bisimilar to \((M,w)\) and its actual type at \(x\), including marker truth, is \(t\), then \(M,w\models P_t\).
2. If \(M,w\models P_t\), there is a finite partial-order model \((N,x)\) realizing **all original subformula values** of \(t\), and a \(\sigma\)-preserving bounded morphism \(f\) from this rooted \(N\) onto the generated model \(M{\upharpoonright}\{v:v\geq w\}\), with \(f(x)=w\). The formal marker bits are not required to be semantically realized exactly in the constructed \(N\).

To prove (1), fix a \(\sigma\)-bisimulation relating the two points and use downward induction on profile size, simultaneously for all finite models and all related points. For any current-profile related pair \((x,w)\), the color \(c_t\) is true at \(w\). Each non-self-witnessed false box at \(x\) has the strictly higher-profile witness \(y\) of §1. By the bisimulation there is \(v\geq w\) related to \(y\), which satisfies the corresponding \(P_s\) by induction. This proves \(L_t\) at **every** such pair of the current profile without using any current-profile \(P\). To prove \(G_{B_t}\) at \(w\), take any \(v\geq w\). The bisimulation supplies \(y\geq x\) related to \(v\). Its profile extends \(B_t\). If strictly larger, the induction hypothesis gives \(P_{t_y}\) at \(v\), witnessing \(F_{B_t}\); if equal, the just-proved local assertion gives \(L_{t_y}\) at \(v\), witnessing \(H_{B_t}\). This proves \(P_t\).

For (2), build a rooted tree of fresh nodes labelled \((u,s)\) with \(M,u\models P_s\), starting from \((w,t)\). At any node \((u,s)\), set \(B=B_s\). Make these choices:
* For each **strict** successor \(v>u\) in \(M\), there is a type \(r\) with \(B_r\supseteq B\) and \(M,v\models P_r\). Indeed \(G_B\) at \(u\) implies \(F_B\lor H_B\) at \(v\). In the former case take the larger-profile \(P_r\) directly. In the latter take a same-profile \(L_r\); transitivity gives \(G_B\) at \(v\), so \(P_r\) holds there. Attach a child \((v,r)\). For \(v=u\), use the node itself as the back witness.
* For each \(b=\Box A\) with \(s(b)=0\) and \(s(A)=1\), use \(L_s\) to attach a child \((v,r)\) with \(v\geq u\), \(B_r\supsetneq B_s\), and \(r(A)=0\). This child may project to \(u\) itself.

Each genuine tree edge increases the base point or strictly increases the profile, never decreasing either. For example \(h_M(u)+2k-|B_s|\), where \(h_M(u)\) is maximum length of a strictly increasing chain starting at \(u\) and \(k\) is the number of boxed subformulas, decreases at each edge. The tree has finite branching and bounded height, hence is finite. Give it the reflexive transitive closure of its parent-to-child edges; this is a partial order, even when distinct tree nodes project to the same base point. At a node of type \(s\) assign every input variable according to \(s\).

Projection onto the first coordinate is forward on the closure because each tree edge is forward in the base. The two back cases \(v=u\) and \(v>u\) have been arranged at each node. Atoms in \(\sigma\) agree because the node's \(P_s\) requires \(c_s\) at its projection. Thus the projection is a bounded morphism on \(\sigma\); the back property at the root makes it onto the generated base model.

The truth lemma for \(S\) holds at all tree nodes by simultaneous induction on subformulas. The only nonpropositional case is \(b=\Box A\). If \(s(b)=1\), then all accessible nodes, including the node itself, have \(b\) in their profiles because of inclusion along tree edges; their local constraint gives value 1 for \(A\). If \(s(b)=0\), either \(s(A)=0\), witnessed at the node itself, or a child was added where \(A\) has value 0. Induction identifies these values with truth of \(A\). This proves (2), without treating the marker's negative bit as a formula obligation.

## 4. Uniformity and size

Set \(I_\sigma(\varphi)=\bigvee_{t:t(\varphi)=1}P_t\). The identity bisimulation in (1) gives \(\mathrm{Grz}\vdash\varphi\to I_\sigma(\varphi)\) by finite-frame completeness. Suppose \(\mathrm{Grz}\vdash\varphi\to\psi\), with no forgotten variables in \(\psi\). If \(I_\sigma(\varphi)\to\psi\) had a finite pointed Grz countermodel, take its generated submodel (which changes no truth values there) and apply (2). To handle **fresh** atoms of \(\psi\) outside \(\operatorname{sig}(\varphi)\), assign their valuations on \(N\) as pullbacks along \(f\); this does not change truth of \(\varphi\), and makes \(f\) preserve all atoms of \(\psi\). The bounded morphism therefore preserves \(\psi\), yielding a root satisfying \(\varphi\land\neg\psi\), a contradiction. This proves full uniform interpolation, not just strongest implication over the retained signature.

Let \(T\leq 2^{m+k}\) be the number of types. A color uses \(O(m+1)\) gates, and each \(L_t\) has at most \(k\) lists of at most \(T\) previously built \(P_s\)'s. Turning each list into a binary disjunction takes at most \(T\) gates and \(2T\) input wires; previously constructed formulas are referenced, not recopied. Each realized profile contributes \(O(T+1)\) local gates and wires to \(F_B,H_B,G_B\), and each \(P_t\) uses one additional conjunction. The output disjunction uses \(O(T+1)\) gates and wires. With at most \(T\) realized profiles, the total is \(O((m+1)(T+1)^2)=2^{O(m)}\); harmless conversion of derived connectives multiplies the bound by only a constant. Enumeration of all coherent types and lists is also single-exponential in \(m\) (apart from ordinary input symbol encoding). If all sharing is removed, a fixed profile expands with all larger-profile references temporarily treated as opaque leaves into size at most \(2^{O(m)}\), and along a branch there are at most \(2k+1\) successive profile blocks. This also gives a \(2^{O(m^2)}\) occurrence/tree upper bound, **not** a tight tree-size assertion.

## 5. Matching lower bound, measured in the input DAG size

For \(n\geq1\) use disjoint atoms \(p_1,\dots,p_n\) and \(q_1,\dots,q_n\). Define
\[
 D_n=\bigvee_{i=1}^n\neg(p_i\leftrightarrow q_i),\qquad
 \varphi_n=\Box D_n\land
 \bigwedge_{i=1}^n\bigl[(q_i\to\Box q_i)\land(\neg q_i\to\Box\neg q_i)\bigr].
\]
Its DAG size is \(O(n)\). Forget all \(q_i\), keeping \(\sigma=\{p_1,\ldots,p_n\}\). For \(\tau\in\{0,1\}^n\) let \(\theta_\tau=\bigwedge_i p_i^{\tau_i}\). The formula \(V_n=\bigvee_\tau\Box\neg\theta_\tau\) says a \(\sigma\)-color is missing from the whole upward cone (including the root). Any model satisfying \(\varphi_n\) must miss the color of the constant \(q\)-vector on its cone. Conversely, when a color is missing, give the \(q_i\) that color constantly on the cone **in the same model**, changing no other valuations. This makes \(\varphi_n\) true at the root, and leaves every conclusion avoiding \(q_i\) unchanged. With finite-frame completeness this proves \(V_n\) is a uniform interpolant, so every uniform interpolant is Grz-equivalent to it.

A finite reflexive total order with one point of each color is a model of \(\neg V_n\) at its least point. If a native modal formula \(C\) is evaluated on a finite reflexive total order at its least point, retain that point and, for each distinct boxed subformula \(\Box A\) of \(C\) with any falsifier of \(A\), the **last** falsifier of \(A\) in the original order. In the resulting suborder, induction preserves the truth of every subformula at every retained point. A true box remains true by induction; a false box at a retained point has a falsifier at or above it, so the last falsifier remains accessible and still falsifies the operand. This suborder has at most one point more than the number of boxed subformulas. Apply this to \(C=\neg I\) in the colored order, where \(I\) is any Grz-equivalent formula to \(V_n\). The suborder still satisfies \(\neg I\), hence \(\neg V_n\), and thus must have at least \(2^n\) points. Therefore \(I\) has at least \(2^n-1\) distinct boxed subformulas when using box as the primitive modality. Equivalently, existential diamonds can be counted instead by retaining the last positive witness for each diamond as well in a mixed primitive language. This gives \(2^{\Omega(n)}\) DAG size for linear-size inputs.

## 6. Short GL variant

The same grouping gives a simplification for finite **strict** partial orders (GL), without the Grz markers and without simultaneous fixed points. Take ordinary Boolean-coherent types, no reflexivity requirements, and let \(B_t\) record only true original boxes. Define \(\operatorname{ok}_B(s)\) to mean \(B\subseteq B_s\) and \(s(A)=1\) for every \(\Box A\in B\). Modify \(L_t\) to include a witness for **every** false box \(b=\Box A\), ranging over types \(s\) with \(\operatorname{ok}_{B_t}(s)\), \(b\in B_s\) and \(s(A)=0\). Thus all witness references are still to strict supersets. Restrict both disjunctions \(F_B,H_B\) to \(\operatorname{ok}_B(s)\). Use the same definitions of \(G_B,P_t,I_\sigma\).

For (1), a maximal falsifier of \(A\) among the strict successors satisfies \(\Box A\) and is \(\operatorname{ok}_{B_t}\), so the witness uses a higher profile; the coverage proof still uses \(G_B\). For (2), now add a child for every strict base successor and for every false-box witness, without a self case. Every child projects to a strict successor, so the tree is finite and its **strict** transitive closure projects forward/back; \(G_B\) propagates by transitivity. Any descendant type has all original positive-box obligations of any ancestor and satisfies their operands by \(\operatorname{ok}\) on its incoming tree edge. The quantification of a true box is only over strict descendants. This supplies the corresponding truth lemma and preserves the same size estimates, including the \(2^{O(m^2)}\) occurrence upper bound. It is a second, simpler upper-bound proof for the already established GL branch, not a separate interpolation question.
