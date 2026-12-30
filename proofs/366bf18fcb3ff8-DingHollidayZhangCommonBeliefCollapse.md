# The exact collapse pattern after adjoining common belief

**Status:** complete paper proof, pending independent review.

**Source and scope.** Ding, Holliday and Zhang, [*When Do Introspection Axioms Matter for Multi-Agent Epistemic Reasoning?*](https://doi.org/10.4204/EPTCS.297.9), TARK 2019, Definitions 5.1–5.3 and §6, pp. 131–134 ([arXiv:1907.09101](https://arxiv.org/abs/1907.09101)). Their §6 asks whether the smaller common-belief fragment collapses CKD4 to CKD and conjectures that with infinitely many agents one or both common-belief fragments will have the same collapsing power as the ordinary alternating fragment. We answer both and determine the equality classes of **the 15 logics of their Figure 1**, not arbitrary extensions or all intermediate languages. Our statements are about their semantic validities; no infinite-agent Hilbert completeness theorem is needed.

## Result

Write F for their smaller fragment $L_{\rm alt}C^p$, the Boolean closure of the ordinary agent-alternating formulas and formulas having only $C$ as modality. Nested $C$'s are permitted in pure $C$-formulas. Write $C_{\rm alt}$ for their larger fragment allowing $C$ to appear inside, or take scope over, agent modalities, with their Definition 5.3 grammar. The modality $C$ uses the **positive** reachability relation of the union of the agent relations. Write `CL|F` for the restriction to $F$ of common-belief validities over the frames validating $L$; similarly for $C_{\rm alt}$. As in the paper, $|A|\ge 2$.

* For finite $A$, the 15 restrictions to $F$ are pairwise different.
* For infinite $A$, the only equalities between distinct logics in the list on $F$ are
$$
    CK|F=CK4|F,\qquad CK5|F=CK45|F,\qquad CKD5|F=CKD45|F.
$$
* On $C_{\rm alt}$, all 15 restrictions are pairwise different for **every** $A$ with $|A|\ge 2$.

In particular CKD4 does not collapse to CKD even in $F$ and even for infinitely many agents. The infinite-agent conjecture fails for both fragments, but adding transitivity alone, without seriality or negative introspection, does become invisible to $F$ for infinite $A$.

## 1. Formulas that separate

Let `◇_C ψ := ¬C¬ψ`. Agent $a\in A$ is fixed.

**Serial transitivity with arbitrary $A$.** The $F$-formula
$$
  \Box_a p\ \longrightarrow\ \neg C(p\to C\neg p)
$$
is valid whenever $R_a$ is serial and transitive. If $\Box_a p$ holds at $x$, choose $xR_a yR_a z$. Both $y$ and $z$ satisfy $p$, the latter by transitivity. Hence $y$ refutes $p\to C\neg p$ and is positively reachable from $x$. For a serial countermodel put every agent relation equal to the three arrows $x\to y\to z\to z$, and let only $y$ satisfy $p$. At $x$, $\Box_a p$ holds and every reachable $p$-world has only non-$p$ worlds positively reachable from it. This directly answers the first §6 question; it does not rely on quantifying or conjoining over the agents.

**Transitivity with finite $A$.** In $F$ consider
$$
  \left(\Box_a p\ \wedge\!
      \bigwedge_{b\in A\setminus\{a\}}
       (\Box_b q\wedge\Box_a\Box_bq)
      \ \wedge\ C(q\to(p\wedge Cp))\right)\longrightarrow Cp .
$$
This is valid when $R_a$ is transitive. In a positive path from the point, if every step is $a$, transitivity makes its endpoint a direct $a$-successor and hence a $p$-point. Otherwise consider the *first* non-$a$ step, of label $b$. Its endpoint satisfies $q$, since the preceding $a$-segment either is empty or contracts to a single step. The $C$-conjunct forces $p$ at that point and its entire positive future. This covers the endpoint of every positive path.

For a countermodel take four points $x,y,z,s$. The $a$-successor rows are $\{y\},\{y,z\},\{y,z\},\{s\}$, respectively; for every $b\ne a$ every row is $\{s\}$. All agent relations are serial and Euclidean. Let $q$ hold only at $s$ and $p$ at $y,s$ but not at $z$. At $x$ the antecedent is true and $Cp$ is false, witnessed by $xR_a yR_a z$. This separates transitivity even in comparison with Euclidean frames; the paper's Proposition 5.5 used a nonserial comparison and Proposition 5.6 needed interaction between $C$ and the agent boxes.

**Negative introspection.** The formula
$$
 (\Diamond_a p\wedge\Diamond_a\neg p)
   \longrightarrow \Diamond_C(p\wedge\Diamond_C\neg p)
$$
is the witness of the paper's Proposition 5.4. Euclideanness gives an $a$-edge from the $p$-successor to the non-$p$-successor. For the stronger comparison needed here, on three points let every agent share the serial transitive fork $x\to y,z$, with loops at $y,z$ and no further edges. Only $y$ satisfies $p$. The antecedent holds at $x$ and the consequent fails. This separates the Euclidean logics from the serial/transitive comparison logics in their same alternating-equivalence classes.

**Symmetry.** The pure $C$-formula $p\to C\Diamond_Cp$ holds if the agent relations are all symmetric, since their union's positive closure is symmetric. It fails at $x$ in the two-point model with $p$ only at $x$ and all agent relations $\{(x,y),(y,y)\}$; these relations are serial, transitive and Euclidean. Thus each symmetry logic in either alternating-equivalence class is distinct from the other members of that class.

**Mixed $C$ with arbitrary $A$.** The $C_{\rm alt}$-formula
$$
  \neg\bigl(\Diamond_a p\wedge\Box_a p\wedge C(p\to\Diamond_a\neg p)\bigr)
$$
is valid when $R_a$ is transitive, without assuming seriality. Indeed the first conjunct supplies an $a$-successor satisfying $p$, the third then supplies its $a$-successor not satisfying $p$, and this contradicts the second by transitivity. It fails in the four-point Euclidean serial model for the finite transitivity separator, for any $A$, when only $y$ satisfies $p$. In that assignment $z$ is a non-$p$ $a$-successor of $y$, and no other point can make the conditional under $C$ false. The formula names only $a$ and obeys Definition 5.3: no occurrence of an $a$-modality scopes over another. Thus the finite conjunction over other agents is unnecessary once the larger fragment is allowed.

## 2. Infinite agents: the positive boundaries

### 2.1. No frame assumptions initially

Let $|A|$ be infinite, let $\varphi\in F$, and let $M,u$ be any pointed model. Let $S\subset A$ be the finite set of explicit agent names in $\varphi$, and take $b\in A\setminus S$. On $N=(S\cup\{*\})\times W_M$ use the projection $\pi(i,x)=x$ and pull back all propositional valuations. Let the new designated point be $(*,u)$. For $a\in S$, define
$$
   (i,x)R'_a(j,y)\quad\Longleftrightarrow\quad
    i\ne a,\; j=a,\;xR_a y.
$$
This relation is transitive because a two-edge $a$-path is impossible. Define $(i,x)R'_b(j,y)$ iff $y$ is positively reachable from $x$ in $M$, and let all other relations be empty. The $b$-relation is transitive.

Induction on an ordinary alternating subformula proves agreement at state $(i,x)$ with $x$, whenever its outermost agent steps along every branch, if any, are different from $i$ and the formula uses only names from $S$. In the modal step $a\ne i$, the available successor projections are exactly the old $a$-successors and the next state has label $i=a$. Boolean steps preserve the applicable condition. At the designated point the condition holds for every alternating constituent of $\varphi$.

Every new edge projects to an old positive path, and every old positive path is realised from any state with that source projection by a single $b$-edge to a state projecting to its endpoint. Thus every point has exactly its old projected $C$-successors. This proves, by an independent induction including nested $C$, agreement for all pure $C$-constituents. Boolean closure gives agreement on $\varphi$. The new frame is transitive and conversely every transitive frame is an unrestricted frame. Hence CK and CK4 agree on $F$.

### 2.2. Euclidean frame assumptions initially

Assume $M$ is Euclidean, with seriality optional. This time we keep all new relations Euclidean and transitive. Use two disjoint spare copies of the whole agent set inside $A\setminus S$, possible since $A$ is infinite and $S$ is finite. Write `a⁰,a¹` for the two copies of each old $a$; no spare name equals an explicit name. On the set $B=S\cup\{a^0,a^1:a\in A\}$ of useful new labels define a map $h:B\to A$ sending $a^i$ to $a$ and acting as the identity on $S$.

Take the alternating-history tree rooted at $u$. A child of history $s$ ending at old world $x$ is $s^{\frown}(c,y)$, with $c\in B$ different from the most recent label of $s$ and (xR_{h$c$}y). Let the projection $\pi(s)$ be its last old world. In the resulting Kripke model, for each $c\in B$:

* from a history not ending in $c$, its $R'_c$-row is all its $c$-children;
* from a history ending in $c$, its $R'_c$-row is all its $c$-siblings, including itself; these are exactly the $c$-children of its parent.

Every edge of label $c$ leads to a history whose $c$-row is the same as the source's $c$-row. This proves both transitivity and Euclideanness. If $M$ is serial, all such rows are nonempty: either an old successor gives a child, or the history itself is a sibling. For every unused name in $A\setminus B$, copy the relation of one fixed useful spare label. This adds no new union edges and preserves seriality when required.

The projection sends *every* new edge to a genuine old edge (of its assigned label, or the fixed spare label for an unused name). For a child edge this is the definition. For a sibling edge, the parent projects to $x$ with (xR_{h$c$}y) and (xR_{h$c$}z) for the two siblings; Euclideanness gives (yR_{h$c$}z), including when $y=z$. Thus no new positive reachability is introduced even though $C$ sees every relation. Conversely, to lift any finite old path starting at $\pi(s)$, at each step of label $a$ choose either $a^0$ or $a^1$ different from the last new label used (or from the last label of $s$ at the first step). This lifts the step as a child edge, and therefore the whole path. The same induction as before preserves pure $C$ and ordinary alternating constituents separately: at an enabled explicit label $a\in S$, the histories move precisely to $a$-children projecting to all $R_a$-successors. Again $\varphi$ has the same truth value. This proves the asserted equalities CK5/CK45 and CKD5/CKD45.

## 3. Why the lists are exact

Theorem 3.6 of the source determines exactly the equality classes on the ordinary alternating fragment. Since that fragment is contained in $F\subseteq C_{\rm alt}$, only two classes can contain any new equality:
$$
 \{K,K4,K5,K45,KB\},\qquad
 \{KD,KD4,KD5,KD45,KDB\}.
$$
Outside these classes the source already separates all logics by ordinary alternating formulas, which are unchanged by the common-belief expansion.

In each class the symmetry formula separates its symmetry member from all others, and the Euclidean separator distinguishes the members with 5 from the remaining nonsymmetric members without 5. For finite $A$, the finite transitivity formula separates the two remaining members with 5 from one another and likewise separates the two remaining members without 5. Hence all classes are singletons. For infinite $A$, the positive equalities in §2 hold, and the serial transitivity formula distinguishes KD from KD4. These are precisely the three stated equalities. Finally the mixed $C$ formula separates all three pairs that remain equal on $F$ for infinite $A$. This establishes all three classifications. The result concerns equality of restrictions, not the complete inclusion order among all distinct restrictions.

No later result addressing these exact questions was located in title, citation and broader phrase searches. The positive proof of §2.2 uses the authors' own sibling construction (their Proposition 3.7); its extra ingredients are projection through the original Euclidean relations and the two spare copies guaranteeing reachability back for common belief.
