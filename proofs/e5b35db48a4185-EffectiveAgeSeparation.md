# Answer to Mooney-Foley Question 6.7: a pseudofinite structure with no effective age realization

Sources:
- Luke Mooney-Foley, [On Fraïssé Limits and Models of Pseudofinite Theories Arising as Cohesive Products of Finite Structures](https://arxiv.org/abs/2612.27939), §6.2 Question 6.7, Theorem 6.4 and Corollary 6.6 (December 2026).
- Connor M. Lockhart, [Fraïssé limits of hereditary classes with free amalgamation are pseudofinite](https://arxiv.org/abs/2612.25841), Theorem 5.2, Lemma 5.3, Corollary 5.4 (December 2026).

**Claim.** Question 6.7 has an affirmative answer, even in the single-binary-relation language of oriented graphs: there is a countably infinite homogeneous, $\aleph_0$-categorical oriented graph $D$ with a $\Delta^0_2$ theory and the finite submodel property for which a single uniformly decidable sequence of finite structures realizes $D$ over *every* cohesive set, but no uniformly decidable sequence of structures from $\operatorname{Age}(D)$ realizes it over even one cohesive set. This follows by combining the two contemporaneous results above with an effective-age obstruction.

## 1. An effective age is necessary

Let $D$ be any countably infinite structure in a finite relational language. Suppose $(B_i)_{i\in\omega}$ is a uniformly decidable sequence of members of its age and one of its cohesive products is isomorphic to $D$.

For a finite structure $F$, let $\eta_F$ be the existential sentence asserting that a tuple of distinct elements induces a copy of $F$ (include both positive and negative relation facts). Then $F\in\operatorname{Age}(D)$ iff $D\models\eta_F$. By effective transfer for uniformly decidable factors, $D\models\eta_F$ entails that at least one $B_i\models\eta_F$. Conversely, every finite structure embedding into a $B_i$ belongs to the age because $B_i$ does.

We can enumerate all isomorphism types in the age by dovetailing over $i$ and finite structures $F$ in the language, testing $B_i\models\eta_F$ by uniform decidability. This argument does not require being able to compute the full domain size of $B_i$. Thus existence of such an age realization forces $\operatorname{Age}(D)$ to be computably enumerable (as a set of finite labelled structure codes, or equivalently isomorphism types).

Already, Lockhart Corollary 5.4 provides continuum many pairwise nonisomorphic countably infinite homogeneous oriented graphs with the finite submodel property, each having an $\aleph_0$-categorical theory; only countably many ages can be c.e., and the age determines a homogeneous graph up to isomorphism. Hence almost all of these graphs provide an example answering Q6.7, using Mooney-Foley Corollary 6.6(1). We next give an explicit example with the stronger $\Delta^0_2$ requirement.

## 2. Explicit construction with finite submodels

Fix a computable enumeration $(T_n)_{n\ge7}$ of Henson's antichain of tournaments: on $\{1,\dots,n\}$, direct each consecutive pair forward, direct $1\to n$, and direct all other pairs backward. Lockhart Lemma 5.3 proves that $T_m$ embeds into $T_n$ iff $m=n$.

Let $K=\{e:\varphi_e(e)\downarrow\}$ be the ordinary halting set and consider the class $\mathcal K$ of finite oriented graphs omitting every $T_{e+7}$ with $e\in K$. It is hereditary, has arbitrary finite edgeless members, and has free amalgamation: an omitted tournament cannot meet both sides outside the common base, where there are no edges. Its countable generic $D$ is homogeneous with age $\mathcal K$; it is infinite and $\aleph_0$-categorical because every tuple of fixed length has one of finitely many atomic diagrams, each determining an automorphism orbit. By Lockhart Theorem 5.2, $D$ has the finite submodel property (even over finite parameters), and consequently $\operatorname{Th}(D)$ is pseudofinite.

By the antichain property,
$$
T_{e+7}\in\mathcal K\quad\Longleftrightarrow\quad e\notin K.
$$
If the age were c.e., the uniformly computable codes of $T_{e+7}$ would enumerate the complement of the halting set, which is impossible. For example, one could run the age enumeration and the halting enumeration in parallel to decide whether $e\in K$. Section 1 excludes any realization by uniformly decidable age factors.

## 3. $\Delta^0_2$ theory and universal arbitrary-factor realization

The age is decidable with oracle $0'$: given a finite oriented graph on $N$ vertices, only the tournaments with $e+7\le N$ need be considered, and the embedding test is finite. Test membership in $K$ for those finitely many indices using the oracle. Reject any forbidden embedding and accept otherwise.

The theory of the homogeneous generic is likewise computable in $0'$. Here is an explicit procedure. For each tuple length $k$, the finite full atomic diagrams of $k$-tuples (including possible equalities between coordinates) are effectively enumerable; retain precisely the ones whose induced finite structures lie in $\mathcal K$, using the age oracle. These are exactly the realized diagrams. By homogeneity they determine complete types. Compute the truth sets of formulas on diagrams by induction. Atomic formulas and Boolean operations are immediate. For an existential quantifier, a tuple satisfies it iff some retained diagram of length $k+1$ extending the given diagram satisfies its matrix. The forward implication is evident. For the reverse, realize the longer diagram in $D$ and carry its prefix to the original tuple by an automorphism, which exists by homogeneity. This algorithm terminates using finite diagrams at each stage and finitely many oracle calls. Thus $\operatorname{Th}(D)\le_T0'$, i.e. it is $\Delta^0_2$.

Mooney-Foley Corollary 6.6(2) now gives a uniformly decidable sequence $(A_i)$ of arbitrary finite oriented-language structures whose cohesive product over every cohesive set models $\operatorname{Th}(D)$. Cohesive products are at most countable; this theory includes the sentences asserting arbitrarily large finite cardinality, and its countably infinite model is unique. Therefore every such cohesive product is isomorphic to $D$. No age-restricted uniformly decidable sequence can even yield one copy, by Sections 1 and 2.

## 4. Exact criterion throughout the tournament family

For arbitrary $I\subseteq\omega$, replace $K$ by $I$ in the definition of the forbidden tournaments, and write $D_I$ for the resulting generic. The age and complete theory both have Turing degree exactly that of $I$: the finite avoidance test and diagram induction work with oracle $I$, while the existential tournament sentences recover its complement. In particular the example above has exactly degree $0'$.

Moreover the age is c.e. iff $I$ is co-c.e. Necessity uses the tournament antichain. For sufficiency, on a candidate finite oriented graph list the finitely many $T_{e+7}$ embedding in it, and wait for all their indices to appear in the enumeration of $\omega\setminus I$; accept precisely when they all do. This gives a c.e. age. By Lockhart's finite submodel property, each finite fragment of the theory then has a model in this effectively enumerable age. Enumerate finite representatives of the age with uniformly decidable finite diagrams and use Mooney-Foley Theorem 6.4(1) to obtain a cohesive product realizing $D_I$. Thus an age-restricted uniformly decidable realization exists exactly when $I$ is co-c.e. For arbitrary-factor realizations there is always at least one cohesive product isomorphic to $D_I$, and one sequence works over all cohesive sets exactly when $I\le_T0'$, by Corollary 6.6 and the exact theory degree above.

## 5. Scope and attribution

This settles the effective separation in Question 6.7, including the optional stronger requirement on the theory and every cohesive set. It does **not** give a counterexample to the separate classical question asking if the finite model property implies the finite submodel property: our example deliberately possesses both. Its obstruction is effectiveness of the age, not lack of finite submodels. It is a short consequence of Lockhart's recent theorem and Mooney-Foley's characterization, neither of whose main results is reproved or claimed as new here; searches for a direct public answer to Q6.7 did not reveal one. Paper proof, awaiting external review and eventual Lean formalization.
