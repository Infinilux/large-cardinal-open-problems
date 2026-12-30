# Goldstern's principle for every C-set

**Candidate ZFC proof of Goto, Problem 5.4, with a stronger general theorem.**
Paper: Tatsuya Goto, *Goldstern's Principle with respect to Hausdorff Measures*,
[arXiv:2512.22852v5, 8 February 2026, §4.1 and Problem 5.4, p.13](https://arxiv.org/pdf/2512.22852v5#page=13).
The problem asks whether \(\mathrm{GP}(\mathcal A(\sim\mathcal A(\boldsymbol\Pi^1_1)))\) holds for Lebesgue measure.
We prove the affirmative answer for the entire classical class of C-sets, the smallest sigma-algebra containing the Borel sets and closed under Souslin's operation.
No determinacy or large-cardinal hypothesis is used. This is paper mathematics, not a Lean verification or an externally reviewed publication.

## 1. Expressions

Work in ZFC on finite products of the Baire and Cantor spaces. A C-expression is a countable well-founded rooted tree of operations:
clopen predicates, complements, and Souslin operations
\[
\mathcal A(E_s:s\in\omega^{<\omega})=
\bigcup_{z\in\omega^\omega}\bigcap_{n<\omega} E_{z\upharpoonright n}.
\]
Countable unions and intersections may either be primitive or encoded by these operations. Clopen predicates and countable operations generate all Borel sets; attaching countably many well-founded expression trees below a new root preserves well-foundedness. Consequently every C-set has such an expression, coded by a real (with clopen codes at leaves). In particular the class in Problem 5.4 lies in C. Coordinate substitutions, taking sections, finite Boolean combinations, and products with Borel constraints preserve these codes.

We need two separate facts. The first ensures that **null sections** remain null in a forcing extension; the second ensures that **monotonicity itself** remains true. Merely knowing that each separate set is Lebesgue measurable does not give either of these two uniform facts.

## 2. A uniform measure certificate

**Lemma 1.** Fix a valid C-expression \(e\) for \(A\subseteq\omega^\omega\times2^\omega\). In every model containing this code,
\[
\mu(A_x)>0
\quad\Longleftrightarrow\quad
\exists w\ R(e,x,w),
\]
where \(R\) is a \(\boldsymbol\Pi^1_1\) predicate in the displayed real parameters. In particular, \(\forall x\ \mu(A_x)=0\) is expressible by a \(\boldsymbol\Pi^1_2\) sentence with parameter \(e\). The expression is evaluated naturally in each model, not restricted to old reals.

**Proof.** At every subexpression node \(t\), write \(V_t\) for the value of that subexpression in the section at \(x\). A certificate supplies well-founded Borel codes for \(L_t,U_t\subseteq2^\omega\); they are intended to satisfy \(L_t\subseteq V_t\subseteq U_t\). At a leaf check that both bounds coincide with its clopen section (or simply use that section for both). At a complement node with child \(s\) check the Borel inclusions \(L_t\subseteq 2^\omega\setminus U_s\) and \(2^\omega\setminus L_s\subseteq U_t\).

At a Souslin node with children indexed by finite strings \(s\), let
\[
D^-=\mathcal A(L_s),\qquad D^+=\mathcal A(U_s).
\]
These two are analytic, since the inputs here are Borel. Require \(D^+\subseteq U_t\). For the lower inclusion, supply compact sets \(K_j\) in a closed presentation \(F^-\subseteq 2^\omega\times\omega^\omega\) of \(D^-\), and require
\[
K_j\subseteq F^-\quad(j<\omega),\qquad
L_t\subseteq\bigcup_j p(K_j).
\]
Here \(p\) is projection to \(2^\omega\). These tests imply \(L_t\subseteq D^-\) and \(D^+\subseteq U_t\), hence soundness of the intended inclusions at the node, given the child inclusions.

For precision about complexity and uniformity, use Borel codes consisting of well-founded trees of clopen leaves, complements and countable unions. Evaluation of a Borel code at an input has a certificate consisting of truth bits for each node and a child index witnessing each true union. A false union requires all child bits false, and a complement requires opposite bits. All checks are countably many finite or arithmetic conditions. One may thus use a closed presentation of \(D^-\) by coding a branch \(z\) as well as positive evaluation certificates for the Borel codes \(L_{z\upharpoonright n}\), for every \(n\). This is obtained directly from the syntax, without a test of equality of arbitrary analytic sets. The same works for \(D^+\).

The well-foundedness tests on the Borel codes are \(\Pi^1_1\). A counterexample to any Borel inclusion is existential over a real plus Borel evaluation certificates, hence analytic. A counterexample to \(D^+\subseteq U_t\) has a branch and an evaluation certificate of nonmembership in \(U_t\), also analytic. Compact sets \(K_j\) can be coded by finitely branching trees on the countable product of digit alphabets, with finite prefix projections; their projections are compact, uniformly coded. The inclusion \(K_j\subseteq F^-\) has a \(\Pi^1_1\) test (any failure has a real witness), as does the Borel inclusion \(L_t\subseteq\bigcup_j p(K_j)\). The whole collection of these requirements, over countably many nodes, is therefore \(\Pi^1_1\) after the certificates have been supplied as one real. No requirement of the form “arbitrary Borel set is contained in an analytic set” is left in the verifier.

Soundness follows by induction on the well-founded expression tree, using monotonicity of the Souslin operation in every argument. For completeness, construct the certificates bottom-up by well-founded recursion, requiring additionally \(\mu(U_t\setminus L_t)=0\). At complements this follows by taking complements of the opposite bounds. At a Souslin node, by induction
\[
D^+\setminus D^-\subseteq \bigcup_s(U_s\setminus L_s),
\]
since outside this countable exceptional union every input has the same truth value. The right-hand side is null. Both \(D^-,D^+\) are analytic and therefore measurable. For each \(j\) choose a compact \(K_j\subset F^-\) whose projection has measure within \(2^{-j}\) of \(\mu(D^-)\). This uses the usual compact approximation theorem for projections of closed sets (Kechris, *Classical Descriptive Set Theory*, Thm. 29.27, also Fact 4.2 in Goto v5). Take \(L_t=\bigcup_j p(K_j)\) and take a Borel hull \(U_t\) of \(D^+\) of equal measure. These choices satisfy all tests and the null-difference requirement. This works on all countably many nodes, including arbitrary countable well-founded ranks; no finite-depth assumption was used.

Finally require an additional compact subset \(H\subseteq L_{\rm root}\) with \(\mu(H)>0\). The positivity test on a compact subset of Cantor space is arithmetic in its tree code (finite cylinder estimates); inclusion into the Borel lower bound is \(\Pi^1_1\). By inner regularity this additional witness exists exactly when the lower bound is positive. Soundness and the equal-measure construction show that this is equivalent to positivity of the actual C-section. Incorporate it into \(w\). This proves Lemma 1. \(\square\)

Notice that this is not a claim that all projective measure predicates are \(\Sigma^1_2\); the countably many children at a Souslin node, and the well-founded countable code, are essential.

## 3. Absoluteness of emptiness and inclusion

**Lemma 2.** If \(E\) is given by a C-expression in \(V\), its emptiness and membership of ground-model points are absolute between \(V\) and an extension by any fixed set forcing, when the expression is evaluated naturally in the extension.

**Proof.** We give a certificate tree construction to make the specific interpretation explicit. For a point \(u\), assign a truth bit to each node. At clopen nodes evaluate the predicate, at complements invert the bit, and at an \(\mathcal A\)-node let \(T\subseteq\omega^{<\omega}\) be the tree of finite strings all of whose relevant initial-segment children were marked true. A true bit requires a branch through \(T\). A false bit requires a strictly decreasing ordinal-valued rank on extensions in \(T\). Either the tree has a branch or it is well-founded and has a rank with countable ordinal values. These are exclusive, and the countable well-founded expression determines the correct flags. Include in one certificate the flags, all chosen branches, and all rank maps at false nodes.

Fix an ordinal \(\gamma\) in the ground model large enough that \(\omega_1\leq\gamma\) in every extension by the chosen forcing; for Laver forcing one can take \(\gamma=\omega_1^V\) since it is proper. For each of the two possible root bits take the tree of finite approximations to \(u\) and its certificate, with ranks less than \(\gamma\). The verification constraints are local: evaluation of a clopen leaf, a branch's membership at each finite length, and the strict rank inequalities on each pair of tree nodes. Encode countably many coordinates into an omega sequence (ordinal coordinates use the discrete alphabet \(\gamma\)); prohibit a finite approximation when a verification constraint is already violated. All certificates are therefore branches of a ground-model tree on a set alphabet; conversely every infinite branch passes every constraint. In both universes the ranks suffice and countable choice supplies certificates whenever the expression has the stated truth value. Induction along the expression tree proves that these two trees project exactly onto the value and its complement, respectively. The recursion tree itself remains well-founded by its ground-model rank. This is also the elementary complementing-tree explanation of the known closure of universally Baire sets under Souslin's operation.

A ground-model tree on a set alphabet with no branch is well-founded and has an ordinal rank which survives forcing. A ground-model branch also survives. Consequently emptiness of either such projection is absolute. Apply the same construction with a fixed ground-model point \(u\) to compare its membership. \(\square\)

In particular, if \(A\subseteq\omega^\omega\times2^\omega\) is C and \(\forall x,x',y\,[x\leq x'\land (x,y)\in A\Rightarrow (x',y)\in A]\) holds in \(V\), the set of violating triples is a C-set obtained from the given code by preimages, complements, and a Borel inequality. It is empty in \(V\), so it is empty in the extension. This step is needed: simply classifying the set by its projective complexity would not make monotonicity Shoenfield-absolute at the higher levels.

## 4. Goldstern's principle

**Theorem.** If \(A\subseteq\omega^\omega\times2^\omega\) is a C-set, \(A_x\) is Lebesgue null for every \(x\), and \(x\le x'\) (pointwise) implies \(A_x\subseteq A_{x'}\), then \(\bigcup_x A_x\) is Lebesgue null.

**Proof.** Force with a Laver real \(d\). Laver forcing is proper, adds an eventually dominating real over the ground model, and preserves the Lebesgue outer measure of all ground-model subsets of \(2^\omega\) (Woodin/Judah–Shelah; the same preservation theorem is used in Goto [arXiv:2206.08147v4 Theorem 3.4](https://arxiv.org/pdf/2206.08147v4#page=4)).

By Lemma 1 and Shoenfield absoluteness, \(\forall x\ \mu(A_x)=0\) remains true in \(V[d]\). By Lemma 2 the original monotonicity also holds in \(V[d]\), and membership of old pairs in the relation is preserved. For every \(x\in V\cap\omega^\omega\), choose a finite modification \(d_s\) of \(d\) that pointwise dominates \(x\). If \(y\in A_x^V\), then \(y\in A_x^{V[d]}\subseteq A_{d_s}^{V[d]}\). There are only countably many finite modifications of \(d\), uniformly enumerated by finite strings. Thus
\[
\left(\bigcup_{x\in\omega^\omega} A_x\right)^V
\subseteq\bigcup_{s\in\omega^{<\omega}} A_{d_s}^{V[d]}.
\]
The right-hand side is null in the extension. The ground-model union was a set in \(V\), whether or not it was known to be measurable. Preservation of its outer measure implies that it already had outer measure zero. \(\square\)

**Corollary.** Goto's Problem 5.4 has an affirmative ZFC answer, and the conclusion holds for every countably iterated combination of complementation, countable Boolean operations and Souslin operations applied to Borel sets. There is no claim for all \(\Sigma^1_2\) sets or for the Hausdorff-measure variant: the compact approximation and outer-measure preservation used here are the Lebesgue ones.

## 5. Prior work, scope and audit

* Goto's v5 Theorems 4.1 and 4.3 prove GP for \(\mathcal A(\Pi^1_1)\) and its complement, respectively, using measure approximation. Those results and the original Goldstern theorem are credited; the new inference here is the uniform bottom-up Borel-sandwich certificate for arbitrary C-expressions, and the explicit forcing-absolute monotonicity step.
* The closure of measurable sets under the Souslin operation is classical (Kechris §§29.C–D, notably Thm. 29.13 and Cor. 29.15); likewise universally Baire sets form a sigma-algebra closed under this operation (Fremlin, [Topological spaces after forcing, §1A](https://www1.essex.ac.uk/maths/people/fremlin/n05622.ro.pdf#page=2)). Lemma 2 is included solely to verify the natural interpretation, not as a priority claim about universal Baireness.
* Searches on the exact arXiv identifier, the author, C-sets, the question number, and public Hexagon/WRS/aiXiv indices on 2026-12-30 did not locate an exact prior answer. Those public indices are not exhaustive, and priority is provisional. The latest located original is v5, which still asks Problem 5.4. No claim about other numbered questions in that paper is made.
* Dependencies: ZFC, classical Borel/analytic coding and compact projection approximation, Shoenfield absoluteness, Laver outer-measure preservation. Both absoluteness steps have been separately checked on all code ranks. This is a complete candidate paper proof of the stated question, not formalized in Lean.
