# Nonamalgamable exact pairs for Cohen, collapse and higher Cohen extensions

**Source:** Miha E. Habič, Joel David Hamkins, Lukas Daniel Klausner, Jonathan Verner and Kameryn J. Williams, *Set-Theoretic Blockchains*, Arch. Math. Logic **58** (2019), 965–997, [DOI:10.1007/s00153-019-00672-Z](https://doi.org/10.1007/s00153-019-00672-Z); [arXiv:1808.01509v5](https://arxiv.org/pdf/1808.01509v5), Definition 6.5, Theorem 6.6 and Questions 6.13–6.14 (PDF p.23 for the questions).
Question 6.13 asks whether an exact pair can be nonamalgamable. Question 6.14 asks whether forcing notions other than Cohen real forcing exhibit exact pairs.

**Answers.** Both affirmative. Every strictly increasing countable Cohen tower has a nonamalgamable exact pair of Cohen extensions. Also, every collapse \(\operatorname{Coll}(\omega,\lambda)\) for an uncountable ground cardinal \(\lambda\), and every higher Cohen forcing \(\operatorname{Add}(\mu,1)\) for an uncountable ground regular cardinal \(\mu\), exhibits nonamalgamable exact pairs. We prove a single result encompassing these examples by adapting the source's exact-pair construction, encoding forbidden information in the last discrepancies between the two generic matrices. This argument concerns exact pairs for towers of generic extensions, not arbitrary pairs of prescribed forcing extensions.

## 1. Forcing setup and the general theorem

Let \(M\) be a countable transitive model of ZFC, \(\mu\) an infinite regular cardinal of \(M\), and \(\Lambda\ge2\) a nonzero ordinal of \(M\) with at least two elements. All regularity and size assertions concerning forcing conditions are evaluated **in \(M\)**. Put
\[
 \mathbb P=\operatorname{Fn}_{<\mu}(\mu,\Lambda)^M,\qquad
 \mathbb Q=\operatorname{Fn}_{<\mu}(\mu\times\mu,\Lambda)^M,
\]
ordered by extension (a stronger condition has a larger domain), and for \(\alpha<\mu\) put
\[
 \mathbb Q_\alpha=\operatorname{Fn}_{<\mu}(\alpha\times\mu,\Lambda)^M.
\]
The first coordinate of the \(\mathbb Q\)-matrix is its column index. The regularity of \(\mu\) in \(M\) ensures that each condition uses a bounded set of columns; \(\mathbb Q\) and each \(\mathbb Q_\alpha\) are \(<\mu\)-closed in \(M\). A bijection of \(\mu\times\mu\) with \(\mu\) in \(M\) gives \(\mathbb Q\cong\mathbb P\); likewise \(\mathbb Q_\alpha\cong\mathbb P\) whenever \(0<\alpha<\mu\).

Assume we are given externally a function \(a:\mu\times\mu\to\Lambda\) such that \(a\upharpoonright(\alpha\times\mu)\) is \(\mathbb Q_\alpha\)-generic over \(M\) for every \(\alpha<\mu\). A full \(\mathbb Q\)-generic matrix is one way to obtain such a function, but full genericity is not assumed. Write
\[
 K_\alpha=M[a\upharpoonright(\alpha\times\mu)],
 \qquad \alpha<\mu .
\]
Each \(K_\alpha\) is a forcing extension of \(M\), and for \(\alpha<\beta<\mu\) the full projection to \(\beta\) is a product-generic extension of the projection to \(\alpha\). This gives a strictly increasing tower, because forcing on any nonempty set of the remaining columns is nontrivial.

**Theorem.** There are two \(\mathbb Q\)-generic matrices \(d_0,d_1\) over \(M\) such that:
1. \(K_\alpha\subseteq M[d_0]\cap M[d_1]\) for every \(\alpha<\mu\).
2. Every model in the full set-generic multiverse of \(M\) which is contained in both \(M[d_0]\) and \(M[d_1]\) is contained in some \(K_\alpha\).
3. No transitive model of ZFC of ordinal height \(\operatorname{Ord}^M\) contains both \(d_0\) and \(d_1\).

In particular \(M[d_0]\) and \(M[d_1]\) are distinct, form an exact pair for the specified tower in the sense of source Definition 6.5, and are nonamalgamable even in the full generic multiverse.

## 2. Two preparations

### 2.1 Bounded restrictions of the original matrix

A \(<\mu\)-closed set forcing over \(M\), for \(\mu\) regular in \(M\), adds no sequences of ordinals of any length \(\nu<\mu\) in \(M\). Indeed a descending recursion deciding the \(\nu\) entries of a name for such a sequence, with lower bounds at limits and a final lower bound, produces a condition deciding the entire sequence. Regularity of \(\mu\) gives the required conditions. For \(\mu=\omega\) this is just absoluteness of all finite ordinal sequences.

Consequently, if \(E\in M\), \(E\subseteq\alpha\times\mu\) has size \(<\mu\) in \(M\), and \(\alpha<\mu\), then
\[
 a\upharpoonright E\in M .
 \tag{1}
\]
Use an enumeration of \(E\) of length \(<\mu\) in \(M\) to read these values inside \(K_\alpha\). For a modification of \(a\upharpoonright(\alpha\times\mu)\) prescribed on such an \(E\), with the prescribed values also in \(M\), the modified matrix is \(\mathbb Q_\alpha\)-generic over \(M\) and generates \(K_\alpha\). To see this, (1) gives the old values in \(M\). At each coordinate in \(E\), transpose its old value with its prescribed value, using the identity if the values agree; outside \(E\) use the identity. These coordinatewise alphabet permutations together define an automorphism of \(\mathbb Q_\alpha\) in \(M\), with inverse also in \(M\). They carry the original generic to the modified generic and allow either matrix to be recovered in the other's extension.

### 2.2 Names and catastrophic information

In \(M\) let \(\theta=\max(\omega,|\mathbb Q|)\). Fix a list, external to \(M\), enumerating all dense open subsets of \(\mathbb Q\) belonging to \(M\), and all ordered pairs of nice \(\mathbb Q\)-names in \(M\) for subsets of \(\theta\). There is such a countable list since \(\mathbb Q,\theta\in M\), the relevant names can be taken from a set in \(M\), and \(M\) is externally countable.

Choose an external real \(z:\omega\to\{0,1\}\) coding a well-order of a subset of \(\omega\) of order type \(\operatorname{Ord}^M\). Such a real exists because \(M\) is a countable transitive model of ZFC. It cannot belong to any transitive ZFC model \(N\) of the same height as \(M\): the coded relation is genuinely a well-order, hence \(N\) would recognize it as a well-order and produce its ordinal order type, necessarily \(\operatorname{Ord}^M=\operatorname{Ord}^N\), which is not an ordinal in \(N\).

Since \(\mu\) is externally a countable limit ordinal with no largest element, choose an external strictly increasing cofinal sequence \((\gamma_n)_{n<\omega}\) in \(\mu\). Define external labels
\[
 \ell(\xi)=
 \begin{cases}
 1+z(n),&\xi=\gamma_n,\\
 0,&\xi\notin\{\gamma_n:n<\omega\}.
 \end{cases}
 \tag{2}
\]
For every bounded initial segment \(\alpha<\mu\), the set \(\{\gamma_n:\gamma_n<\alpha\}\) is finite, because the sequence is strictly increasing and cofinal of order type \(\omega\). Its elements and their finitely many associated bits belong to \(M\). Thus for any \(\alpha<\mu\),
\[
 \ell\upharpoonright\alpha\in M,
 \tag{3}
\]
by constructing the function with default value \(0\) and those finite exceptions. We will not require the full label function to belong to \(M\) or to either endpoint model.

Fix in \(M\) a partition of \(\mu\) into three disjoint unbounded sets \(R_0,R_1,R_2\), for example by the residue modulo 3 of the finite part of an ordinal (write it as a limit ordinal or 0 followed by a finite ordinal). Each part is unbounded since \(\mu\) is an infinite initial ordinal. The partition provides a fixed method of reading a label from an ordinal below \(\mu\).

## 3. Construction of the exact pair

We construct \(d_0,d_1\) in \(\omega\) many external stages. At a stage with cutoff \(\alpha<\mu\), both matrices are completely defined on \(\alpha\times\mu\), and blank above that initial segment. The completed matrices differ from \(a\upharpoonright(\alpha\times\mu)\) on \(<\mu\) coordinates in \(M\), with the modification functions belonging to \(M\). Thus, by Section 2.1, the completed left portions are each \(\mathbb Q_\alpha\)-generic over \(M\) and generate the same model \(K_\alpha\). They have the further invariant, for each completed column \(\xi<\alpha\), that
\[
 \Delta_\xi=\{\eta<\mu:d_0(\xi,\eta)\ne d_1(\xi,\eta)\}
\]
is nonempty and has a largest element \(\delta_\xi\in R_{\ell(\xi)}\). Initially the cutoff is \(0\), and the invariants are vacuous.

Handle the next dense open set \(D\in M\) and the next pair of names \(\sigma,\tau\) from the list (repetition or efficient interleaving is immaterial). Let
\[
 \mathbb Q^{\mathrm{tail}}_\alpha
 =\operatorname{Fn}_{<\mu}([\alpha,\mu)\times\mu,\Lambda)^M.
\]
The forcing \(\mathbb Q\) is the ordinary two-factor product of \(\mathbb Q_\alpha\) and this tail forcing: the union of two conditions of size \(<\mu\) again has size \(<\mu\). The projection of \(D\) to \(\mathbb Q_\alpha\) is dense. Each current left generic meets this projection, so on each side \(i=0,1\) one can choose a finite or \(<\mu\)-sized tail condition \(p_i\) which, together with some condition in its actual left generic, meets \(D\).

Now evaluate the left part of the name \(\sigma\) in the first completed generic, and the left part of \(\tau\) in the second. The product factorization yields corresponding names \(\sigma',\tau'\) for subsets of \(\theta\) with respect to the tail forcing, in the common model \(K_\alpha\). The tail forcing calculated there has exactly the same conditions as in \(M\): \(<\mu\)-closure of \(\mathbb Q_\alpha\) has added no new sequences of ordinals of length \(<\mu\). In particular the selected tail conditions are conditions in \(M\).

Look for an ordinal \(\xi<\theta\) and refinements \(q_0\le p_0,\ q_1\le p_1\) in this tail forcing which force opposite truth values for \(\xi\in\sigma'\) and \(\xi\in\tau'\), respectively. If they exist, choose them. Otherwise keep \(q_i=p_i\). In the latter case, \(p_0\) and \(p_1\) already decide all these membership statements, with the same decisions. To verify this, fix any \(\xi<\theta\); stronger conditions deciding that membership are dense on each side. Pair any one such decision on one side with a decision on the other. If opposite decisions are impossible, every deciding refinement on either side gives exactly the same value, so already \(p_0,p_1\) force that value. Hence, in the no-opposite-decision case, the set
\[
 x_{\sigma,\tau}
 =\{\xi<\theta:p_0\Vdash_{K_\alpha}\check\xi\in\sigma'\}
 \tag{4}
\]
is in \(K_\alpha\), by Separation using the set forcing relation, and is forced to be the value of each name by its corresponding \(p_i\).

Choose a new cutoff \(\beta\) with \(\alpha<\beta<\mu\) that contains every column used by either \(q_i\) strictly below \(\beta\), and also has \(\beta>\gamma_n\) for the current stage index \(n\). This is possible by the regularity of \(\mu\) in \(M\): each \(q_i\) uses a set of column indices of size \(<\mu\) in \(M\), hence bounded. All finitely many bounds being compared are ordinals below \(\mu\).

Complete the two matrices on the entire new column interval \([\alpha,\beta)\), initially by copying \(a\) except at the prescribed coordinates of \(q_0,q_1\) where the appropriate prescribed value is used. For each new column \(\xi\in[\alpha,\beta)\), choose a row index \(\delta_\xi<\mu\) strictly above every row index mentioned by either \(q_0\) or \(q_1\), and with \(\delta_\xi\in R_{\ell(\xi)}\). One can use the least such index for each of the three possible labels. A common bound for all the mentioned row indices exists in \(M\) by regularity, and each \(R_j\) is unbounded. At \((\xi,\delta_\xi)\), the first matrix keeps the value of \(a\); in the second matrix replace that value by a different element of \(\Lambda\) (e.g. replace 0 by 1 and every nonzero value by 0). Both entries were unspecified by the selected conditions. Thus this new column now has a last discrepancy, exactly at \(\delta_\xi\). Every other discrepancy in it is at a row mentioned by one of the conditions, strictly below \(\delta_\xi\). This is the required label.

The modification step respects the genericity invariant on the completely filled initial segment. The conditions \(q_0,q_1\) belong to \(M\), as does the function \(\ell\upharpoonright\beta\) by (3). The added set \(\{(\xi,\delta_\xi):\alpha\le\xi<\beta\}\) belongs to \(M\) and has size \(<\mu\) there; the same is true of the combined modification domains consisting of this set and the domains of \(q_0,q_1\). By (1), \(a\) restricted to this combined domain belongs to \(M\). Therefore the prescribed modifications on the new columns, including the replacements by a different alphabet value, are functions in \(M\) on domains of size \(<\mu\) in \(M\). Combining with the earlier modification functions still has size \(<\mu\) and belongs to \(M\). Section 2.1 applies to the new filled prefixes, so they generate \(K_\beta\) and are each \(\mathbb Q_\beta\)-generic. The discrepancy labels for old columns are unchanged. This finishes the stage; no completed column is ever modified again.

Let \(d_0,d_1\) be the union of the respective matrices over all stages. The cutoffs are cofinal in \(\mu\), so the final matrices are total. Every dense open set on the list was met by a condition in each side which remains part of its final matrix. Thus both matrices give \(M\)-generic filters for \(\mathbb Q\). Every \(\alpha<\mu\) is below some completed cutoff \(\beta\), and the corresponding restriction of either final matrix generates \(K_\beta\). This gives \(K_\alpha\subseteq M[d_0]\cap M[d_1]\).

### 3.1 No additional common subsets of \(\theta\)

Suppose \(x\subseteq\theta\) belongs to \(M[d_0]\cap M[d_1]\), with nice names \(\sigma,\tau\) from \(M\) for the respective values. At the stage handling this pair, the opposite-decision choice could not have been made: if made, both chosen conditions would have persisted into the respective final generics and forced distinct values. Hence the construction was in the no-opposite-decision case. Formula (4) then gives \(x=x_{\sigma,\tau}\in K_\alpha\) for the cutoff at that stage. We conclude that
\[
 \mathcal P(\theta)\cap M[d_0]\cap M[d_1]
 \ \subseteq\ \bigcup_{\alpha<\mu}K_\alpha.
 \tag{5}
\]
This does not assert that the **whole intersection** of the two endpoint models is equal to the union of the tower.

### 3.2 The exact-pair property

First suppose \(W\) is a model of the full generic multiverse with
\[
 M\subseteq W\subseteq M[d_0]\cap M[d_1].
\]
The ordinary intermediate model theorem applied to the set forcing extension \(M[d_0]\) represents \(W\) as \(M[J]\) for a generic filter \(J\) on a complete Boolean subalgebra \(\mathbb C\in M\) of the Boolean completion \(\mathbb B\in M\) of \(\mathbb Q\). The algebra \(\mathbb B\) has a dense subset of size at most \(\theta\) in \(M\). Let \(E\) be such a dense set of nonzero elements. For each \(b\in E\), form the least element \(\pi_{\mathbb C}(b)\in\mathbb C\) above \(b\), which exists by completeness. It is nonzero. Given any nonzero \(c\in\mathbb C\), choose \(b\in E\) with \(0<b\le c\); then \(0<\pi_{\mathbb C}(b)\le c\). So the set of these projections is dense in \(\mathbb C^+\) in \(M\), and has size at most \(\theta\).

Fix in \(M\) a surjection \(e:\theta\to E_{\mathbb C}\) onto this nonempty dense set. The subset \(x=\{\xi<\theta:e(\xi)\in J\}\) belongs to \(W\). It determines \(J\): a generic filter on \(\mathbb C\) is the upward closure of its intersection with a dense subset of \(\mathbb C^+\). For any \(c\in J\), density of the elements below \(c\) or incompatible with \(c\) ensures that the generic contains some dense-set element below \(c\). Consequently \(W=M[x]\). Since \(x\subseteq\theta\) is common to the two endpoint extensions, (5) gives \(x\in K_\alpha\) for some \(\alpha<\mu\), and \(W\subseteq K_\alpha\).

Finally consider any model \(U\) of the **full** generic multiverse contained in both endpoint models, without assuming \(M\subseteq U\). The two models \(M,U\) are amalgamable since \(M[d_0]\) is a common upper bound. By the source's Proposition 6.4 (finite amalgamable families in the full generic multiverse have a least upper bound), their least upper bound \(W=M\vee U\) exists. Each of \(M[d_0]\) and \(M[d_1]\) is an upper bound of \(M,U\), so \(W\) is contained in both. Also \(M,U\subseteq W\). Applying the preceding argument to \(W\) yields \(U\subseteq W\subseteq K_\alpha\) for some \(\alpha<\mu\). This proves exactness with the full multiverse quantifier, not just among extensions above \(M\).

### 3.3 Nonamalgamability

In every column \(\xi<\mu\) of the final matrices, the discrepancy set has a largest element \(\delta_\xi\) whose membership in the fixed ground partition \(R_0,R_1,R_2\) gives \(\ell(\xi)\). In a candidate transitive ZFC model of height \(\operatorname{Ord}^M\) containing both matrices and \(M\), the discrepancy sets and their maxima are computed absolutely. The fixed partition is in that model; indeed it can also be defined from the ordinals alone. Replacement therefore recovers the entire label function (2). Its nonzero set, ordered by the ordinal order, has genuine order type \(\omega\), so by enumerating it in increasing order we recover
\[
 z(n)=\ell(\gamma_n)-1
\]
for each \(n\). This contradicts the choice of catastrophic real \(z\). The same argument excludes any transitive ZFC model of that height containing both matrices, even without assuming it contains \(M\), because the partition is ordinal-definable and both matrix domains determine the actual ordinal \(\mu\). Thus they have no common upper bound in the full generic multiverse, whose models all have the same ordinal height.

This completes the proof of the theorem.

## 4. Application to Question 6.13: Cohen towers

Let
\[
 M[c_0]\subsetneq M[c_1]\subsetneq M[c_2]\subsetneq\cdots
\]
be any strictly increasing tower of Cohen extensions of \(M\). Exactly as in the source Theorem 6.6, factor the successive extensions by Cohen forcing. The quotient of the Cohen Boolean algebra over an intermediate model has a countable dense subset in that intermediate model. If the resulting extension is proper, its generic is on an atomless part of this separable Boolean algebra; the atomless separable forcing is equivalent to Cohen forcing. Thus there are generators \(a_n\in 2^\omega\) such that every finite list of them is product-Cohen generic over \(M\) and
\[
 M[a_0,\ldots,a_n]=M[c_n]\qquad(n<\omega).
\]
Here the matrix with \(n\)-th column \(a_n\) need not be globally product-generic. Its bounded finite-column projections have precisely the needed genericity.

Apply the theorem with \(\mu=\omega,\ \Lambda=2\). The forcing \(\mathbb Q\) is the usual countable product of Cohen bits with finite conditions, equivalent to a single Cohen real. The theorem gives a nonamalgamable exact pair of Cohen extensions for the tower. The addition of \(K_0=M\) below the original tower does not affect exactness.

For the Cohen case alone, the coding step admits an even simpler description: each new column differs from the original column in finitely many entries on both sides. One can instead choose a single extra fresh-row flip on the second side if needed, so that the cardinality of the finite discrepancy set in column \(n\) is congruent to \(z(n)\) modulo two. These parities are computable from the two matrices together, and this gives the same nonamalgamability conclusion without changing any exactness argument. The largest-discrepancy coding in the general proof extends this to uncountable closed forcings.

Thus Question 6.13 is answered affirmatively, even for every prescribed strictly increasing countable Cohen tower.

## 5. Application to Question 6.14: forcings genuinely different from Cohen real forcing

* **Collapse forcing.** Let \(\lambda>\omega\) be any uncountable cardinal in \(M\), and take \(\mu=\omega,\ \Lambda=\lambda\). The forcing \(\mathbb P\) is the usual collapse by finite partial functions from \(\omega\) to \(\lambda\), denoted \(\operatorname{Coll}(\omega,\lambda)\). Every \(\mathbb P\)-generic union is a surjection onto \(\lambda\), because for each \(\rho<\lambda\) the conditions taking value \(\rho\) somewhere form a dense set. This forcing genuinely collapses a ground uncountable cardinal and hence is not equivalent to Cohen real forcing. Choose \(a\) to be a full \(\mathbb Q\)-generic matrix, available externally because \(M\) is countable. For every \(0<\alpha<\omega\), the model \(K_\alpha\) is an extension obtained by \(\operatorname{Coll}(\omega,\lambda)\). The endpoint pair also consists of extensions by that very forcing, by \(\mathbb Q\cong\mathbb P\). Thus collapse forcing exhibits exact pairs (indeed nonamalgamable ones) in its own multiverse, and the exactness established is stronger, holding in the full set-generic multiverse.

* **Higher Cohen forcing without adding reals.** Let \(\mu>\omega\) be any regular uncountable cardinal of \(M\), and take \(\Lambda=2\). The forcing \(\mathbb P=\operatorname{Add}(\mu,1)\) with conditions of size \(<\mu\) is \(<\mu\)-closed and adds a new subset of \(\mu\). In particular it adds no reals over \(M\) and is not equivalent to Cohen real forcing. Again take a full \(\mathbb Q\)-generic \(a\); every \(K_\alpha\), for \(0<\alpha<\mu\), and each endpoint model are obtained by this same higher Cohen forcing, since the corresponding matrix forcings are isomorphic to \(\mathbb P\). The theorem gives a nonamalgamable exact pair for this strictly increasing tower. Internally the tower is indexed by the regular cardinal \(\mu\) of \(M\); externally it is countable. No assumption \(\mu^{<\mu}=\mu\) is needed: the common-name argument uses \(\theta=\max(\omega,|\mathbb Q|)\), the actual ground size of the forcing, rather than erroneously assuming \(|\mathbb Q|=\mu\).

These examples answer Question 6.14 positively in two different ways: one collapses uncountable cardinals and the other adds no reals. In both cases the exact-pair property and nonamalgamability are established in the full multiverse, and therefore also in any restricted multiverse containing those endpoints and the tower.

**Prior-work check:** The final arXiv v5, author-hosted journal version and exact statements of Definition 6.5, Theorem 6.6, Proposition 6.4 and Questions 6.13–6.14 were checked. The original exact-pair construction and earlier work of Balcar–Hájek and Truss are explicitly credited; our addition is the compatible per-column catastrophic-information coding and the extension to regular-cardinal matrix forcing, with a generic-subset size bound for the lower model. Both WRS indexes, searches for later work answering the two exact questions, and public Hexagon and aiXiv indexing showed no matching proof. These searches are not exhaustive. The neighboring Question 6.12 is not claimed here; a disjoint Cohen-real construction proving its main intersection counterexample was previously given by Jonathan Schilhan in [this 2018 Math Stack Exchange answer](https://math.stackexchange.com/questions/2740359/if-mg-cap-mh-m-must-g-times-h-be-generic/2741524).
