# A quantifier-free modal tableau for complete-additivity consequence

**Status:** Complete paper proof, pending independent external review. It addresses the first question in §10 of Wesley H. Holliday and Tadeusz Litak, [*Complete Additivity and Modal Incompleteness*](https://doi.org/10.1017/S1755020317000259), *Review of Symbolic Logic* 12 (2019), 487–535; see the accessible [author version, §§9.2–10](https://arxiv.org/pdf/1809.07542v2#page=48). The issue is a syntactic conservativity characterization of \(\mathcal V\)-completeness, preferably without quantifiers or global quantificational modalities. The extension given here is a finite-rule, branching modal proof system with eigenparameters, not the single-conclusion Hilbert rule scheme \(\mathcal V^\ell\)-mod of §9.2. Sufficiency of that particular Hilbert rule scheme is not claimed here.

The paper's Corollary 4.5 (the first-order condition \({\sf R}\) for complete additivity) and Corollary 6.8 (recursive axiomatizability by translating into first-order logic) are prior results. The construction below gives an internal modal tableau instead: there is no translation of a proof into quantified formulas, no universal modality in the object language, and no unrestricted bivalence split on modal formulas. The two new binary rule schemes can be checked directly in the original modal language. A countable term algebra built from an unsuccessful proof search furnishes the countermodel.

## 1. Exact statement and basic proof syntax

Fix a finite or countable modal signature. A BAO means a Boolean algebra with normal finitely additive diamonds, one per modality. Let \(\mathcal V\) be the class in which each of these operators preserves every join that exists, with no lattice completeness or atomicity assumption. More generally one can demand this only for a specified subset of the modalities.

For a set \(\Sigma\) of modal formulas, write \(\Sigma\models_{\mathcal V}\theta\) in the **global algebra-validity** sense of Holliday–Litak: every BAO in \(\mathcal V\) validating \(\Sigma\) under every valuation validates \(\theta\) under every valuation. This is not local consequence at a point, nor the consequence under one valuation of the formulas \(\Sigma\). If \(L\) is normal, its \(\mathcal V\)-completeness means \(L=\{\theta:L\models_{\mathcal V}\theta\}\).

**Theorem.** There is a uniform syntactic construction \(L\mapsto L^{\mathrm{tab}\mathcal V}\) whose finite proofs have only ordinary modal formulas (including auxiliary propositional letters), signs, and records of eigenvariable-introduction steps. For all \(\Sigma,\theta\), these rules with global axiom instances from \(\Sigma\) prove \(\theta\) iff \(\Sigma\models_{\mathcal V}\theta\). Consequently \(L\) is \(\mathcal V\)-complete iff the minimal tableau extension is conservative over \(L\). This also holds for the version in which only the specified modal operators are completely additive.

Add a spare countably infinite alphabet of auxiliary propositional letters to the original alphabet, disjoint from the letters in the input formulas. They need not denote atoms or worlds. Within a branch they stand for particular elements of the algebra. A sign \(+\varphi\) asserts that the value of \(\varphi\) is \(1\) for the chosen branch valuation; \(-\varphi\) asserts that its value is *not* \(1\), and does not assert that its value is zero. To simplify notation, write \(+(u=0)\) and \(-(u=0)\) for \(+\neg u\) and \(-\neg u\); inequalities \(+(u\le v)\), \(-(u\le v)\) abbreviate \(+(u\to v)\), \(-(u\to v)\). Equality \(+(u=v)\), if used, is \(+(u\leftrightarrow v)\).

Start the refutation tableau at \(-\theta\). One unbranching rule adds \(+\sigma[\vec t/\vec p]\) for any \(\sigma\in\Sigma\) and any substitution of modal terms in the enlarged alphabet for its variables. At a branch, let \(\Gamma\) be its unsigned positive labels. Close the branch if some \(-\varphi\) on it has a finite proof of \(\varphi\) from \(K\cup\Gamma\) by modus ponens and necessitation; use the appropriate multimodal \(K\). Here \(K\) supplies all instances of its usual axioms; there is **no** uniform substitution on positive labels from \(\Gamma\). This distinction prevents newly chosen witnesses from becoming universally quantified assumptions. Syntactically a closure certificate is simply the indicated finite Hilbert derivation.

## 2. The complete-additivity rules

For each operator \(\Diamond_i\) required to be completely additive, use the following schemes. In a split, inherited labels and records remain on both branches.

1. **Choose a witness.** For arbitrary modal terms \(a,b\), choose a fresh auxiliary letter \(c\) not in \(a,b\) or anywhere on the existing branch (including its records). Put \(w=b\wedge c\). Split into:
   * \(+(a\wedge\Diamond_i b=0)\);
   * \(-(w=0)\), and a record \((i,a,w)\) attached to this branch.

2. **Test that witness.** At any point below a record \((i,a,w)\), for any modal term \(d\), split into:
   * \(+(w\wedge d=0)\);
   * \(-(a\wedge\Diamond_i(w\wedge d)=0)\).

The record just identifies an earlier proof step and refers to the same term \(w\) in all its subsequent tests. It is not an extra modal connective, predicate, formula or axiom. Equivalently the second rule takes a pointer to the second successor of an instance of the first rule on the branch. A proof is a finite rule tree all of whose leaves close. Equivalently, for the fixed background \(\Sigma\), let \(\mathscr C_\Sigma\) be the **least** set of finite branch histories containing the histories with a base closure certificate and closed under the operation of placing a parent into the set whenever every successor of a single allowed expansion is already in the set. All expansions have finite arity, so membership is exactly finite closure; the union of the finite iterations of this definition is already closed. For a normal logic \(L\), its unsigned theorem extract \(L^{\mathrm{tab}\mathcal V}\) consists of the original-language \(\theta\) for which the one-label history \((-\theta)\) belongs to \(\mathscr C_L\). This is the intended minimal extension; in particular \(L\subseteq L^{\mathrm{tab}\mathcal V}\) by instantiation and a base closure.

To check soundness, use the condition \({\sf R}\) from Holliday–Litak: if \(A\wedge\Diamond_i B\ne 0\), there is \(0<W\le B\) such that
\[
 0<D\le W\quad\Longrightarrow\quad A\wedge\Diamond_i D\ne 0.
\tag{*}
\]
A \(\mathcal V\)-algebra model for a branch respects its records when the value of \(w\) is nonzero and the recorded values satisfy \((*)\); reassigning a fresh letter is harmless to earlier branch assertions. In \(\mathcal V\) the first rule then preserves satisfiability in some successor: either take the first branch, or assign \(c=W\) for a witness from \({\sf R}\), so that \(b\wedge c=W\). The second rule holds because \(w\wedge d\) is below \(w\). It is enough to test terms of this form: every element \(D\le W\) that is named by a term \(d\) equals \(W\wedge D\). The normal Hilbert rules preserve algebraic value \(1\) for the chosen valuation, so closure is sound. The global-input rule is sound under algebra validation of \(\Sigma\). Hence a finite closed tableau implies \(\Sigma\models_{\mathcal V}\theta\).

## 3. Completeness by a single fair branch

Suppose no finite tableau closes the root \(-\theta\). A finite branch state is open for this argument if it has no finite closed extension. This is a metatheoretic predicate, not a proof test. From an open state, applying any rule leaves at least one open successor: otherwise put the finitely many closing extensions underneath that rule to close the original state.

Construct one increasing chain of open states, meeting the following countable requirements fairly:

* add every global substitution instance of every \(\sigma\in\Sigma\);
* apply the witness rule to every triple \((i,a,b)\) for a designated operator \(i\) and modal terms \(a,b\);
* for each record actually placed along the branch, test it against every modal term \(d\).

This can be done by dovetailing the fixed enumerations of all terms and global instances, numbering created records in order and dovetailing pairs of record numbers and terms (postpone a test until its record exists). Each step introduces only finite data, so a fresh letter is available whenever needed. Here we work in a countable signature and \(\Sigma\) is a set of its finite formulas. The closure certificates themselves need not be decided by the schedule.

Let \(\Gamma\) be the union of the positive labels. Let \(T\) be the closure of \(K\cup\Gamma\) under modus ponens and necessitation, with no substitution rule on \(\Gamma\). On the algebra of modal terms define \(\varphi\sim\psi\) iff \(\varphi\leftrightarrow\psi\in T\). This is a BAO congruence: the Boolean congruence and identities follow by propositional logic, while \(\varphi\leftrightarrow\psi\in T\) gives \(\Box_i\varphi\leftrightarrow\Box_i\psi\in T\) using \(K\) and necessitation; the normality identities are in \(K\). The quotient \(B\) has canonical valuation at the term classes, with value \(1\) for \(\varphi\) exactly when \(\varphi\in T\). Each positive label holds; each negative label holds too, since its failure would give a finite Hilbert certificate for its opposite at some finite stage of the branch. In particular \(\theta\) fails and \(B\) is nontrivial.

Every assignment of finitely many variables in \(B\) uses term classes. Evaluation under it is evaluation of a substitution instance under the canonical valuation. Since all global instances of each \(\sigma\in\Sigma\) are on the branch, \(B\) validates \(\Sigma\).

For a designated \(i\), take arbitrary \(A,B_0\) in the quotient with \(A\wedge\Diamond_i B_0\ne0\), and represent them by \(a,b\). Their witness-rule instance cannot have selected the first branch. Its recorded \(w\) represents a nonzero \(W\le B_0\), and for each term \(d\) representing an element \(D\le W\) with \(D\ne0\), the test on this record could not select the first branch. Thus \(A\wedge\Diamond_i D\ne0\), as required by \({\sf R}\). Every designated operator is therefore completely additive, so \(B\) is the required countermodel.

For clarity, \({\sf R}\) is equivalent to complete additivity even when arbitrary joins do not always exist. If it fails at \(A,B_0\), the set of all \(D\le B_0\) with \(A\wedge\Diamond_i D=0\) meets every nonzero interval below \(B_0\); its join is \(B_0\), but all its images are bounded by \(\neg A\) while \(\Diamond_i B_0\) is not. Conversely, if \(B_0=\bigvee S\), all \(\Diamond_i s\) for \(s\in S\) are \(\le t\), and \(\Diamond_i B_0\nleq t\), apply \({\sf R}\) with \(A=\neg t\). It gives \(W>0\) below \(B_0\). Some \(W\wedge s\) for \(s\in S\) is nonzero, because otherwise \(\neg W\) bounds \(S\) and hence \(B_0\), contrary to \(0<W\le B_0\). Applying \((*)\) to this \(W\wedge s\) contradicts monotonicity and \(\Diamond_i s\le t\).

This proves exact adequacy and, taking \(\Sigma=L\), the conservativity characterization. For a finite set of fixed-valuation hypotheses one can instead put their positive labels at the root and omit their global substitution instances; for a countable set, add those individual positive labels as a separate unbranching rule. In particular the system separates fixed-valuation hypotheses from globally valid axioms.

## 4. Other algebraic boundaries with the same proof syntax

For comparison, the same tableau gives one common pure modal proof format for the familiar \(\mathcal A\), \(\mathcal A\mathcal V\) and \(\mathcal T\) consequence relations discussed in the paper. This is not a claim that their underlying definability, discrete-frame or tense-logic characterizations are new.

* **Atomicity** \(\mathcal A\): for each term \(a\), split into \(+(a=0)\), or a fresh parameter \(c\) with \(-(w=0)\), \(w=a\wedge c\), and a record for \(w\). Testing that record against a term \(d\) splits into \(+(w\wedge d=0)\) or \(+(w\wedge d=w)\). Satisfaction of the record is exactly the assertion that \(w\) denotes an atom, and in the quotient every \(d\) is represented by a term. Combine both sets of rules for \(\mathcal A\mathcal V\).
* **Residuals** \(\mathcal T\): require each \(\Diamond_i\) to have a right adjoint as an operation on its Boolean order. For each term \(a\), introduce a fresh \(c\) with \(+(\Diamond_i c\le a)\) and a record \((i,a,c)\) of this residual witness. Each test at \(d\) splits into \(-(\Diamond_i d\le a)\) or \(+(d\le c)\). Monotonicity and the introduced bound show that the recognized \(c\) is the largest element whose \(\Diamond_i\)-image is below \(a\), giving the adjoint. Soundness chooses that largest element; fairness provides one for every parameter in the quotient. No inverse modality is present in the object language.

The same finitely witnessed closure test and scheduling proof apply to those rule sets; the only change in building their algebra is the corresponding verification of the recorded witnesses. These variants belong to one proof-theoretic answer, not separate problem counts.

**Scope and prior checks.** The journal's §10 first question concerns a conservativity criterion via suitable minimal extensions, preferably without quantificational connectives. The result above supplies such a criterion for a signed tableau extension. It does not claim sufficiency of the specific unlabelled, single-conclusion \(\mathcal V^\ell\)-mod calculus asked about at the end of §9.2, nor that the resulting modal logics have ordinary Kripke completeness. The 2016 ToLo abstract by Litak already proposed nonstandard conservative extensions informed by the \(\forall\exists\forall\) condition and global quantificational modalities; the 2019 paper left this quantifier-free characterization open. Targeted searches did not locate this tableau characterization in a later primary source, and direct repository checks against refreshed public main found no matching result.
