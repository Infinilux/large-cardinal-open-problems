# Ordinal-labelled collapse forcing over Dedekind-finite sets

**Source question.** Asaf Karagila and Philipp Schlicht, *How to have more things by forgetting how to count them*, Proc. R. Soc. A **476** (2020), 20190782, [DOI](https://doi.org/10.1098/rspa.2019.0782), [arXiv:1910.14480](https://arxiv.org/abs/1910.14480), Question 6.12, p. 11 of the [published version](https://research-information.bris.ac.uk/ws/portalfiles/portal/245004215/Full_text_PDF_final_published_version_.pdf). The first part of the question asks for an analogue of Theorem 6.1 for \(\operatorname{Col}(A,\kappa)\), generalizing the theorem for \(\operatorname{Add}(A,1)=\operatorname{Col}(A,2)\). The second part asks about arbitrary forcing adding a fresh subset. Here we answer the **first part**, uniformly for every ordinal \(\kappa\ge2\). We do not claim an answer for arbitrary forcing.

This is a paper proof, not a Lean-checked formalization.

## Theorem

In ZF let \(A\) be an infinite Dedekind-finite set and let \(\kappa\ge 2\) be an ordinal. Put
\[
P=\operatorname{Col}(A,\kappa)
  =\operatorname{Fn}(A,\kappa,{<}\omega).
\]
The second equality uses the original definition (well-orderable conditions of size strictly smaller than \(A\)) and the Dedekind-finiteness of \(A\). We order \(P\) by extension, writing \(q\supseteq p\) for the stronger condition.

The following are equivalent.

1. \([A]^{<\omega}\) is Dedekind-finite.
2. Every antichain in \(P\) has a finite union of domains.
3. \(P\) has the **finite-coordinate decision property**: whenever \(p_*\) forces that exactly one \(x\in\check X\) satisfies a given formula \(\psi(x)\), for a ground-model set \(X\) and arbitrary forcing-name parameters in \(\psi\), the union of the domains of all inclusion-minimal conditions extending \(p_*\) which force \(\psi(\check x)\) for some \(x\in X\) is finite.
4. \(P\) adds no ordinal-indexed sequence of elements of any fixed ground-model set.
5. \(A\) remains Dedekind-finite in every \(P\)-extension.
6. No ground-model set strictly smaller than \(A\) in the cardinal injection ordering becomes equipotent to \(A\) in a \(P\)-extension.
7. \(P\) adds no Cohen real over the ground model.
8. \(P\) adds no real over the ground model.
9. \(P\) adds no set of ordinals over the ground model.
10. \(\kappa^A\), with the product of the discrete topologies on \(\kappa\), is extremally disconnected.

Thus preservation of Dedekind-finiteness for the collapse of *any* infinite Dedekind-finite set into a fixed ordinal is governed by the same combinatorial condition as in the binary case of the original paper. The stronger sequence statement (4) also implies preservation of every ground-model Dedekind-finite set, not just \(A\).

Conditions (2) and (3) are replacements for the antichain and finite-decision assertions of the original theorem, not assertions that its original ten conditions all carry over verbatim. If \(\kappa\) is infinite, already the conditions \(\{\langle a,n\rangle\}\), for a fixed \(a\in A\) and \(n<\omega\), make a countably infinite antichain. They have only one coordinate in their combined domain. A formula such as “\(g(a)=0\)” likewise has infinitely many distinct minimal deciding conditions for an infinite \(\kappa\); the support, rather than the number of such conditions, is the finite quantity.

## 1. Two elementary combinatorial facts

Assume first that \([A]^{<\omega}\) is Dedekind-finite.

**Fact 1.** If \(F_\xi\subseteq A\) is finite for each \(\xi<\theta\), where \(\theta\) is an arbitrary ordinal and the family is given as a set-function, then \(\bigcup_{\xi<\theta}F_\xi\) is finite.

Indeed, the range \(\{F_\xi:\xi<\theta\}\) is well-orderable by the least indices at which its members occur. An infinite well-ordered range would give an injection of \(\omega\) into \([A]^{<\omega}\), using its first \(\omega\) members. Consequently the range has only finitely many members, and their union is finite. The same conclusion holds for a well-orderably indexed family, by taking any one well-ordering of the index set. This fact does not choose enumerations of the individual finite subsets of \(A\).

**Fact 2 (the finite sunflower lemma in ZF).** If \(\mathscr F\) is an infinite family of \(k\)-element sets, \(k<\omega\), there is a finite root \(t\) such that \(\mathscr F\) contains arbitrarily large finite sunflowers with root \(t\): the pairwise intersections of distinct members of each sunflower equal \(t\).

Here is a proof, also covering \(k=1\). Induct on \(k\), with the \(k=0\) claim vacuous. If there are arbitrarily large finite pairwise disjoint subfamilies, take \(t=\varnothing\). Otherwise take a finite pairwise disjoint subfamily of maximum size. Its finite union meets every member of \(\mathscr F\), since a disjoint member could be adjoined. Some point \(a\) of that union belongs to infinitely many members of \(\mathscr F\); otherwise \(\mathscr F\) would be a union of finitely many finite families. Deleting \(a\) from the infinite subfamily of members containing \(a\) leaves an infinite family of distinct \((k-1)\)-element sets. By induction there are arbitrarily large sunflowers in this new family with a fixed root; adjoining \(a\) to the root and the members proves the assertion. This is the finite sunflower principle used in Karagila–Schlicht, Lemma 6.4. The argument is finite and uses no choice or infinite \(\Delta\)-system lemma.

We use the following common observation. Let \(\mathcal H\subseteq P\) be a family of conditions, each of domain size \(k\), whose family of distinct domains is infinite. A given common lower bound on the information, \(p_*\subseteq p\) for every \(p\in\mathcal H\), is allowed; take \(p_*=\varnothing\) when no restriction is imposed. For \(q\supseteq p_*\), write
\[
\mathscr F(q)=\{\operatorname{dom}(p):p\in\mathcal H,\ q\subseteq p\}.
\]
Choose a \(q\supseteq p_*\) for which \(\mathscr F(q)\) is infinite and \(|\operatorname{dom}(q)|\) is maximum among all such \(q\). This is a finite maximum: \(p_*\) is a candidate, and size \(k\) cannot occur since then at most one domain is possible.

Apply Fact 2 to \(\mathscr F(q)\), obtaining arbitrarily large finite sunflowers with fixed root \(t\). Necessarily
\[
\operatorname{dom}(q)\subseteq t,\qquad |t|<k.
\]
In fact \(t=\operatorname{dom}(q)\). If not, for each \(v:t\to\kappa\) extending \(q\), the family \(\mathscr F(v)\) is finite by the maximality of \(|\operatorname{dom}(q)|\). Its union \(F_v=\bigcup\mathscr F(v)\) is finite. The index set of assignments \(v\) is well-orderable: fix one ordering of the finite set \(t\) and use the lexicographic well-order of the finite power of the ordinal \(\kappa\). Fact 1 makes \(\bigcup_v F_v\) finite. But every member \(d\) of every one of the \(t\)-rooted sunflowers belongs to some \(\mathscr F(v)\), because \(d=\operatorname{dom}(p)\) for a \(p\in\mathcal H\) extending \(q\), and \(p\upharpoonright t\) is such a \(v\). The same finite set would therefore contain the union of arbitrarily large sunflowers of distinct \(k\)-element sets, an impossibility.

We have proved:

> If the size-\(k\) conditions under consideration have infinitely many different domains, then there is a condition \(q\) of size \(<k\) and arbitrarily large sunflowers of those domains, all represented by conditions extending the **same** \(q\), whose root is exactly \(\operatorname{dom}(q)\).

The key point is that the root assignments are well-orderable, even though there may be infinitely many of them. Thus the finite-colour pigeonhole argument for the binary collapse is not needed.

## 2. Antichains and deciding values

### Antichains

If an antichain \(\mathcal H\) has infinitely many different size-\(k\) domains for a fixed \(k\), apply the common observation to those conditions. Take any two distinct domains of one of the sunflowers. Conditions in \(\mathcal H\) representing these domains and extending the fixed \(q\) agree on their intersection, namely \(\operatorname{dom}(q)\), and hence are compatible: their union is a condition. This contradicts the antichain property.

Consequently the union \(F_k\) of the size-\(k\) domains belonging to an antichain is finite for each \(k<\omega\). The sequence \(k\mapsto F_k\) is defined without any choices. Fact 1 makes the union of all the \(F_k\) finite. This proves (1) implies (2).

### Deciding values

Fix a ground-model set \(X\), a condition \(p_*\), and a formula \(\psi(x)\) with name parameters as in (3). The set of extensions \(p\supseteq p_*\) forcing \(\psi(\check x)\) for some \(x\in X\) is dense below \(p_*\), by the forcing theorem. In particular, existential quantification over \(\check X\) can be decided on a dense set by strengthening to a condition naming a particular ground-model member of \(X\). This does not use a maximal antichain or the maximum principle requiring choice.

Each such condition contains an inclusion-minimal deciding subcondition extending \(p_*\), since its domain is finite. Write \(\mathcal M\) for the set of all these minimal deciding conditions. Each \(p\in\mathcal M\) forces a unique value \(x_p\) of \(x\), and two compatible members of \(\mathcal M\) must force the same value.

Suppose infinitely many different size-\(k\) domains occur in \(\mathcal M\). Use the common observation on the size-\(k\) members of \(\mathcal M\), obtaining \(q\supseteq p_*\) and arbitrarily large sunflowers rooted at \(\operatorname{dom}(q)\). Fix one size-\(k\) member \(p_0\in\mathcal M\) extending \(q\), and write \(x_0=x_{p_0}\).

We show that \(q\) itself forces \(\psi(\check x_0)\). For an arbitrary \(r\supseteq q\), choose a sunflower with more than \(|\operatorname{dom}(r)\cup\operatorname{dom}(p_0)|\) members. Its petals (the parts outside \(\operatorname{dom}(q)\)) are disjoint, and some petal misses \(\operatorname{dom}(r)\cup\operatorname{dom}(p_0)\). Take \(p\in\mathcal M\), extending \(q\), representing that sunflower member. It is compatible with \(p_0\) and with \(r\), separately. Compatibility with \(p_0\) gives \(x_p=x_0\) by uniqueness. Compatibility with \(r\) gives an extension \(p\cup r\) of \(r\) forcing \(\psi(\check x_0)\).

We have shown the conditions forcing \(\psi(\check x_0)\) to be dense below \(q\). The forcing theorem therefore gives \(q\Vdash\psi(\check x_0)\). As \(|\operatorname{dom}(q)|<k\), this is a strictly smaller deciding subcondition of \(p_0\) extending \(p_*\), contrary to minimality. Notice the argument does not require \(p_0\) and \(r\) themselves to be compatible.

For each \(k\), the family of size-\(k\) domains of members of \(\mathcal M\) is consequently finite, so its union \(F_k\) is finite. Fact 1 again shows that
\[
\bigcup_{p\in\mathcal M}\operatorname{dom}(p)=\bigcup_{k<\omega}F_k
\]
is finite. This proves (1) implies (3).

For ordinary propositions \(\varphi\), use \(X=\{0,1\}\) and
\[
\psi(i)\iff(i=1\land\varphi)\lor(i=0\land\neg\varphi).
\]
Every condition forces exactly one of the two labelled values to satisfy this formula, in the sense of forcing the existence and uniqueness. Deciding \(\psi(i)\) for one of the labels is exactly deciding the truth of \(\varphi\). Hence the value lemma gives finite support for all minimal truth decisions as a special case, independently of the antichain proof.

## 3. No new ordinal-indexed sequences

Let \(G\) be \(P\)-generic, let \(g=\bigcup G\), and let \(f\in V[G]\) be a function \(\theta\to X\) where \(\theta\) is an ordinal and \(X\) is a set of the ground model \(V\). Take a name \(\dot f\) and \(p_*\in G\) forcing that it is a function from \(\check\theta\) to \(\check X\). If \(\theta=0\), the result is immediate; suppose otherwise.

For each \(\xi<\theta\), put \(\psi_\xi(x)\) for the formula \(\dot f(\check\xi)=x\), and let \(E_\xi\) be the finite union of domains of inclusion-minimal conditions extending \(p_*\) deciding this value. The preceding section proves finiteness. The sets \(E_\xi\) are uniformly defined by the forcing relation, so \(\langle E_\xi:\xi<\theta\rangle\) exists in \(V\) by Replacement; no choices of deciding conditions have been made. Fact 1 makes
\[
E=\bigcup_{\xi<\theta}E_\xi
\]
finite.

In the extension \(q=g\upharpoonright E\) is a finite partial function with ground-model pairs, hence belongs to \(V\). Moreover \(q\in G\): each of its finitely many pairs occurs in a condition in \(G\), and a common stronger condition for this finite collection lies in \(G\).

For every \(\xi<\theta\), the generic filter contains some minimal decision \(p\) for \(\psi_\xi\) below \(p_*\). Indeed the extensions of such minimal deciding conditions are dense below \(p_*\); being weaker than their extensions, the minimal conditions are also in \(G\). Their domains are included in \(E\), hence \(p\subseteq q\). It follows that \(q\) forces the value of \(\dot f(\check\xi)\) to equal the unique ground-model value forced by \(p\). Since this holds for every \(\xi\), the actual graph of \(f\) equals
\[
\left\{(\xi,x)\in\theta\times X:
              q\Vdash\dot f(\check\xi)=\check x\right\}.
\]
The set on the right is in \(V\), by Separation using the forcing relation, the ground-model name and \(q\). Thus \(f\in V\). This proves (1) implies (4).

In particular there can be no new injection from \(\omega\) into any fixed ground-model set. Hence (5) follows, and more generally all ground-model Dedekind-finite sets remain Dedekind-finite. A subset of an ordinal is coded by its characteristic function with values in 2, so (9) follows, and hence (8) and (7).

Finally (5) implies (6). If \(D\) is a strictly smaller ground-model set, fix an injection \(i:D\to A\) in the ground model; it cannot be surjective. A new bijection \(A\to D\), composed with \(i\), would give an injective non-surjective self-map of \(A\), contrary to its Dedekind-finiteness in the extension.

## 4. Extremal disconnectedness

For a condition \(p\), let \(N_p=\{h\in\kappa^A:p\subseteq h\}\), a basic clopen cylinder, with \(\kappa\) discrete. Let \(U=\bigcup_{p\in I}N_p\) be any ground-model open subset, for \(I\subseteq P\). In the extension interpret the same code by the formula
\[
\varphi\iff (\exists p\in\check I)\ p\subseteq g.
\]

For a condition \(r\), the following are equivalent:

* \(N_r\cap U=\varnothing\);
* \(r\) is incompatible with every \(p\in I\);
* \(r\Vdash\neg\varphi\).

For the first two, two finite functions agreeing on their intersection have a common total extension in the ground model by assigning 0 elsewhere. For the second and third, if some \(p\in I\) is compatible with \(r\), their union forces \(\varphi\); if every \(p\in I\) is incompatible with \(r\), the generic extending \(r\) can extend none of them.

It follows that the complement of the ground-model closure of \(U\) is
\[
\bigcup\{N_r:r\Vdash\neg\varphi\}.
\]
Each such \(r\) has a minimal negative deciding subcondition, which is also minimal as a truth-deciding condition because a weaker positive decision could not have a stronger negative decision. By the proposition case of Section 2, the domains of all minimal truth-deciding conditions are contained in one finite set \(E\subseteq A\). Thus the last union can be taken just over the minimal negative decisions, supported on \(E\). It has the form
\[
\{h\in\kappa^A:h\upharpoonright E\in S\}
\]
for some \(S\subseteq\kappa^E\). A finite product of discrete spaces is discrete, so every such \(S\) is clopen; restriction to \(E\) is continuous. Consequently the complement of the closure of \(U\) is clopen, and its closure is open. This holds for every open \(U\), proving (10) from (1). Infinite unions of cylinders were not assumed to be closed merely because their individual members are clopen.

## 5. The converse implications in one construction

Suppose now \([A]^{<\omega}\) is Dedekind-infinite. There is a ground-model sequence \(\langle A_n:n<\omega\rangle\) of pairwise disjoint nonempty finite subsets of \(A\).

For completeness, from an injection \(n\mapsto B_n\) of \(\omega\) into \([A]^{<\omega}\), its union must be infinite (a finite set has only finitely many subsets). The differences \(B_n\setminus\bigcup_{i<n}B_i\) are finite and pairwise disjoint. Infinitely many are nonempty, or the entire union would be finite. Enumerating those indices in increasing order gives the desired sequence, without choosing a member of each set.

**Failure of (2).** Take the conditions \(p_n\) assigning 0 to all earlier \(A_i\), \(i<n\), and 1 to every element of \(A_n\). They form a countably infinite antichain: for \(n<m\), their values conflict on all of \(A_n\). Their combined domain is infinite.

**Failure of (3).** In any generic extension there is a least natural number \(n\) for which \(g\upharpoonright A_n\) is constantly 0. Existence is forced since for any finite condition an untouched \(A_n\) can be assigned the constant value 0. Thus there is a formula with a unique value in the ground-model set \(\omega\), saying that \(x\) is this least \(n\). Each particular \(n\) can be forced as the least such index by assigning earlier blocks constantly 1 and \(A_n\) constantly 0. Any condition forcing \(n\) to be the least such index must specify all coordinates of \(A_n\) with value 0: an unspecified coordinate could be extended with value 1, and a specified nonzero coordinate would already contradict that decision. Taking an inclusion-minimal subcondition deciding this value for each \(n\) (existentially, not making an infinite sequence of choices), the union of the domains of all minimal deciding conditions contains every \(A_n\). Hence the finite-coordinate decision property fails.

**Failure of (5) and (6).** For every \(N<\omega\) the conditions specifying that some \(A_n\) with \(n\ge N\) contains exactly one coordinate with value 1 are dense. Given a finite condition \(p\), find an \(n\ge N\) with \(A_n\) disjoint from its domain. Assign 1 to one element of \(A_n\) and 0 to every other element. Only a single choice from one nonempty finite set is needed for this extension. Thus in every generic extension the set of indices with exactly one such coordinate is infinite. Enumerate those natural-number indices increasingly and send each to its unique value-1 coordinate in its block. This is an injection \(\omega\to A\) by disjointness.

An injection \(\omega\to A\) yields a bijection \(A\to A\setminus\{a\}\) by shifting its infinite sequence, where \(a\) is the first member. Each member of \(A\) belongs to the ground model; by ground-model Dedekind-finiteness, this proper ground-model subset is strictly smaller than \(A\) in the ground-model injection ordering. Hence \(A\) is collapsed.

**Failure of (7), (8), (9), and (4).** Define
\[
r(n)=1\quad\Longleftrightarrow\quad
      (\forall a\in A_n)\ g(a)=0.
\]
Then \(r\) is a Cohen real over \(V\). Explicitly, for \(p\in P\), let \(\pi(p)\) be the finite partial binary function on \(\omega\) which assigns
- 1 to \(n\) if \(p\) specifies all coordinates of \(A_n\) with value 0;
- 0 to \(n\) if \(p\) specifies a nonzero value at some coordinate in \(A_n\);
- no value otherwise.

The domain of \(\pi(p)\) is finite since \(p\) can touch only finitely many of the pairwise disjoint nonempty blocks. Every finite binary extension \(s\supseteq\pi(p)\) can be lifted by a finite extension of \(p\): for any newly required 1, fill that block with zeros; for any newly required 0, assign 1 to a currently unspecified point of the block, which exists because its value was still undecided. Only finitely many assignments and choices are involved, and the blocks are disjoint. Hence there is \(p'\supseteq p\) with \(s\subseteq\pi(p')\).

For each dense subset \(D\) of \(\operatorname{Fn}(\omega,2,{<}\omega)\) belonging to \(V\), this proves the density in \(P\) of conditions whose \(\pi\)-image extends some member of \(D\). By genericity \(r\) extends a member of every such \(D\), which is precisely Cohen genericity. In particular \(r\notin V\): for any fixed ground-model binary sequence \(b\), conditions disagreeing with \(b\) somewhere form a dense set of the binary Cohen forcing. The sequence \(r:\omega\to 2\) is new, and its associated real is a new subset of an ordinal.

**Failure of (10).** In \(\kappa^A\) define two disjoint opens
\[
U_\epsilon=\left\{h:
\text{the least }n\text{ with }h\upharpoonright A_n
       \text{ not constantly }0\text{ exists and }n\equiv\epsilon\pmod2
\right\}\quad(\epsilon=0,1).
\]
They are open because testing constancy of a finite block and all earlier blocks uses only finitely many coordinates. The all-zero function \(h_0\) is in the closure of each: for any basic neighbourhood of \(h_0\), choose a sufficiently late block of the specified parity untouched by its finitely many coordinates and set that block constantly 1, with all other coordinates 0. But \(U_1\) is a disjoint open set and hence is disjoint from \(\overline{U_0}\). Every neighbourhood of \(h_0\) meets \(U_1\), so \(h_0\) is not an interior point of \(\overline{U_0}\). Therefore the closure of the open \(U_0\) is not open.

Every proposed condition fails when (1) fails. This finishes the proof of the theorem.

## Scope and novelty check

The forward finite-coordinate lemma extends the finite-valued decision arguments of Karagila–Schlicht Theorem 6.1 and Lemmas 6.7–6.10: the maximum common assignment and the well-ordered union argument replace the original finite number of root assignments. The negative arguments use the original disjoint-block method, with the appropriate ordinal-valued modifications. No assumption that \(A\) is a set of reals, linearly orderable, or taken from a particular symmetric model is made. The separate arbitrary-forcing part of Question 6.12 remains outside the theorem.

Searches by exact paper title, arXiv number, DOI, author names, question number and finite-coordinate/sunflower collapse keywords located the original 2020 theorem and later work on Cohen's particular symmetric model (e.g. upwards homogeneity), but no matching general characterization. Both local WRS answer and paper indexes and the repository's current research index had no match for this source or result at the time of checking. Public indexed Hexagon and aiXiv searches also yielded no matching answer. These are bounded priority checks, not a claim that all mathematical literature has been exhausted.


Independent mathematical audit: source §5 and Theorem 6.1 / Q6.12 were checked; a well-orderable subset of an infinite Dedekind-finite A is finite. The maximum common assignment argument uses a finite maximum, sunflower roots containing its domain, and a well-orderable family of assignments with finite combined support by Fact 1. The finite petals separately avoid the arbitrary condition and one fixed deciding condition, proving dense uniqueness without the maximum principle. The new sequence support is one finite ground-model set and its restriction is itself in the ground model. All negative implications use definable disjoint finite blocks and finite choices, including the Cohen projection and nonopen closure. Ordinal-valued single-coordinate antichains explain why the binary assertions must be modified. Actual Hexagon catalogue queries `1910.14480`, `Karagila Schlicht`, `Dedekind finite collapse`, the source title and `finite coordinate decision` returned no matching works. The arbitrary-forcing part remains unproved; no priority guarantee or Lean/human peer review.
