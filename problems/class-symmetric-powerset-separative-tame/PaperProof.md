# A separative partial order for the class-symmetric Powerset counterexample

**Source:** Peter Holy, Emma Palmer and Jonathan Schilhan, *A General Theory of Class Symmetric Systems*, [arXiv:2603.29521v1, §6, Proposition 37 and the paragraph immediately following it, pp. 21–22](https://arxiv.org/pdf/2603.29521v1#page=22), 31 March 2026. The authors construct a tame class forcing with a class symmetric system whose symmetric extensions fail Powerset. Their displayed forcing is antisymmetric but not separative; they report a separative modification that is not antisymmetric, and explicitly leave the simultaneous two properties unresolved.

**Candidate complete answer to that question.** We obtain both properties at once, with a tame underlying forcing, and compute the exact symmetric set universe. We use a ground model of GBC (Gödel–Bernays with global choice; one may take a ZFC model with its definable global well-order). No large cardinal assumption or extra strength beyond this background is needed. We do not assert the uniform statement over arbitrary choiceless GB grounds.

## 1. A genuine class forcing instead of redundant labels

Let \(C=\operatorname{Fn}(\omega\times\omega,2,{<}\omega)\), the usual set forcing adding a sequence of countably many Cohen reals \(c_\alpha\), \(\alpha<\omega\). Let
\[
Q=\{q:q\text{ is a set-sized partial function }\omega\times\operatorname{Ord}\to2\}.
\]
Both are ordered by reverse inclusion. A condition in \(Q\) assigns independent bits, not labels for already-assigned bits. The product \(C\times Q\) is separative and antisymmetric.

For \(s\in C\), put \(a(s)=\{\alpha:\exists n\ ((\alpha,n)\in\operatorname{dom}s)\}\); for \(q\in Q\), put \(b(q)=\{\alpha:\exists\gamma\ ((\alpha,\gamma)\in\operatorname{dom}q)\}\). Take the following definable dense subclass as the actual forcing:
\[
P=\{(s,q)\in C\times Q:a(s)\subseteq b(q)\}.
\tag{1}
\]
Order it componentwise by reverse inclusion. The top condition is \((\varnothing,\varnothing)\). From any product condition one obtains a member of \(P\) by adding one dummy coordinate at each of the finitely many missing rows. The order is antisymmetric because conditions are literal pairs of partial functions. It is separative: if \(p\not\le r\) in \(P\), it is also the case in the full product; either there is already a conflicting bit or a bit required by \(r\) and not present in \(p\), in which case extend \(p\) by its opposite. Refine the resulting incompatible product condition into \(P\). Thus the two required properties hold simultaneously for the very forcing used in the symmetric system.

Importantly, a nontrivial actual Cohen component on row \(\alpha\) entails a nonempty dummy restriction on that row, by (1); distinct dummy conditions have genuine forcing content. We do not take the separative quotient of a forcing with merely redundant labels.

## 2. Tameness of the underlying class forcing

We check Definition 3 and the definition of tameness preceding Theorem 36 of the source. The class \(Q\) is closed under every set-length descending chain: take the union of the graph functions. We provide a direct proof of pretameness for \(P\).

Let \(\langle D_i:i\in I\rangle\) be a set-indexed sequence of dense subclasses of \(P\) and \(p_*=(s_*,q_*)\in P\). Use global choice in the ground to enumerate \(I\) and to make the following set-length recursions with class parameters. Process the dense classes successively, keeping \(s_*\) fixed and strengthening a single dummy condition. For the current \(D_i\), with incoming dummy condition \(q'\), build an antichain of \(C\)-conditions below \(s_*\) together with a decreasing sequence of \(Q\)-conditions:
* If the antichain is not maximal below \(s_*\), take \(u\le s_*\) incompatible with all its previous members.
* By density of \(P\) in \(C\times Q\) and density of \(D_i\) in \(P\), strengthen \((u,q')\) (where \(q'\) now denotes the current dummy condition) to a condition \((v,w)\in D_i\).
* Add \(v\) to the antichain, record \((v,w)\), and set the next dummy condition to \(w\). Take unions of dummy conditions at limits.

Because \(C\) is a set, this process terminates with a maximal antichain before \(|C|^+\) steps. Let \(d_i\) be the set of recorded pairs, and take the common lower bound of the dummy conditions. Continue through all \(i\in I\) and let \(q_\infty\) be the union of all resulting dummy conditions. All the recursions are of set length, and GBC permits the indicated selections and collection of the recorded predense sets. Thus \(p_\infty=(s_*,q_\infty)\le p_*\) is in \(P\).

For each \(i\), every \(P\)-condition below \(p_\infty\) has Cohen component compatible with a member \(v\) of the corresponding maximal antichain. Its dummy component extends the recorded \(w\) associated with \(v\), by the cumulative construction. Hence it is compatible with \((v,w)\in d_i\); one may take a product common refinement and refine into \(P\). This proves that \(d_i\subseteq D_i\) is predense below \(p_\infty\). We have verified pretameness.

Now fix any \(P\)-generic \(G\) over the ground and denote by \(c\) and \(h\) the unions of its Cohen and dummy components respectively, viewed as the graphs of functions. Because \(P\) is dense, \(G\) induces a generic for the full product. The generic filter is recovered as all \(P\)-conditions whose partial functions are included in \(c,h\): every such condition is compatible with every member of \(G\), and the class of conditions either extending it or incompatible with it is dense. For every ground set \(D\subseteq\omega\times\operatorname{Ord}\), the class
\[
\{(s,q)\in P:D\subseteq\operatorname{dom}q\}
\]
is dense, so \(h\upharpoonright D\in V\). Indeed a condition of \(G\) contains that entire restriction as a ground function.

Take any set-sized \(P\)-name \(\tau\). The union of the domains of the dummy restrictions in **all** conditions occurring recursively in the name tree of \(\tau\) is a ground set \(D_\tau\). Its valuation in \(G\) is computed in \(V[c]\) by recursion on this ground name tree, since membership of each condition \((s,q)\) in \(G\) is the test \(s\subseteq c\) and \(q\subseteq h\upharpoonright D_\tau\), and the latter restricted function is in \(V\). We conclude
\[
V[G]_{\rm sets}=V[c].
\tag{2}
\]
The converse inclusion follows from the ordinary projection to \(C\), or by lifting each \(C\)-name along the dense product restriction. In particular the left-hand set universe satisfies Powerset. Pretameness gives the ordinary class forcing theorem and preservation of \(\mathrm{GB}^-\) by the equivalence recalled after Definition 3 of the source. With (2), this shows tameness in the precise sense used in §6.

## 3. The class symmetric system

For each row \(\alpha<\omega\), a permutation \(\pi_\alpha\) of \(\operatorname{Ord}\) moving only a set of ordinals is coded by a set-supported permutation map, with identity outside its support. Let \(\mathcal G\) consist of sequences of such set codes \(\langle\pi_\alpha:\alpha<\omega\rangle\). Such a sequence is itself a set, and these parameters define a class of class automorphisms of \(P\):
\[
\pi(s,q)=(s,\pi q),\qquad
(\pi q)(\alpha,\pi_\alpha(\gamma))=q(\alpha,\gamma).
\]
Composition and inversion act on the set codes. They preserve (1), since no row changes, and they preserve the order. Every one-row transposition of two ordinal coordinates is included.

For a finite \(e\subseteq\omega\), let
\[
H_e=\{\pi:\forall\alpha\in e,\ \pi_\alpha=\mathrm{id}\}.
\]
Then \(H_{\varnothing}=\mathcal G\), \(H_{e\cup f}=H_e\cap H_f\), and every \(H_e\) is normal in this row-preserving group. The normal filter of subgroups generated by the \(H_e\) is therefore parametrized by the finite sets \(e\), satisfying Definition 1 of the source. Define support, symmetry and hereditary symmetry as in its Definition 2. All automorphism codes and filter-base codes are sets, rather than quantification over arbitrary third-order objects.

The usual ground check-names are hereditarily symmetric. For \(\alpha<\omega\) and \(\gamma\in\operatorname{Ord}\), define a name for the real \(c_\alpha\) by
\[
\dot c_{\alpha,\gamma}
=\{(\check n,(s_{\alpha,n},q_{\alpha,\gamma,b})):n<\omega,\ b\in2\},
\]
where \(s_{\alpha,n}\) assigns just the value \(1\) at \((\alpha,n)\), and \(q_{\alpha,\gamma,b}\) assigns just the value \(b\) at \((\alpha,\gamma)\). Each listed condition obeys (1). The name is fixed by \(H_{\{\alpha\}}\), and all its member names are checks; it is thus hereditarily symmetric. Its evaluation is precisely \(c_\alpha\): if \(c_\alpha(n)=1\), the generic dummy bit at \((\alpha,\gamma)\) has one of the two values \(b\) and the corresponding condition belongs to \(G\); conversely any such condition in \(G\) has the required genuine bit equal to \(1\). In particular the two possibilities for the dummy bit are both used; the name does not assume a fixed value for that bit.

## 4. Exact valuation of symmetric set names

Let \(S\) denote the set universe of the symmetric extension. We prove
\[
S=\bigcup\{V[c_\alpha:\alpha\in e]:e\in[\omega]^{<\omega}\}.
\tag{3}
\]

First, consider any symmetric set-sized \(P\)-name \(\tau\) with support \(e\) (in particular, this applies to a hereditarily symmetric name). Form the set \(\operatorname{Occ}(\tau)\) of conditions appearing at any depth in the recursive name tree. This is a ground set: start with the conditions directly paired with member names of \(\tau\), then include the conditions directly paired with member names of those names, and so on, and take the union. By induction on depth,
\[
\operatorname{Occ}(\pi(\tau))=\pi[\operatorname{Occ}(\tau)].
\tag{4}
\]
If a dummy coordinate \((\alpha,\gamma)\) occurred in one of these conditions for \(\alpha\notin e\), choose \(\gamma'\) not appearing in row \(\alpha\) anywhere in \(\operatorname{Occ}(\tau)\), possible since that occurrence set is a set. Let \(\pi\) exchange \(\gamma,\gamma'\) in row \(\alpha\) and act identically everywhere else. Then \(\pi\in H_e\). By (4) an occurrence with the fresh coordinate \((\alpha,\gamma')\) appears in \(\pi(\tau)=\tau\), contradicting its choice. Thus **every** dummy condition in the whole recursive tree mentions only rows in \(e\). By the defining condition (1), all the genuine Cohen components in this whole tree also mention only rows from \(e\).

Apply the evaluation argument for (2), now using only the finitely many reals indexed by \(e\) and the same ground dummy restriction to \(D_\tau\). It shows \(\tau^G\in V[c_\alpha:\alpha\in e]\). This proves the inclusion from left to right in (3). The traversal of the entire name tree is essential; it avoids assuming that mere support restrictions on the top-level conditions also restrict the valuations of their subnames.

For the other inclusion, take any ordinary \(C_e=\operatorname{Fn}(e\times\omega,2,{<}\omega)\)-name. Lift it recursively to a \(P\)-name as follows. For every condition \(s\) paired with a member name, replace it by all the finitely many conditions \((s,q)\) where \(q\) has domain \(\{(\alpha,0):\alpha\in a(s)\}\) and arbitrary bit values there, pairing each with the recursively lifted member name. For \(s=\varnothing\) use the empty \(q\). The lifted name is fixed by \(H_e\), and recursively so are its constituent names. It is hereditarily symmetric with support \(e\). By induction on the name rank it has exactly the original \(C_e\)-valuation: for each \(s\) included in the restricted Cohen generic, one of those finitely many choices of dummy bits is included in \(h\). Thus every set of \(V[c_\alpha:\alpha\in e]\) is in \(S\), proving (3).

## 5. Powerset fails, with two further elementary consequences

If there were a set \(A\in S\) containing all subsets of \(\omega\) belonging to \(S\), (3) would put \(A\) in one \(V[c_\alpha:\alpha\in e]\) for some finite \(e\). This is a transitive ZFC model. But for any \(\beta\notin e\), \(c_\beta\) is Cohen-generic over that model by the product factorization of the original \(C\), so \(c_\beta\notin V[c_\alpha:\alpha\in e]\). On the other hand \(c_\beta\subseteq\omega\) is in \(S\) by its hereditarily symmetric name above. Hence \(c_\beta\notin A\), contradiction. The powerset of \(\omega\) does not exist in \(S\). This is true in every generic extension by the displayed symmetric system.

The underlying \(P\) admits ordinary forcing relations by pretameness, so the symmetric system admits forcing relations as well (the paragraph before and the relativization in Lemma 21 of the source). Thus this is not merely an ill-defined symmetric evaluation outside the authors' forcing framework.

For clarity, two other consequences of the same argument are available:
* The system is not stratified. Let \(X\) be the ground set of conditions consisting of, for each \(\alpha<\omega\), the empty Cohen condition with a sole dummy bit \(0\) at \((\alpha,0)\). If a symmetric set of conditions contains \(X\) and has finite support \(e\), choose \(\alpha\notin e\). Transpositions on that row move the labelled bit to every ordinal, forcing the set of conditions to contain a proper class, impossible. Thus no symmetric set covers \(X\), confirming directly why Theorem 36's stratification hypothesis does not apply.
* Class Collection also fails in the resulting second-order symmetric extension, in the particular axiomatization of §1 of the source. For each \(\alpha,\gamma\), take the canonical hereditarily symmetric ordered-pair name for \((\check\alpha,\dot c_{\alpha,\gamma})\). The class name consisting of all these pair names coupled with the top condition is symmetric with empty support: the group only permutes \(\gamma\) within each row. Its evaluation is the graph of the class function \(\alpha\mapsto c_\alpha\) on \(\omega\), because the alternative label names all have the same valuation. A set covering its range would contradict (3) as above. Thus the example also witnesses class Replacement/Collection failure with a tame antisymmetric separative underlying \(P\). We do not claim here that pure first-order Collection without class parameters fails.

The two additional conclusions are the same construction, not separately counted answers.

## 6. Scope, comparison, and verification

The basic insight of the source's Proposition 37 is credited: a set-sized symmetric name cannot carry conditions whose support moves over a proper class. In their example repeated ordinal labels have redundant forcing content, preventing separativity. Here each label is real information for a closed class forcing; density ties that information to any nontrivial Cohen component in its row. The proper-class orbit contradiction extends to the entire recursive tree of the name, and (3) identifies precisely the set universe rather than only showing failure of a power set. This is a complete construction addressing the explicit simultaneous separativity/antisymmetry question with a tame forcing, not a solution of Questions 38–43 of the source.

Checked the original v1 on arXiv (the abs page currently lists only that version), the specific question extracted by [Emergent Mind](https://www.emergentmind.com/open-problems/antisymmetric-separative-class-forcing-witnessing-powerset-failure), the authors' publication lists, the existing GitHub repository, and targeted prior-art searches involving the authors, paper identifier, exact terminology, Hexagon and WRS. No identical construction was found in this bounded check; this is not an exhaustive novelty certification. The above is a paper proof, not Lean-formalized or externally refereed.

Selection estimate using rubric v1.3: \(K=4.2,A=4.7,I=4.3,D=4.0,T=4.1\), total 4.26/5, since the target is a genuine structural obstruction explicitly left in a new general class-forcing framework. Actual provisional score: \(K=3.9,A=4.8,I=3.9,D=3.6,T=4.0\), \(A_{\rm eff}=4.704\), total 4.02/5. The full stated question is answered, and the same construction gives an exact finite-extension union with failures of Powerset and class Collection; novelty is a short dense-product construction with a reusable orbit-of-recursive-name condition. No broader solution of the general pretameness characterization is claimed.
