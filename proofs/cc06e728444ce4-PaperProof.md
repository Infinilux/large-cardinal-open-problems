# Product cancellation for linear order embeddings fails even under strong weak-choice principles

## Source, result and status

Garrett Ervin, Alberto Marcone and Thilo Weinert, *Untranscendable order types*, arXiv:2602.24285v1 (27 February 2026), [§6.2, Question 6.7](https://arxiv.org/html/2602.24285v1#S6.SS2): does ZF prove that from \(\rho\tau\leqslant\varphi\psi\) one can infer \(\rho\leqslant\varphi\) or \(\tau\leqslant\psi\)? Here multiplication is the antilexicographic product (copies of the first order indexed by the second), and \(\leqslant\) denotes order embeddability. The authors prove the implication in ZFC (Corollary 4.7 of Proposition 4.6) and specifically ask whether choice can be removed.

We give a negative relative-consistency answer and strengthen it in two independent directions.

**Theorem.** Assuming \(\operatorname{Con}(\mathsf{ZF})\):

1. There is a model of \(\mathsf{ZF}+\mathsf{BPI}+\mathsf{AC}_\omega\) containing four linear orders \(X,Y,Z,W\) with
   \[
   XY\leqslant ZW,\qquad X\not\leqslant Z,\qquad Y\not\leqslant W.
   \]
   In particular, the Ordering Principle together with countable choice does not suffice for cancellation.
2. For each prescribed regular infinite cardinal \(\kappa\) in a ZFC+GCH ground, there is a cardinal-preserving-below-\(\kappa^+\) symmetric extension of that ground satisfying \(\mathsf{ZF}+\mathsf{DC}_{<\kappa}\) with the same counterexample. Here the displayed preservation assertion concerns the chosen forcing preserving \(\kappa\), its regularity, and the cardinals at most \(\kappa^+\); it is not intended to characterize all higher cardinals. In particular, ordinary DC and arbitrarily long prescribed bounded fragments of dependent choice do not suffice.

These are separate consistency models. We do not assert the simultaneous conjunction of BPI and DC. The algebraic construction and the obstruction below are the mathematical contribution; the choice-transfer and symmetric-model machinery are existing results, explicitly cited.

## 1. A uniform algebraic construction

Let \((A,<)\) be any nonempty dense linear order without endpoints. Define
\[
 B=\{(l,r)\in A^2:l<r\},
\]
with *both* coordinate orders reversed and with the first coordinate primary:
\[
 (l,r)<_B(l',r')\quad\Longleftrightarrow\quad
 l>l'\ \text{or}\ (l=l'\text{ and }r>r').
\]
For a\(\in A\) write \(A_{\geq a},A_{\leq a},A_{<a},A_{>a}\) for the corresponding induced suborders. Set
\[
 X=A,\quad
 L=\sum_{a\in A^*}A_{\geq a},\quad
 R=\sum_{a\in A^*}A_{\leq a},\quad
 Z=L+R,
\]
\[
 Y=\sum_{\beta\in B}2=2B,\qquad
 W=\sum_{\beta=(l,r)\in B}\bigl(A_{<l}+1+A_{>r}\bigr).
\]
All sums are disjoint tagged sums. In \(L\) an element is \((L,a,x)\) with \(x\geq a\), and in \(R\) it is \((R,a,x)\) with \(x\leq a\). Thus in each of \(L,R\) the anchor \(a\) is ordered decreasingly and the inner \(x\) increasingly. Within a \(W\)-block, write \(\ell_\beta(x)\) for the left element named by \(x<l\), \(c_\beta\) for its middle singleton, and \(r_\beta(x)\) for the right element named by \(x>r\).

Fix any \(z_0\in Z\) (one element, not a simultaneous choice). We define an embedding \(e:XY\longrightarrow ZW\), with source elements \((x,\beta,i)\) for \(i=0,1\) and target elements \((z,w)\), by
\[
\begin{array}{ll}
e(x,\beta,0)=(z_0,\ell_\beta(x)),&x<l,\\
e(x,\beta,0)=((L,l,x),c_\beta),&x\geq l,\\
e(x,\beta,1)=((R,r,x),c_\beta),&x\leq r,\\
e(x,\beta,1)=(z_0,r_\beta(x)),&x>r .
\end{array}
\]
For distinct source \(B\)-indices the images have the same respective outer \(B\)-indices and hence preserve order. For fixed \(\beta\), the two successive source copies of \(A\) are split as
\[
 A_{<l}+A_{\geq l}+A_{\leq r}+A_{>r}.
\]
The first and fourth pieces are embedded into the left and right of the \(W\)-block using its outer order. The middle two pieces are embedded in the single target fiber at \(c_\beta\), with the first in \(L\) and the second in \(R\), each increasing. This verifies strictly increasing and injective on all four pieces and across every boundary. The embedding is a ZF construction.

Our task is to arrange \(A\) so that neither individual factor comparison has an embedding. All further proofs use the same two simple facts about supported maps: the possible moving coordinates of an output come from its inputs, and a reverse primary coordinate cannot vary increasingly with an input coordinate which is itself increasingly ordered.

## 2. The saturated dense order obstruction

Work externally in a choice ground containing a \(\kappa\)-saturated, \(\kappa\)-homogeneous DLO \(A\) of size \(\kappa\), where \(\kappa\) is regular with \(\kappa^{<\kappa}=\kappa\). Saturation means all strict cuts specified by fewer than \(\kappa\) lower and upper bounds are realized. Such an order is obtained by a chain of \(\kappa\) many stages of size \(\kappa\), realizing every cut with fewer than \(\kappa\) parameters at each stage. Regularity ensures all parameters of a desired cut occur in one stage. Back-and-forth of length \(\kappa\) extends every order isomorphism between subsets of size less than \(\kappa\) to a full order automorphism.

Suppose that any candidate map between the above orders has an external support \(S\subset A\) of cardinality less than \(\kappa\), in the sense that it commutes with every order automorphism fixing \(S\) pointwise; tags are fixed, and atoms are acted on coordinatewise. We show that neither of the two forbidden embeddings is supported.

For every finite tuple \(u\) of inputs, an output atom belongs to \(S\cup\operatorname{ran}(u)\): otherwise saturation supplies another atom with the same strict cut over this small set, and homogeneity extends the map moving the former to the latter while fixing all of \(S\cup\operatorname{ran}(u)\). That would move a coordinate of the output while fixing the function and its input. In addition, for a fixed orbit of inputs under the pointwise stabilizer of \(S\), every output tag is constant and every output atom is either a fixed member of \(S\) or one fixed input-coordinate projection. This follows by applying an automorphism mapping any chosen input in that orbit to another. We may enlarge \(S\) by one atom so it is nonempty. Saturation gives nonempty tails lying strictly below all of \(S\) and strictly above all of \(S\).

### Lemma 2.1: no supported increasing injection \(A\to Z\)

Consider the orbit of \(x\) strictly below all of \(S\). It is a single orbit, since all such \(x\) have the same strict cut over \(S\), and it has more than one point by saturation. The output tag \(L\) or \(R\) is constant there. An output anchor cannot be \(x\): then as \(x\) increases the output anchor increases and the \(Z\)-order, which reverses anchors, strictly decreases. Consequently the anchor is a fixed member \(a\in S\). Injectivity forces the inner coordinate to be \(x\), since the two coordinates would otherwise both be fixed. But \(x<a\), so the output cannot be in \(L\), whose inner coordinate must be at least its anchor. The entire far-left orbit maps into \(R\).

The same argument on the far-right orbit forces its image into \(L\): the fixed anchor \(a\in S\) is now below \(x\). This contradicts increasingness since \(L<R\).

### Lemma 2.2: no supported increasing injection \(Y\to W\)

Fix \(\beta=(l,r)\) with \(l<s<r\) for all \(s\in S\). For each single fixed tag \(i<2\), all input pairs satisfying this rectangular condition constitute one stabilizer orbit. Both outer output coordinates, naming some \(\beta'\in B\), lie in \(S\cup\{l,r\}\); if the output is not a middle singleton then its inner atom lies there too. Each coordinate is a fixed projection or fixed support atom on the whole orbit.

Suppose one input coordinate, say \(l\), is omitted from both outer output coordinates. Keep \(r\) fixed, vary \(l\) below \(S\), and keep the tag \(i\) fixed. Then the outer \(W\)-block and the within-block left/middle/right tag are fixed. Injectivity requires that the inner coordinate vary, and by the projection property it must be \(l\). But the input order decreases with increasing \(l\), while the inner \(W\)-order increases with increasing \(l\). This is impossible for an increasing injection. Exactly the same argument, varying \(r\) above \(S\) with fixed \(l\), shows that \(r\) must occur in the outer pair too.

Hence the outer pair consists of \(l,r\), in that order because it belongs to \(B\). No atom of \(S\cup\{l,r\}\) is strictly outside the interval \([l,r]\), so no left or right element of this \(W\)-block can be the output. Thus both distinct inputs \((\beta,0)\) and \((\beta,1)\) must be mapped to \(c_\beta\), another contradiction.

These lemmas also apply to the finite-support ordered Mostowski model by using \(\kappa=\omega\) and the ordinary rational DLO of atoms.

## 3. Transfer to pure ZF retaining any prescribed bounded dependent choice

We explain this explicitly, rather than assuming that a transfer of an arbitrary choice axiom follows merely from a Jech–Sochor bounded-rank transfer.

Start in ZFC+GCH. Fix a regular \(\kappa\) and a saturated homogeneous DLO \(A\) as in Section 2; choose regular \(\lambda>\kappa^+\). Let
\[
 \mathbb P=\operatorname{Fn}_{<\lambda}(A\times\lambda\times\lambda,2)
\]
ordered by extension. This is closed under decreasing sequences of length less than \(\lambda\). It adds no sequences of ground elements of length less than \(\lambda\) (decide the entries recursively and take a lower bound), so in particular preserves all cardinals at most \(\kappa^+\), the regularity of \(\kappa\), and adds no subsets of the ground finite powers \(A^n\), of size \(\kappa\).

In the full generic extension let \(g_{a,\xi}\subseteq\lambda\) be the generic subset at coordinate \((a,\xi)\). Distinct coordinates give distinct subsets by the dense requirement of a differing bit at a fresh last coordinate. Define
\[
 \widetilde a=\{g_{a,\xi}:\xi<\lambda\},\qquad
 \widetilde A=\{\widetilde a:a\in A\}.
\]
These \(\widetilde a\)'s are nonempty, pairwise disjoint and distinct.

The group \(\widetilde G\) consists of all lifts of order automorphisms \(\rho\) of \(A\) through arbitrary permutations of the individual \(\lambda\)-fibers. A lift acts as
\[
 \pi(a,\xi)=(\rho(a),\sigma_a(\xi)),
 \qquad
 (\pi p)(\rho(a),\sigma_a(\xi),\eta)=p(a,\xi,\eta).
\]
For \(S\in[A]^{<\kappa}\) and \(E\in[A\times\lambda]^{<\kappa}\), let \(H(S,E)\) consist of lifts with \(\rho\) pointwise fixing \(S\) and \(\pi\) pointwise fixing \(E\). The subgroups \(H(S,E)\) generate a normal filter which is \(\kappa\)-complete, since fewer than \(\kappa\) many supports may be united and \(\kappa\) is regular. Conjugation simply transports the two support sets. The names for \(g_{a,\xi}\) have support \((\varnothing,\{(a,\xi)\})\); the names for \(\widetilde a\) have support \((\{a\},\varnothing)\), and the name for \(\widetilde A\) together with its transported dense linear order is invariant under the entire group. Thus they are hereditarily symmetric. Use the resulting symmetric submodel \(N\) of ZF. The generic-structures construction is the two-coordinate version of Jech–Sochor and Karagila's *Preserving Dependent Choice*, Theorem 4.3 ([arXiv:1810.11301](https://arxiv.org/pdf/1810.11301)), with a larger closure cardinal for an especially simple relation argument below.

By the standard preservation lemma (Karagila, Lemma 3.1), a \(\kappa\)-closed forcing and \(\kappa\)-complete filter preserve \(\mathsf{DC}_{<\kappa}\) in the symmetric submodel of a ZFC ground. Both hypotheses hold here. For explicitness, to force a branch of length \(\nu<\kappa\) in any internally suitably closed tree without maximal nodes, recursively strengthen conditions and choose hereditarily symmetric names for its successive nodes, using the symmetric forcing theorem; at limits take lower bounds and a node extending the previously constructed sequence. The previous sequence is hereditarily symmetric because it uses fewer than \(\kappa\) names and the filter is \(\kappa\)-complete. Finally the full branch name is hereditarily symmetric for the same reason, and a common lower bound exists by closure. This shows below each condition forcing the tree hypotheses that a condition forcing the branch exists. Equivalently, Lemmas 3.1–3.2 show closure under sequences of length less than \(\kappa\) in the full extension. The ground remains inside \(N\), which lies inside the full extension; hence the indicated cardinal preservation also holds in \(N\).

Here is the exact relation-support fact needed in the obstruction. If a relation \(P\) on finitely many copies of finite powers of \(\widetilde A\), with fixed finite tags, belongs to \(N\), pull it back externally by \(a\mapsto\widetilde a\) to a relation \(P^*\) on the corresponding ground tuples. In the full extension this pullback is a subset of a ground set of size at most \(\kappa\). The \(\lambda\)-closure gives \(P^*\in V\), the ground. Write \(\widehat{P^*}\) for its canonical lifted relation name (not assumed a priori hereditarily symmetric). Since its value is \(P\), there is a condition \(p\) forcing
\[
 \dot P=\widehat{P^*}
\]
in the full forcing language, where \(\dot P\) is a hereditarily symmetric name having support \((S,E)\) for some \(S,E\) as above.

Put \(S'=S\cup\operatorname{proj}_A(E)\), still of size less than \(\kappa\). Fix any ground \(\rho\in\operatorname{Aut}(A,<)\) fixing \(S'\) pointwise. Choose a lift \(\pi\) which is the identity on all individual coordinates over the supported outer atoms in \(S'\). For each outer atom \(a\notin S'\), the set of fiber indices used by \(p\) above \(a\) has size less than \(\lambda\). Choose \(\sigma_a\) sending these indices outside all those used by \(p\) above \(\rho(a)\), possible since both forbidden sets are smaller than \(\lambda\); extend to a permutation of \(\lambda\) using ground AC. Because \(\rho\) fixes \(S'\) pointwise, it maps the complement of \(S'\) into itself. Thus \(p\) and \(\pi p\) agree where their domains overlap over \(S'\) and have disjoint used pair-coordinates elsewhere. They are compatible, and \(\pi\in H(S,E)\).

The translated condition therefore forces
\[
 \dot P=\widehat{\rho(P^*)},
\]
since \(\pi\dot P=\dot P\). A common extension of \(p,\pi p\) forces the two canonical lifted ground relations equal. The canonical names for distinct \(\widetilde a\)'s are forced distinct, so \(P^*=\rho(P^*)\). We have proved that every such relation is supported by \(S'\). This argument did not select names or witnesses inside the choiceless model: the pullback, the forcing relation, and the choice of compatible lifts all take place externally in the ground/full extension.

In \(N\), form the four orders over \(\widetilde A\) as in Section 1, using its internal transported order. Any graph of a candidate embedding \(X\to Z\) or \(Y\to W\) is a finite tagged relation of the specified kind. Different tuple arities can be kept as a finite union of separate relations, taking the union of their support sets. The external pullback would be a supported map over \(A\) and is ruled out by Section 2. Yet the Section 1 positive embedding belongs to \(N\) by its explicit ZF definition. This proves part 2 of the Theorem.

One can fix any bound on required lengths of DC and take a larger regular \(\kappa\) from the GCH ground. This proves separate relative consistencies at all such bounded strengths, not a claim that the proper class scheme of all dependent-choice lengths is compatible with the counterexample.

## 4. Counterexample under BPI and countable choice simultaneously

The finite-support Mostowski model suffices for BPI alone. For the simultaneous statement with countable choice, use Howard–Rubin's model \(\mathcal N38\), described in full in E. Tachtsis, *The Boolean prime ideal theorem does not imply the extension of almost disjoint families to MAD families*, Bull. Polish Acad. Sci. Math. 68(2) (2020), 105–115, published online 2021, DOI:10.4064/ba201014-22-1, [§4 Definitions 4.1, Facts 4.2–4.3, Theorem 4.4](https://www.impan.pl/shop/en/publication/transaction/download/product/114057). (The transfer citation below uses the exact numbered theorem in this source.) Its ambient atoms are a copy of \(A=\mathbb Q^\omega\) with the lexicographic order, externally in ZFA+AC. For \(n<\omega\) the \(n\)-level blocks are the classes of equality of initial segment of length \(n+1\). These blocks are ordered as \(\mathbb Q^{n+1}\) with the lexicographic order, externally a countable dense linear order without endpoints.

The group \(G_n\) is the full group of order automorphisms of this \(n\)-block order, acting on atoms by changing their initial segment of length \(n+1\) and leaving their remaining tail unchanged. The full group is \(G=\bigcup_n G_n\). A supporting set \(S\) is externally countable, well-ordered by the atom order, and has only finitely many \(n\)-prefixes for each \(n\). The pointwise stabilizers of these supports generate the model filter. We use these exact support and group conditions, not the erroneous assumption that \(G\) is the full order-automorphism group of \(\mathbb Q^\omega\). Enlarge any chosen support by one atom so it is nonempty.

It is Howard–Rubin's theorem, as stated verbatim in Tachtsis Theorem 4.4, that this permutation model of ZFA satisfies
\[
 \mathsf{BPI}+\mathsf{AC}_\omega+\neg\mathsf{DC}.
\]
The atom order and the Section 1 constructions are invariant and hereditarily symmetric. The embedding \(e\) of Section 1 is definable from a single chosen element \(z_0\) of \(Z\) and therefore belongs to the model.

We must redo the two negative embedding arguments, because here a whole atom need not be a fixed support atom or an input atom. Instead the following prefix-by-prefix version is sufficient.

For an internal map \(f\) with support \(S\), fix \(n\). Write \(S_n=\{s\restriction(n+1):s\in S\}\), a finite set in the \(n\)-block order. For a given input tuple of atoms \(u\), every output atom's \(n\)-prefix belongs to \(S_n\) or to the set of the input \(n\)-prefixes. Otherwise an order automorphism of the \(n\)-block order fixing those finitely many prefixes would move the output prefix. Its lift in \(G_n\) fixes \(S,u\), so fixes \(f(u)\), contradiction. This uses only finite homogeneity of the rational block order, as guaranteed by Fact 4.3.

In a single orbit of such input tuples under the subgroup of \(G_n\) fixing \(S_n\), their tails beyond \(n\) are fixed. By equivariance, the output tag and all output tails beyond \(n\) are constant on that orbit, and each output atom's \(n\)-prefix is either one fixed member of \(S_n\) or a fixed input-prefix projection. These conclusions are external facts about the action on a finite tuple; no internal choice of a sequence of automorphisms is needed.

### Lemma 4.1: no increasing embedding \(X\to Z\) in \(\mathcal N38\)

Here only \(n=0\) is necessary. Fix an arbitrary tail of an input atom and vary its first coordinate \(q\in\mathbb Q\) strictly below the finitely many first coordinates of the support. This is one \(G_0\) orbit under the stabilizer and has infinitely many points. On this orbit the anchor first coordinate of the output in either \(L\) or \(R\) cannot be the increasing input \(q\), because the anchor is ordered decreasingly. Therefore its first coordinate belongs to the finite support-prefix set and is constant; its remaining coordinates are also constant on the orbit, as is the \(L/R\) tag. Injectivity forces the inner atom first coordinate to be \(q\), with its other coordinates fixed. Since \(q\) is below the anchor's first coordinate, the output must be in \(R\). Repeating with a fixed-tail orbit above all support first coordinates forces the outputs to be in \(L\). Every input from the first orbit is strictly below every input from the second. This contradicts monotonicity.

### Lemma 4.2: no increasing embedding \(Y\to W\) in \(\mathcal N38\)

Fix individual atoms \(l,r\) such that \(l_0<s_0<r_0\) for every \(s\in S\). Fix a label \(i\in\{0,1\}\). Write \(\beta=(l,r)\) and let its putative image \((\beta,i)\mapsto w_i\) lie in the \(W\)-block named by \(\beta'_i=(l'_i,r'_i)\).

For an arbitrary \(n\), the prefixes \(l\restriction(n+1)\) and \(r\restriction(n+1)\) lie below and above, respectively, every member of the finite prefix set \(S_n\). The subgroup of \(G_n\) fixing \(S_n\) acts transitively on the tuples whose two prefixes lie in these respective extreme intervals, with the tails of \(l,r\) beyond \(n\) held fixed.

If the \(n\)-prefix of the input \(l\) were omitted from both outer output prefixes, vary that input prefix within the left extreme interval and keep the other input prefix and both tails fixed. By the orbit fact, both outer atoms of the output would remain fixed (their tails are invariant under \(G_n\)), and the within-block tag would remain fixed. Injectivity then forces any inner atom to have prefix the varying input prefix of \(l\); its own tail is fixed. Increasing this prefix decreases the input in \(B\) but increases the output in the left or right piece of the same \(W\)-block. Contradiction. Varying the \(r\)-prefix in the right extreme interval gives the same contradiction if the \(r\)-prefix is omitted. Thus the two outer prefixes of \(w_i\) must be
\[
 (l'_i\restriction(n+1),\, r'_i\restriction(n+1))
   =(l\restriction(n+1),\,r\restriction(n+1)),
\]
where the order follows from \(l'_i<r'_i\). The argument is valid for *every* \(n\) at the same fixed input \((\beta,i)\), not at unrelated inputs. Therefore \(l'_i=l\) and \(r'_i=r\) as full atoms.

If \(w_i\) were a left or right element of this block, its inner atom \(x\) would satisfy \(x<l\) or \(x>r\). The prefix fact at \(n=0\) says that \(x_0\) belongs to \(S_0\cup\{l_0,r_0\}\). If \(x_0\in S_0\), then \(l<x<r\), impossible. If \(x_0=l_0\), the prefix fact at each larger \(n\) can only give \(x\restriction(n+1)=l\restriction(n+1)\), because neither an \(S\)-prefix nor an \(r\)-prefix starts with \(l_0\). Hence \(x=l\), still impossible. Likewise \(x_0=r_0\) implies \(x=r\). No left or right image is possible, so \(w_i=c_\beta\) for both labels. This contradicts injectivity and proves the lemma.

Finally we pass from this permutation model to pure ZF **while retaining BPI and countable choice simultaneously**. The pertinent sentence
\[
 \neg\mathsf{PC}:\quad
 \exists X,Y,Z,W\ (X,Y,Z,W\text{ linear orders},\
 XY\leqslant ZW,\ X\not\leqslant Z,\ Y\not\leqslant W)
\]
is boundable. More explicitly, take four domains, four order relations and an embedding graph as existential witnesses. The two nonembedding clauses quantify only over subsets of the products of the corresponding domains. With standard ordered pairs all these sets, their elements, and the sets needed to check order embedding, lie in a fixed finite number of iterated powersets of the union of the quantified domains (one may use ten iterations, or just \(\mathcal P^\omega\) with nested power-set convention). Relativizing all checks to that segment changes neither existence nor nonexistence. Thus \(\neg\mathsf{PC}\) is the existential closure of a boundable formula. Pincus's theorem that such statements are (up to equivalence) injectively boundable is Tachtsis Fact 5.4, citing Pincus 1972, p. 722.

Pincus's transfer theorem for *joint* BPI, countable choice and injectively boundable statements is explicitly Tachtsis Theorem 5.5:

> If a conjunction of injectively boundable statements, BPI and countable choice has a permutation model, it also has a ZF model.

The reference given there is D. Pincus, *Adding dependent choice*, Ann. Math. Logic 11 (1977), 105–145. The hypothesis now holds in the Howard–Rubin model by the construction and Lemmas 4.1–4.2. Consequently pure ZF+BPI+\(\mathsf{AC}_\omega\)+\(\neg\mathsf{PC}\) is relatively consistent. This is part 1 of our theorem. The stronger ZF+BPI+DC assertion is not claimed.

To see that the result includes the plain independence statement: ZFC proves PC by the source Proposition 4.6/Corollary 4.7; by the usual relative-consistency of ZFC with ZF, no stronger starting consistency strength was used for either negative model.

## 5. Choice-preserving boundary and sharpness

The precise role of the source's choice step can be seen without a new axiom: ZF suffices for the positive product inequality whenever the first source order \(X\) has a well-orderable cofinal subset (or, by reversal, a well-orderable coinitial subset). Indeed, fix a well-ordered enumeration of a cofinal subset of \(X\), and suppose \(X\not\leqslant Z\). For each input block \(y\), let \(E_y\) be the nonempty set of target indices \(w\) met by its embedded image. It cannot be a singleton, since this would embed \(X\) into one \(Z\)-fiber. If \(E_y\) has a minimum, choose the index met by the first (in the fixed enumeration) point of the cofinal subset whose target index is strictly above that minimum. Such a point exists by monotonicity of the block embedding. If \(E_y\) has no minimum, use the index of one fixed point of \(X\). These assignments are definable without simultaneous choice, monotone in \(y\), and never select the minimum of \(E_y\) when a minimum exists. If distinct \(y<y'\) selected the same index, it would have to be the minimum of \(E_{y'}\), by the product order. This contradiction yields an increasing injection \(Y\to W\). The coinitial case uses the same argument avoiding maxima. In both of our countermodels, the support proof exploits the absence of a well-orderable cofinal or coinitial enumeration of the dense order. This boundary does not assert an equivalence of PC with any currently named choice axiom.

The counterexamples also display the exact gap from the source's weaker ZF implication \(XY\leqslant ZW\Rightarrow X\leqslant Z2\) or \(Y\leqslant W\). In our construction \(X\leqslant Z2\) is explicit: choose one \(a\in A\), send \(x\leq a\) into the \(R\)-block with anchor \(a\) of the first copy of \(Z\), and \(x>a\) into the \(L\)-block with anchor \(a\) of the second. Also \(Y=2B\leqslant 2W\) by doubling the central-singleton embedding of \(B\) into \(W\), while both unweakened inequalities fail. In particular the finite multiplicative enlargement in the source cannot be discarded even with the indicated widely used weak-choice principles.

## Bibliographic and priority audit

- E. Ervin, A. Marcone, T. Weinert, *Untranscendable order types*, arXiv:2602.24285v1, 27 February 2026, Proposition 4.6, Corollary 4.7, Question 6.7. Author PDF [p. 31](https://www.garrettervin.com/untranscendable.pdf). The problem is exact, not a stronger/new conjecture substituted for it.
- T. Jech, *The Axiom of Choice*, North-Holland 1973, Ch. 4/§4.5, Ch. 6/Thm 6.1, and Ch. 7/§7.1, for the ordered Mostowski model and first embedding theorem. The general support construction above is given explicitly and is a relative of known machinery.
- A. Karagila, *Preserving dependent choice*, arXiv:1810.11301, Lemmas 3.1–3.2 and Theorem 4.3, for the standard closure and generic-structures technique.
- P. Howard and J. E. Rubin, *The Boolean prime ideal theorem plus countable choice do not imply dependent choice*, Math. Logic Quart. 42 (1996), 410–420, §§5–6; model \(\mathcal N38\).
- E. Tachtsis, Bull. Polish Acad. Sci. Math. 68(2) (2020), 105–115, DOI:10.4064/ba201014-22-1, [PDF](https://www.impan.pl/shop/en/publication/transaction/download/product/114057), §§4–5, Thm 4.4 (the exact Howard–Rubin model), Fact 5.4 (boundable implies injectively boundable), Thm 5.5 (simultaneous BPI and countable-choice transfer). The latter cites D. Pincus, *Adding dependent choice*, Ann. Math. Logic 11 (1977), 105–145; see also Pincus, *Zermelo–Fraenkel consistency results by Fraenkel–Mostowski methods*, JSL 37 (1972), 721–743.
- Priority checked on 29 December 2026: live WRS public paper search yielded zero hits for both "2602.24285" and "untranscendable"; live Hexagon catalog search for "untranscendable" yielded zero works. GitHub code search in Infinilux/xiaoti-kuangzuo returned zero for the exact arXiv ID, distinctive word, and author combination. Public web searches for the original ID, Q6.7, product-order cancellation and Mostowski, plus aiXiv and AFTD queries, found the original question and background works but no matching counterexample claims. This is a reasonable provisional priority audit, not proof of absolute novelty.
- Status: complete candidate paper proof, no Lean formalization, not independently peer reviewed. This solves Question 6.7 only. No claims for Questions 6.1–6.6 or 6.8–6.13.