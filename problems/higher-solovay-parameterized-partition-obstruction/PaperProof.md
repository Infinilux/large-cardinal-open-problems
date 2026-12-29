# A general parity obstruction to full partition relations in higher Solovay models

**Status (29 December 2026):** Complete candidate paper proof, independently checked internally; not Lean-checked or peer-reviewed. Negative answer to Alejandro Poveda and Sebastiano Thei, [*Combinatorics in Higher Solovay Models*](https://arxiv.org/abs/2509.18991v4), arXiv:2509.18991v4, §4, Question 4 (PDF p. 22). The source proves a partition theorem for ordinal-definable colorings and asks whether unrestricted, in particular subset-of-\(\kappa\)-parameter-definable, colorings satisfy it. The unrestricted relation fails in every singular strong-limit higher Solovay model constructed inside ZFC.

## Theorem

Suppose \(W\models\mathrm{ZFC}\), \(\kappa\) is an infinite singular strong-limit cardinal of \(W\), and \(N=L(\mathcal P(\kappa)^W)^W\). Then there is in \(N\) an \(\mathbb F_2\)-linear map

\[
\ell:(\mathcal P(\kappa),\triangle)\longrightarrow\mathbb F_2
\]

such that \(\ell(\{a\})=1\) for every \(a<\kappa\). Moreover, the map is definable in \(N\) from a single parameter \(p\subseteq\kappa\) and the ordinal \(\kappa\).

Consequently, for every infinite well-orderable cardinal \(\tau\leq\kappa\),

\[
N\models\kappa\nrightarrow(\tau)^\tau_2.
\]

This includes \(\tau=\omega\) and applies whether brackets denote subsets of cardinality \(\tau\) or subsets of order type \(\tau\).

### Proof

Write \(\theta=\operatorname{cf}^W(\kappa)<\kappa\). In \(W\), choose a partition \(\langle I_i:i<\theta\rangle\) of \(\kappa\) into bounded intervals, using a cofinal increasing continuous sequence of ordinals beginning at zero. Each \(|I_i|<\kappa\). The intervals are part of the parameter data below and need not be ordinal-definable.

For any set \(J\), the finite subsets of \(J\) form a linear subspace \(([J]^{<\omega},\triangle)\) of the \(\mathbb F_2\)-vector space \((\mathcal P(J),\triangle)\). Finite cardinality modulo two is a linear functional on that subspace. In \(W\), use basis extension to extend it to a functional \(d_J:\mathcal P(J)\to\mathbb F_2\). Equivalently, extend the linearly independent singletons to a basis and assign zero to the added basis elements. In particular, \(d_J(\{x\})=1\) for every \(x\in J\).

Choose such \(d_i=d_{I_i}\) simultaneously for every \(i<\theta\), and one such \(d=d_\theta\) on \(\mathcal P(\theta)\). All these choices are made in \(W\), not in the choiceless model \(N\).

**Small-code lemma.** The tuple

\[
z=\langle\kappa,\theta,\langle I_i:i<\theta\rangle,\langle d_i:i<\theta\rangle,d\rangle
\]

has transitive closure of size at most \(\kappa\) in \(W\), and is definable in \(N\) from a single subset of \(\kappa\).

Indeed, strong limit gives \(2^{|I_i|}<\kappa\) and \(2^{|\theta|}<\kappa\). The graph of \(d_i\) contains one pair for each subset of \(I_i\); the transitive closures of these pairs, including the ordinal members of the subsets, together contribute at most \(2^{|I_i|}\cdot\kappa\leq\kappa\) objects. The graph of \(d\) has the analogous bound. Taking \(\theta<\kappa\) many such graphs and including the intervals, ordinals and the sequences themselves still gives size at most \(\kappa\).

In \(W\), enumerate the transitive set \(\operatorname{TC}(\{z\})\) bijectively by an ordinal \(\gamma\leq\kappa\), arranging that index zero represents \(z\). Pull membership back to a well-founded extensional relation \(E\subseteq\gamma\times\gamma\). The domain and the relation can be coded together as one subset \(p\subseteq\kappa\), by a fixed ordinal pairing function and numerical tags. Such a pairing exists canonically in ZF: well-order ordinal pairs by their maximum, then lexicographically, taking the rank of each pair. Restricted to \(\kappa\times\kappa\), the well-order has type \(\kappa\) for every infinite initial ordinal \(\kappa\). The construction is absolute between \(W\) and \(N\), and \(\kappa\) is still a cardinal of \(N\), since any smaller bijection in \(N\) would be one in \(W\).

By definition \(N\) contains every subset of \(\kappa\) from \(W\), hence it contains \(p\) and decodes the same domain and relation. External well-foundedness implies internal well-foundedness, and extensionality is absolute. Mostowski collapse in \(N\) exists by ZF and, by uniqueness, agrees with that in \(W\). Its value at zero is \(z\). This proves the lemma.

**The global functional.** Now work only in \(N\). For every \(A\subseteq\kappa\) put

\[
B_A=\{i<\theta:d_i(A\cap I_i)=1\},\qquad
\ell(A)=d(B_A).
\]

These expressions are well-defined because \(N\) and \(W\) have exactly the same subsets of \(\kappa\), hence of every \(I_i\) and of \(\theta\); the local functional domains are identical. Separation and Replacement form the sets \(B_A\) and the function \(\ell\) inside \(N\). By linearity of the local maps,

\[
B_{A\triangle A'}=B_A\triangle B_{A'}.
\]

Linearity of \(d\) therefore proves linearity of \(\ell\). If \(a<\kappa\), precisely one interval \(I_j\) contains \(a\). Every other coordinate evaluates the empty set to zero, so \(B_{\{a\}}=\{j\}\), and \(\ell(\{a\})=d(\{j\})=1\). The construction is definable from the code \(p\) and \(\kappa\).

**Negative partition relations.** Fix any infinite initial ordinal \(\tau\leq\kappa\) and let \(c\) be the restriction of \(\ell\) to \([\kappa]^\tau\) in \(N\). If \(H\in[\kappa]^\tau\), choose \(a=\min H\). Then \(H\) and \(H\setminus\{a\}\) are both in \(N\), and have the same infinite cardinality. If instead brackets denote order type \(\tau\), deleting the first point preserves the order type as well: the first \(\omega\) elements can be shifted one position, with all later elements fixed. But

\[
c(H\setminus\{a\})=\ell(H\triangle\{a\})=\ell(H)+1\ne c(H).
\]

Both are members of \([H]^\tau\), so \(H\) is not homogeneous. This holds for every candidate \(H\) and proves the theorem. \(\square\)

## Application to the exact question

In [Poveda–Thei, arXiv:2509.18991v4, §3.3 and §4, Question 4](https://arxiv.org/html/2509.18991v4#S4), the source's partition result is for ordinal-definable colorings of \([\kappa]^\omega\) into \(V_\mu\), for every \(\mu<\kappa\). The authors ask whether the unrestricted relation holds in \(L(\mathcal P(\kappa))^{V[G]}\), specifically discussing parameters in \(\mathcal P(\kappa)\).

In their setting \(\kappa\) is a singular strong limit of countable cofinality in the ambient ZFC forcing extension \(W=V[G]\). Apply the theorem with \(\tau=\omega\). The coloring takes precisely two values, \(0\) and \(1\), lying in \(V_\mu\) for \(\mu\geq2\); it refutes the unrestricted assertion and is definable from a single subset-of-\(\kappa\) parameter, with \(\kappa\) allowed as an ordinal parameter. No alteration of Prikry sequences is required. The original ordinal-definable partition theorem is not refuted: the parity tables were chosen in \(W\), and their code need not be ordinal-definable in \(N\).

The obstruction applies to every singular strong limit in ambient ZFC, at arbitrary cofinality and to every infinite well-orderable length. This is independent of the specific forcing used to produce the higher Solovay model and does not assume measurability of \(\kappa^+\). It neither asserts nor refutes the Baire or perfect-set results of the source, and does not answer its other open questions.

## Source and priority checks

- [arXiv version history](https://arxiv.org/abs/2509.18991) confirms v4 (June 3, 2026) as the latest version on December 29, 2026; v3 was withdrawn. Question 4 and the definitions were checked in the source PDF and HTML.
- Searches of the current repository for the exact identifier and source authors did not find the same problem. Public search for the exact title, identifier, question, and counterexample, including publicly indexed Hexagon and WRS pages, did not reveal an earlier proof. The live platform indices were not exhaustively accessible; absolute research priority is not asserted.
- Extending finite parity by a vector-space basis is elementary and not claimed as new. The contribution is combining the local linear functionals through the small-code lemma, giving a global parity map on the entire \(\mathcal P(\kappa)\) in the choiceless inner model and the obstruction to the explicit open problem.


**Refinement.** [ParameterBoundary.md](ParameterBoundary.md) shows that the bad parameter already lies in the ordinary normal-coordinate Prikry projection of the original construction, whereas the source's positive proof still works with fixed ground subset-of-κ parameters.
