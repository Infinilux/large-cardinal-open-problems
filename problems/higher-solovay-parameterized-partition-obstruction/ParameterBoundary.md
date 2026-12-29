# Ground parameters versus the normal-coordinate Prikry projection

**Addendum, 29 December 2026**, to [the parity-obstruction proof](PaperProof.md). This is a same-question refinement, not another solved-problem count.

In Poveda–Thei's [higher Solovay construction](https://arxiv.org/abs/2509.18991v4), let \(V\) be the ground, \(G\) the Merimovich forcing generic and \(N=L(\mathcal P(\kappa))^{V[G]}\). Write \(G_{\{\kappa\}}\) for the projected generic at the singleton domain \(\{\kappa\}\), and \(s_\kappa\) for its increasing cofinal sequence of order type \(\omega\). The source identifies the singleton-domain forcing with usual tree Prikry forcing (Remark 2.21), gives the projection (Lemma 2.22), and uses precisely this sequence in Theorem 3.6. The primal forcing adds no bounded subsets of \(\kappa\) (its Prikry property and \(\kappa\)-closed direct extension; see also the explicit equality \(V_\mu^{V[G]}=V_\mu^V\) in the proof of Theorem 3.6).

**Proposition.** The following two statements hold in the source's setting.

1. Any coloring in \(N\) that is first-order definable there from ordinal parameters and a fixed subset of \(\kappa\) belonging to \(V\), with domain \([\kappa]^\omega\) and range in \(V_\mu\) for \(\mu<\kappa\), has an infinite homogeneous set. In fact the proof of source Theorem 3.6 provides a homogeneous final segment of \(s_\kappa\).
2. There is a two-coloring in \(N\) with no infinite homogeneous set, definable there from a single subset of \(\kappa\) already belonging to \(V[G_{\{\kappa\}}]\). Thus the failure of the unrestricted relation in Question 4 does not require any parameter added by a nonnormal coordinate.

## Proof

**Ground-parameter positive side.** Fix a ground \(a\subseteq\kappa\), and express the internal definition of the coloring by a formula \(\varphi(s,x,\alpha,a)\) relativized to \(L(\mathcal P(\kappa))\). This is absolute between the ambient models with the same full \(\mathcal P(\kappa)\), the same ordinals, and the same \(a\) that occur in the source's constellation argument. The point is that those models have the identical inner model at which the formula is evaluated, and \(a\) itself is in it because it is a subset of \(\kappa\).

Run the proof of Theorem 3.6 with \(\check a\) as an additional parameter in every forcing formula. Claim 3.6.1 uses the direct-extension closure and the Prikry property to decide a color in the unchanged ground \(V_\mu\); adding the fixed parameter does not change any closure or density calculation. Claim 3.6.2 transfers the forced statement to \(V[G]\) by the constellation lemma, preserving the original normal projection's sequence. Claim 3.6.3 replaces that sequence by an arbitrary infinite subsequence of the resulting tail, adjoining the fixed initial stem as in the source. Both alternative generics are over \(V\); hence they agree on \(a\), and still compute the same full \(\mathcal P(\kappa)\), so the very same absoluteness step works with \(\varphi(s,x,\alpha,a)\). The resulting tail is homogeneous. In particular, bounded subset-of-\(\kappa\) parameters are covered because the forcing adds no bounded subsets.

**Normal-projection negative side.** In \(V\), where \(\kappa\) is strongly inaccessible, choose for every bounded ordinal interval \(I\subseteq\kappa\) a linear map \(d_I:\mathcal P(I)^V\to\mathbb F_2\) extending finite parity, and choose \(d:\mathcal P(\omega)^V\to\mathbb F_2\) with the same property. There are \(\kappa\) many such intervals and each table has cardinality less than \(\kappa\). As in the small-code lemma of the main proof, the table of all these maps, including their actual domains, has transitive closure of size at most \(\kappa\); choose a single ground code \(p_0\subseteq\kappa\) for it using an ordinal relation and Mostowski collapse.

In \(V[G_{\{\kappa\}}]\) decode the increasing sequence \(s_\kappa=\langle a_n:n<\omega\rangle\) and use it to partition \(\kappa\) into \(I_0=[0,a_0)\) and \(I_{n+1}=[a_n,a_{n+1})\). Each interval belongs to \(V\) individually; the sequence of intervals need not. Since no bounded subsets of \(\kappa\) are added by the full forcing, every local \(d_{I_n}\) is still defined on the full \(\mathcal P(I_n)\) of \(V[G]\), and \(d\) on its full \(\mathcal P(\omega)\). This is also true in the intermediate projection extension.

Combine \(p_0\) with the range of \(s_\kappa\) using two tags and the fixed ordinal pairing described in the main proof. The resulting single code \(p\subseteq\kappa\) belongs to \(V[G_{\{\kappa\}}]\) and therefore to \(N\). In \(N\) decode the maps and the sequence (by increasing enumeration of its range), and set

\[
\ell(A)=d(\{n<\omega:d_{I_n}(A\cap I_n)=1\}),\qquad A\subseteq\kappa.
\]

Linearity and the value \(\ell(\{a\})=1\) are verified exactly as in the main proof. Restrict to \([\kappa]^\omega\). Every infinite \(H\) and its deletion of the least element have opposite colors. The code \(p\) is the one permitted subset-of-\(\kappa\) parameter; no generic at any other extender coordinate occurs in the construction.

This gives the claimed boundary between ground parameters and parameters in the ordinary Prikry projection. The code includes preselected ground parity tables, so we do **not** claim the coloring is definable from \(s_\kappa\) alone without additional definability assumptions on those tables. The positive side is a direct preservation of the source's proof and is credited to that argument. \(\square\)
