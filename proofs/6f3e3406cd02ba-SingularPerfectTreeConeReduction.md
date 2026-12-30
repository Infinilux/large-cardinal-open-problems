# Singular binary perfect-tree forcing is locally regular perfect-tree forcing

**Draft for independent review.** Source: Mirna Džamonja, [*Friedman–Gitman's κ-Perfect Set Forcing for Regular and Singular Cardinals*, arXiv:2612.42026v1, §§2, 4](https://arxiv.org/html/2612.42026v1#S4), submitted December 25, 2026. Theorem 4.1 of that version leaves open a collapse alternative for its singular \(\kappa\)-perfect forcing. We rule out that alternative and identify the generic extensions of that forcing. This is not a solution to Solovay's problem (SP), and does not describe the wider-branching perfect-tree or ideal-tree forcings discussed in the introduction of the source.

Let \(\kappa\) be singular, let \(\theta=\operatorname{cf}(\kappa)\), and fix a strictly increasing continuous cofinal sequence \(C=\langle\kappa_i:i<\theta\rangle\) in \(\kappa\), as in the source. Work in ZFC. If “increasing” permits repetitions, take the increasing enumeration of the range, which still has order type \(\theta\) and is continuous. In Definition 4.2, let \(\mathbb P_{\kappa,C}\) be the forcing of downward-closed subtrees \(p\) of \({}^{<\kappa}2\) in which every node has an immediate successor and a splitting extension, every proper limit-length path belongs to \(p\), and the splitting positions along each node form a closed subset of its length. All splitting positions of \(p\) must belong to the range of \(C\). Strengthening means passing to a subtree. Let \(\mathbb S_\theta\) be precisely the regular \(\theta\)-perfect-tree forcing of Definition 2.1 (the same conditions on \({}^{<\theta}2\), with no extra restriction on splitting positions). In particular \(\mathbb S_\omega\) is ordinary Sacks forcing.

**Theorem.** For each \(p\in\mathbb P_{\kappa,C}\) there is \(T_p\in\mathbb S_\theta\) such that
\[
  \mathbb P_{\kappa,C}\downarrow p\ \cong\ \mathbb S_\theta\downarrow T_p
\]
as forcing orders. The two full forcings give exactly the same generic extensions of the ground model. In particular \(\mathbb P_{\kappa,C}\) preserves every ground-model cardinal larger than \(\nu=2^{|{}^{<\theta}2|}\) and the cofinality of each ordinal of ground-model cofinality larger than \(\nu\).

This conclusion holds with neither \(2^{<\theta}=\theta\) nor the strong-limit assumption. Under just \(\nu<\kappa\), in particular whenever \(\kappa\) is strong limit, \(\kappa\) and \(\kappa^+\) are both preserved. Thus the collapse alternative in the source's Theorem 4.1 does not occur. When additionally \(2^{<\theta}=\theta\) and \(2^\theta=\theta^+\), all cardinals and cofinalities are preserved (below \(\theta^+\) use the regular perfect-tree theorem, as checked below).

## Projection onto the splitting coordinates

Any node of a condition \(p\) extends to every prescribed greater length less than \(\kappa\): recursively take an immediate successor (say the least available bit) at successor steps and take the union at limit steps using the tree's closure. The same recursion builds a full branch of \(p\) through a node. Define
\[
  \pi_j(s)(i)=s(\kappa_i)\quad(i<j),\qquad
  T_p\cap{}^j2=\{\pi_j(s):s\in p\cap{}^{\kappa_j}2\}\quad(j<\theta).
\]
Before \(\kappa_0\) there is only one path. At every sampled level \(\kappa_j\), the map \(\pi_j\) is injective: the first disagreement between two distinct nodes of the same length is a splitting position of \(p\), necessarily some \(\kappa_i\) with \(i<j\). The maps commute with restrictions to earlier sampled levels, and injectivity means that compatible projected nodes come from compatible physical nodes.

The projected tree \(T_p\) is downward closed, and all its nodes extend to any later projected level. A node \(\pi_j(s)\) splits in \(T_p\) if and only if \(s\) splits in \(p\): the two immediate projected successors read precisely the bit at \(\kappa_j\); an available physical successor extends through the block to length \(\kappa_{j+1}\). Physical splitting extensions occur at sampled positions, so every projected node has a splitting extension. If \(j<\theta\) is a limit and \(u\in{}^j2\) has all proper restrictions in \(T_p\), the unique physical nodes lifting the restrictions are nested and have lengths cofinal in \(\kappa_j\); their union belongs to \(p\) by closure and lifts \(u\). Finally, a projected splitting-limit index \(i<j\) along \(u\in T_p\cap{}^j2\) corresponds to the physical splitting-limit position \(\kappa_i<\kappa_j\) along its lift, by continuity of \(C\). This limit is a split by the condition defining \(p\). Thus \(T_p\) belongs to \(\mathbb S_\theta\).

## Inverse lifting and full cone isomorphism

For \(x\in[T_p]\) let \(f_x\in{}^\kappa2\) be the union of the unique lifts of \(x\upharpoonright j\) over \(j<\theta\). They agree by the preceding injectivity argument. Every \(p\)-branch is uniquely recovered from its sampled bits this way.

Now take \(T\in\mathbb S_\theta\) with \(T\subseteq T_p\), and put
\[
   p[T]=\{s\in p:\exists x\in[T]\ (s\subseteq f_x)\}.
\]
Each node of \(T\) extends to a full branch of \(T\), by the same recursion as above. So \(\pi_j\) maps \(p[T]\cap {}^{\kappa_j}2\) **onto** \(T\cap{}^j2\), and splitting at a sampled node corresponds exactly to splitting in \(T\). There are no splits away from those positions since \(p[T]\subseteq p\). The relation likewise gives a splitting extension above every physical node, by extending along one of its witnessing branches to a sampled level and then to a split of \(T\).

To check physical closure, let \(0<\delta<\kappa\) be a limit and suppose every proper initial segment of \(s\in{}^\delta2\) belongs to \(p[T]\). Then \(s\in p\) by closure. Put \(\eta=\operatorname{otp}\{i:\kappa_i<\delta\}<\theta\) and \(u=\langle s(\kappa_i):i<\eta\rangle\). If \(\eta=0\), \(u\) is the root of \(T\). If \(\eta=i+1\), the proper initial segment of length \(\kappa_i+1<\delta\) has a witnessing branch, which shows \(u\in T\). If \(\eta\) is a nonzero limit, each proper restriction of \(u\) likewise belongs to \(T\); use its closure. Extend \(u\) to a branch \(x\) of \(T\). Both \(s\) and \(f_x\upharpoonright\delta\) lie in \(p\) and agree on all sampled bits below \(\delta\), so the first-disagreement argument proves equality. This verifies closure, including when \(\delta=\kappa_i\). To check closure of splitting positions, fix \(s\in p[T]\), with length \(\delta\), and use a witnessing branch \(x\) and the same definition of \(\eta,u\). Its splitting positions are exactly the \(\kappa_i<\delta\) for which \(u\upharpoonright i\) splits in \(T\), by branch extension for each immediate projected successor. A proper physical limit of these positions equals some \(\kappa_j<\delta\) by continuity and cofinality of \(C\), and \(j\) is a limit of the corresponding splitting indices below \(\eta\). By the split-closure of \(T\), the physical position \(\kappa_j\) also splits. Thus \(p[T]\) is a condition of \(\mathbb P_{\kappa,C}\).

It follows that \(T_{p[T]}=T\). Conversely any \(q\subseteq p\) in \(\mathbb P_{\kappa,C}\) is recovered from \(T_q\): every \(q\)-node lies on a full \(q\)-branch, and a full \(T_q\)-branch lifts uniquely to a branch of \(q\), since all its sampled prefixes lift within \(q\). Consequently \(p[T_q]=q\). Both maps preserve inclusion, proving the claimed isomorphism.

## Consequences and scope

A \(\mathbb P_{\kappa,C}\)-generic filter contains a condition \(p\); its restriction to the cone gives the same extension and can now be replaced by an \(\mathbb S_\theta\)-generic below \(T_p\). Conversely let \(p_*\) consist of the strings which are 0 at every nonsampled position. It is a condition and \(T_{p_*}={}^{<\theta}2\), so every \(\mathbb S_\theta\)-extension occurs as a \(\mathbb P_{\kappa,C}\)-extension below \(p_*\). This is an equality of the families of extensions, not a claim that the two full forcing orders are isomorphic.

The regular forcing has size at most
\[
 \nu=2^{|{}^{<\theta}2|}.
\]
Every ground-model cardinal \(>\nu\) and cofinality \(>\nu\) are therefore preserved. In particular the original strong-limit \(\kappa\) hypothesis gives \(\nu<\kappa\): first \(2^{<\theta}\le 2^\theta<\kappa\) and then \(2^{|{}^{<\theta}2|}<\kappa\). No hypothesis \(2^{<\theta}=\theta\) is needed for preserving \(\kappa,\kappa^+\) in the strong-limit case. Under the source's separate hypothesis \(2^{<\theta}=\theta\), \(|{}^{<\theta}2|=\theta\), so the displayed bound is exactly \(2^\theta\), and \(2^\theta<\kappa\) is sufficient by itself. For regular \(\theta\), \(2^{<\theta}=\theta\) gives \(\theta^{<\theta}=\theta\): every map of length \(<\theta\) to \(\theta\) has bounded range, and maps into each bound can be coded as subsets of a set of size \(<\theta\). The regular-case preservation theorem in [Džamonja §2–3](https://arxiv.org/html/2612.42026v1#S3), or classical Sacks fusion at \(\theta=\omega\), then preserves all cardinals and cofinalities up to \(\theta^+\). If \(2^\theta=\theta^+\), the cardinal bound and this regular argument together give full preservation.

The regular forcing adds a new subset of \(\theta\), so the singular forcing still adds a **bounded** subset of \(\kappa\). Indeed this obstruction is already in the source's Lemma 4.5 and the extraction of the sampled bit sequence in Corollary 4.6. The new consequence is the cone isomorphism and exact small-forcing reduction, which remove the possibility of a \(\kappa^+\)-collapse in Theorem 4.1, not a positive result for (SP). Dobrinen–Hathaway–Prikry ([APAL 2020](https://doi.org/10.1016/j.apal.2020.102827)) and Levine–Mildenberger ([Israel J. Math. 2024](https://doi.org/10.1007/s11856-024-2607-z)) study related singular perfect forcings, but in this application the critical feature is the single fixed cofinal sequence of permitted **binary** splitting coordinates. We use no identification with their wider-product forcings.

