# Minimal descriptions do not restore the finite-model property

**Scope.** [Md. Aquil Khan, *Modal Logics for Covering Systems in Rough Set Theory*, §8](https://arxiv.org/html/2612.32970#S8) asks whether the \(C_*\) and \(C_\#\) logics have the finite-model property after restricting to covers in which every point has a nonempty minimal description. The answer to the finite-model-property question is **no for both systems**. This does not address the separate question about strongly complete deductive systems.

For a covering \(\mathcal C\) of \(W\), write \(I(P)=\bigcup\{B\in\mathcal C:B\subseteq P\}\), and write \(\mathrm{md}(u)\) for the inclusion-minimal covering blocks containing \(u\). Write \(M(u)=\bigcup\mathrm{md}(u)\). In the systems at issue \(\Box\) is interpreted by \(I\), and \(\triangledown\) by either
\[
U_*(P)=I(P)\cup\bigcup_{u\in P\setminus I(P)}M(u),
\qquad U_\#(P)=\bigcup_{u\in P}M(u).
\]

**Finite validity.** Consider the formula
\[
(p\wedge\neg\Box p\wedge\Box q)\ \longrightarrow\ \Box(q\wedge\triangledown p).
\tag{1}
\]
At a point \(u\) satisfying the antecedent, write \(P=V(p),Q=V(q)\). Then \(u\in P\setminus I(P)\) and there is a block \(B\) with \(u\in B\subseteq Q\). In a finite cover, one can descend among the blocks containing \(u\) inside \(B\) to a minimal block \(D\). It is also globally minimal among covering blocks containing \(u\), because any proper subblock of \(D\) lies inside \(B\). Accordingly \(D\subseteq Q\), and \(D\subseteq M(u)\subseteq U_*(P)\cap U_\#(P)\). This same block witnesses the consequent of (1) for either semantics.

**Infinite countermodel with minimal descriptions.** Let \(W=\{x,z\}\cup\{y_0,y_1,\ldots\}\), with all displayed points distinct. Take the blocks
\[
D=\{x,z\},\qquad B_n=\{x\}\cup\{y_j:j\ge n\}\quad(n\ge0),
\qquad \{z\},\ \{y_n\}\quad(n\ge0),
\]
and no others. All points other than \(x\) have their singleton block as a minimal block. At \(x\), the block \(D\) is minimal and every \(B_n\) fails to be minimal since it contains \(B_{n+1}\); hence \(\mathrm{md}(x)=\{D\}\). Set \(P=\{x\}\) and \(Q=W\setminus\{z\}\). At \(x\), \(p\) holds, \(\Box p\) fails (there is no block \(\{x\}\)), and \(\Box q\) holds via \(B_0\). But \(I(P)=\varnothing\) and \(U_*(P)=U_\#(P)=D\). Therefore the argument of the final \(\Box\) has truth set \(Q\cap D=\{x\}\), whose lower approximation is empty. Formula (1) fails at \(x\), in both semantics, even though all points have nonempty minimal descriptions.

Formula (1) therefore separates validity on finite covering models from validity on the specified class. The extra property enjoyed by finite covers is stronger than just the existence of some minimal block at a point: every block through the point contains a minimal one through that point. The descending chain through \(x\) isolates exactly this distinction. \(\square\)
