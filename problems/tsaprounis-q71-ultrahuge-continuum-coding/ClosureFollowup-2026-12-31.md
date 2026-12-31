# Closure follow-up: reindexing below \(\theta^+\) (2026-12-31)

This note revisits the closure objection raised against §3.1 of
\`PaperProof.md\`. It does **not** certify the whole Q7.1 construction, and it
does not replace the independent audit \`Audit-2026-12-31.md\`. It isolates one
point that needs a more precise formulation.

## Claim

Assume the cardinal-preservation assertions already used in §§1.1 and 3.1:
in particular, \(\theta\) and its successor are computed the same in
\(W=M[G_\rho]\) and in the ambient extension \(V[G]\). Suppose

\[
  {}^{\theta}W\cap V[G]\subseteq W.
\]

Then for every ordinal \(\eta<\theta^+\), every ambient
sequence \(x:\eta\to W\) belongs to \(W\).

## Proof

Because \(\eta<\theta^+\) and \(\theta^+\) is preserved, \(W\) computes
\(|\eta|\leq\theta\). Thus there is in \(W\) a surjection
\(p:\theta\twoheadrightarrow\eta\). This is a cardinal-arithmetic fact
inside \(W\); it is not obtained by applying the external closure assumption.

In \(V[G]\), form \(y=x\circ p:\theta\to W\). The assumed external
\(\theta\)-closure gives \(y\in W\). In \(W\), define
\[
q(\alpha)=\min\{\beta<\theta:p(\beta)=\alpha\}
\]
for \(\alpha<\eta\). Replacement gives \(q:\eta\to\theta\) in \(W\), and
then \(x=y\circ q\in W\). The case \(\eta\leq\theta\) is included by the
same argument (or by the identity/inclusion maps).

Consequently the sentence in §3.1 saying that sequences of every length
\(\eta<\theta^+\) are obtained “by reindexing via a surjection
\(\theta\to\eta\)” is mathematically sound **provided** the proof has
explicitly established preservation of \(\theta^+\), not merely that
\(\theta\) remains a cardinal.

## Consequence for the grouped diagonalization

At a proper limit stage \(\lambda<\theta^+\), the preceding chain is a
\(\lambda\)-sequence of members of \(W\), hence belongs to \(W\). The internal
\(\leq\rho\)-directed closure can therefore bound it whenever the argument
has shown \(\lambda\leq\rho\) (as intended by the choice of the target
interval). Thus the earlier objection “there is no surjection
\(\theta\to\eta\) when \(\theta<\eta<\theta^+\)” is false in cardinal
arithmetic: every such \(\eta\) has cardinality \(\theta\), so a
surjection exists.

This removes that particular closure objection. It does **not** verify the
other dense-presentation, cardinal-preservation, or lift/recovery steps in
the paper. A final proof should cite the exact lemma preserving
\(\theta^+\) (and the bound \(\lambda\leq\rho\)) at the point where this
reindexing is used. No Lean or external peer review is claimed here.
