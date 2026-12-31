# Holy–Lücke–Müller Q7.3 audit (2026-12-31)

## Scope and status

The repository rates this outward-compactness question at 4.5. The candidate
paper addresses only the **first** independent subquestion: it gives a
relative negative answer to the proposed global-superstrongness biconditional
using the exact `Psi_gss) rank-inclusion clause and the
Cai–Tsaprounis local consistency obstruction.

The second independent subquestion, asking whether the first
outward-large/global-superstrong cardinal can be singular, remains explicitly
unresolved.

## Source-level checks

* The translation from `Psi_gss)-largeness to actual inner-model
  embeddings uses the paper's Lemma 2.5, including the rank-inclusion
  coordinate. The audit confirms that this coordinate is the one controlling
  `V_{j(kappa)}subseteq M), not the critical point.
* If a witness has critical point below the tested cardinal, restricting it to
  `V_{gamma+1}) yields the required set embedding. The cited
  Cai–Tsaprounis theorem then implies an internal model of the global
  superstrong theory, giving the consistency obstruction.
* In a model of `T+not Con(T)`, the obstruction rules out smaller
  extendible critical points; hence the candidate's relative counterexample
  at the successor of a globally superstrong cardinal follows by
  incompleteness. The paper correctly labels the resulting model-theoretic
  consistency argument as potentially nonstandard and does not overstate it
  as a well-founded universe.
* The optional transitive-rank-model version is separately conditioned on
  the existence of a least rank satisfying `T); it is not silently inferred
  from `Con(T)).

No source-level contradiction was found in the stated first-subquestion
argument.

## Remaining boundary

This audit does not address the singular-minimum question, nor does it
classify all `Psi_gss)-large cardinals or establish a well-founded relative
consistency result from bare `Con(T)). There is no Lean formalization or
fresh executable replay. The safe status is a scoped negative answer to the
first subquestion with the second still open.
