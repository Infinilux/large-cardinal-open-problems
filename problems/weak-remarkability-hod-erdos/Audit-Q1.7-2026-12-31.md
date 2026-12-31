# Wilson Q1.7 scoped-strengthening audit (2026-12-31)

## Scope and status

Wilson Q1.7 remains open in full generality. The repository's paper is a
scoped strengthening: it handles colorings that are ordinal-definable from a
fixed small-rank parameter (and the corresponding relative HOD inner models)
under weak remarkability plus failure of Sigma-2 reflection. It does not cover
arbitrary non-OD colorings in V.

## Source-level checks

* The fixed-point argument chooses the least rank obstruction and checks its
  definition locally in sufficiently rank-closed levels. The proof explicitly
  avoids assuming the source and target rank heights are equal.
* The local `B(a,theta)) test includes a formula code, finite ordinal
  parameters, uniqueness in `V_theta), and badness. The paper explains why
  set satisfaction and the absence of an omega-homogeneous sequence are
  absolute at the required rank bounds.
* Minimality fixes the least color range and definition rank under the weakly
  remarkable embedding. The critical point sequence then yields homogeneity
  for every finite arity, not merely invariance under a uniform shift.
* The final tree argument transfers an infinite branch from the embedding
  extension back to V via well-foundedness absoluteness.
* The HOD_x consequence is separately limited to colorings available in the
  relative inner model. It does not silently turn the low-parameter theorem
  into a theorem about all V-colorings.

No source-level contradiction was found in this scoped argument.

## Remaining boundary

The unrestricted Wilson Q1.7 / DGN Q6.3 question remains open. There is no
Lean formalization or fresh executable replay in this directory. The result
should remain classified as a supplementary low-parameter/relative-HOD
theorem, not a full numbered-question solution.
