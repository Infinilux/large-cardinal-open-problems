# Dot formalization progress

Updated 2026-12-30. Work branches only; this is not an inventory of all mathematical proofs or a claim of peer review. Existing work on main is not counted as new.

| Problem | Verified Lean work | Remaining scope |
|---|---|---|
| Goh uniform separators | `problems/goh-coanalytic-separator-uniform-diagonal/lean/UniformSeparator.lean` (f3177a4) | Conditional core; see local README. |
| Wild matching Ramsey stability | `problems/wild-matching-ramsey-stability/lean/TwoLayer.lean` (f3177a4) | Conditional/two-layer core; see local README. |
| Ben-Neria–Müller rank-to-rank Mitchell order Q5.1/Q5.2 | Branch `formalize/dot-mitchell` at faa4bad; finite and grouped literal families, countable poset realization in the project universe, family quotient and nontransitivity; 118 build jobs and fresh kernel replay | Retain project hypotheses, distinguish individual extenders from family comparisons; avoid speculative extensions. |
| Khan–Hayat–Haidar Remark 7.4 | `adjacent-math/k-adjacency-single-join/lean/ElevenVertex.lean` (f0d10e7); eleven-vertex existence subquestion complete, exact dimensions 8 and 12; strict build and fresh kernel replay | Both uniform linear bounds now complete in `LinearBounds.lean` (811 lines); exact-excess lower construction and smaller-order exclusion not formalized. |
| Qi Q3 (LTY) | `problems/qi-lty-critical-cut-height/lean/LTY.lean`; all-level odd-generator lemma, exact quotient order, greatest class, well-founded iff bounded, finite order size and algebraic counterexample | Finite-quotient representation in actual rank embeddings, eventual critical-point/oddness identification and the I2 existence input not yet formalized. Full set-theoretic Q3 not counted as complete. |

Next pass: for Remark 7.4, the remaining exact E₄(s) endpoint needs the original H₄,r lower construction and small-size classification. Otherwise prioritize an unformalized precise original subquestion with a complete paper proof and manageable dependencies; check the latest main tree before editing. In particular, consider the discrete/combinatorial original questions. Use established library foundations when available, preserve theorem interfaces and document genuine assumptions rather than accepting the desired conclusion as a premise.
