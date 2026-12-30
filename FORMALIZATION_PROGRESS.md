# Dot formalization progress

Updated 2026-12-30. Work branches only; this is not an inventory of all mathematical proofs or a claim of peer review. Existing work on main is not counted as new.

| Problem | Verified Lean work | Remaining scope |
|---|---|---|
| Goh uniform separators | `problems/goh-coanalytic-separator-uniform-diagonal/lean/UniformSeparator.lean` (f3177a4) | Conditional core; see local README. |
| Wild matching Ramsey stability | `problems/wild-matching-ramsey-stability/lean/TwoLayer.lean` (f3177a4) | Conditional/two-layer core; see local README. |
| Ben-Neria–Müller rank-to-rank Mitchell order Q5.1/Q5.2 | Branch `formalize/dot-mitchell` at faa4bad; finite and grouped literal families, countable poset realization in the project universe, family quotient and nontransitivity; 118 build jobs and fresh kernel replay | Retain project hypotheses, distinguish individual extenders from family comparisons; avoid speculative extensions. |
| Khan–Hayat–Haidar Remark 7.4 | `adjacent-math/k-adjacency-single-join/lean/ElevenVertex.lean` (f0d10e7); eleven-vertex existence subquestion complete, exact dimensions 8 and 12; strict build and fresh kernel replay | Both uniform linear bounds complete in `LinearBounds.lean`; `ExactLarge.lean` exact E₄(s) for s≥8 and no feasible nonempty graph for s<5; `SmallExcess.lean` exact E₄(5) and exact lower witnesses for 6,7. `SixBound.lean` now proves E₄(6)=2 analytically (325 lines); only E₄(7) universal upper remains. SevenProfiles/SevenSearch now verify actual-graph reduction and completeness of the pruned sorted search (390 lines); TenProfiles/ExactSeven add full order-ten safe-deletion bridge and precise conditional E₄(7) endpoint. Two finite computed obligations remain (no trusted native axiom). |
| Qi Q3 (LTY) | `problems/qi-lty-critical-cut-height/lean/LTY.lean`; all-level odd-generator lemma, exact quotient order, greatest class, well-founded iff bounded, finite order size and algebraic counterexample | Finite-quotient representation in actual rank embeddings, eventual critical-point/oddness identification and the I2 existence input not yet formalized. Full set-theoretic Q3 not counted as complete. |

| Enayat Q7.2 | `problems/uniform-two-colour-class-ramsey/lean/UniformRamsey.lean`; uniform two-colour reduction and set-length Hartogs chain, abstract model interface including nonstandard arities | GBC syntax, class comprehension/collection and internal model instantiation, source Theorem 4.9 not yet Lean. |

| Kaplan §3 ordinary Ketonen filter conjecture | `problems/kaplan-ordinary-ketonen-filter-obstruction/lean/DiagonalCapture.lean`; ground diagonal lemma, all finite critical intervals, partition–intersection completeness and precise trace extension, no-proper-filter conditional endpoint | Actual finite normal ultrapower construction and source forcing-model incomparability / internal-model interfaces remain. |

| Otto Research Problem 3.1(b) | `adjacent-math/translucent-word-automata/lean/Translucent.lean`, full independent deterministic prefix-code global-mode nonsemilinear counterexample; actual scanner, acceptance and Parikh proofs. | Complete original semilinearity subquestion. Other parts of 3.1 not claimed. |

| Pelayo Gómez Problem 9.3 (chromatic splitting-level ideals) | `problems/chromatic-tree-ideal-katetov-classification/lean/Chromatic.lean` and `CanonizationBridge.lean`; complete inclusion classification, genuine injective sufficient run-word criterion (finite and infinite runs), periodic positive comparison, finite-prefix compactness, full finite-height grid and lattice obstruction | Arbitrary-map compactification/localization canonization §3.1–3.3 remains; conditional necessity fully reduced to this input. Central P9.1 and full Katětov P9.3 not claimed, P9.4 not yet formalized. |

Next pass: prioritize additional important original questions with complete, self-contained Lean endpoints; check latest main before beginning. E₄(7) finite certificate remains deferred due to pure-kernel memory bottleneck. Mathlib cache was blocked by network policy; do not bypass. Other completed conditional proofs retain documented source-model hypotheses.
