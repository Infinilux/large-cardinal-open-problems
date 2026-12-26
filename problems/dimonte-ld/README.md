# Dimonte: LD-algebras beyond I0

Original problem: V. Dimonte, *LD-algebras beyond I0*, NDJFL 60 (2019), §4, especially the two inequalities preceding Question 4.2. [Preprint](https://arxiv.org/pdf/1701.01343#page=10).

- First small inequality: j·k ≠ k·k, where j is proper and k is weakly proper but not proper. [Paper proof](paper/FirstInequality.md) complete as a paper argument; [abstract Lean core](lean/FixedCutoff.lean) independently compiled on Lean 4.36.0 with warnings-as-errors and no axioms; full set-theoretic formalization not done.
- Second inequality: j·j ≠ k·j — [existential forked-game paper proof candidate](paper/SecondInequalityForkGame.md) constructs a proper/non-proper pair with common low restriction and a shared first high orbit point. The abstract [common-orbit Lean core](lean/CommonOrbit.lean) was independently compiled without axioms. The full set-theoretic construction awaits independent review. Earlier [conditional fixed-point enumeration reduction](paper/SecondInequalityReduction.md) remains available; the new proof does not require its extra hypothesis.
- Freeness of the special two-generator algebra — open. The 2025 I2 construction of a different free two-generator algebra does not settle this special case.
