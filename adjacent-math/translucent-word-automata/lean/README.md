# Otto Research Problem 3.1(b): nonsemilinearity

Source: Friedrich Otto, *Finite Automata with Translucent Words: Many Variants and Open Problems*, 35th Theorietag 2025, [Research Problem 3.1(b), printed p. 68](https://www.informatik.uni-giessen.de/theorietag2025/2025-Theorietag35-Schotten.pdf#page=76). Repository proof: [IndependentNonSemilinearity.md](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/adjacent-math/translucent-word-automata/paper/IndependentNonSemilinearity.md).

`Translucent.lean` is a complete concrete counterexample in the ordinary returning, independent, deterministic, prefix-code, global maximal-prefix model. It defines the exact six-state automaton and five-letter alphabet from the manuscript, with the separator named `mark`. The code is permitted to overlap readable initial letters, as allowed in the independent variant.

* The scan relation exists, is unique, skips a finite concatenation of code words, and skips a longest such prefix. Ordinary transitions delete one symbol and are deterministic.
* The one-separator restriction is proved from the actual accepting computations, not imposed on the language. The paired-block round invariant and even-halving/odd-terminal analysis are verified.
* Every accepted one-separator word satisfies #a ≤ 2^(#c); the explicit words (ab)^(2^k)(cd)^k mark are accepted for every k.
* The Parikh image is proved not to be a finite union of linear components. The proof handles the one-separator slice directly using the repetition of period vectors, then shows such a semilinear image would give a linear bound contradicted by the powers-of-two witnesses. No closure theorem or unverified language equivalence is assumed.

The endpoint `Otto.problem_3_1b_counterexample` gives the precise machine validity properties and nonsemilinearity; `Otto.not_semilinear` is the original negative counterexample. This answers the semilinearity subquestion only, not the other problems of Research Problem 3.1.

Verification (Lean 4.36.0, Std):
```sh
lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o Translucent.olean Translucent.lean
LEAN_PATH=. leanchecker --fresh Translucent
```

The audited endpoints depend only on the standard Lean axioms propext, Classical.choice and Quot.sound. No custom axioms, sorry or native checking.
