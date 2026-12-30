# Hamkins–Yao Questions 18 and 19

[Consolidated argument](../paper/IteratedHODGroundsShortProof.md) · [Lean file](HODGrounds.lean) · [Questions, §13](https://arxiv.org/pdf/2611.19573v1#page=24)

The two conditional deductions use the same attempted ordinary HOD history. The defining step for each target is required only when every earlier target is a ZF-ground. The arbitrary stage order represents ordinals, long enough for the set bound in Q19.

* `successor` combines the SVC collapse facts, first-prong invariance, composition and two applications of the intermediate model theorem. It works even when the input ground lacks Choice.
* `limit_ground` obtains a common ordinary ground of the earlier successors, then compares the relative and ordinary histories by induction **through** the candidate limit. The conclusion at that limit is a ZF-ground. Only strictly earlier targets are required to be grounds.
* `q18` rules out first failure. Every iterate is a ZF-ground and every successor is an ordinary ZFC ground. This covers the first clause and the ZF follow-up.
* `q19` transports the original bedrock through any finite path of forcing extensions and grounds. Intermediate-model codes and Hartogs force repetition among successor stages. The proof turns a repeated pair into a fixed point and proves constancy at every later stage, including limits.

The hypotheses reflect §§1–4 of the paper. `Geology` supplies ground and HOD facts including the joint collapse and homogeneity calculation. Its `AC` predicate denotes an intermediate ZFC model. `Tower` abstracts the ground-index recursion. `Relative` supplies set-directedness, substitution for finitely many parameters and the relative-iteration theorem of [Grigorieff, §10.1, Theorem 1](https://people.math.wisc.edu/~awmille1/old/m873-03/grigor.pdf#page=42) in its generic-extension case. `GroundFacts` supplies common grounds and the set bound for an interval of ordinary grounds. The background theorems and the implementation of the first-order codes are inputs. No assertion about Question 20 is used or obtained.

Run in this directory with Lean 4.36.0 and Std.

~~~sh
lake build HODGrounds
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true HODGrounds.lean
lake env leanchecker --fresh -v HODGrounds
~~~
