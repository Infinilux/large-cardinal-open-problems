# Tachtsis–Wajch Questions 11.1 and 11.12

Source: [Constructing crowded Hausdorff P-spaces in set theory without the axiom of choice, §11](https://arxiv.org/html/2510.11935v1#S11).

These two modules use native, model-owned sets in an arbitrary model of ZF (YesMetaZFC). The final theorems are:

- `TachtsisWajch.question_11_1_all`: CUC implies PS0 and all displayed alternatives PS0(I), PS0(II), PS0(C).
- `TachtsisWajch.question_11_12`: CUC, PS0 and PS1 are equivalent. The previously established directions in Theorem 7.4 are credited to the original authors; the reverse directions are consequences of the new CUC implication.

The proof constructs canonical countable transversals and their corresponding local P-space criterion. No choice axiom is assumed inside the object model. The two question numbers are covered by one unified new answer, not counted twice.

## Reproduction

Lean 4.36.0, YesMetaZFC `fdf328e5e071457225cbe981b98f7091b7e341b5`. First build `CanonicalPspace`, then `CanonicalPspaceVariants`; both were independently checked with `--trust=0 -DwarningAsError=true` and use only the three standard Lean axioms.

## Question 11.5, well-orderable branch only

`WellOrderableCrowdedPspace.lean` (imports `CanonicalPspace`) proves `question_11_5_WO` and the impossibility when all uncountable cardinals are singular. The non-well-orderable branch is not claimed resolved, and Gitik's published model is not itself constructed here. Both source files freshly replayed with strict flags and standard axioms only.

## Questions 11.3(1) and 11.4

`LocalizedPspace.lean` (imports the preceding modules) proves `question_11_3_1_iff` and `question_11_4_literal` in a genuine ZF model, including the converse of each local countable-union criterion. These are additional checked consequences of the unified result, not separately counted under the strict independent-answer ledger. Question 11.3(2) is not claimed resolved.
