# An exact ZF criterion for well-orderable crowded Hausdorff P-spaces

Source: Tachtsis–Wajch, [Constructing crowded Hausdorff P-spaces in set theory without the axiom of choice](https://arxiv.org/html/2510.11935v1#S11), Q11.5(1)–(3), *the explicitly asked well-orderable (WO) branch only*. The unrestricted nonwellorderable branch is not settled by this proof.

**Theorem (ZF).** P(WO,0-dim,T_2,crow) is equivalent to G(cf(aleph)>aleph_0), the existence of a well-ordered cardinal of uncountable cofinality.

In fact, under failure of G(cf(aleph)>aleph_0), every well-orderable subset of every T1 P-space is closed.

Proof. The forward use of G is already source Theorem 10.1(1)(ii)→(iii), based on Theorem 5.1. We prove the reverse. Suppose there is no well-ordered cardinal of uncountable cofinality. Then every infinite well-ordered cardinal has countable cofinality. In any T1 P-space, finite subsets are closed and countable unions of closed sets are closed (the latter follows by complementation from the definition of P-space).

Induct on the infinite initial ordinals kappa, together with the finite base case, to show every subset Y of the space of cardinality kappa is closed. Given such a Y, fix a bijection f:kappa→Y and a cofinal sequence (alpha_n) of ordinals strictly below kappa, possible since cf(kappa)=omega. Then Y=union_n f[alpha_n], and each f[alpha_n] has well-ordered cardinality strictly below kappa. Such sets are closed by the induction hypothesis. Their countable union is closed, proving the induction. This uses only the well-founded order of initial ordinals and single witnesses fixed for each Y, not any global choice principle.

If the underlying space is well-orderable, every subset is now closed, so the topology is discrete. No nonempty discrete space is crowded (has no isolated points). Thus a nonempty well-orderable crowded Hausdorff P-space, even without the zero-dimensional restriction, implies the existence of a well-ordered cardinal of uncountable cofinality. Combined with the original implication, this gives the claimed equivalence.

## Responses to Q11.5

- (2) WO branch: not strictly weaker than G; precisely equivalent.
- (3) WO branch: false in Gitik's model M17 where all uncountable well-ordered cardinals are singular. Cofinalities of ordinals are regular well-ordered cardinals in ZF, so in this model there is no uncountable cofinality of a well-ordered cardinal. Apply the theorem.
- (1) WO branch: unprovable in ZF relative to the consistency assumption of Gitik's construction, namely arbitrarily large strongly compact cardinals as stated in [Gitik, All uncountable cardinals can be singular, Israel J. Math. 35 (1980), 61–88](https://cris.tau.ac.il/en/publications/all-uncountable-cardinals-can-be-singular/). No absolute consistency claim or optimal strength claim.

All three conclusions are consequences of a single reverse implication, counted once as the independent WO question. The general existence of a crowded Hausdorff P-space with possibly nonwellorderable underlying set in Gitik's model remains unresolved in this note.

## Audit

The source explicitly separates WO from the unrestricted principle in all three subquestions. Its existing forward implication and earlier model results are credited. WRS full answer/paper datasets, TR public open-problems index and source/author terms found no directly matching answer. Candidate paper proof, external review and Lean verification pending.
