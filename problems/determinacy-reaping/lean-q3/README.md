# Bahrke–Trang Question 3 · the finite counting argument

[Question 3, p. 14](https://arxiv.org/pdf/2611.14366v1#page=14) · [Paper proof](../paper/MaximalIndependenceWithoutDC.md) · [Lean source](Independence.lean)

`BT.q3` constructs a set U outside the family F such that adding U preserves independence. It works with any ideal I and assumes the two pieces of background below. In particular there is no assumption of countable completeness for I or of dependent choice. [Question 1](../lean-yesmetazfc/README.md) concerns reaping and uses a separate project.

## Connection to the question

* `Fibers` supplies a countably infinite sequence of distinct members and an enumeration of realized bit signatures on that sequence. The standing axiom on [p. 1](https://arxiv.org/pdf/2611.14366v1#page=1) supplies the sequence for any infinite family. On an ordinal the realized signatures are well-orderable by least representative. Under AD they are countable. Repetitions in the enumeration cause no difficulty.
* `Category` is used only for G, the set of reals whose fiber union almost contains a finite Boolean combination. If G is meager, some real avoids it in both orientations. Otherwise the Baire property and [Miller's lemma, Lemma 22](https://arxiv.org/pdf/2611.14366v1#page=10) give a perfect almost-disjoint family in G. We index a subfamily by Baire space using the injection into Cantor space that writes each successive number k as k ones followed by a zero.
* `Logic.value` supplies classical yes/no decisions on propositions, as available in classical ZF. The implementation never extracts an element from a general existential statement into data. The kernel reports only `propext` and `Quot.sound` for the audited statements, including `BT.q3`. The argument is a conditional deduction on the displayed data. It does not formalize the surrounding model of AD.

## Proof

1. `avoid` refines a pattern with fresh coordinates to avoid any initial finite block of fibers. Thus `incompatible` proves that **all** witness pairs on two almost-disjoint indices clash.
2. `cylinder` and `finite_bound` enumerate binary assignments on the combined support of a finite list. Each consistent pattern of length at most n accepts at least a fraction 2⁻ⁿ of the rows. Disjointness gives the bound 2ⁿ. The estimate remains valid with repeated entries.
3. `projection` only extracts witnesses by induction over a finite list. For each n at most 2ⁿ different n-th coordinates occur among branches with a witness of length at most n. `diagonal` tests the integers from 2ⁿ down to 0, taking the first omitted value at each coordinate. The resulting branch can have no finite witness. This short version of the paper's last counting step bypasses the ranking of finite sets of reals.
4. Consequently G is meager. `splitter` produces a union of fibers splitting every Boolean combination. `q3` verifies strictness and independence for the enlarged family explicitly, using `none` for the new member.

This yields the negative answer for **infinite** families under the standing hypotheses. Finite maximal families for atomic ideals are outside the claim.

## Check

~~~sh
lake build Independence
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true Independence.lean
lake env leanchecker --fresh -v Independence
~~~
