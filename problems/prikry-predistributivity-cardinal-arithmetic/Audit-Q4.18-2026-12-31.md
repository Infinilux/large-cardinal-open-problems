# Benhamou–Thei–Weltsch Q4.18 audit (2026-12-31)

## Scope

The candidate proves a ZFC sufficient condition for an (omega,kappa)-predistributive forcing to add no bounded subsets of kappa: it is enough that every smaller countable-cofinality cardinal mu satisfy 2^mu<kappa. It also gives the corresponding necessary condition for the first new bounded subset and relative independence at omega_2.

The general classification requested by Q4.18 remains open.

## Source-level checks

* The predistributivity property is correctly inherited by a cone below a condition.
* For a small ground power set, the dense family includes both coordinate-decision sets and one disagreement-witness family for every old binary function. Its cardinality is bounded by 2^|alpha|, which is the essential hypothesis.
* At the least cardinal mu receiving a new subset, all proper initial segments are ground-model objects. Predistributivity covers the mu many initial-segment decision dense sets by countably many uniform families; uncountable cofinality would produce one ground condition deciding an unbounded set of coherent initial segments, contradiction.
* The conclusion cf(mu)=omega and 2^mu>=kappa follows without assuming kappa regular or measurable. The CH/MA omega_2 split is clearly separated from the general case.

No source-level contradiction was found in this range theorem.

## Remaining boundary

The result does not classify the remaining cases, including possible successors of countable-cofinality cardinals with 2^mu>=kappa. It has no Lean formalization or fresh executable replay. Keep it labeled a substantial sufficient-condition theorem and omega_2 independence result, not a complete Q4.18 solution.