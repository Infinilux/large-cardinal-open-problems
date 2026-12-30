# Complete classification of \(h(n,5)\)

**Additional literature audit:** [WRS-P010255-v1](https://worldresearchstate.com/research/papers/WRS-P010255/v/1/) establishes an eventual translation law and a finite but unevaluated formula for order five. Separately Shin Young Jae's [20 December 2026 Lean repository](https://github.com/young3325/Degree-Monotone-Path-Saturation/tree/cdb9af1145a15e4769371fcbdb6fd40ee3658c51), also [indexed by AI Proof Watch](https://aiproofwatch.com/problems/degree-monotone-path-saturation-six-plus-two), establishes exactly the residue-2 case. We credit that prior case; our remaining residue formulas and complete small-order exceptions are the distinct full-range contribution. External human review remains pending.

For a simple graph, a path is degree-monotone if successive vertex degrees in the ambient graph are nondecreasing in one direction. The saturation number \(h(n,5)\) is the minimum number of edges of an \(n\)-vertex graph having no degree-monotone path on five vertices, but acquiring such a path whenever any missing edge is inserted.

Randjelović [*On the saturation number for degree-monotone paths*, §5](https://arxiv.org/pdf/2612.26514#page=12) and Davoodi [arXiv:2612.23384](https://arxiv.org/abs/2612.23384) established the asymptotics and the exact residues 0 and 1; exactness for general \(n\) remained open in those papers. The four remaining residue-class proofs in this folder give the complete answer.

For all \(n\ge1\),
\[
h(n,5)=
\begin{cases}
\binom n2,& 1\le n\le4,\\
9,& n=5,\\
11,& n=9,\\
7t,&n=6t,\ t\ge1,\\
7t+2,&n=6t+1,\ t\ge1,\\
7t+4,&n=6t+2,\ t\ge1,\\
7t+5,&n=6t+3,\ t\ge2,\\
7t+6,&n=6t+4,\ t\ge1,\\
7t+7,&n=6t+5,\ t\ge1.
\end{cases}
\]
Equivalently, for \(n\ge6\) other than \(n=9\), put \(n=6t+r\), \(0\le r<6\). The value is \(7t\) when \(r=0\), \(7t+2\) when \(r=1\), and \(7t+r+2\) when \(2\le r\le5\).

The proofs:
* [Residue 2](ResidueTwo.md), with an eight-vertex eleven-edge block.
* [Residue 3](ResidueThree.md), including the order-nine exception.
* [Residue 4](ResidueFour.md), using a complete four-vertex block.
* [Residue 5](ResidueFive.md), including the order-five exception.

All four lower bounds are structural arguments using the degree counts and local restrictions from the source papers, with explicit insertion witnesses for the constructions. The \(n\le4\) values follow because saturation with fewer than five vertices is possible only in a complete graph. No exhaustive computational search is needed for the theorem.

This solves the explicitly posed exact-value problem for threshold \(k=5\). The separate Problem 15 (existence and value of the limit \(h(n,k)/n\) for every \(k\)) and exact threshold \(k=6\) are not settled here. The paper proofs have been independently checked internally; external peer review and Lean formalization are pending.
