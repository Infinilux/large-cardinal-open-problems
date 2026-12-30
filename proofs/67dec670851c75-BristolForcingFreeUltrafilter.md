# A forceable weak choice principle over the Bristol model

## A precise instance of Question 10.18, using an announced theorem

In [*Approaching a Bristol model*](https://doi.org/10.1017/bsl.2025.10126), Question 10.18, journal PDF p.44, Asaf Karagila asks whether choice principles can be forced over the Bristol model.

Here is one explicit weak ultrafilter-choice principle: every infinite well-orderable set carries a free ultrafilter. In ZF this statement is equivalent to the existence of a free ultrafilter on ω. The latter fails in the Bristol model by the companion answer to Question 10.16.

We show that it is forceable by set forcing over any model of ZF+DC, so in particular over the Bristol model **using the announced result that it satisfies DC**. Karagila explicitly announces the positive DC result with Jonathan Schilhan in footnote 41 of the same published article. Their paper *Bristol models satisfy dependent choice* is also listed as in preparation in the references of [*Sequential and distributive forcings without choice*](https://doi.org/10.4153/S0008439522000753). We have not located a complete publicly available proof of that announcement. Accordingly, the application to the Bristol model below is dependent on this announced theorem and does not count as an independent resolution.

## Proposition

Let N be any model of ZF+DC. Forcing with P=([ω]^ω,⊆*) over N adds no new subsets of ω and adds a free ultrafilter on ω. Here the order means that q is stronger than p iff q∖p is finite; one may use the corresponding separative quotient of this preorder.

**Proof.** Every descending sequence (p_n:n∈ω) of conditions has a lower bound. Indeed each finite intersection ⋂_{i≤n}p_i is infinite, because p_n is almost contained in every earlier p_i. Recursively take k_n from that intersection with k_n>k_{n-1} (choose the least available integer each time). Then q={k_n:n∈ω} is infinite and q⊆*p_i for all i. P is countably closed; this particular closure argument does not need Choice.

To see that no real is added, let a condition p force that dot(r) is a subset of ω. By the forcing theorem, for each bit n every stronger condition has an extension deciding n∈dot(r). DC in N supplies a descending sequence of conditions below p which decide all these membership assertions in order. A countably closed lower bound q therefore decides the entire real to equal the subset of ω formed in N from those truth values. Such q are dense below p. Applying this to every real name shows P adds no new subsets of ω. The use of DC here is essential to the general dense-decision argument; we do not assume countable closure alone gives this in arbitrary models of ZF.

Let G⊆P be generic and define in the extension

    U={A∈P(ω)^N : there is p∈G with p⊆*A}.

This is a proper filter: it contains cofinite sets, is upward closed, and for two members use a common stronger condition in G to witness membership of their intersection. It contains no finite set because every condition is infinite. For any A⊆ω in N, the set of conditions q satisfying q⊆*A or q⊆*(ω∖A) is dense: given an infinite p, one of p∩A and p∖A is infinite and is such an extension. The generic filter meets this dense set, so U decides A or its complement. Since the extension has the same subsets of ω as N, U is a free ultrafilter on the entire extension's powerset of ω, not merely on the ground's proper subalgebra. ■

Finally, for an arbitrary infinite well-orderable set X in the extension, choose an injection e:ω→X (for a given wellorder, use its first ω elements). The family of subsets A⊆X with e^{-1}[A]∈U is a free ultrafilter on X. Conversely, the stated weak choice principle applied to X=ω gives a free ultrafilter on ω.

By the companion proof of Question 10.16 this principle fails in the Bristol model before forcing. The proposition therefore gives a nontrivial example of a weak choice principle which becomes true in a set-forcing extension, conditional on the DC theorem announced by the original author. It is not a claim that AC, AC for all well-orderable families, or the Boolean prime ideal theorem can be forced over the Bristol model.
