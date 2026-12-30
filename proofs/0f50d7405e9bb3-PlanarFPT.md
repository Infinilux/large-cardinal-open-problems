# Multipacking on planar graphs is fixed-parameter tractable in solution size

**Source.** Das–Islam–Lokshtanov, *On the Complexity of Multipacking*, ESA 2026, [§6 Question 1, second sentence](https://drops.dagstuhl.de/storage/00lipics/lipics-vol388-esa2026/html/LIPIcs.ESA.2026.152/LIPIcs.ESA.2026.152.html#sec-6), [DOI](https://doi.org/10.4230/LIPIcs.ESA.2026.152). We answer the explicit FPT question affirmatively. The unparameterized polynomial-time/NP-hardness question on planar graphs is not determined here.

A multipacking S satisfies |S∩B_r(v)|≤r for every vertex v and integer r≥1. The existence of a multipacking of size at least k is equivalent to that of size exactly k, by downward closure.

## 1. FO expression and nowhere-dense model checking

For r fixed, the condition dist(v,x)≤r is definable by a first-order graph formula δ_r(v,x) expressing a walk of length at most r (finite disjunction, allowing repetitions is harmless). For k≥1 the finite first-order sentence

    ∃x_1…x_k [
      all x_i are distinct
      ∧ ⋀_{r=1}^{k−1} ⋀_{J⊆[k], |J|=r+1}
             ¬∃v ⋀_{j∈J} δ_r(v,x_j)
    ]

expresses exactly existence of a multipacking of size k: the inner negation forbids any radius-r ball from containing r+1 chosen distinct points; radii r≥k automatically satisfy the bound. Its length is a function of k alone. By Grohe–Kreutzer–Siebertz, *Deciding first-order properties of nowhere dense graphs*, [JACM 2017 / arXiv:1311.3899](https://arxiv.org/abs/1311.3899), first-order model checking on every effective nowhere-dense class is FPT in formula length. Planar graphs are such a class. This proves FPT, indeed on any fixed effective nowhere-dense class, given the usual promise of class membership.

## 2. An elementary planar reduction to bounded treewidth

Alternatively the result follows from a useful geodesic observation. If the graph has a geodesic of length at least 3(k−1), choose k vertices spaced three edges apart along it. Any ball of radius r containing t chosen vertices has graph distance between the first and last at least 3(t−1), because the path is geodesic, and at most 2r by the center. Thus

    t ≤ floor(2r/3)+1 ≤ r   for every integer r≥1.

The inequality is direct for r=1,2 and follows from 2r/3+1≤r for r≥3. Hence these choices form a multipacking. If no component contains such a long geodesic, each component has diameter less than 3(k−1). The standard planar diameter/treewidth bound (e.g. Eppstein's diameter and treewidth bound for planar graphs) gives treewidth O(k) for each component and hence for the graph. Compute an FPT approximate tree decomposition for that bound and apply bounded-treewidth first-order model checking (or Courcelle's theorem) to the displayed sentence. The diameter test requires only polynomial work. The case k=0 is trivial; k=1 is just nonemptiness.

This is a second direct proof of the requested parameterized result with no reliance on the general nowhere-dense theorem beyond basic planar width theory.

## Source and priority audit

The source's official §6 Question 1 expressly separates planar complexity and FPT in solution size. The proof uses standard model-checking and diameter theorems; these are credited, not claimed new. The related author's different fixed-radius multipacking problem on bounded-degree planar graphs (arXiv:2602.07927) does not determine this all-radii parameterized question. Searches of the arXiv source 2602.07982, author follow-ups, exact problem and actual WRS/IIS/AIxIV/Hexagon/Transoperability indices found no directly matching answer. General treewidth-parameterized Multipacking and the other stated questions remain open here. External review pending.
