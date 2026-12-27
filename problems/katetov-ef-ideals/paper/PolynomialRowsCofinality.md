# The cofinality of a countably polynomially bounded row ideal

**Source.** Pratulananda Das, Rafał Filipów, Szymon Głąb and Jacek Tryba, *The Katětov order in-between ED and Fin⊗Fin*, Annals of Pure and Applied Logic 172 (2021), 102976, [DOI](https://doi.org/10.1016/j.apal.2021.102976), [arXiv:2011.03777v3, Question 2, p.15](https://arxiv.org/pdf/2011.03777v3#page=15). The question asks whether cof*(I(F))=c for each countable F with I(F)≠Fin⊗{∅}. We give an exact ZFC computation for a particular countable family yielding a relative consistency counterexample (and hence independence of the universal equality relative to ZFC). The authors' Theorem 6.3 giving equality c for singly generated families remains intact.

For k≥1 let f_k(n)=(n+1)^k, and take F={f_k:k≥1}. The ideal I(F) from Definition 3.1/Proposition 3.3 is exactly

    I = {A⊆ω² : for some k≥1 and all sufficiently large n,
                       |A_n|≤(n+1)^k}.

Indeed any finite sum of members of F is eventually bounded by the polynomial of one higher exponent than its largest exponent; conversely f_k itself is a generator. Early rows are unrestricted. In particular every graph of a function ω→ω belongs to I, so the excluded degenerate ideal is not I. This ideal is tall: an infinite set with infinite row has an infinite subset within that row, and otherwise an infinite set meeting infinitely many rows has an infinite partial selector.

**The theorem.** cof*(I)=cof(N), where N is the classical null ideal on the reals.

We use Bartoszyński's 1984 localization theorem; see [Cardona–Mejía, *Localization and anti-localization cardinals*, Theorem 4.2](https://arxiv.org/html/2305.03248#S4). For any natural-valued h tending to infinity, the minimum cardinality of a family of slaloms S∈∏_n[ω]^{≤h(n)} such that each g∈ω^ω is eventually contained in some S (g(n)∈S(n) for all but finitely many n) is cof(N).

## Lower bound

Suppose B⊆I is a family cofinal under ⊆* (modulo finite sets of points of ω²). Each B∈B has finite rows of width at most 2^n for all sufficiently large n because any fixed polynomial is eventually bounded by 2^n. Define the slalom S_B(n) to be B_n when |B_n|≤2^n and the empty set otherwise. Every g∈ω^ω defines a graph A_g∈I, hence some B∈B satisfies A_g⊆*B. Therefore g(n)∈S_B(n) for all sufficiently large n. The localization theorem for h(n)=2^n implies |B|≥cof(N).

## Upper bound

For each k≥1 and n<ω fix an enumeration without repetition of all finite subsets of ω of cardinality at most (n+1)^k. This set is countably infinite, so denote the enumeration by E_{k,n}:ω→[ω]^{≤(n+1)^k}. Let L be a family of cof(N) slaloms of width at most n+1 localizing all g∈ω^ω, by the same theorem.

For each k≥1 and S∈L take the set B_{k,S} whose nth row is

    (B_{k,S})_n = ⋃_{i∈S(n)} E_{k,n}(i).

Its width is at most (n+1)^{k+1}, so B_{k,S}∈I. Include also each initial-row enlargement B_{k,S}∪([0,m)×ω) for m<ω. This enlarges the family by a countable factor and leaves each member in I.

Given any A∈I, choose k so its late rows obey the kth width bound, encode each late row A_n by its E_{k,n} index g(n), and use any code for the initial exceptional rows. Some S∈L localizes g eventually. Consequently all sufficiently late rows of A are contained in B_{k,S}. One of the finite-initial-row enlargements contains A itself. The family is thus cofinal even under exact inclusion, and has size cof(N). This proves equality.

## The consistency conclusion

In the standard countable-support iteration of Sacks forcing of length ω₂ over a CH ground, cof(N)=ℵ₁<c=ℵ₂: the Sacks property gives a ground-model cofinal family of null Borel sets, and the standard iteration preserves cardinals while raising the continuum. See the classical analysis in Bartoszyński–Judah, *Set Theory: On the Structure of the Real Line*, and standard Sacks model results; this is not a new forcing assertion. In that model I(F) is a counterexample to the question. Conversely under CH Proposition 6.2 in the source gives d≤cof*(I(F))≤c for all nondegenerate countable families, and d=c=ℵ₁. Hence the universal assertion holds under CH and is relatively independent of ZFC (assuming its consistency). 

The original's Q1 concerning the Katětov order on Fσ members is separate and not claimed solved. Its Theorem 5.5 already gives the corresponding Σ⁰₄ construction, not the Fσ question. The computation above uses known localization cardinals explicitly, not a new localization theorem. The author version v3 (2023-08-18) and the [author's APAL preprint](https://mat.ug.edu.pl/~rfilipow/papers/2021-APAL-preprint.pdf#page=15) retain Q2. Exact source, question number and relevant mathematical terms searched with no direct prior proof located within available sources; priority not guaranteed. Candidate paper proof checked independently within the project, no external review claimed.
