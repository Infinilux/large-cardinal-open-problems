# Two restrictions on possible Icarus and I0 counterexamples

**Status:** conditional deductions for Questions 10.8 and 11.3. These are direct consequences of standard tools, not asserted as full solutions or priority claims.

Source: Vincenzo Dimonte, *I0 and rank-into-rank axioms*, arXiv:1707.02613, Proposition 10.5, Question 10.8 and Question 11.3, https://arxiv.org/pdf/1707.02613.

## 1. A cofinality obstruction to nonproper single-parameter Icarus embeddings

Work in ambient ZFC. Set A=V_{λ+1} and M=L(X,A) for an Icarus set X⊆A. Let j:M→M be a weakly proper elementary self-embedding with critical point below λ, and Θ=Θ^M, the supremum of the ordinals onto which A is mapped by a surjection in M. As usual j fixes λ, A and Θ.

If every increasing orbit (j^n(α):n<ω) with α<Θ is bounded below Θ, then j is proper. In particular if cf^V(Θ)>ω, then j is proper; nonproperness requires cf^V(Θ)=ω and an actual j-orbit cofinal in Θ.

Proof: given α<Θ, let β=sup_n j^n(α)<Θ. Choose in M a surjection A→β+1 (β+1<Θ). By choice in the ambient universe, for each j^n(α) choose a preimage a_n∈A. A countable sequence of elements of A can be coded as a single element of A: since A=P(V_λ) and λ is a limit of inaccessible cardinals, code the pairs (n,x) for x∈a_n into V_λ. The sequence of preimages therefore belongs to M, and evaluation of the chosen M-surjection shows (j^n(α):n<ω)∈M. This is not an assumption that M is closed under all countable sequences of ordinals; the boundedness below Θ is what supplies the required code.

By elementarity and fixation of ω, the image of this sequence is the shifted sequence (j^(n+1)(α):n<ω). The orbit is nondescending, hence j(β)=β. As α was arbitrary, j has cofinally many fixed points below Θ. Proposition 10.5 of the source implies properness. Conversely if some orbit is cofinal in Θ, no fixed point above its starting point can lie below Θ, so Proposition 10.5 rules out properness.

Thus the remaining Q10.8 issue is specifically the possible existence of a single-parameter Icarus model with an externally countably cofinal Θ and a cofinal orbit. This does not exclude the phenomenon for the general multi-parameter L(N) models of the older nonproperness theorems.

## 2. A high measurable rules out V=L(V_{λ+1})[U_j]

Let j:L(A)→L(A) be weakly proper and U_j the derived set ultrafilter on the L(A)-subsets of A (as in §5 of the source). Put W=L(A)[U_j], formed with the indicated set predicate.

Suppose V has a measurable cardinal μ>λ. Then V≠W.

Indeed, assume V=W and take the ordinary normal measure ultrapower k:V→N at μ in ambient ZFC, collapsed to a transitive class. Because A has rank λ+1 and U_j is a set of subsets of A of rank at most λ+3, both have rank below μ. Thus k(A)=A and k(U_j)=U_j. The ultrapower N contains these sets and all ordinals. The relativized constructible hierarchy built from A and predicate U_j is absolute between transitive models containing them: the construction starts from the same transitive base, successor levels use satisfaction over the same set structure with the restricted predicate, and limits take unions. Hence W calculated inside N is identical to W calculated in V. In particular W⊆N⊆V. The assumed equality V=W therefore forces N=V. But the ordinary nontrivial ultrapower embedding k:V→V contradicts Kunen's inconsistency theorem in ZFC.

The same observation applies whenever V has a nontrivial elementary embedding into a transitive inner class with critical point above the ranks of A and U_j. This gives a necessary condition for a counterexample to Q11.3: no measurable cardinal above λ. It does not follow from I0 as stated that measurable cardinals above λ exist, so the remaining case is not solved.

Finally, if W=L(A)[U_j] happens to satisfy AC, then (in W) the sets A and U_j are the same, the inner model L(A) is unchanged, and the weakly proper embedding is the definable ultrapower map from U_j. Thus W itself would be an instance of the equality asked about in Q11.3. Determining AC in W is a precise alternative formulation of the obstruction, not an established general result.

