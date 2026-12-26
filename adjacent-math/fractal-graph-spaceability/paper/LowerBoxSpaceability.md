# A full spaceability answer for prescribed lower box dimension

**Candidate paper solution of the explicit spaceability part of Question 3.20.** Liu–Shi–Zhang, [On strong spaceability of continuous functions and fractal dimensions, arXiv:2605.25037v2, Question 3.20](https://arxiv.org/html/2605.25037v2#S3), ask about (α,β)-lineability and spaceability of the continuous functions on [0,1] with graph of lower box dimension s, for 1<α<β and 1<s≤2.

We prove the spaceability classification: for finite α<β, it holds; for any finite α<ℵ₀ and β=𝔠, it holds; for infinite α it fails by the source's Corollary 2.11; for finite α and infinite β<𝔠 it is impossible by the dimension of closed infinite-dimensional subspaces of a separable Banach space; β>𝔠 is also impossible. In particular all finite-dimensional subspaces of this set (with zero adjoined) embed into a closed continuum-dimensional subspace contained in the same set with zero adjoined. We also prove (α,β)-lineability for α<𝔟 and α<β≤𝔠, where 𝔟 is the bounding number. General lineability for larger infinite α is not claimed solved. Question 3.19 (pure Hausdorff) has an independent earlier resolution by Raposo Jr–Pellegrino [arXiv:2610.15992](https://arxiv.org/abs/2610.15992), which we do not count.

## 1. A Cantor coding lemma with resistance to cancellation

Let 1<s≤2 and let f_1,…,f_p be arbitrary finitely many continuous real functions on [0,1]. Put d=s−1. On an interval choose a two-branch Cantor set K with equal-length cylinders at each level n, and length L_n proportional to r^n if d<1, where r=2^{-1/d}<1/2. For d=1 take L_n proportional to 2^{-n}/(n+1)^2. At every stage put the two child intervals at the endpoints of their parent. In the first case the gap between children is proportional to (1−2r)r^{n−1}; in the second it is proportional to 2^{−(n−1)}(1/n²−1/(n+1)²). Both gaps D_n decrease for n≥1, and log D_n = −(n/d) log 2 + o(n). Distinct cylinders at level n are separated by at least D_n. The uniform Bernoulli measure on K consequently has interval mass ≤C_ε δ^{d−ε} for each ε>0, while the level covers give upper box dimension ≤d. Thus Hausdorff and both box dimensions of K are d.

Identify K with infinite binary sequences through these cylinders. In the sequence positions distinguish very sparse indices V={N_j:j≥1}, where N_j≥j² and the sequence is strictly increasing. All other positions are called horizontal. Let a second two-branch Cantor set C of dimension one use the lengths 2^{−j}/(j+1)^2 just described; write Δ_j for its j-th gap. Define g on K by taking only the binary digits at the positions N_j and using them to select the point in C. This is continuous. Choose the sparse indices so large that, for all i≤p,
     
    ω_i(L_{N_j−1}) ≤ 2^{−j} Δ_j,

where ω_i is the uniform modulus of continuity of f_i. This is possible since each Δ_j>0 and all ω_i tend to zero.

Fix real coefficients a_i and b≠0, and write F(x)=Σ_i a_i f_i(x)+b g(x). We show that its restricted graph over K has Hausdorff dimension s. Give the binary sequences independent fair bits and push this probability measure to the graph. Treat horizontal and vertical bits as independent product coordinates.

First, to belong to a horizontal band of width at most 2δ, all allowed x must share the first n bits for any n with D_n>2δ. Choose the largest such n, so δ is between comparable-in-logarithm consecutive gaps. There are n−o(n) horizontal bits among these n bits. Thus the horizontal probability of possibly having x in that band is at most 2^{−n+o(n)}≤C_εδ^{d−ε}, without conditioning on any vertical bits.

Now fix a horizontal sequence. If two vertical sequences first differ at their j-th bit, the corresponding x,x' share the first N_j−1 bits and |x−x'|≤L_{N_j−1}; their g-values differ by at least Δ_j. Hence
     
    |Σ_i a_i(f_i(x)−f_i(x'))|
      ≤ (Σ_i|a_i|) 2^{−j} Δ_j
      ≤ (Σ_i|a_i|) 2^{−j}|g(x)−g(x')|.

For all sufficiently large j this is ≤(|b|/2)|g(x)−g(x')|. Partition the vertical sequence space by a fixed finite prefix long enough to guarantee this for distinct sequences in each part. In each such prefix the map from vertical digits to the F-values has the uniform lower Lipschitz bound
     
    |F(x)−F(x')|≥(|b|/2)|g(x)−g(x')|.

In a vertical band of width 2δ, the g-values of the inverse set within a prefix thus lie in an interval of length at most 4δ/|b|. The dimension-one Bernoulli Cantor measure on C has interval mass ≤C_{ε}δ^{1−ε}, using its level separation just as for K. Summing over the finitely many fixed prefixes, the conditional vertical probability of that band is bounded by C_{ε,a,b}δ^{1−ε}, uniformly in the horizontal bits.

For a ball of radius δ, both the horizontal and the vertical band conditions must hold. Integrating the conditional vertical bound over the permissible horizontal coordinates gives graph probability ≤C_{ε,a,b}δ^{d+1−2ε}. By the mass distribution principle this graph has Hausdorff dimension ≥d+1=s. The reverse inequality follows by covering K by small intervals and taking their products with the bounded range interval of F (the usual product-with-interval Hausdorff dimension bound). Thus every F as above has restricted graph dimension exactly s, no matter what the coefficients a_i are. The argument also permits g to be altered by subtracting an affine function and rescaled by a nonzero constant: such changes of the graph are bi-Lipschitz affine shears and scalings.

## 2. One fixed compact carrier and a closed c₀ subspace

Choose one Cantor set K₀ of the preceding kind containing its two outer endpoints (we may use [0,1] as the original interval). Its Hausdorff and box dimensions are d. Choose pairwise disjoint clopen cylinders K_j in K₀ given by binary prefix 0^j1, j≥1, whose only accumulation outside the cylinders is the all-zero point. Apply Section 1 separately on each K_j to the given f_i, using its tail lengths and choosing its own sparse indices. Obtain g_j on K_j with sup norm one; extend it by zero to the rest of K₀. If desired subtract the endpoint affine interpolant before normalization; this does not affect the dimension lemma. Each is continuous on K₀ by clopenness.

For each b=(b_j)∈c₀, the function G_b=Σ_j b_j g_j is continuous on K₀, as the series converges uniformly (disjoint supports and coefficients tending to zero). Its norm is max_j |b_j|. Extend it affinely across every open gap of K₀ in [0,1]; denote the extension by E(G_b). The extension E preserves norm and is linear. Therefore
     
    Y={E(G_b): b∈c₀}

is an isometric copy of c₀, in particular closed, of Hamel dimension 𝔠. Every y∈Y has upper box dimension of its entire graph at most d+1=s by the original paper's Lemma 2.7. Specifically, the number of dyadic mesh squares covering an affine gap extension is at most a constant times δ⁻¹ times the number of horizontal δ-columns meeting K₀ plus one: the remaining columns form at most that many continuous segments, on each of which the graph is affine and of bounded length. This estimate is global and does not incorrectly use countable stability of box dimension.

## 3. Preserving the lower box dimension when adding an arbitrary original subspace

Let W be an arbitrary finite p-dimensional subspace of C[0,1] such that every nonzero w∈W has graph lower box dimension s. Use a basis of W as f_i above. If y=E(G_b) is nonzero, some b_j≠0. For any w∈W the restricted graph of w+y over K_j has Hausdorff dimension s by Section 1. In particular its whole graph has lower box dimension at least s, and W∩Y={0} (otherwise a nonzero y=w would imply the zero function on K_j has Hausdorff graph dimension s, by using −w).

For the upper inequality, for any continuous functions w,y the number of δ-mesh boxes meeting the graph is comparable, by fixed constants, to
     
    δ⁻¹ + δ⁻¹ Σ_{I} osc_I(w),

where I runs through horizontal δ-intervals. Use this expression for w+y and subadditivity of oscillation to obtain N_δ(G_{w+y})≤C(N_δ(G_w)+N_δ(G_y)). If w≠0 take a sequence of scales along which its lower box exponent tends to s. On all scales y has upper box exponent at most s, so along this same sequence w+y has exponent at most s+o(1). If w=0 the upper estimate follows directly for y. If y=0 retain the original property of w. We have therefore proved
     
    (W+Y)\{0} ⊂ lowerB_s[0,1].

The sum is closed because Y is closed and W finite-dimensional (equivalently its image under the quotient by Y is finite-dimensional and closed). Its Hamel dimension is 𝔠 and it contains W. This answers (p,𝔠)-spaceability positively for every positive finite p. For finite β>p choose an appropriate β-dimensional subspace of W+Y containing W; it is again closed. For infinite p use the original Corollary 2.11, which rules out spaceability regardless of β. Every closed infinite-dimensional subspace of separable C[0,1] has Hamel dimension 𝔠 (the standard basic-sequence argument gives continuum many linearly independent vectors therein, and separability bounds cardinality above by continuum). Thus no infinite intermediate β<𝔠 can occur. These statements settle the spaceability alternative of Question 3.20 for all requested cardinal pairs.

## 4. Some infinite-dimensional lineability

If instead W has countable Hamel dimension, enumerate its basis and require at stage j only the first j moduli in the sparse-index inequality of Section 1. For each finite linear combination its coefficients eventually fall under the inequality, which is all the proof uses. Thus W∩Y=0 and every nonzero element of W+Y still has lower graph dimension s. The sum need not be closed; this proves lineability for countable α and any α<β≤𝔠.

More generally if the Hamel basis has cardinality α<𝔟, let F_i(j) be an integer beyond which ω_i(L_{n−1})≤2^{-j}Δ_j; the family of functions F_i:ω→ω of size less than the bounding number has a common eventual dominator. Choose N_j growing sparsely and eventually above each F_i(j). For any fixed finite combination of basis elements all its modulus constraints hold for sufficiently large j, so the same construction gives W⊕Y and establishes (α,β)-lineability whenever α<𝔟 and α<β≤𝔠. The case α≥𝔟 of lineability is not claimed answered.

## Status and priority

Question 3.20 and Corollary 2.11 of [the current arXiv v2](https://arxiv.org/html/2605.25037v2) specify the exact problem and known obstruction; Lemma 2.7 supplies the gap-extension bound. The new lower-box argument avoids requiring synchronized lower-box scales for two arbitrary fractal functions, by giving the perturbation an upper-box bound and guaranteeing the lower bound on a Cantor restriction against every linear combination. The earlier pure-Hausdorff solution [2610.15992](https://arxiv.org/abs/2610.15992) is credited and excluded from new-question counts; that work still identifies the lower-box problem as open. Actual WRS, IIS, TruReTuring, Transoperability, aiXiv, Luminary and ordinary targeted literature searches found no corresponding earlier lower-box answer. This is not a guarantee of global priority; external review and Lean verification are pending.
