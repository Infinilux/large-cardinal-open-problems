# Every CT₄ space is metrizable and compact; continuous Tietze extension

Source: Yang–Wu, [Axioms of Continuous Separation](https://arxiv.org/pdf/2608.13086v2#page=30), PDF Problems 9.3 and 9.6 (HTML 9.52 and 9.55). Our [nonmetrizable CT₃ construction](NonmetrizableOnePointCT3.md) gives the CT₃ existence side of 9.3, whereas the stronger CT₄ existence question has a negative answer. The proof combines a previously established continuous separation construction with published generalized metrization results.

## Metrizability

Let X be CT₄. It is normal Hausdorff, in particular regular, and by the source's countable compactness theorem (HTML Theorem 4.13) it is countably compact. From the separately proved [parametric Urysohn lemma](ParametricUrysohn.md), restrict to singleton pairs to obtain a jointly continuous map
    u:(X²\Δ)×X→[0,1],
    u(x,y,x)=0, u(x,y,y)=1.
The restrictions are continuous because singleton maps into the full Vietoris hyperspace are continuous. Thus X is weakly continuously Urysohn (wcU).

Use the established metrization theorem of Gartside and Reznichenko, *Katětov revisited*, Topology and its Applications 108 (2000), 67–74; see the precise recorded statements in Gruenhage's [Generalized metric spaces survey, Theorem 4.4](https://webhome.auburn.edu/~gruengf/papers/genmetricfinalb.pdf#page=8). A generalized 2-Maltsev space has property (P), and a regular Morita M-space with (P) is metrizable. In the survey's convention write Π_i⊂X³ for the equality set of the other two coordinates, with Δ the full diagonal. The generalized 2-Maltsev condition requires a Gδ subset of X³\Π₃ containing Π₁\Δ and whose relative closure misses Π₂\Δ. Take the open Gδ set {u>2/3} in X³\Π₃: on Π₁\Δ the evaluation coordinate is y, so u=1, and on Π₂\Δ it is x, so u=0. The closure lies in {u≥2/3}, proving the required separation.

Every countably compact Hausdorff space is an M-space: in the normal open-cover sequence characterization of Morita M-spaces, choose the constant sequence of covers {X}; every choice sequence has a cluster point by countable compactness, and the normal star-refinement requirements are trivial. See also [Rishel, on M-spaces](https://dml.cz/bitstream/handle/10338.dmlcz/700765/Toposym_03-1971-1_80.pdf?sequence=1). Thus our CT₄ space is a regular M-space with (P), so the quoted theorem gives a metric. Countable compactness then gives compactness. No nonmetrizable CT₄ space exists. The argument does not assert the converse that every compact metric space is CT₄.

## Jointly continuous Tietze extension

We prove the following strong, precise version of 9.6: for every CT₄ space there is a continuous selection of extensions of real-valued continuous functions on arbitrary nonempty closed domains, simultaneously continuous in the graph data and in the evaluation point. Here graph data carries the Vietoris topology on compact subsets of X×R. (Because X is compact by the preceding theorem, all the closed domains are compact.)

Fix M>0 if extensions must stay within [−M,M]; the unconstrained real-valued case is treated by omitting this restriction. Let Γ be the space of graphs of continuous functions f:A→[−M,M] for nonempty closed A⊂X. Equip Γ with the Hausdorff metric on graphs (equivalently the Vietoris topology). Let C(X) carry the uniform norm, and for G=graph(f) set
    L(G)={F∈C(X): F|_A=f, ||F||∞≤M}.
Each such subset is nonempty, closed, and convex by the ordinary Tietze extension theorem and the fixed bound.

The multifunction L is lower semicontinuous. To see this at G, fix F∈L(G). If G' tends to G in the Hausdorff metric, every (a,s)∈G' is close to some (b,F(b))∈G; uniform continuity of F on compact X gives
    ε(G')=sup_{(a,s)∈G'} |F(a)−s| →0.
The continuous residual f'−F|_{A'} on the new domain A' extends to a function E' on X with ||E'||∞≤ε(G') by Tietze. Clip F+E' to [−M,M]. The result F' belongs to L(G') and satisfies ||F'−F||∞≤ε(G'), since clipping is nonexpansive and leaves F unchanged. Therefore every open set meeting L(G) meets L(G') in a whole parameter neighborhood.

Apply Michael's continuous selection theorem for lower semicontinuous multifunctions with nonempty closed convex values in a Banach space on a paracompact parameter space (Γ is metric), obtaining a continuous map G↦F_G∈L(G). The evaluation map (F,x)↦F(x) is jointly continuous under the uniform norm, so (G,x)↦F_G(x) is the desired continuous extender. For functions with arbitrary real range, use graph space in X×R and L(G) consisting of all extensions, with the same residual bound and no clipping. All these graphs are compact because their domains are compact and their functions are continuous. Empty-domain data, if allowed, is an isolated point of the extended Vietoris graph space and may be assigned the zero function.

This version also agrees with Zenor's general wcU continuous-extender theorem, recorded as Theorem 4.1 in the same Gruenhage survey. The previously proved parametric Urysohn lemma and this Tietze extension theorem together give concrete strengthened versions of both lemmas requested in Problem 9.6.

The arguments identify the precise dependence on published metrization and continuous selection theorems; those theorems are not new claims. Priority of this application, and external review of the proof, remain pending.


## Elementary stronger result: regular countably compact CT₂ spaces

In fact one may replace CT₄ by CT₂ together with regularity and countable compactness in the metrizability assertion. The following elementary proof also gives a necessary conclusion for Problem 9.5 (every compact CT₂ space is metrizable), without yet proving that such spaces are CT₃ or CT₄.

Let φ=(φ₁,φ₂) be a CT₂-map. In the product of the off-diagonal pair space and X, define the predicates
    R(p,a,q) : q∉φ₁(p,a),     S(p,a,q) : q∉φ₂(p,a).
Both relations are open by the upper Vietoris topology and regularity, as in the parametric Urysohn proof, and they are disjoint because the two closed values cover X. For p≠a, R(p,a,p) and S(p,a,a) always hold.

**First countability.** Fix x. Starting with U₀=X, if U_n is a singleton we are done; otherwise choose a_n∈U_n\{x}. By regularity and openness of R at (x,a_n,x), choose an open neighborhood U_{n+1} of x with closure in U_n\{a_n} and with R(p,a_n,q) for all p,q∈U_{n+1}. If some y≠x belongs to every closure cl U_n, both x and y belong to every U_n, and so do all sufficiently late a_j. In particular R(w,a_i,a_j) holds for w=x or y whenever j>i. The distinct sequence (a_i) has a cluster point z by countable compactness. Choose w∈{x,y} distinct from z. Since S(w,z,z) holds and S is open, choose two sufficiently late indices i<j with a_i,a_j sufficiently close to z to force S(w,a_i,a_j). This contradicts disjointness of R and S. Thus the intersection of all closures is {x}. In a countably compact regular space these nested sets are a local base: if none is contained in an open neighborhood O of x, choose points in cl U_n\O, whose cluster point must lie in every closure and outside O. Contradiction. This proves first countability.

**Separability.** Choose a decreasing countable local base W(b,n) at each b. Inductively construct increasing finite subsets A_n, starting from any nonempty A₀. For each b choose an open neighborhood V_n(b), contained in W(b,n) if b∈A_n, such that V_n(b) omits every a∈A_n\{b} and R(p,a,q) holds for all p,q∈V_n(b) and all such a; finitely many conditions suffice by openness. Every open cover of a countably compact space has a finite set S_n whose star in the cover covers X: otherwise recursively choose points not in the union of all cover members containing any previous chosen point. Then no cover member contains two of the chosen points, contradicting their cluster point. Apply this to the cover {V_n(b):b∈X} and put A_{n+1}=A_n∪S_n.

Let A=∪A_n, countable. For any x∉A, choose y_n∈S_n and b_n such that x,y_n∈V_n(b_n). For any fixed a∈A, eventually a∈A_n and b_n≠a: if b_n=a for infinitely many n, then x∈W(a,n) for infinitely many n, implying x=a. Therefore R(x,a,y_n) holds for all sufficiently large n. By countable compactness and first countability, extract a subsequence y_n→z∈cl A. Since S is open and disjoint from R, S(x,a,z) fails for every a∈A. If z≠x, the true statement S(x,z,z) and continuity in the second coordinate give some a∈A with S(x,a,z), contradiction. Hence z=x, showing x∈cl A. Thus A is dense.

**Second countability.** On a Hausdorff space the off-diagonal pairs from a dense subset are dense in the off-diagonal pair space, by disjoint neighborhoods of distinct points. For each pair of distinct x,y choose d,e∈A with R(d,e,x) and S(d,e,y), using their open conditions at (x,y). The open sets U_{d,e}=X\φ₁(d,e) and V_{d,e}=X\φ₂(d,e) are disjoint and contain x and y respectively. Given x∈O open, all the V_{d,e} for those pairs with x∈U_{d,e} cover X\O. There are only countably many, and that closed set is countably compact, so finitely many suffice. The corresponding finite intersection of the U's is an open neighborhood of x contained in O. These countably many finite intersections form a countable base. Regular second-countable spaces are metrizable, and countably compact metric spaces are compact, completing the stronger theorem.

The same argument recovers the CT₄ conclusion without the generalized metrization theorem. It does not by itself prove CT₂⇒CT₃ or CT₄ on compact spaces.
