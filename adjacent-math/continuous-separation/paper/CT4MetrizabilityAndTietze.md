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
