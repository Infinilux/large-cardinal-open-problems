# A dense subspace of the real line that fails continuous separation

Source: Yang–Wu, [Axioms of Continuous Separation](https://arxiv.org/pdf/2608.13086v2#page=30), PDF Problem 9.1 (HTML Problem 9.50). It asks whether every dense subspace of R is CT₃.

**Theorem.** X=Q∪[0,1] is a dense subspace of R that is not even CT₂. Thus the answer is negative. This complements the affirmative [Problem 9.2](ZeroDimensionalCT3.md).

Suppose a CT₂-map φ=(φ₁,φ₂) exists on the domain of ordered pairs of distinct points of X, with nonempty closed outputs carrying the Vietoris topology; the outputs cover X, with the first output avoiding the first point and the second avoiding the second.

Write I=[0,1]. Fix y∈X\I and define H:I→Cld(X) by H(x)=φ₁(x,y), continuous and satisfying x∉H(x). For every clopen set C in X, the condition H(x)∩C≠∅ is clopen in I: its complement is the upper-open condition H(x)⊂X\C. As I is connected, this hit condition is independent of x. Each point z∈X\I has a neighborhood base of clopen intervals in X, using irrational endpoints outside I. Since the sets H(x) are closed, the membership of z in H(x) is determined by hitting all such neighborhoods; hence E=H(x)∩(X\I) is independent of x.

The closed set H(0) avoids 0 and H(1) avoids 1. It follows that E stays a positive distance from both endpoints. Choose irrational a<0 and b>1 sufficiently near those endpoints that the clopen set C=X∩(a,b) contains I and misses E. Thus H(x)∩C=H(x)∩I for all x. Intersection with a clopen C is continuous into the hyperspace that allows the empty set: lower subbasic preimages use C∩U, and upper preimages use U∪(X\C). Regard the images as closed subsets of I, with its subspace Vietoris topology. The empty-set condition is clopen, so either H(x)∩I is empty for every x, or it is nonempty for every x.

In the latter case the map m(x)=min(H(x)∩I) is continuous: for nonempty closed subsets of the compact interval, the conditions min F<t and min F>t are respectively lower- and upper-open. But m(x)≠x, since x∉H(x), and m(0)>0 while m(1)<1. The intermediate value theorem is a contradiction. Therefore for every fixed y outside I the conclusion is
    φ₁(x,y)∩I=∅ for all x∈I.

Now take x₀=1/2 and a sequence of negative rational y_j→0. All φ₁(x₀,y_j) avoid I. On the other hand, φ₂(x₀,0) is closed and avoids 0, so because the two outputs cover X, φ₁(x₀,0) contains a neighborhood of 0 in X. It therefore meets a nonempty open interval U contained in (0,1/2). The Vietoris lower-open condition of meeting U must then hold for φ₁(x₀,y_j) for all sufficiently large j, by continuity at the pair (x₀,0). This contradicts their avoidance of I.

Finally CT₃ implies CT₂ by restricting the second input to singleton closed sets (the singleton embedding into the Vietoris hyperspace is continuous), so X also fails CT₃. The proof gives a negative answer without requiring a classification of all dense real subspaces.

Status: complete independent paper counterexample; external review pending.
