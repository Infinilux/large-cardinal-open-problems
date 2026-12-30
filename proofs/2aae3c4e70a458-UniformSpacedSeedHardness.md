# Counting uniform binary words matching a single positive spaced seed is #P-complete

**Source.** *On the Complexity of Language Membership for Probabilistic Words*, [arXiv:2510.08127v2, after Proposition 7.5 and §8](https://arxiv.org/html/2510.08127v2#S8), explicitly leaves open #P-hardness of counting length-n binary words that contain a factor matching a single partial word v using only 1 and wildcard ?. The stricter assumptions correspond to uniform input words and the classic spaced-seed sensitivity problem. We prove #P-completeness under polynomial-time Turing reductions; our proof uses only two calls to the counting oracle. The prior Ma–Li (2007) NP-hardness is credited, not counted again.

## 1. Encoding clique counts in a distance graph

Let G be an arbitrary graph on r vertices. Choose increasing nonnegative integers x_1,…,x_r of polynomial size with unique three-term sums as multisets (repetition allowed). Such a B_3 sequence is polynomial-time constructible greedily: at each step, equal sums with distinct multiplicities of the new variable exclude at most one integer per pair of three-term multisets, O(r^6) integers in total. Equal multiplicities cancel and are ruled out by uniqueness for the previously chosen numbers (pad shorter sums identically). Choose the first integer larger than the previous x that is not excluded. Thus the maximum is O(r^7). Uniqueness for two-term sums also follows by adding a fixed common term.

Let D={x_j−x_i: i<j and ij∈E(G)}. The positive difference x_j−x_i uniquely identifies its pair by B_2. For M≥x_r−x_1 define H_M on integers 0,…,M with two vertices adjacent iff their absolute difference is in D.

**Lemma.** Every clique of H_M with k≥3 vertices is a translate or a reflected translate of a unique k-clique of G (under the x-coordinate embedding), and the two orientations do not overlap.

Take its two least vertices a<b, so b−a=x_j−x_i for a unique i<j. For any further clique point y>b the distance identity (b−a)+(y−b)=y−a gives

    (x_j−x_i)+(x_l−x_h)=(x_v−x_u).

By B_3, the multiset {j,l,u} equals {i,h,v}. Since each edge is positively oriented, the least index on the right is min(i,h), which on the left can only be u; thus u=i or u=h. Cancelling u and applying the remaining multiset identity shows either j=h,l=v or l=i,j=v (other possibilities force a zero-length edge). Accordingly y is either a+x_k−x_i for some k>j, or a+x_j−x_k for some k<i. A point cannot be both, since that would violate B_2. Moreover two further points of different orientations cannot be adjacent: their signed difference is x_k+x_l−x_i−x_j where k>j and l<i. Equality to ±(x_v−x_u) would violate B_3, since the disjoint pairs {k,l} and {i,j} cannot be balanced by adding at most one further index to each side. Therefore all further points have a single common orientation, fixing the unique clique of G since their pairwise distances are unique. Conversely any clique of G yields all its translated and reflected translated copies; for k≥3 the third point distinguishes the orientation, so they are disjoint possibilities. This proves the lemma.

Let C_k(H_M) denote the number of k-cliques. Each k-clique of G of coordinate span s gives exactly M−s+1 translated copies in each of two orientations. Consequently, for any M≥x_r−x_1 and k≥3,

    C_k(H_{M+1}) − C_k(H_M) = 2 C_k(G).

The empty, singleton and edge clique counts of G are already directly known. We will recover all the clique counts of H_M using one oracle call.

## 2. Encoding cardinality and edge count in shifted seed supports

Set b=M+4 and choose integer R>binom(M+1,2)+2|D|. Construct a finite set S of nonnegative integer positions as follows:

- for each d∈D place b pair-blocks {z,z+d};
- place b(R−2|D|) singleton blocks;
- choose all block start positions so that consecutive starts differ by more than M+max(D∪{0}).

The first start is zero. Thus for every T⊆{0,…,M}, no translated blocks touch even after adding T. A pair-block's translated union has cardinality 2|T| minus the number of pairs in T at distance d; a singleton contributes |T|. Consequently

    |S+T| = b(R|T| − e_H(T)),

where e_H(T) is the number of edges in the induced subgraph of H_M on T.

Make a single partial pattern v of length m=max S+1 having a 1 at positions of S and ? elsewhere. In a uniformly chosen fair binary word of length m+M the possible starts of v are exactly 0,…,M. For any nonempty T of starts, simultaneous matches have probability 2^{−|S+T|}. By inclusion–exclusion the hit probability is

    P = Σ_{∅≠T⊆[0,M]} (−1)^(|T|+1) (2^b)^{−(R|T|−e_H(T))}.

Let N_{k,e} count subsets of size k with e edges in H_M. The map (k,e)↦Rk−e is injective on all possibilities, since R exceeds the maximum edge count. Let Q=2^b and multiply P by Q^{R(M+1)}. This gives a signed-radix integer

    Σ_{k≥1,e} (−1)^(k+1) N_{k,e} Q^{R(M+1)−Rk+e}.

Every coefficient has absolute value ≤2^{M+1}<Q/2. Thus we recover all coefficients exactly by taking the residue modulo Q centered in (−Q/2,Q/2), subtracting it, dividing by Q, and repeating. The oracle gives the exact count of matching words and hence exact P upon division by 2^{m+M}. Every quantity manipulated has polynomial bit length: M, b, R, the number of blocks, the spacing and the resulting pattern/word lengths are all polynomial in r. All arithmetic, including the iterative digit extraction, runs in polynomial time.

The coefficient for e=binom(k,2) gives C_k(H_M). Make this oracle call for M and another for M+1, then apply §1 to recover all C_k(G), hence the total number of cliques of G. Counting cliques is #P-hard (by complementing the graph from counting independent sets). The target problem is in #P by guessing the entire length-n word (n is unary) and checking all starts of the pattern in polynomial time. Thus the restricted problem is #P-complete under polynomial-time Turing reductions. ∎

## Source, scope, and prior audit

The original paper, §7 after Proposition 7.5 and §8, explicitly asks this exact uniform-input, positive-only seed restriction. Ma–Li, [JCSS 2007](https://doi.org/10.1016/j.jcss.2007.03.008), establishes a previous NP-hardness result, which the source distinguishes from #P-hardness. The reduction above uses inclusion–exclusion and balanced coefficient extraction to count, rather than decide, and does not claim a new proof of their NP-hardness result per se. Actual public WRS index, IIS, AIxIV, Hexagon, Transoperability, TruReTuring and ordinary search by the source ID, spaced-seed sensitivity, completion counting, and authors found the Ma–Li predecessor but not a matching #P-hardness proof under both restrictions. External review pending.
