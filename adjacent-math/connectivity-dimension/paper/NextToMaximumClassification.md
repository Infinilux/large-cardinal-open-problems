# Structural classification of graphs with connectivity dimension n−2

**Literature audit pending:** the same earlier WRS-P010970 report listed [20 December 2026](https://worldresearchstate.com/research/browse/2026-12/21/) may cover this classification. The individual report was initially inaccessible, so provisionally exclude this question from new-result counts pending scope comparison. Below is an independent proof.

Source: Gottwald–Hofmann, [The connectivity dimension of a graph](https://arxiv.org/abs/2508.09336), Open Problem 1, second subquestion. This answers the n−2 part; the dimension-two part is separate.

For a graph G on n vertices, write K_{xy}=κ(x,y) for distinct vertices; the diagonal is the distinguished self-value infinity. Call two distinct vertices x,y connectivity twins if K_{xz}=K_{yz} for all z outside {x,y}; this defines an equivalence relation (transitivity uses symmetry for the possibly exceptional third vertex). Call K uniform if all off-diagonal entries are equal.

**Theorem.** For n>=5, cdim(G)=n−2 iff K is nonuniform and has at least one of the following two structural forms:

1. Exactly two connectivity-twin classes.
2. One exceptional vertex u such that the restriction of K to distinct pairs in V minus {u} is constant, and the row K_{ux} for x≠u takes at most two values.

This classifies via the local-connectivity matrix (which is computable by standard local connectivity algorithms); it works for any symmetric off-diagonal matrix with a distinguished diagonal value, not only graph matrices. For connected graphs of order four the qualifying graphs are exactly the paw and the diamond; for connected graphs with n=2 or 3 none qualifies (n=1 gives n−2<0).

## Reduction to triples

Set D(x,y)={z outside {x,y}:K_{xz}≠K_{yz}}. A landmark set distinguishes all pairs involving a landmark by its diagonal value. Thus when precisely three vertices are omitted, it fails to resolve iff some omitted pair x,y has D(x,y) contained in the third singleton. A set omitting two vertices works iff their D is nonempty. It follows that dimension n−2 is equivalent to nonuniformity and

    every triple {a,b,c} contains a pair x,y with D(x,y)⊆{the remaining point}.

Here a uniform matrix is exactly the case D(x,y)=empty for every pair (for n>=3 by symmetry), yielding dimension n−1. A resolving set stays resolving upon adding landmarks, so excluding sets of size n−3 excludes all smaller sets.

Both structural forms imply the triple condition. In (1) use a pair of twins among three vertices. In (2), if the omitted triple contains u, its other two points agree at every outside coordinate; if not, two of the three share the same u-row value and agree everywhere outside the triple.

## Necessity

First assume |D(x,y)|<=1 for all pairs. Nonuniformity provides a,b with D(a,b)={c}. Write u=K_ab, v=K_ac, w=K_bc, so v≠w. For every point x outside {a,b,c}, K_ax=K_bx=d_x. At least one of D(a,c) containing b or D(b,c) containing a holds, since otherwise u=v=w. By the size restriction on D, this forces K_cx=d_x. For each of the pairs (a,x),(b,x),(c,x), comparisons at the other two designated vertices cannot both differ, so

    d_x∈{u,v}∩{u,w}∩{v,w}.

Since v≠w this intersection is nonempty only if u=v or u=w. Exchange a,b to assume u=v≠w; then every d_x=u. Further D(b,x) contains c, so for any other external y the entry K_xy must equal K_by=u. The matrix has one exceptional edge bc with value w and every other off-diagonal entry u. It has exactly two twin classes, {b,c} and its complement (n>=5).

Otherwise fix a,b with |D(a,b)|>=2. For each x outside {a,b}, the triple condition forces either D(a,x)⊆{b} or D(b,x)⊆{a}, since D(a,b) is not contained in {x}. These two alternatives cannot both hold, for equality of the relevant external coordinates would imply D(a,b)⊆{x}. Partition the external vertices into X (first alternative) and Y (second). When Y empty, restriction to X∪{a} is uniform: for distinct x,x' in X the first alternative gives K_xx'=K_ax' and, by symmetry, K_ax. The same reasoning when X is empty shows Y∪{b} uniform. The remaining exceptional row has at most two values: three vertices in the uniform core with distinct exceptional-row values would form an omitted triple resolved by the exceptional vertex alone. This gives (2).

Suppose both X,Y nonempty. The identities defining the alternatives and symmetry give constant α inside X∪{a}, constant β inside Y∪{b}, constant γ across these two classes except possibly K_ab=δ. For example whenever x∈X,y∈Y, K_xy=K_ay=K_bx, which forces all these cross entries equal. Within the indicated classes, equality of rows at other vertices gives the internal constants as above (a singleton X causes no difficulty since just one internal edge exists).

If δ=γ then all members of the first class are twins, as are all members of the second. Since K is nonuniform, the classes cannot merge into a single twin class, and (1) follows.

If δ≠γ and X contains distinct x,x', then α≠γ is impossible: the omitted triple {a,x,y} for any y∈Y is resolved by outside b on the pair (a,x), since δ≠γ, and by outside x' on both other pairs, since α≠γ. Therefore |X|>=2 implies α=γ. By symmetry |Y|>=2 implies β=γ. But D(a,b) consists exactly of X when α≠γ together with Y when β≠γ (omitting the respective sets if equal). Its size >=2 consequently requires X,Y both singletons, contradicting n>=5. This proves necessity.

For the stated small connected orders, the two connected trees on four vertices are uniform of connectivity 1, C4 is uniform of connectivity 2, K4 uniform of connectivity 3. The remaining connected graphs paw and diamond have two twin classes and a nonuniform matrix, giving dimension 2 by the triple criterion. For order two or three every connected graph has uniform connectivity and dimension n−1. This finishes the second subquestion, without asserting an explicit graph-topological classification for the remaining cdim=2 case.

For completeness, disconnected small orders also follow from the source's Lemma 1 (component additivity, with i isolated vertices contributing max(i−1,0)). At n=3 precisely K2 disjoint union K1 has dimension n−2. At n=4 all disconnected nonempty-edge graphs qualify: K3+K1, P3+K1, 2K2, and K2+2K1. The edgeless graph has dimension n−1. Neither graph at n=2 qualifies.
