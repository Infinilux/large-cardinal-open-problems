# Coproducts of weak-split extensions of topological Abelian groups

**Status:** paper proof completed for Question 5.22 and independently checked within this project; external review and Lean verification pending. The proof does not use the Bohr topology and does not answer Question 5.24.

Source: M. V. Ferrer, S. Hernández-Muñoz, L. J. Hernández-Paricio, *Weak split extensions of topological Abelian groups*, arXiv:2606.08069v1, Question 5.22, https://arxiv.org/pdf/2606.08069#page=26 (also Question 1 in the published version, DOI 10.3934/era.2026078). The question asks whether arbitrary coproducts of weak-split extensions are weak-split, with the coproduct topology in the category of topological Abelian groups.

## 1. A coproduct neighborhood base

For the empty index set all three coproduct groups are trivial and the conclusion is immediate. Assume I is nonempty. Let A=⊕_{i∈I} A_i denote the algebraic direct sum with the topological Abelian group coproduct topology. Let ι_i be the canonical coordinate inclusions. Given for each i and positive integer n a symmetric zero-neighborhood V_{i,n} in A_i, put

    U(V) = ⋃_{k≥1} (W_1+⋯+W_k),
    W_n = ⋃_{i∈I} ι_i(V_{i,n}).

These sets are a zero-neighborhood base. Here is a self-contained verification.

They contain zero and are symmetric, since the groups are Abelian and every V_{i,n} is symmetric. They form a filter base under coordinatewise intersections. For any V take symmetric neighborhoods V'_{i,n}⊆V_{i,2n−1}∩V_{i,2n}. Adding two finite sums from U(V') assigns their n-th summands to the (2n−1)-st and 2n-th slots of U(V), padding with zeros when necessary. Hence U(V')+U(V')⊆U(V). The usual Abelian topological group neighborhood criterion gives a group topology. Every inclusion ι_i is continuous because the preimage of U(V) contains V_{i,1}.

Conversely, in any group topology making all inclusions continuous, for any target zero-neighborhood O choose symmetric zero-neighborhoods O_n with O_1+⋯+O_k⊆O for every finite k (choose recursively O_1+O_1⊆O and O_{n+1}+O_{n+1}⊆O_n). In each coordinate choose V_{i,n} with ι_i(V_{i,n})⊆O_n. Then U(V)⊆O. Thus the indicated group topology is the finest group topology making all inclusions continuous, exactly the coproduct topology.

## 2. Coordinatewise pointed continuous maps are continuous on coproducts

Let each f_i:A_i→X_i be any continuous map with f_i(0)=0, not necessarily a homomorphism. Then

    f : ⊕ A_i → ⊕ X_i,   (a_i)↦(f_i(a_i))

is well defined and continuous for the coproduct topology on both sides.

Proof: it suffices to establish continuity at zero for any family of pointed maps, because at any fixed a=(a_i), the maps g_i(t)=f_i(a_i+t)−f_i(a_i) are again continuous and pointed, and the corresponding coproduct map is f(a+t)−f(a).

Fix a zero-neighborhood O in ⊕X_i. Choose symmetric zero-neighborhoods O_n in ⊕X_i whose initial finite sums lie in O, as in §1. For each i,n choose a symmetric zero-neighborhood D_{i,n} in A_i such that ι_i(f_i(D_{i,n}))⊆O_n, using continuity at zero of f_i and of the inclusion of X_i. Choose symmetric V_{i,n} recursively with

    V_{i,1}+V_{i,1} ⊆ D_{i,1},
    V_{i,n+1}+V_{i,n+1} ⊆ V_{i,n}∩D_{i,n+1}.

We may also arrange V_{i,n}⊆D_{i,n} for all n (as zero is available). For any fixed i and any finite set F⊆{n,n+1,...}, we have

    ∑_{r∈F} V_{i,r} ⊆ V_{i,n}+V_{i,n} ⊆ D_{i,n}.

Indeed pad with zeros and induct downwards from the largest index, using V_{i,r+1}+V_{i,r+1}⊆V_{i,r}. This is the elementary geometric-tail sum property for these nested neighborhoods.

Now take a∈U(V). Write it as a finite sum with at most one coordinate summand in every slot r. For each coordinate i that occurs in this expression, let n_i be its first occupied slot. Its total coordinate a_i is a sum of terms from V_{i,r} with distinct r≥n_i, hence belongs to D_{i,n_i}. Thus ι_i(f_i(a_i))∈O_{n_i}. The indices n_i of distinct coordinates are distinct. It follows that

    f(a) = ∑_i ι_i(f_i(a_i)) ∈ O,

because the O_n contain zero and every initial finite sum lies in O. This proves f(U(V))⊆O, and establishes continuity at zero, hence everywhere.

## 3. The coproduct extension

Let E_i=(B_i→^{j_i}X_i→^{p_i}A_i) be a family of weak-split extensions in TA. Choose a continuous pointed section s_i of each p_i. The algebraic direct sum sequence is exact, and the induced homomorphisms j,p are continuous by the group coproduct universal property. By §2 the coordinatewise map s=⊕s_i, which need not be a homomorphism, is continuous and pointed, with ps=id.

For completeness, j is a topological embedding: the continuous pointed map r_i:X_i→B_i given by

    r_i(x) = j_i^{-1}(x−s_i(p_i(x)))

satisfies r_i j_i=id. By §2, r=⊕r_i is continuous, with rj=id. Thus j maps B homeomorphically onto its image, the algebraic kernel of p.

And p is open. For x∈O with O an open subset of X, continuity of s at zero supplies a zero-neighborhood U in A with s(U)⊆O−x. Therefore p(O) contains p(x)+U. This holds for every x∈O, making p(O) open. The induced algebraic sequence is thus a topological extension in the precise sense of the source, and s witnesses its weak splitting.

This gives an affirmative answer to Question 5.22 for arbitrary index sets, not just countable ones. No assumption that coordinate sections are homomorphisms or that the topology is the box or product topology has been made. The proof works specifically with the coproduct in topological Abelian groups. The paper's separate question about the Bohr topology cannot be inferred from it.

中文：直和拓扑的零邻域可由逐槽位的坐标邻域有限和组成。每个坐标只记首次出现的槽位，后续项用递缩邻域控制；不同坐标的首次槽位互异，因此各坐标连续截面的直和值整体仍连续。再验证核的嵌入和商映射开性，即证明任意弱分裂扩张的余积仍弱分裂。
