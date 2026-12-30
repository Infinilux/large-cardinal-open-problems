# Every branch group contains generalized torsion

Source: Fariña-Asategui–Merladet Urigüen–Ng, [RFRS branch and weakly branch groups](https://arxiv.org/abs/2612.40770), introduction (biorderability of their Theorem 4 examples) and Question 7 (more general biorderability question).

**Theorem.** No branch group on a nontrivial spherically homogeneous rooted tree is biorderable, with the usual definition of a branch group (level-transitive, and every level's product of rigid stabilizers has finite index).

Proof. Choose a level n with at least two vertices and g∈G moving a vertex v at that level. The product Rist_G(n) of rigid stabilizers is normal of finite index, so g^m∈Rist_G(n) for some m>0. Since the rigid stabilizers have pairwise disjoint support, write g^m=∏_w y_w, where y_w∈rist_G(w) and the factors commute. If y_v≠1 let y=y_v. If y_v=1, take any nonidentity y∈rist_G(v), possible since branch groups are weakly branch. In either case y commutes with g^m. Since g moves v, y and y^g=g⁻¹yg are nonidentity automorphisms with disjoint supports, and c=y⁻¹y^g differs from the identity. But
    c c^g ... c^{g^{m−1}}=y⁻¹ y^{g^m}=1.
Thus c is a nontrivial generalized torsion element. In a bi-invariant total order either c>1 and all its conjugates are >1, or c<1 and all conjugates are <1; their product cannot be 1. This contradiction proves the theorem.

In particular the growing GGS branch examples in Theorem 4 of the source are not biorderable, answering the explicit question about those examples. The theorem also excludes branch groups in the more general Question 7. It does not by itself exclude all weakly branch groups, whose rigid stabilizer products need not have finite index.

Status: independent proof, no matching public prior result found in WRS full indexes, source ID and keywords, IIS (the source question is indexed as open), and ordinary related-web searches. Priority and external review are not established.
