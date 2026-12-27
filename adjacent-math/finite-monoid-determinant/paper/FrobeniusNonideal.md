# A Frobenius contracted monoid algebra with a nonideal character stabilizer set

**Source.** Shahzamanian, *The Determinant of a Class of Finite Semigroups with Central Idempotents*, [arXiv:2612.27017v1, Open Problem 3.10](https://arxiv.org/html/2612.27017v1#S3.SS2), asks for a finite zero monoid M=G⊔N with abelian unit group, nilpotent ideal and central idempotents for which C₀M is Frobenius yet I_χ is not an ideal for some nontrivial character χ. We give a 13-element example with G=C₂. Its nilpotence index is exactly four, making the bound in source Proposition 3.21 sharp.

## 1. The monoid

Let G={1,g}, g²=1. Besides G take the following disjoint set N:

    0, A_0,A_1,B_0,B_1,C_0,C_1,h,u,v,t.

Zero is absorbing. Use indices modulo two. The left and right actions of g are:

- g A_i=A_i, A_i g=A_{i+1};
- g B_i=B_{i+1}, B_i g=B_i;
- g C_i=C_{i+1}, C_i g=C_{i+1};
- h,u,v,t are fixed on both sides.

The only nonzero products of two elements of N are

    A_i B_j = t if i=j, else 0;      B_i A_j=C_{i+j};
    A_i h=u;                        h B_i=v;
    C_i h=h C_i=t;
    B_i u=u B_i=t;
    A_i v=v A_i=t.

Other products are zero, and 1 is the identity.

**Associativity.** The two g-actions are commuting involutions, so associativity with at least two unit factors follows. Left and right g-multiplication commute with the listed products in the required equivariant way: the output of B_i A_j changes its subscript if either B's left or A's right subscript changes, while A_i B_j uses the left-fixed A and right-fixed B and t is fixed; every other nonzero output is fixed and independent of indices. The central balancing identity (xg)y=x(gy) holds for A_i B_j since either flips exactly one of its indices, and for B_i A_j since both middle actions are fixed. For all other listed nonzero pairs it holds because the outputs are independent of the potentially flipped index; unlisted pairs remain zero. These check associativity with one unit.

For triples in N, a nonzero product under either parenthesization can occur only for the index-independent kinds A_i h B_j, B_i A_j h, h B_i A_j, because products equal to t annihilate N, products C_i can continue nontrivially only with h, u only with B_i, and v only with A_i (on the appropriate side). In each of the three kinds both parenthesizations give t. All other triple products vanish, including triples with a zero factor. This proves associativity. Also N³={0,t} and N⁴={0}, so N is a nilpotent ideal. No nonzero element of N is a unit or an idempotent. The idempotents of M are 0 and 1, both central.

For the nontrivial character χ(g)=−1, the source's I_χ consists precisely of elements fixed under left multiplication by g. Thus A_0∈I_χ, but B_0 A_0=C_0 and gC_0=C_1≠C_0, so I_χ is not a left ideal.

## 2. The algebra is Frobenius

In A=C₀M (where 0 is contracted to the zero vector), let

    e_±=(1±g)/2,
    a=(A_0+A_1)/2, α=(A_0−A_1)/2,
    b=(B_0+B_1)/2, β=(B_0−B_1)/2,
    c=(C_0+C_1)/2, γ=(C_0−C_1)/2.

Its Peirce blocks for e_+,e_− have bases

    e_+ A e_+: e_+,a,b,h,c,u,v,t;
    e_− A e_−: e_−,γ;
    e_+ A e_−: α;
    e_− A e_+: β.

Define a linear functional λ by λ(t)=λ(C_0)=1 and zero on the other monoid basis elements. We prove (x,y)↦λ(xy) is nondegenerate.

In the ++ block, e_+,t pair nondegenerately: λ(e_+t)=λ(te_+)=1, λ(t²)=0, and t annihilates the six intermediate basis elements. Removing this hyperbolic pair by a basis adjustment if necessary, the six intermediate basis elements have nondegenerate pairing because the three low elements a,b,h pair with v,u,c via

    av=va=bu=ub=hc=ch=t,

and all other low-to-high or high-to-low products in these two three-element lists are zero. The high elements multiply each other to zero. Thus their Gram matrix in this order has form [[L,I],[I,0]] and is invertible for every low-low matrix L. The pairing of e_+ with c does not change this argument: subtract λ(c)t from c to eliminate its e_+ pairing on both sides, without changing any of the six-element block products. Hence the entire ++ block is nondegenerate.

In the -- block e_− acts as identity and γ²=0, with λ(γ)=1/2. The 2×2 Gram matrix is nondegenerate. Finally λ vanishes on the offdiagonal blocks and

    αβ=t/2,    βα=γ.

Both cross-pairings have value 1/2, whereas each same offdiagonal block has square zero. Peirce multiplication and λ's vanishing on offdiagonal terms ensure the diagonal blocks pair only with themselves and the offdiagonal blocks pair only with each other. The complete Gram matrix is therefore nondegenerate. By the standard associative-bilinear-form criterion this makes A Frobenius. ∎

This proves the source's existence question. No well-defined multiplication on M/G is required in Open Problem 3.10 (and the source §3.3 explicitly avoids that assumption); our claim is exactly the stated one. The original proposition excluding this phenomenon for G=C₂ and N³=0 is therefore sharp.

## Source and priority audit

The source v1 (16 Dec 2026) states the question explicitly. Searches of the author's publications, actual WRS paper/answer data, TR, Transoperability, IIS, Diderot, math.distributed and AIxIV, and conventional literature searches found no matching counterexample. An online discussion of a different quotient multiplication assumption does not resolve this exact character-ideal question. As an auxiliary independent check the 13³ triples and the Gram matrix determinant were verified directly, but associativity and nondegeneracy here have mathematical proofs independent of finite testing. Candidate proof pending external review.
