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

## 3. Stronger construction preserving a well-defined orbit quotient

There is also an 18-element example satisfying the additional condition Ga=aG for every a, and hence GaGb=Gab. It answers the same numbered question and is not a second count.

Take G=C₂×C₂ and denote two independent coordinate maps p,q:G→F₂. Let N={0,A_i,B_i,C_i,D_i (i=0,1),h,k,u,v,t}, disjoint from G. Indices are in F₂. On A_i, the left G-action translates i by p(g) and the right by q(g); on B_i the actions translate by q(g) and p(g), respectively; on C_i both translate by q(g); on D_i both by p(g). All of h,k,u,v,t are fixed on both sides. These actions make Ga=aG. Define nonzero products in N by

    B_i A_j=C_{i+j};    A_i B_j=D_{i+j};
    A_i h=k A_i=u;      h B_i=B_i k=v;
    C_i h=h C_i=t;      D_i k=k D_i=t;
    u B_i=B_i u=t;      v A_i=A_i v=t.

All other products in N vanish, 0 is absorbing, and G retains its group law. For triples with unit factors, left and right equivariance follows from the stated coordinate actions; balancing in the middle of A_iB_j uses q on both sides and of B_iA_j uses p on both, and all other listed outputs with possibly nontrivial actions on their inputs are index-independent. For triples entirely in N, nonzero values can occur only for the cyclic rotations of B_i A_j h and A_i B_j k (the products C_i,D_i,u,v in the table identify exactly these triples). In each rotation both parenthesizations equal t. All other triples give zero, proving associativity, N³={0,t}, and N⁴={0}. Again only 0,1 are idempotents. For the character χ(g)=(-1)^{q(g)}, the left stabilizer of A_0 is ker p, not contained in ker q, but that of B_0A_0=C_0 equals ker q. Thus I_χ is not a left ideal.

To check Frobenius, write e_s for the four primitive group algebra idempotents indexed by the characters s=0,p,q,p+q. Denote plus and minus half sums of A_i,B_i,C_i,D_i respectively by a,α; b,β; c,γ; d,δ. The (0,0) Peirce block has basis e_0,a,b,h,k,c,d,u,v,t. Its four lower elements (a,b,h,k) pair in each direction with (v,u,c,d) via the identity times t, and the upper four multiply each other to zero. The (p,p) block is spanned by e_p,δ, the (q,q) block by e_q,γ, and the (p+q,p+q) block by e_{p+q}. The offdiagonal (p,q),(q,p) blocks are spanned by α,β, with αβ=δ and βα=γ; other blocks are zero.

Set λ(t)=λ(C_0)=λ(D_0)=λ(e_{p+q})=1, λ to zero on the other original nonunit basis elements and on the other three primitive idempotents. In the (0,0) block the e_0,t pair and the four dual lower/upper pairs yield an invertible Gram matrix just as in §2 (subtract suitable multiples of t to remove e_0 pairings). The p and q diagonal blocks are dual-number algebras with nonzero λ-value on δ,γ, respectively, hence nondegenerate. The one-dimensional (p+q) block has nonzero λ(e_{p+q}). The offdiagonal pair has λ(αβ)=λ(βα)=1/2, both nonzero, while λ vanishes on offdiagonal elements, so these blocks do not pair with the diagonal blocks. The whole bilinear form is nondegenerate, giving a Frobenius contracted algebra. Thus even adding the well-defined orbit quotient hypothesis from the author's related results does not force the character-stabilizer ideal property. The stronger example was independently checked but the proof above is by the displayed multiplication and algebraic pairings, not enumeration.
