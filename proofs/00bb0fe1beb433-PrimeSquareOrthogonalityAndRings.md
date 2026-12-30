# Orthogonal associative operations on p and p² points; simultaneous mappings of finite rings and lattices

Supplement to Araújo–Bentz–Cameron–Hendrey–Kinyon, *Complete Mappings of Semigroups*, [arXiv:2608.25092v1, Problems 15.7 and 15.12](https://arxiv.org/html/2608.25092v1#S15). We solve the indicated full subclasses only; the general problems remain open.

## 1. The maximum number of pairwise orthogonal semigroup operations

Two operations on an n-element set S are orthogonal when (x,y)↦(x*y,x∘y) is a bijection S²→S². Let M(n) be the maximum size of a pairwise orthogonal family of associative operations. For every prime p,
    M(p)=3,     M(p²)=floor(3(p+1)/2).

In any family with ≥2 members, each operation is balanced: every output is achieved by exactly n ordered pairs. A nonempty proper ideal I of size s would receive at least 2ns−s² pairs (one input in I), whereas balance requires exactly ns; impossible for 0<s<n. Thus each semigroup is finite simple, and by the classical Rees theorem completely simple. For prime order p, the only underlying types are the left and right projections and a cyclic group operation. Two commutative operations cannot be orthogonal because both agree on (x,y) and (y,x). The two projections and any group sum attain three.

At order p² there are projections, commutative group operations, and the following three types, up to relabeling and normalization of the Rees matrix:
* left group L: the two components are r(x), g(x)+g(y);
* right group R: the components are g(x)+g(y), l(y);
* rectangular band B: the components are r(x), l(y).
Here each component map takes p values, the two maps defining a coordinate system are jointly bijective onto the p×p grid, and the additive component is in F_p.

Suppose there are a left groups, b right groups and c rectangular bands, and no projection or group. Hold x fixed and compare two y's: the g-partitions of the L operations and the l-partitions of B operations must be pairwise orthogonal partitions (no two distinct y in a common block of both). Otherwise the corresponding two operations would give identical paired outputs. Each partition uses p·binom(p,2) unordered pairs out of binom(p²,2); hence a+c≤p+1. Holding y fixed gives b+c≤p+1. Comparing (x,y) to (y,x), the r-partitions of L and l-partitions of R must likewise be pairwise orthogonal, giving a+b≤p+1. Thus a+b+c≤floor(3(p+1)/2).

If a projection is present, for every other operation the corresponding input-fixed translation is injective. Apart from the opposite projection and group operations, only the corresponding opposite-type groups qualify (left groups if the fixed input is y, right groups if x). The relevant component partitions give at most p+1 of those. If the opposite projection is present there are no left/right groups in the family, and at most one group. Also no L or R can coexist with any commutative group: distinct commuting pairs exist within a same r or l block, so swapping such inputs gives identical pair outputs. Consequently there are at most p+2 operations in the projection case. If there is a commutative group but no projection, it excludes other commutative groups and L/R, leaving at most p+1 bands by the partition bound. Finally p+2≤floor(3(p+1)/2) for p≥2.

For the lower bound assume p is odd. Partition the p+1 one-dimensional directions in F_p² into s=(p+1)/2 ordered pairs of distinct directions (U_i,W_i). Let P_i project onto W_i along U_i, Q_i=I−P_i. The following operations are associative, by idempotence of the projections:
    L_i(x,y)=x+P_i y,
    R_i(x,y)=Q_i x+y,
    B_i(x,y)=P_i x+Q_i y.
Two L or two R operations are orthogonal since differences of their corresponding projections are invertible (distinct kernels and images). Two B operations are orthogonal since their paired outputs recover x and y separately via the two distinct kernels. For mixed pairs, elementary elimination reduces orthogonality of L_i,R_j to invertibility of I−Q_jP_i; for L_i,B_j to that of Q_j−P_jP_i; and symmetrically for R_i,B_j. To verify these, in a basis with a rank-one idempotent S=diag(1,0), write another rank-one idempotent T=[[a,b],[c,1−a]], where bc=a(1−a). Then det(I−ST)=1−a and det(I−S−ST)=−a. The value a=1 holds precisely when the images or the kernels coincide; a=0 precisely when Im(T)=Ker(S) or Ker(T)=Im(S). All the directions used by distinct pairs are different, so the mixed determinants are nonzero. For i=j, Q_iP_i=0 and Q_i−P_i is invertible as well, including the symmetric case. Thus there are 3s operations.

For p=2, cycle the three available directions as pairs (U_i,W_i) by a fixed-point-free cyclic permutation. The three B_i are mutually orthogonal by the different kernels of each component, and each is orthogonal to x+y: from P_i x and Q_i y and the sum one recovers both other components. This gives four, attaining the upper bound.

## 2. Simultaneous complete mappings on finite commutative rings

A complete mapping of an operation * is a bijection α for which x↦x*α(x) is also a bijection. For finite commutative unital rings R, simultaneous complete mappings for addition and multiplication exist exactly when R is a product of fields F_{2^{m_i}} with each m_i≥2 (allow the zero ring as an empty product).

Suppose the multiplication map θ(x)=xα(x) is bijective. For every ideal I, θ(I)⊆I; finiteness gives θ(I)=I. If α(x)∈I then θ(x)∈I, whence x∈I. Hence α(I)=I by bijectivity and finiteness. For any a, write a=θ(x). Taking I=(a) shows x∈I and α(x)∈I, so a∈(a²). The ring is therefore von Neumann regular and reduced: a nilpotent a with a=a²b satisfies a=a^k b^{k−1}=0 for some k. By the standard Artinian ring decomposition, R is a product of finite fields. Each coordinate axis is an ideal preserved by α, θ and x+α(x) (the last by finiteness and its injectivity), so restrict to one field F_q. Its α fixes zero by preservation of the zero ideal. On nonzero elements multiply all θ(x)=xα(x): writing P=∏_{x≠0}x gives P=P², hence P=1. If q is odd, P=−1 since inverse pairs cancel except the unique nontrivial involution, impossible. For q=2 the only α fixing zero is identity, whose addition map is constant. For q=2^m, m≥2, choose c∈F_q minus {0,1}; α(x)=cx works since (1+c)x and cx² are bijections. Coordinatewise application yields a simultaneous mapping.

## 3. Finite lattices

In any nonempty finite lattice, the only simultaneous complete mapping for meet and join is identity. In fact if θ(x)=x∧α(x) is a permutation, then θ(x)≤x for every x. Sum any integer rank along a linear extension of the finite partial order over all x. As θ is a bijection, the sums are equal; all individual inequalities must be equalities. Therefore θ(x)=x, equivalently x≤α(x). Repeat with α to get α(x)=x. The identity is simultaneously complete for both idempotent operations.

## Provenance and limitations

We use the established Rees structure theorem and the elementary classification of finite reduced commutative Artinian rings. Searches of the actual WRS, IIS, TruReTuring and Transoperability indexes, ordinary literature on orthogonal associative operations, and simultaneous additive and multiplicative complete mappings did not find these specific numerical bounds and classifications; other questions from the same paper have known answers. These are complete subclasses, not solutions for arbitrary cardinality, noncommutative rings, or general multiple-operation algebras. They are counted separately as supplemental paper proofs pending external review.
