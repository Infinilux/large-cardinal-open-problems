# Exact ordinary and symbolic square v-numbers of edge ideals

**Earlier peer-research preprint:** Kumar–Minh–Vu, *V-numbers of symbolic-ordinary discrepancy modules*, [arXiv:2609.22872v2, Theorems 4.2, 4.5 and 4.7](https://arxiv.org/html/2609.22872v2#S4.T7), already gives the same exact symbolic, ordinary and equality characterizations. The independently derived proof below is retained as a reproduction and is not counted as a new answer.

Source: Chau–Hà–Jayanthan–Vu, [arXiv:2608.26591](https://arxiv.org/abs/2608.26591), Question 2.8. This note gives an explicit graph-theoretic classification for the equality asked there. Paper proof; external review and Lean formalization pending. The triangle-colon identity also occurs in the source's Theorem 2.7; we use it in an exact minimization.

Let G be a finite simple graph, I its edge ideal over any field. Put h(G)=min{|A|: A independent, N(A) is a minimal vertex cover}. For an edgeless graph h=0. This is v(I): a squarefree monomial on an independent set A has colon precisely the variables in N(A); that colon is prime iff N(A) is a vertex cover, in which case it is minimal because each of its vertices has an edge to A. Conversely any monomial prime witness has independent support, and reducing exponents preserves that colon. Monomial ideals admit monomial witnesses for v by their multigrading.

For G with an edge define e(G)=1 if an h-optimal A has two distinct vertices with a common neighbor, and e(G)=2 otherwise.

**Theorem.** For every G containing an edge,
    
    v(I^(2)) = h(G)+e(G),
    v(I²) = min(h(G)+e(G), 3+min_{T triangle} h(G-N[T])).

An empty minimum is infinity. Thus the two v-numbers are equal exactly when every triangle T satisfies 3+h(G-N[T]) >= h(G)+e(G). For edgeless G the two v-numbers are zero.

## 1. Symbolic square witnesses

Write P_C=(x_v:v in C) over minimal vertex covers C. The symbolic square is the intersection of P_C². For a monomial f with exponents w, membership in P_C² is exactly w(C)>=2. A prime colon (I^(2):f) must be one of the minimal P_C, since the displayed primary decomposition has no embedded primes. This holds precisely when w(C)=1 and all other minimal covers have weight >=2: a zero-weight cover would contribute P_C² to the colon and prevent the prime P_C; the active cover must be unique by incomparability. More explicitly, inclusion of the prime P_C in the colon forces all other cover weights >=2 (choose a vertex of C outside that cover); properness then forces weight_C=1.

Write c for the unique token in C, D=V-C, and w_D for residual token weights. For v in C, replacing v in C by its D-neighbors gives a cover, not containing v, hence containing a minimal cover distinct from C. Necessarily

    w_D(N_D(v)) >= 1 (v != c),    w_D(N_D(c)) >= 2.

Conversely a distinct minimal cover omits some v in C and must contain every D-neighbor of v. If it omits c, those neighbors supply two tokens; if it retains c, the omitted v supplies at least one additional token. Thus the inequalities are sufficient.

The positive residual support A is independent and N(A)=C. Its size is at least h. If degree is h+1, all residual tokens are distinct and h-optimal, and c has two neighbors in A. Conversely such an A gives a witness of degree h+1. In every case choose an h-optimal A, any c in N(A), and duplicate one token adjacent to c if necessary; this gives degree at most h+2. This proves the first formula.

## 2. Ordinary square witnesses not in the symbolic square

Every symbolic witness f just constructed also satisfies (I²:f)=P_C: for v in C, choose a token in its residual neighborhood, and a distinct token adjacent to c (possible by the two-token inequality). Their edges to the extra v and the original c divide x_v f; repeated vertices are allowed only with their available token multiplicity. Therefore P_C is contained in the colon, and I² is contained in P_C², giving the reverse inclusion.

Conversely let f be an ordinary square monomial prime witness P with f outside I^(2). Choose C of weight <2. Then P is contained in (P_C²:f), hence in P_C. Since every edge monomial m satisfies m² f in I², primality gives I contained in P. Minimality of P_C implies P=P_C. For a vertex v in C, x_v f in I² implies weight_C=1, and for every other minimal cover choose v in C outside it, forcing its weight >=2. Thus f is one of the symbolic witnesses, and the least degree in this case is h+e.

## 3. Ordinary square witnesses lying in the symbolic square

For f in I^(2) outside I², make the finite clone graph in which vertex v is replaced by w(v) independent copies, with complete joins for original edges. Its minimum vertex cover size is the minimum of w(C) over original minimal covers: a clone cover must contain all copies of one side of each original edge of positive multiplicity, and any zero-multiplicity vertex can be included for free. Thus its cover size is at least two. Its matching size is at most one, since a matching of size two is precisely two edge monomials dividing f.

A finite simple graph with pairwise intersecting edges is either a star (possibly one edge) or a triangle plus isolates: two edges ab,ac force every edge through a or equal bc, and if bc occurs no edge ad outside the triangle can occur. Cover size at least two excludes stars. The triangle clones have distinct original vertices T, each of multiplicity one (an extra copy would yield a matching of size two). All other positive-weight vertices are outside N[T] and independent. Hence f=x_T g, with g supported independently in H=G-N[T].

Directly (I²:x_T)=I+(x_v:v in N[T]). Each variable in N[T] supplies an edge disjoint in token usage from the appropriate edge of T; an edge monomial also supplies a second edge. Conversely a monomial supported outside N[T] with independent support has no way to supply a second edge with x_T. Consequently

    (I²:x_T g) = (x_v:v in N[T]) + (I(H):g),

where the latter ideal is extended from the variables of H. This is prime iff (I(H):g) is prime, and the minimum possible degree of x_T g is 3+h(H). Conversely a minimum witness on H yields this prime and x_T g is indeed outside I² and inside I^(2) (all covers meet T twice). This gives the second formula by combining the two disjoint witness cases.

## 4. Consequences

The precise difference is max(0, h(G)+e(G)-3-min_T h(G-N[T])). In particular all triangle-free graphs have equality, and all graphs with h+e<=3 do as well. For any individual graph this uses only independent support/minimal-cover data and its induced triangle-neighborhood deletions, not symbolic or ordinary ideal computations. The formulas include disconnected graphs and isolated vertices.
