# Ramsey theorems for subspaces projecting onto a fixed space and for tuples of parallel affine spaces

**Source.** Aleksander Ivanov and François Jaffrennou, *Ramsey property for spaces with bilinear forms*, [arXiv:2503.08312v1](https://arxiv.org/pdf/2503.08312v1#page=5), §§2.1–2.2: Questions B (p.5), C (p.7), D (p.8). We answer C and D affirmatively over every finite field, and give the exact classification for Question B in the finite-hyperbolic-rank alternating space over GF(2). The paper's Proposition 2.7 already proves C for projection dimension at most one, and its Theorem 2.3 supplies the proper nonzero projection obstruction relevant to B. Question A was addressed separately and is not counted here. We use the classical finite vector-space Ramsey theorem of [Graham–Leeb–Rothschild (1972)](https://fanchung.ucsd.edu/ron/papers/72_09_ramsey_categories.pdf#page=1); the following reduced-echelon restriction argument concerns these three questions, not a new proof of that classical theorem.

## 1. An elementary compatibility lemma

Let F be a finite field, and fix the ordered standard coordinates on an ambient finite F-vector space E. For each subspace S of dimension at least n, let s_1,...,s_d be its uniquely normalized reduced row echelon basis, ordered by increasing pivot columns p_1<...<p_d. Define the surjection

    L_S:S→F^n,  L_S(s_i)=e_i for i≤n, and 0 for i>n.

Here e_i are the standard target basis. Equivalently L_S is evaluation on S at its first n pivot columns.

**Lemma.** If S⊆H with dim S≥n and L_H restricted to S is onto, then L_S=L_H restricted to S.

Indeed let h_1,...,h_D be the reduced row echelon basis of H, with pivot columns q_1<...<q_D. Write the reduced row echelon basis of S in the h_i-coordinate space as rows of the d×D matrix M. Let N be the D×dim E matrix with rows h_i. The product MN is itself in reduced row echelon form: a coefficient row whose first nonzero column is j has its first nonzero ambient coordinate at q_j (rows h_i with i>j vanish before q_j); and the ambient q_j column of MN is exactly column j of M, because N's pivot columns are unit columns. Thus its pivot locations are the q_j's corresponding to M's pivot columns. Surjectivity of L_H|S means the first n columns of M have rank n. Hence M's first n pivot columns are precisely columns 1,...,n; these columns are the first n unit columns, and every other row has zero values there. Consequently the first n ambient pivot columns of S are q_1,...,q_n. Evaluation on those columns is both L_S and L_H|S, proving the lemma.

## 2. Question D: parallel-affine-space tuples

Fix n≥1, a positive number of colors r, and 0≤t<k. An n-space-tuple based on a t-dimensional space U has the form (U+v_1,...,U+v_n), where v_1,...,v_n are linearly independent modulo U. Equivalently it specifies an (n+t)-dimensional vector space S, its surjection L:S→F^n, and the labeled fibers

    U=ker L,  U+v_i=L^{-1}({e_i}).

The equivalence uses the fact that the classes of v_i form a basis of S/U, so L is uniquely specified by these labeled fibers. For n=0 the empty tuple statement is trivial (if the base space is retained, it is just the usual vector-space Ramsey theorem).

Take a sufficiently large dimension m supplied by GLR for the dimensions n+t,n+k and r colors. Given any r-coloring χ of the t-based n-tuples in E=F^m, color each (n+t)-space S by the color of the tuple of fibers of its canonical L_S from §1. GLR produces an (n+k)-space H all of whose (n+t)-subspaces receive one color. Let W=ker L_H, k-dimensional, and choose w_i with L_H(w_i)=e_i. Consider the n-tuple (W+w_1,...,W+w_n).

Every t-based subtuple (U+v_1,...,U+v_n) of this tuple under the question's coordinatewise containment has U≤W (take differences of points of any one nonempty coset), and L_H(v_i)=e_i for all i. Its span S=U+span(v_1,...,v_n) has dimension n+t and L_H|S is onto; the tuple is exactly the fibers of this restriction. By the compatibility lemma it is exactly the tuple used when coloring S. Since all these S have one color, every such subtuple is monochromatic. This gives the full Ramsey property for all parameters of D.

## 3. Question C: the subspaces projecting onto a fixed space

Write V=R⊕A_1 with R=ker π and A_1 finite-dimensional of dimension n. The class is all finite-dimensional U with π(U)=A_1. Fix two such dimensions d≤e (necessarily d≥n), and a number of colors r; all finite surjections to the fixed target with the same domain dimension are isomorphic over that target, by choosing bases of their kernels and compatible sections. For d=e the required assertion is immediate. Identify A_1 with F^n by any basis. Choose E⊂R of dimension supplied by GLR for d,e,r. Use as the finite ambient member C=E⊕A_1 (the case n=0 is the classical theorem).

Given an r-coloring of all d-dimensional subspaces in C projecting onto A_1, color every d-dimensional S⊂E by the color of

    Γ_S={s+L_S(s):s∈S}.

This graph projects onto the full target A_1. GLR gives an e-dimensional H⊂E for which all such S⊂H have the same color. Let B'=Γ_H. It too projects onto A_1 and has dimension e. Every d-dimensional U⊂B' projecting onto A_1 is the graph of L_H|S on its R-projection S⊂H; this map is surjective. The lemma yields U=Γ_S. Thus these U all receive the same color. This answers C affirmatively for any finite projection dimension and every finite field, including the source's GF(2) case. It establishes the Ramsey statement for copies respecting the map to the fixed target and hence the source's subspace-family interpretation.

## 4. Question B: exact classification

Let V=R⊕W where R is the countably infinite radical, W is the nondegenerate alternating space of dimension 2k, k≥1, and π is the projection onto W. For every finite subspace A with π(A)≠0, the age has the required Ramsey property with respect to copies of A if and only if π(A)=W.

**Positive direction (new remaining case).** If π(A)=W, the rank of the restricted form on A is 2k: it is the pullback of the nondegenerate form on W along the surjection π|A. Thus every isometric copy of A has full projection onto W, and every B containing A also has full projection and rank 2k. All finite full-projection spaces of a given dimension are mutually isometric, because their form is a pullback of the same alternating form and the remaining part is radical. Apply §3 to the projection onto W with dimensions dim A, dim B. All isometric copies of A inside the resulting copy of B are full-projection d-subspaces and receive one color. The isometries may even be taken as restrictions of ambient isometries: match the finite kernel subspaces by an automorphism of R, then match finite sections by adding a linear R-valued function of the W-coordinate. Hence the argument works with the source's global-isometry convention as well.

**Negative direction (credit original Lemma 2.2 and Theorem 2.3).** Let 0<dim π(A)<2k. Choose a finite B containing A with projection W (e.g. W plus a sufficiently large finite radical subspace). Every isometric copy B' has full projection and dim(B'∩R)=dim B−2k, at least dim(A∩R). Color copies of A by their projections into W, with finitely many colors. The symplectic group of W is transitive on nonzero vectors by Witt's lemma, so a proper nonzero subspace π(A) cannot be fixed by the whole group. Choose two distinct symplectically isometric copies C_1,C_2 of π(A) in W. In B' choose a linear section s:W→B' and a radical subspace U of dimension dim(A∩R). Then U+s(C_i) for i=1,2 are isometric copies of A in B' with distinct projection colors; they are also global-isometry copies, by the same extension of the symplectic automorphism, radical automorphism and section twist. Consequently no copy of B is monochromatic.

The positive statement also shows that the assertion of Proposition 2.4, if read literally for A_1=W and all full-projection B', cannot be valid. Its proposed coloring distinguishes whether the radical components of the section vectors are independent modulo the kernel. One can choose a graph full-projection B' whose projection to R is injective; every full-projection A'⊆B' then has its section-vector radical components independent modulo its kernel, so the quoted inference that both colors must occur is invalid. More generally, by §3 no coloring can obstruct all full-projection B' for sufficiently large ambient size. This explains why the positive case does not conflict with a genuine obstruction for proper nonzero projections.

## Source and priority

The proof explicitly relies on known GLR; existing reduced-echelon Ramsey factorization literature, e.g. [The Ramsey properties for Grassmannians over R, C, arXiv:1910.00311](https://arxiv.org/abs/1910.00311), is related background, not claimed new. The original Proposition 2.8 gives an implication D→C; here the compatibility lemma directly yields the positive results and full classification in B. The follow-up [Brenner–Hubička–Jahel–Nešetřil arXiv:2611.38698v1](https://arxiv.org/abs/2611.38698) addresses Question A (infinite copy-degrees for symplectic spaces over GF(2)); it is not the finite-radical-codimension or fixed-projection result here. Exact source and question-number searches, WRS paper and answer indices and TR catalog were checked; no directly corresponding answer to B's remaining case or C/D located, within the limits of search. The three explicitly named questions are distinct; the previously known proper-projection obstruction in B and dimension-one case in C are credited and not counted separately. Candidate written proof independently checked within the project, not Lean-verified or externally peer-reviewed.
