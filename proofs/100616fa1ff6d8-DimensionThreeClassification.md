# Classification of faithful image multiplication modules when the maximal ideal has dimension three

Source: Leoreanu-Fotea and Cumpăratu, [Image Multiplication Modules over Commutative Rings](https://arxiv.org/abs/2612.40528), Problem 9.1. The paper treats square-zero Artinian local rings; in dimension three Corollary 6.21 obtains four possible top/radical dimension pairs but leaves isomorphism classes open. We give their full classification over each **fixed** ring, including rings without coefficient fields, and a uniform linear-subspace parameterization for higher dimensions (not a short orbit list for all dimensions).

## 1. A square-zero presentation, valid in mixed characteristic

Let $(R,\mathfrak m,k)$ be an Artinian local commutative ring with $\mathfrak m^2=0$ and $H=\mathfrak m$ of finite dimension $d\ge1$ as a $k$-vector space. Let $M$ be finitely generated, $U=M/\mathfrak mM$, $W=\mathfrak mM$. The action gives a tensor $\rho:H\to\operatorname{Hom}_k(U,W)$, $\rho(h)(\bar x)=hx$; the images span $W$.

Choose a basis of $U$ and lift it to generators of $M$ (Nakayama). The surjection $R^u\twoheadrightarrow M$ has kernel $K\subseteq\mathfrak mR^u=H\otimes_k k^u$, since the induced map on tops is an isomorphism. Every $k$-subspace of this latter space is an $R$-submodule. Thus $M=R^u/K$, with $U=k^u$, $W=(H\otimes_k U)/K$ and action the canonical bilinear quotient map. Conversely an action tensor $\rho$ with images spanning $W$ yields its surjective linearization $H\otimes U\to W$ and its kernel $K$, hence realizes a module over the original ring without assuming a coefficient field.

Two such modules are isomorphic over the fixed ring iff their tensors differ by changes of bases on $U,W$, not by any change of basis of $H$:
$$
\rho'(h)=P\rho(h)Q^{-1}\quad(h\in H),\qquad
P:W\overset\sim\longrightarrow W',\ Q:U\overset\sim\longrightarrow U'.
$$
Necessity follows from the induced maps on top and radical. For sufficiency lift the matrix $Q$ to a matrix over $R$ with unit determinant (because its reduction has nonzero determinant). Its action on $\mathfrak mR^u$ only depends on $Q$ since $\mathfrak m^2=0$, and it carries the kernel of the old action tensor to that of the new one. It therefore descends to a module isomorphism.

## 2. Simplified exact IMM criterion

A nonzero faithful module is IMM iff
* $\rho$ is injective (faithfulness),
* $\bigcap_{h\in H}\ker\rho(h)=0$,
* for every line $k w\subset W$ there exists $h\in H$ with $\operatorname{im}\rho(h)=k w$.

The last two are necessary by the source Theorems 6.7 and 6.16: $\operatorname{Soc}(M)=W$ and each radical line is an ideal multiple, hence is the image of some nonzero action map. (The exceptional simple module is not faithful when $H\ne0$.) For sufficiency, any $R$-endomorphism induces maps $A$ on $U$ and $D$ on $W$ with $D\rho(h)=\rho(h)A$. For every line of $W$ choose a rank-one action map onto it; the equation implies $D$ preserves that line. A linear map preserving every line is scalar, say $D=\lambda I$, also in the one-dimensional case. Then $\rho(h)(A-\lambda I)=0$ for every $h$, so the common-kernel condition forces $A=\lambda I$. If $\lambda\ne0$, the endomorphism is surjective by Nakayama and hence invertible by finite length. Otherwise its image lies in $W$, where every subspace is an ideal multiple by summing the rank-one actions for basis lines. Thus $M$ is IMM.

In particular, for any $d$ a uniform parameterization with explicit acceptance conditions is available: choose $1\le u\le d^2$, take a subspace $K\subset H\otimes k^u$, put $W=(H\otimes k^u)/K$, require $1\le \dim W\le d$, and check that neither $h\otimes k^u\subset K$ nor $H\otimes v\subset K$ holds for a nonzero $h$ or $v$ respectively, and every line of $W$ is the image of some $h\otimes k^u$. Quotient the admitted kernels by the action of $I_H\otimes\operatorname{GL}_u(k)$. This parameterization is exact for split and nonsplit rings alike; the dimension bounds are from source Theorem 6.16. For a finite field this is a finite algorithm for all isomorphism classes without any module endomorphism tests. We now give an explicit orbit classification for $d=3$.

## 3. Complete list for $d=3$

The source Corollary 6.21, whose dimension bounds do not require a coefficient field, gives precisely $(u,w)=(1,3),(2,2),(3,2),(3,1)$, where $w=\dim W$. The extremes give one isomorphism type each, respectively $R$ and the injective hull $E_R(k)$, by the source Theorems 6.17 and 6.15. For the other two dimension pairs:

### 3.1 $(u,w)=(2,2)$

Here the injective action identifies $H$ with a hyperplane $T$ of $2\times2$ matrices. Every such hyperplane has zero common kernel (the matrices vanishing on any chosen nonzero vector have dimension only two). Every line $L\subset W$ is an image of a nonzero element of $T$, since the space of matrices with images contained in $L$ has dimension two and intersects any hyperplane nontrivially. Thus **all** injective action tensors in this case give faithful IMM modules.

Use the nondegenerate trace pairing on matrices; the one-dimensional annihilator of $T$ is spanned by a nonzero matrix, either rank one or rank two. Independent changes of bases of $U,W$ transform $T$ respectively into the upper triangular or trace-zero hyperplane (the annihilator transforms by inverse left/right multiplication, preserving rank).

**Rank-one annihilator.** Write
$$
\rho(h)=\begin{pmatrix}a(h)&b(h)\\0&c(h)\end{pmatrix},
$$
where $(a,b,c)$ is a basis of $H^*$. Its isomorphism class is determined exactly by the **ordered** pair $([a],[c])$ of distinct one-dimensional subspaces of $H^*$. Every such ordered pair occurs by choosing a third independent form. To see necessity, the singular locus in $H$ is the union of the distinct planes $\ker a$ and $\ker c$. On the former, action maps have a common nonzero kernel but their images span $W$; on the latter, action maps have a common image line but their common kernel is zero. These distinguish the planes intrinsically and in order. For sufficiency, if the ordered pair agrees, the first and last linear forms differ by independent nonzero scalars and the middle form may differ by a nonzero scaling and addition of a combination of the first and last. Multiplication of upper triangular matrices on the left and right by independent invertible upper triangular matrices realizes all such changes: the three scaling coefficients are $l_{11}r_{11}$, $l_{11}r_{22}$, $l_{22}r_{22}$, and the two additive coefficients of the middle entry are $l_{11}r_{12}$ and $l_{12}r_{22}$. Hence the claimed complete invariant.

**Rank-two annihilator.** Normalize the hyperplane to $T=\mathfrak{sl}_2(k)$, the trace-zero matrices:
$$
\rho(h)=\begin{pmatrix}a(h)&b(h)\\c(h)&-a(h)\end{pmatrix}.
$$
The invariant is precisely the projective quadratic form $[\det\circ\rho]$ on the fixed three-dimensional space $H$. Its possible values are just the projective forms linearly equivalent, up to nonzero scalar, to $a^2+bc$ in a basis of $H^*$. Any module isomorphism multiplies the determinant by a nonzero scalar, proving necessity.

For sufficiency it is enough to show that every determinant similitude $G$ on $T$ is a scalar times conjugation by an invertible two-by-two matrix. A nonzero trace-zero singular matrix is rank-one nilpotent; its image and kernel coincide in a line, and each such line indexes exactly one projective rank-one nilpotent. The three matrices
$$
n_1=E_{12},\qquad n_2=E_{21},\qquad n_3=\begin{pmatrix}1&-1\\1&-1\end{pmatrix}
$$
form a basis of $T$ and are singular, with three distinct associated lines. The images under $G$ also give three distinct lines. There is a projective linear automorphism of $k^2$ carrying the first ordered triple of lines to the second (send the first two to coordinate lines and adjust scalings to match the third), so composing $G$ with inverse conjugation leaves the three projective nilpotents fixed. Write the resulting map as $n_i\mapsto c_i n_i$. The polarized determinant $B(n_i,n_j)=\det(n_i+n_j)-\det n_i-\det n_j$ is nonzero for each $i\ne j$ (the values are units $\pm1$, valid also in characteristic two). If the similitude factor is $\mu$, then $c_ic_j=\mu$ for each distinct pair. All $c_i$ are nonzero, so they are equal. This gives scalar conjugation, which is a left/right matrix equivalence. Applying to $G=\rho'\rho^{-1}$ proves sufficiency. This classification uses neither algebraic closure nor a restriction on characteristic.

### 3.2 $(u,w)=(3,2)$

Put $T=\rho(H)\subset\operatorname{Hom}(k^3,k^2)$. It has dimension three and satisfies the two image/kernel conditions in Section 2. For a line $L\subset W$, put $T_L=\{h\in T:\operatorname{im}h\subseteq L\}$. It is nonzero. If any $T_{kw_1}$ had dimension at least two, choose $w_2$ independent of $w_1$, and a nonzero map $w_2\otimes\beta$ in $T_{kw_2}$. Then $T=w_1\otimes A\oplus k(w_2\otimes\beta)$ for a two-dimensional $A\subset U^*$. The existence of an image map onto $k(w_1+w_2)$ forces $\beta\in A$. This gives a nonzero common kernel, contradiction. Thus all $T_L$ are one-dimensional.

Choose nonzero $h_1=w_1\otimes\alpha$, $h_2=w_2\otimes\beta$ in $T$ and a nonzero map onto $k(w_1+w_2)$. There are two cases.

**Plane type.** If $\alpha,\beta$ are proportional, rescale so they agree, and write $T=(W\otimes k\alpha)\oplus kg$. The common-kernel condition implies $g|_{\ker\alpha}:\ker\alpha\to W$ is an isomorphism. Conversely this property makes the common kernel zero, and the plane $W\otimes k\alpha$ supplies images on all lines. A map $g$ with any nonzero coefficient, plus a map in that plane, restricts on $\ker\alpha$ to a nonzero multiple of the isomorphism and hence has rank two. Thus the nonzero rank-one maps are exactly those in that plane.

Over the fixed ring the sole invariant is the two-dimensional subspace $P=\rho^{-1}(W\otimes k\alpha)$ of $H$ (the rank-at-most-one locus). Every plane occurs. For sufficiency choose a basis $x,y$ of $P$ and $z$ outside it; write $\rho(x)=w_1\otimes\alpha$, $\rho(y)=w_2\otimes\alpha$, $\rho(z)=g$ for an independent pair $w_1,w_2$. The isomorphism $U\to k\oplus W$, $u\mapsto(\alpha(u),g(u))$, puts the action in the canonical form: $x$ and $y$ send the first coordinate to $w_1,w_2$ respectively; $z$ sends the $W$-coordinate identically to $W$. Two actions with the same $P$ can use the same basis of $H$ and hence are equivalent by linear changes of top and radical only. This is the family represented in the source Example 6.22.

**Exceptional triple type.** If $\alpha,\beta$ are independent, choose $h_3=(w_1+w_2)\otimes\gamma\ne0$, also in $T$. It is independent of $h_1,h_2$, since otherwise $\gamma$ would be proportional to both $\alpha$ and $\beta$. Together they form a basis. Their common kernel is zero iff $\alpha,\beta,\gamma$ are a basis of $U^*$, which is therefore forced. In that basis the rows of $xh_1+yh_2+zh_3$ are $x\alpha+z\gamma$ and $y\beta+z\gamma$. A direct comparison of independent coordinates proves that a nonzero map has rank one iff precisely one of $x,y,z$ is nonzero. The images of rank-one maps are therefore exactly $kw_1,kw_2,k(w_1+w_2)$. They constitute all lines of $k^2$ iff $k=\mathbb F_2$. Over that field the displayed construction satisfies the criterion, giving extra isomorphism classes not of plane type.

Their complete invariant over the fixed ring is the **unordered set of three independent lines in $H$**, namely the three preimages of these rank-one axes; independent means that their direct sum is $H$. Necessity is immediate from rank preservation, and sufficiency follows by matching the three line sets. Every permutation of the three lines of $\mathbb F_2^2$ is induced by an invertible matrix, and an invertible change of basis on the top matches the three independent functionals. This realizes the equivalence for matching line sets, and every independent triple in $H$ gives such a module. The plane and triple types are not equivalent: their rank-at-most-one loci differ.

## 4. Number of classes over every fixed ring with finite residue field

For $k=\mathbb F_q$, let $N_q=q^2+q+1$ be the number of projective points (or planes) in dimension three. The rank-one hyperplane case has $N_q(N_q-1)$ ordered distinct pairs; the rank-two hyperplane case has $|\operatorname{GL}_3(q)|/[(q-1)|\operatorname{PGL}_2(q)|]=q^2(q^3-1)$ projective determinant forms. Here the determinant similitude group was proved in Section 3.1 to be scalar times conjugation, with the conjugation subgroup isomorphic to $\operatorname{PGL}_2(q)$ and trivial intersection with scalar transformations (a scalar conjugation preserving the three nilpotent projective lines is induced by a scalar two-by-two matrix and is the identity). The plane type has $N_q$ choices. The exceptional triple type exists only for $q=2$ and then has $|\operatorname{GL}_3(2)|/6=28$ choices. Finally add the two extreme cases. The total number is
$$
N_q^2+q^2(q^3-1)+2+28\mathbf1_{q=2}.
$$
For example every such ring with residue field $\mathbb F_2$ has exactly $107$ faithful finitely generated IMM module isomorphism classes. The fixed ring need not split over the residue field.

This completes the previously missing isomorphism classification in dimension three (including mixed characteristic). In higher dimensions Section 2 gives an explicit orbit parameterization, not an evaluated list of all orbits. Problem 9.1 in the strongest sense of classifying such orbits for arbitrary $d\ge4$ is not claimed solved. Paper proof; external review and formalization pending.
