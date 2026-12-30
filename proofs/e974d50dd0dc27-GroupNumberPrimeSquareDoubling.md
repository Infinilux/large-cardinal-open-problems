# Group-number doubling under multiplication by a prime square

**Question.** [MathOverflow 469898 (2024)](https://mathoverflow.net/questions/469898/number-of-finite-groups-is-operatornamegnu4n-geq-2-operatornamegnun) asks whether \(\operatorname{gnu}(4n)\ge2\operatorname{gnu}(n)\) for every positive integer \(n\), where \(\operatorname{gnu}(n)\) counts isomorphism classes of groups of order \(n\). The answer is yes, more generally with \(4\) replaced by \(p^2\) for any prime \(p\). This note gives a paper proof of the forum question, not a claim of priority.

## 1. Directly indecomposable groups for a counting factor

For every \(m\ge2\) there are at least \(2^m\) directly indecomposable groups of order \(p^{2m+2}\). To see this, put \(V=\mathbb F_p^m\). For \(u,v\in\mathbb F_p\), let \(c(u,v)\) be the carry \(\lfloor(\widetilde u+\widetilde v)/p\rfloor\) modulo \(p\), using representatives in \(\{0,\ldots,p-1\}\). Use the same notation coordinatewise on \(V\). Given a linear map \(T:V\to V\), define a group \(G_T\) on \(\mathbb F_p\times V\times V\times\mathbb F_p\) by
\[
(r,v,z,t)(r',v',z',t')=
(r+r',v+v',z+z'+rv'+Tc(v,v'),t+t'+c(r,r')).
\]
The carry satisfies the normalized cocycle identity because both sides count the total carry in adding three representatives; the bilinear term is likewise a normalized cocycle. Thus the operation is associative, the all-zero tuple is the identity, and inverses are obtained by negating the first two coordinates and choosing the last two to make their product zero.

Its commutator in the third coordinate is \(rv'-r'v\) (with the convention \([x,y]=xyx^{-1}y^{-1}\)); all other commutator coordinates vanish. Hence its center \(Z\) is the space of last two coordinates, and its derived group \(D\) is just the third coordinate. The center is elementary abelian. The element \(x=(1,0,0,0)\) satisfies \(x^p=(0,0,0,1)\), so \(Z=D\langle x^p\rangle\).

If \(G_T=H\times K\), we may choose \(H\) containing an element with first coordinate \(r\ne0\). The image of its centralizer in \(G_T/Z=\mathbb F_p\oplus V\) is the line spanned by its own image, since \(rv'=r'v\). Therefore the image of \(K\) lies in the image of \(H\). The images of the two direct factors in the central quotient intersect trivially, so \(K\subseteq Z\). The projection onto the elementary abelian factor \(K\) kills all commutators and \(p\)-th powers, hence kills \(Z\); this forces \(K=1\).

To separate isomorphism types, observe that \(\{0\}\oplus V\) is intrinsic in \(G_T/Z\): its nonzero elements have centralizer image of dimension \(m\), whereas elements with \(r\ne0\) have centralizer image of dimension one. An isomorphism \(G_T\to G_{T'}\) thus induces some \(S\in\operatorname{GL}(V)\) on that hyperplane and a nonzero scalar \(b\) on the one-dimensional quotient. Commuting a lift of \((1,0)\) with lifts in the hyperplane shows that the induced map on \(D=V\) is \(bS\). Also the \(p\)-th power of any lift of \((0,v)\) equals \((0,0,Tv,0)\): the repeated coordinate additions produce total carry \(\widetilde v\), while the bilinear and first-coordinate carry terms vanish and central choices have exponent \(p\). Thus \(T'S=bST\). In particular, selecting companion matrices for the \(p^m\) monic polynomials of degree \(m\) produces at least \(p^m/(p-1)\) distinct group isomorphism types: for each nonzero \(b\), the characteristic polynomial of \(T'\) is determined by that of \(bT\). For \(p=2\) this bound is \(2^m\); for \(p\ge3\), it is at least \(2^m\), as \(p^2\ge4(p-1)\) and \(p\ge2\).

## 2. Counting

We use [the factor-class reduction of verret](https://mathoverflow.net/a/470015) with an explicit class whose counting series has the needed exact doubling.

Let \(u_k\) count binary primitive necklaces of length \(k\), so \(u_1=2\) and \(u_k\le2^k/k\) by the orbit size \(k\). Every binary word of length \(r\) has a unique primitive root with length dividing \(r\), giving \(\sum_{k\mid r}k u_k=2^r\). Taking formal logarithms proves
\[
\prod_{k\ge1}(1-y^k)^{-u_k}=(1-2y)^{-1}.
\]

Fix \(p\). Select \(C_p\), one directly indecomposable group of order \(p^2\), and \(u_k\) such groups of order \(p^{2k}\) for each \(k\ge2\). For \(k=2\), \(u_2=1\), so take \(C_{p^4}\); for \(k\ge3\), use the construction with \(m=k-1\), since \(u_k\le2^{k-1}\). Let \(s_j\) count the groups of order \(p^j\) made entirely from the selected direct factors. The Remak–Krull–Schmidt theorem for finite groups makes multisets of factors unique up to isomorphism, and consequently
\[
\sum_{j\ge0}s_j x^j=(1-x)^{-1}(1-x^2)\prod_{k\ge1}(1-x^{2k})^{-u_k}
=\frac{1+x}{1-2x^2}.
\]
In particular \(s_{j+2}=2s_j\) for every \(j\ge0\).

Again by Remak–Krull–Schmidt, each finite group splits uniquely up to the isomorphism classes of its factors into the product of a group made from the selected factors and a group with none of those factors. Write \(n=p^a q\) with \(p\nmid q\), and let \(b_i\) count groups of order \(p^i q\) with no selected factor. Then
\[
\operatorname{gnu}(n)=\sum_{i=0}^a b_i s_{a-i},\qquad
\operatorname{gnu}(p^2n)=\sum_{i=0}^{a+2} b_i s_{a+2-i}
\ \ge\ 2\sum_{i=0}^a b_i s_{a-i}.
\]
This proves the claim. \(\square\)
