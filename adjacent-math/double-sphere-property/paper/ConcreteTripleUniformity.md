# A dimension-free UDSP modulus for concrete JC*-triples (Problem 10.2, partial)

Source: Peralta–Saavedra, [Double spheres, measures of eccentricity, partial isometries and tripotents](https://arxiv.org/pdf/2612.39683#page=61), Problem 10.2. We prove a common positive UDSP modulus for every concrete real or complex JC*-triple with complete tripotents, including every real or complex C*-algebra with extreme contractions (nonunital allowed). The remaining exceptional abstract JB*-triples are not handled here.

Specifically for \(0<\varepsilon\le2\) we obtain
\[
 \delta_{\rm JC}(\varepsilon)
  =\tfrac12\left(2-\sqrt{4-3\varepsilon^4/64}\right).
\]
Let \(E\subset B(H,K)\) be a norm closed real or complex subtriple under \(\{x,y,z\}=(xy^*z+zy^*x)/2\). The extreme \(u\) is a complete tripotent, hence a partial isometry with initial and final projections \(p=u^*u,\ f=uu^*\), whose Peirce-0 space in \(E\) vanishes. Thus \((1-f)a(1-p)=0\) for \(a\in E\). Fix \(a\in B_E\) with \(\|a-u\|\ge\varepsilon\).

## 1. Projection cutoffs in the ambient operators

Set \(b=a-u\). Orthogonal domains yield \(\|b\|^2\le\|bp\|^2+\|b(1-p)\|^2\le\|bp\|^2+\|fb\|^2\), the last because \(b(1-p)=fb(1-p)\). By taking adjoints of the subtriple and the two vectors if necessary, assume \(\|(a-u)p\|\ge\varepsilon/\sqrt2\). In the unital operator corner \(pB(H)p\) put \(h=\operatorname{Re}(pu^*ap)\) and \(c=\min\sigma(h)\). Since
\[
 p(a-u)^*(a-u)p\le2(p-h),
\]
we have \(c\le1-\varepsilon^2/4\). Put \(\eta=\varepsilon^2/4\le1\) and \(\Delta=\eta^2/8>0\). For any threshold \(t\in(c+\Delta/2,c+\Delta)\), let \(r=\chi_{(-\infty,t]}(h)\) in the ambient corner, a nonzero orthogonal projection, and \(q=1-r\) on \(H\). Define in ambient operators
\[
 v_t=-ur+(1-uru^*)a q .
\]
The two terms have orthogonal input and output subspaces, so \(v_t\) is a contraction. On \(rH\) it equals \(-u\), hence has norm 1 and is an antipode of \(u\).

The error splits as \((a-v_t)=(a+u)r+uru^*a q\), on orthogonal domains. Since \(c r\le rhr\le t r\),
\[
 \|(a+u)r\|^2\le2(1+t).
\]
Put \(B=ru^*a r\) in the \(r\)-corner. The second term satisfies
\[
 \|uru^*a q\|^2\le\|r-BB^*\|\le1-\max(c,0)^2 .
\]
Indeed \(u\) is isometric on \(rH\), \(aa^*\le I\), and \(\operatorname{Re} B\ge c r\); if \(c\ge0\), \(\|B^*x\|\ge c\|x\|\) by Cauchy–Schwarz, giving \(BB^*\ge c^2r\), while otherwise the trivial bound suffices. Thus
\[
 \|a-v_t\|^2
 \le2(1+c+\Delta)+1-\max(c,0)^2
 \le4-3\eta^2/4 .
 \tag{1}
\]
For \(c\ge0\) this is \(4-(1-c)^2+2\Delta\le4-3\eta^2/4\); for \(c<0\) it follows from \(3+2\Delta\le4-3\eta^2/4\).

## 2. Turn the spectral projections into genuine subtriple elements

Choose \(N\) distinct thresholds \(t_j\) in the indicated open interval and continuous real functions \(g_j(h)\) on the corner, equal to zero below \(t_j-\rho_j\), to the corner unit \(p\) above \(t_j+\rho_j\), and between 0 and \(p\), with transition intervals pairwise disjoint and lying strictly in \((c+\Delta/2,c+\Delta)\). Write \(F_j=p-g_j^2\), \(G_{R,j}=1-p+g_j\), \(G_{L,j}=1-f+u g_j u^*\). Form
\[
 w_j=-u F_j+G_{L,j}a G_{R,j}.
 \tag{2}
\]
This is a contraction: factor it as the product of row \([uF_j^{1/2},G_{L,j}]\), the diagonal operator \(\operatorname{diag}(-I,a)\) (between the appropriate direct sums of \(H,K\)), and column \([F_j^{1/2};G_{R,j}]\). The row times its adjoint is \(uF_ju^*+G_{L,j}^2=I_K\); the adjoint of the column times the column is \(F_j+G_{R,j}^2=I_H\). Thus the row and column are contractions and the middle factor is contractive.

The crucial point is \(w_j\in E\). The Peirce-2 JB*-algebra \(E_2(u)\) has unit \(u\) and under the isometric identification \(x\mapsto u^*x\) with a Jordan operator algebra in the \(p\)-corner, the self-adjoint part of its element \(P_2(u)a\) corresponds to \(h\). The continuous functional calculus yields \(u g_j,uF_j\in E_2(u)\), including nonunital \(E\). With \(x_j=u(p-g_j)\in E_2(u)\), expanding triple products gives
\[
 G_{L,j}aG_{R,j}=a-2\{x_j,u,a\}+Q(x_j)Q(u)a,
 \qquad Q(x)y=\{x,y,x\}.
\]
Indeed \(x_j u^*=f-u g_j u^*\), \(u^* x_j=p-g_j\), and \(Q(x_j)Q(u)a=x_j u^*a u^*x_j\). This expresses (2) entirely using elements of \(E\) and its triple operations.

For the common nonzero spectral projection \(r_0=\chi_{(-\infty,c+\Delta/2]}(h)\), each \(w_j\) acts as \(-u\) on \(r_0H\). The average \(w=N^{-1}\sum_j w_j\) is hence a contraction in \(E\), with \(\|w\|=1\) and \(\|u-w\|=2\): it is an actual antipode in the original space.

Compare with the ideal projection cutoffs \(v_{t_j}\) of Section 1. Let \(r_j=\chi_{(-\infty,t_j]}(h)\), \(E_j=g_j-(p-r_j)\), and let \(R_j\) be the spectral projection of the \(j\)-th closed transition band. The \(R_j\)'s are orthogonal and \(\|E_j\|\le1\); \(E_j\) and \(F_j-r_j\) are supported there. Write \(L_j=1-ur_ju^*\), \(q_j=1-r_j\); then
\[
 w_j-v_{t_j}=-u(F_j-r_j)+uE_j u^*aG_{R,j}
                         +L_j a E_j.
\]
The first terms have disjoint initial and final spectral supports, so their average norm is at most \(1/N\). The second terms have mutually orthogonal ranges in \(u R_j H\), each norms at most 1, so the norm of their average is at most \(1/\sqrt N\) by summing squared norms on a vector. The third terms have orthogonal domains and the same estimate by taking adjoints. Thus
\[
 \|a-w\|\le\sqrt{4-3\eta^2/4}+1/N+2/\sqrt N .
\]
Take \(N\) large enough that the final two terms sum to at most \((2-\sqrt{4-3\eta^2/4})/2\). The asserted shared modulus follows. All constructions and estimates are dimension-independent and work over real as well as complex Hilbert spaces.

This covers all concrete JC*-triples, in particular C*-algebras without any von Neumann algebra or unitarity assumption on the extreme element. In the general abstract JB*-triple problem the exceptional non-JC* cases remain to be settled; we do not claim full resolution. Independent mathematical checking completed; external review pending.
