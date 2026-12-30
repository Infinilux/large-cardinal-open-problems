# Boundary indices: obstruction to scalar-normal determination and an outward index at the origin

Source: Nguyen Nhat Huy and Doan Quang Tien, [Degree theory and its applications: zeros of continuous maps under a boundary sign condition](https://arxiv.org/abs/2612.41146), Remark 8.22, Proposition 8.23, Question 3, pp. 39–41. Use the same convention: $C$ is a convex body with $0\in\partial C$, $f:C\to\mathbb R^n$ continuous with $\langle x,f(x)\rangle\le0$ on $\partial C$, and finitely many zeros. For $f(0)\ne0$, the index at an isolated zero $b$ is computed using the degree of $f_\epsilon=f-\epsilon\operatorname{id}$ on the local interior $\operatorname{int}C\cap B(b,r)$ for small $\epsilon>0$. We prove a negative answer to determination from the data in 3(a), and a positive index-formula answer to 3(b) with an explicit convention.

## 1. Q3(a): the tangential index and entire scalar normal behavior do not determine the boundary index

There are smooth maps with isolated degenerate zeros at the same smooth boundary point, having **identical full boundary values** and **identical scalar function $\langle x,f(x)\rangle$ throughout the body**, but different local indices. In particular neither the tangential boundary index nor even the whole scalar function along the normal (or all interior directions) suffices to determine that local index.

Work in $\mathbb R^2$ on the closed disk $C=\overline B(e_1,1)$ where $e_1=(1,0)$. Write $x=(u,y)$, $Jx=(-y,u)$, and set
$$
t=2u-u^2-y^2,\qquad H=t^2-y^2.
$$
On $C$, $0\le u\le2$, $t\ge0$; on its boundary, $t=0$. Fix $k>1$ and $0<r<\min(1,(k-1)/4)$. Choose a smooth nonnegative nonincreasing real function $\chi$ of $u$ on $[0,2]$, with $\chi(0)>0$ and $\chi=0$ for $u\ge r$. Define
$$
f_1(x)=Hx+yJx-\chi(u)e_1,\qquad
f_2(x)=Hx+(y-kt)Jx-\chi(u)e_1.
$$
They are smooth and both $f_i(0)=-\chi(0)e_1\ne0$. They agree on $\partial C$ since $t=0$ there, and on all of $C$ their scalar radial functions coincide:
$$
\langle x,f_i(x)\rangle=H|x|^2-\chi(u)u.
$$
On the boundary this is $-y^2|x|^2-\chi(u)u\le0$, so both satisfy the precise boundary sign condition.

Let $b=(2,0)$. Both maps vanish there. Their zeros are isolated and finite, as verified below. Near $b$, $\chi=0$ and the values of the perturbed maps $f_{i,\epsilon}=f_i-\epsilon\operatorname{id}$ are represented in the oriented basis $(x,Jx)$ by
$$
(H-\epsilon,y)\quad\text{or}\quad(H-\epsilon,y-kt).
$$
This basis is nonsingular and positively oriented in that neighborhood. For the first map, zeros require $y=0$ and $t=\sqrt\epsilon$. There is precisely one zero near $b$, with $u=1+\sqrt{1-\sqrt\epsilon}$, strictly inside the disk. It is regular with negative Jacobian sign: the determinant for the component map $(H-\epsilon,y)$ is $\partial H/\partial u=4t(1-u)<0$ there; multiplying by the oriented basis preserves the sign because differentiating the basis contributes no term at a zero. Hence $i(f_1,b)=-1$.

For the second map, a zero near $b$ would require both $y=kt$ and $H=\epsilon>0$, but $H=(1-k^2)t^2\le0$. There is no zero, hence $i(f_2,b)=0$.

The common true boundary tangent vector is $\tau=(-y,u-1)$ (unit length on the circle). Near $b$ the tangential component is $\langle f_i,\tau\rangle=y(y^2+u)$, because $H=-y^2$ there and $u^2+y^2=2u$. It has isolated index $+1$ in the positive tangent coordinate at $b$. Thus the index difference persists even with the same nonzero tangential index. The maps have degenerate derivatives at $b$ because $\nabla H(b)=0$ makes the radial component's differential vanish.

For clarity, there are only finitely many zeros in the entire body, as stipulated by Remark 8.22. For $u\ge r$, $\chi=0$ and $x\ne0$, so a zero requires $H=0$ and respectively $y=0$ or $y=kt$. In both cases $t=0,y=0$ follow, hence $b$. At $u=0$ only the origin is in $C$ and it is not a zero. For $0<u<r$:
* If $f_1(x)=0$ then its second coordinate $y(H+u)$ vanishes. If $y\ne0$, $H=-u$ makes its first coordinate $Hu-y^2-\chi(u)$ negative. Thus $y=0$, and the first coordinate equation reduces to $u^3(2-u)^2=\chi(u)$. The left side is strictly increasing on $(0,r)$, the right nonincreasing, so at most one zero there.
* If $f_2(x)=0$, the radial scalar equality gives $H=\chi(u)u/|x|^2\ge0$, so $|y|\le t$. The second coordinate equation is $y(H+u)=kut$. But $H\le t^2\le4u^2<(k-1)u$, so if $t>0$, $y(H+u)\le t(H+u)<kut$, a contradiction. If $t=0$, $H=-y^2\ge0$ implies $y=0$, impossible for $0<u<r$ on the circle. Thus the second map has no other zero.

This answers the determination aspect of Question 3(a) in the negative: additional data about the tangential field **in the interior normal collar**, not only its boundary index and the scalar radial variation, are necessary. It does not prohibit a formula using the whole interior vector field.

## 2. Q3(b): a canonical outward convention preserving every nonorigin index

Assume now $f(0)=0$ and all zeros are isolated and finite. Fix any nonzero $v\in N_C(0)$, the outward normal cone at the origin, and let
$$
F_{\epsilon,\eta,v}(x)=f(x)-\epsilon x+\eta v,
\qquad \epsilon,\eta>0.
$$
This has no zeros anywhere on the boundary: at any nonzero $x\in\partial C$,
$$\langle x,F_{\epsilon,\eta,v}(x)\rangle\le-\epsilon|x|^2<0$$
because $\langle x,v\rangle\le0$, while at the origin its value is the nonzero $\eta v$. The perturbed value at the origin belongs to the normal cone. By the source's degree alternative (Proposition 8.7/Corollary 8.8),
$$\deg(F_{\epsilon,\eta,v},\operatorname{int}C,0)=0.$$

Choose small disjoint neighborhoods $B(b,r_b)$ around all zeros with no other original zero in their closures. On the spherical portions of their boundaries, $f$ is bounded away from zero, hence for sufficiently small $\epsilon,\eta$ no perturbation zero occurs there; likewise on the complement of these neighborhoods by compactness. Define
$$
i_{\rm out}(f,b)=\deg(F_{\epsilon,\eta,v},\operatorname{int}C\cap B(b,r_b),0).
$$
The value is independent of the sufficiently small positive parameters and of the radii by homotopy invariance and excision. It is also independent of the chosen nonzero normal, because for any two such normals a line segment between them remains in the normal cone and does not pass through zero: the normal cone of a full-dimensional convex body is pointed, since opposite nonzero normals would place the body in a hyperplane. Homotope using small perturbations along this segment, with the same strict sign on the flat boundary. For $b\ne0$, one may homotope $\eta$ to zero within the local neighborhood (which excludes the origin), still with the strict sign condition on its body boundary and no zeros on the spherical portion. Thus $i_{\rm out}(f,b)$ agrees exactly with the original radial index at every nonorigin zero. Additivity now gives the desired formula
$$
\boxed{\sum_{b:f(b)=0}i_{\rm out}(f,b)=0.}
$$
In particular the canonical outward index at the origin equals the negative sum of all other local radial indices.

The directional convention matters: one must not assert independence of *arbitrary* sign-preserving perturbations when $f(0)=0$. For example with $C=\overline B(e_1,1)$ in any positive dimension and $f=-\operatorname{id}$, the only zero is the origin. The outward perturbation $F_-=-(1+\epsilon)x-\eta e_1$ has its unique zero outside $C$ and local origin index zero; the inward perturbation $F_+=-(1+\epsilon)x+\eta e_1$ has a unique zero at $\eta e_1/(1+\epsilon)$ strictly inside, giving index $(-1)^n$. Both obey the strict boundary sign away from zero for small positive $\epsilon,\eta$ because $\langle x,e_1\rangle=|x|^2/2$ on the boundary, and both have nonzero origin value. Thus the outward convention, which treats the origin on the normal-cone side, is a genuine choice but is canonical within that cone.

More generally, consider **any** sufficiently uniformly close admissible approximation $F$ of $f$ with no boundary zeros. At every nonorigin zero the local degree is unchanged: homotope $F$ to $f-\epsilon\operatorname{id}$ on the same small neighborhood. At positive interpolation time the strict sign of the second map gives nonvanishing on the body boundary away from zero, at time zero $F$ is assumed nonvanishing there, and on the spherical seam uniform closeness to $f$ prevents a zero. Additivity and the source Corollary 8.8 therefore give the exact origin-index possibilities:
$
i_F(f,0)=-\sum_{b\ne0:f(b)=0}i(f,b)+( -1)^n\mathbf1_{\{F(0)\notin N_C(0)\}}.
$
If the origin is singular, the source Theorem C(i) forces $F(0)\in N_C(0)$, so this value is unique for all such approximations. If the origin is smooth, Theorem C(ii) forces $F(0)$ to be a nonzero normal vector of either sign. Both signs are always realizable, not just in the example: the outward shift above gives the first sign, and the source Proposition 8.14(c) supplies an admissible continuous self-map $g:C\to C$ with $g(0)$ a nonzero inward normal vector. Then $F=f-\epsilon\operatorname{id}+\eta g$ is uniformly close for suitable small positive parameters, has strict boundary sign away from zero and has nonzero inward origin value. Consequently at smooth points there are exactly two possible values differing by $(-1)^n$, whereas at singular points there is a unique perturbation index. This completes the origin index issue without claiming sign-independent uniqueness where it fails.

These two statements treat the original Question 3 under its precise finite-zero assumptions, both with smooth and general continuous fields where appropriate. Independently checked, with external review and formalization pending.
