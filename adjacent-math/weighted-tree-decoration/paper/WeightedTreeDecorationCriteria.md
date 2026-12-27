# Geometric criteria for unbalanced edge decorations of a regular tree

**Source.** Moises Gomez Solis, *Incidence Kernels and Flat Bands on Edge-Decorated Graphs*, [arXiv:2612.35895v1](https://arxiv.org/pdf/2612.35895v1), §5.1 and §6, Problem 6.1. The problem asks for the compatible square-summable base vectors, closedness of the range of the weighted incidence operator, dimension of its kernel, and decorations with cell-energy eigenspaces independent of the base operator. We give necessary and sufficient criteria for all four questions, in terms of products of endpoint weights, weighted boundary expansion, effective resistances of rooted branches, and a local inverse series.

## 1. Definitions and statement

Retain the source's hypotheses. The base is the infinite regular tree $T_k$, $k\ge2$. Every edge $e$ is replaced by a finite irreducible Hermitian Jacobi cell $Q_e$ of size $m_e$, with nonzero endpoint couplings, uniformly bounded $\|Q_e\|$ and uniformly bounded endpoint couplings. All $Q_e$ share an eigenvalue $\mu$; its normalized eigenmode $\psi_e$ is unique up to phase and has nonzero endpoints. No uniform gap to the other cell eigenvalues is assumed. The decorated operator is
$$
 J_B^{\rm dec}=\begin{pmatrix}B&X^*\\X&D\end{pmatrix},
 \qquad D=\bigoplus_e Q_e,
$$
where $B$ is an arbitrary self-adjoint operator on $\ell^2(V)$, with the domain specified by the source. $D$ and $X$ are bounded.

We can work in a real gauge without losing generality. The decorated graph with every original edge replaced by its finite path is itself a tree. Starting at one vertex, diagonal unitary phases can therefore make every hopping along its edges real positive, including the cell endpoint couplings. In this gauge the $Q_e$, couplings and chosen $\psi_e$ are real. The block $B$ is conjugated by a diagonal unitary on the base; the class of all self-adjoint $B$ (or even all bounded self-adjoint $B$) is unchanged. In this gauge write $\tau(v,e)$ for the coefficient of the cell mode at the endpoint $v$: the positive endpoint coupling times the corresponding signed component of $\psi_e$. Thus $\tau(v,e)$ is real, nonzero, and uniformly bounded. This is the endpoint coefficient in §5.1. In an arbitrary complex gauge one uses the coefficients of $X^*\psi_e$ for the incidence map (conjugate the endpoint coupling if it is the coefficient in $X$). Their absolute values are the same as those in the source's notation. In these coordinates the compatibility recurrence uses the conjugates of the incidence coefficients, since it is the equation $N_\tau^*f=0$. The actual compatible vector in the original Hilbert space can equivalently be recovered from the real-gauge vector by the inverse base diagonal unitary. For the incidence range and kernel dimension, any two complex choices of endpoint coefficients with the same magnitudes on a tree give unitarily equivalent incidence maps: fix the phase at one vertex; traversing each outward edge determines an edge phase from its parent coefficient and then a child vertex phase from its child coefficient. There is no cycle obstruction. Multiplying on the left and right by these vertex and edge diagonal unitaries transforms one map to the other. Thus the results treat both the real coefficients used in the proof and arbitrary complex phases. Define
$$
 (N_\tau a)(v)=\sum_{e\ni v}\tau(v,e)a_e.
$$
The compatibility equation for the base is $N_\tau^*f=0$. Choose a root $o$ and define the unique nonzero formal solution $g$ normalized by $g(o)=1$:
$$
 g(w)=-\frac{\tau(v,e)}{\tau(w,e)}g(v)
 \quad\text{for every outward edge }e=\{v,w\}.
$$
Every $g(v)$ is real and nonzero. Write
$$
 m(v)=|g(v)|^2,\qquad
 c(e)=|g(v)\tau(v,e)|^2=|g(w)\tau(w,e)|^2,\qquad
 r(e)=c(e)^{-1}.
$$
These weights are intrinsic once $g(o)$ is fixed. In the statements below the vertex mass $m(S)$ is the sum of $m(v)$ on $S$, and $c(\partial S)$ is the sum of $c(e)$ over edges with exactly one endpoint in $S$. Let $M=m(V)\in(0,\infty]$.

**Theorem.** The following criteria answer Problem 6.1.

1. The compatibility space $\Lambda=\ker N_\tau^*$ is $\{0\}$ if $M=\infty$, and $\mathbb Cg$ if $M<\infty$. In particular
   $$
     M=\sum_{v\in V}\prod_{e=(x,y)\in[o,v]}
     \frac{|\tau(x,e)|^2}{|\tau(y,e)|^2},
   $$
   where the empty product is 1.

2. Define
   $$
      h=\inf\left\{\frac{c(\partial S)}{m(S)}:
      \varnothing\ne S\subset V,\ S\text{ finite},\
      m(S)\le M/2\text{ if }M<\infty\right\}.
   $$
   Then $\operatorname{Ran}N_\tau$ is closed if and only if $h>0$.

3. For a finite nonempty connected vertex subtree $K$, call an outward boundary edge $(v,w)$ with $v\in K,w\notin K$ a *finite-resistance direction* if the component beyond $w$ (after deleting $\{v,w\}$) has finite effective resistance to infinity from $w$ in the electrical network with resistances $r(e)$. Let $p(K)$ count these directions. Then
   $$
    \dim\ker N_\tau=\sup_{K}\max\{p(K)-1,0\}.
   $$
   A finite right side means the ordinary finite dimension; an unbounded right side means infinite Hilbert dimension, countably infinite by separability. The direction test is given by the explicit monotone finite-tree recursion in §4.

4. If $M<\infty$, let
   $$
      z_e=-\big((Q_e-\mu)|_{\psi_e^\perp}\big)^{-1}(Xg)_e,\qquad
      L=\sum_e\|z_e\|^2\in[0,\infty].
   $$
   Here $(Xg)_e$ is orthogonal to $\psi_e$ by compatibility, and the formula denotes the inverse on $\psi_e^\perp$ (the zero vector for a one-dimensional cell). The eigenspace $\ker(J_B^{\rm dec}-\mu)$ is independent of $B$ for *all* self-adjoint base operators if and only if
   $$
             M=\infty\quad\text{or}\quad(M<\infty\text{ and }L=\infty).
   $$
   In that case it is exactly
   $$
      \big\{(0,(a_e\psi_e)_e):a\in\ker N_\tau\big\}.
   $$
   Otherwise it already depends on $B$ among bounded self-adjoint base operators. The inverse-series test is explicit in the nonresonant eigenmodes $\phi_{e,\lambda}$ of each finite cell:
   $$
       L=\sum_e\sum_{\lambda\in\sigma(Q_e)\setminus\{\mu\}}
            \frac{|\langle\phi_{e,\lambda},(Xg)_e\rangle|^2}{|\lambda-\mu|^2}.
   $$

The criteria use no boundedness of the formal product $g$ or its reciprocal, no uniform lower bound on the couplings, and no uniform cell spectral gap.

## 2. Compatibility and the weighted transformation

Because a tree has a unique path from $o$ to every vertex, the compatibility equation
$\tau(v,e)f(v)+\tau(w,e)f(w)=0$ has exactly the formal solutions $f=tg$; its square-summable solutions are precisely those asserted in part 1. The displayed formula for the mass is obtained by multiplying the squared absolute endpoint ratios along the unique path.

Orient the base edges arbitrarily. If $v$ is the tail of $e$ and $w$ its head, put $q_e=g(v)\tau(v,e)=-g(w)\tau(w,e)$. Then $q_e^2=c(e)>0$. The map
$$
  u\longmapsto f=gu:\ell^2(V,m)\longrightarrow\ell^2(V)
$$
is unitary even if $g$ or $1/g$ is unbounded pointwise: its norm is preserved exactly and its inverse is pointwise division. For $u\in\ell^2(V,m)$ we have
$$
   (N_\tau^*(gu))(e)=q_e(u(v)-u(w)),
   \qquad
   \|N_\tau^*(gu)\|^2=\mathcal E(u):=\sum_{e=\{v,w\}}c(e)|u(v)-u(w)|^2.
$$
The weighted degree ratio is uniformly bounded:
$$
  A=\sup_v\frac{\sum_{e\ni v}c(e)}{m(v)}
    =\sup_v\sum_{e\ni v}|\tau(v,e)|^2<\infty.
$$
It is positive. Thus $\mathcal E(u)\le2A\|u\|_m^2$. Its nullspace consists of constants when $M<\infty$, and is trivial otherwise.

## 3. Closed range via weighted edge expansion

The closed-range theorem for bounded operators gives equivalence between closed range of $N_\tau$ and a positive lower bound
$$
   \mathcal E(u)\ge \gamma\|u\|_m^2
$$
on the orthogonal complement of the constant nullspace (on the whole space if $M=\infty$), for some $\gamma>0$.

Necessity of $h>0$: insert $u=1_S$ for a finite set $S$. When $M=\infty$, its energy is $c(\partial S)$ and its squared norm is $m(S)$. When $M<\infty$, subtract its mean $m(S)/M$; the energy is unchanged and the squared norm becomes $m(S)(1-m(S)/M)\ge m(S)/2$ for the sets in the definition of $h$. Hence $h\ge\gamma$ in the infinite-mass case and $h\ge\gamma/2$ in the finite-mass case.

For sufficiency first observe that the defining inequality $c(\partial S)\ge h\,m(S)$ holds also for *any* subset of finite mass that satisfies the corresponding half-mass requirement (when $M<\infty$). Indeed, exhaust $S$ by finite sets $S_j$; the boundary conductance changes by at most
$$
 \sum_{v\in S\setminus S_j}\sum_{e\ni v}c(e)
 \le A\,m(S\setminus S_j)\longrightarrow0.
$$
Taking limits proves the assertion, avoiding any assumption that finite mass implies finitely many vertices.

For a nonnegative real $u\in\ell^2(V,m)$ with support of mass at most $M/2$ if $M<\infty$, apply this inequality to the superlevel sets of $u^2$. All its positive superlevel sets have finite mass by square summability. Summing layer-cake identities over edges and vertices using nonnegative terms gives
$$
 h\|u\|_m^2
 \le\sum_{\{v,w\}}c(e)|u(v)^2-u(w)^2|.
$$
Cauchy–Schwarz then bounds the right side by
$$
 \mathcal E(u)^{1/2}
 \left(\sum_{\{v,w\}}c(e)(u(v)+u(w))^2\right)^{1/2}
 \le \mathcal E(u)^{1/2}(2A)^{1/2}\|u\|_m.
$$
Thus $\mathcal E(u)\ge h^2\|u\|_m^2/(2A)$ for these $u$.

When $M=\infty$, apply the preceding estimate to the positive and negative parts of an arbitrary real $u$. The energy of their difference is at least the sum of their energies since their per-edge differences have product nonpositive; their squared norms sum to $\|u\|_m^2$.

When $M<\infty$, choose a weighted median $b$ of the values of $u$, so that both strict superlevel and strict sublevel sets of $u$ at $b$ have mass at most $M/2$. Such a finite median exists by the usual quantile argument for the finite measure $m$. The positive and negative parts of $u-b$ now qualify. Their norms sum in square, and the same energy comparison gives
$$
 \mathcal E(u)=\mathcal E(u-b)
    \ge \frac{h^2}{2A}\|u-b\|_m^2
    \ge \frac{h^2}{2A}\|u-\bar u\|_m^2,
$$
where $\bar u=M^{-1}\sum_vm(v)u(v)$ is the weighted mean (the minimizing constant in squared norm). This furnishes the desired estimate for all mean-zero real $u$. In both mass cases the extension to complex $u$ follows by separating real and imaginary parts. If $h>0$ the gap is therefore at least $h^2/(2A)$, completing part 2.

## 4. Kernel dimension from the resistance of tree branches

For an edge oriented tail-to-head, put $I_e=q_e a_e$. This maps $\ell^2(E)$ isometrically onto the space of currents of finite energy $\sum_e r(e)|I_e|^2$. At each vertex $v$ we have
$$
   g(v)(N_\tau a)(v)=\sum_{e\ {\rm out\ of}\ v}I_e
                       -\sum_{e\ {\rm into}\ v}I_e.
$$
Consequently the incidence kernel is isometric to the Hilbert space $\mathcal F$ of finite-energy divergence-free currents. The orientation signs are immaterial.

**Finite-resistance direction test.** In the component beyond an edge $(v,w)$, root it at $w$, with the parent $v$ excluded. All further children are the ordinary children in this rooted branch. For any vertex $x$ of the branch set $R_x^{(0)}=0$ and define
$$
  R_x^{(d+1)}
    =\left(\sum_{y\ {\rm child\ of}\ x}
                   \frac{1}{r(xy)+R_y^{(d)}}\right)^{-1}
     \qquad(d\ge0).
$$
The expression is well defined since there are $k-1\ge1$ children, each resistance is positive finite, and each finite-depth value is finite. The root value is the effective resistance of that branch from its root to the wired depth-$d$ boundary: to send one unit of current from a node to that boundary, split it over its children, whose series energies have coefficients $r(xy)+R_y^{(d-1)}$. Minimizing the sum of these coefficients times the squared split currents under sum one gives the reciprocal-of-sum formula, by Cauchy–Schwarz and its equality case. In particular these finite values are nondecreasing in $d$.

Define the effective resistance to infinity by $R_x=\lim_dR_x^{(d)}$, allowing infinity. The root resistance is finite exactly when there is a unit outward current on the whole branch, divergence one at its root and zero at all other vertices, of finite energy. To verify this without any additional network theorem, truncate an infinite unit current to depth $d$. Its energy bounds $R_x^{(d)}$ from above by the finite minimization, so a finite-energy unit current forces the limit finite. Conversely, if the limit is finite, choose the finite-depth minimizing currents and extend each by zero outside its finite branch. Their total energies are bounded by $R_x$. Every fixed edge has positive resistance and hence a bounded sequence of currents. Because the edge set is countable, a diagonal subsequence converges on every edge. Finite valence implies the limiting current has divergence one at the root and zero elsewhere (each fixed vertex is eventually interior). Its energy is at most $R_x$ by the finite-partial-sum inequality. This gives the claimed unit current, and proves that the recursion indeed determines each finite-resistance direction. It also means a branch cannot carry a nonzero net supplied current of finite energy when its resistance is infinite.

Now root an arbitrary finite connected vertex subtree $K$ of $T_k$. Its boundary consists of finitely many oriented edges leading to pairwise disjoint infinite branches; each such branch meets $K$ at exactly the boundary edge, by the tree property. Let $P_K$ be the coordinate projection from $\mathcal F$ onto all *outward* currents on these finitely many boundary edges. If a direction has infinite resistance, its coordinate must be zero: otherwise restrict the current to its outside component, normalize its nonzero supplied current to one (currents may be complex), and use the preceding test. Moreover the sum of all boundary currents is zero by summing the divergence equations on $K$. Hence the image of $P_K$ is contained in the space of vectors supported on the $p(K)$ finite-resistance directions with coordinate sum zero.

Every such vector is realized. For each nonzero boundary current extend it into its outside branch by multiplying a finite-energy unit current there by this boundary value. The boundary edges themselves contribute finite total energy. Prescribe the internal currents on the edges of $K$ so that the divergence is zero at each vertex there. This is possible and unique: removing an internal edge splits $K$ into two components, and conservation determines the current crossing this cut as the negative of the sum of the prescribed outward boundary currents on one side. The total boundary sum zero makes the choice independent of which side is used, with the corresponding orientation. Alternatively the same equations are solved recursively by eliminating leaves of the finite tree $K$. The internal energy is finite since there are finitely many edges with positive finite resistances. The boundary and branch extensions therefore form a global finite-energy divergence-free current with the desired boundary vector.

It follows that $\dim\operatorname{im}P_K=\max(p(K)-1,0)$. We justify passing to the full dimension carefully. On each $K$, restriction of a global flow to the internal edges is determined by its boundary currents, by the uniqueness just proved. For an exhausting sequence of finite balls $K_j$, let $P_{K_j}$ be these boundary projections. Their dimensions cannot exceed $\dim\mathcal F$. Conversely, suppose $\mathcal F$ has $d$ linearly independent currents. In their $d$-dimensional span, restrictions to the growing finite balls' internal edges are eventually injective: the nullspaces of these restrictions are decreasing subspaces with trivial intersection, since a current vanishing on every edge is zero; their finite dimensions must eventually stabilize, and then be zero. For such a ball, $P_{K_j}$ is injective on this span. Thus the supremum of the boundary projection dimensions is at least $d$. Applying this to each finite independent set of flows proves the stated dimension formula for finite and infinite dimension. This closes part 3 without assuming that all ends are electrically accessible, or that a single ray suffices when a branch has finite resistance.

## 5. Independence of the cell-energy eigenspace

Write an eigenvector as $(f,y)$, with $f\in\operatorname{Dom}B$ and $y\in\bigoplus_e\mathbb C^{m_e}$. The cell equation is
$$
       (D-\mu)y=-Xf.
$$
Taking its inner product with each $\psi_e$ gives $N_\tau^*f=0$. If $M=\infty$, then $f=0$ by part 1. The cell equations force $y=(a_e\psi_e)_e$ with $a\in\ell^2(E)$, and the base equation forces $N_\tau a=0$. This proves independence in the first case.

If $M<\infty$, a prospective eigenvector with nonzero base component can be scaled to have $f=g$. The compatibility equation implies that $(Xg)_e\in\psi_e^\perp$. Thus the general solution of the cell equation is
$$
        y_e=z_e+a_e\psi_e
$$
with the local particular solution $z_e$ defined in the theorem, orthogonal to $\psi_e$. Every such solution has $\|y_e\|^2=\|z_e\|^2+|a_e|^2$. In particular, if $L=\infty$, no such $y$ can be square summable for any choice of coefficients. Every eigenvector again has zero base component and precisely the eigenspace asserted in the theorem. The absence of a uniform lower bound on the cell spectral gaps is why this additional case cannot be omitted.

It remains to prove failure of independence when $M<\infty$ and $L<\infty$. Then $g\in\ell^2(V)$ and $z=(z_e)_e\in\bigoplus_e\mathbb C^{m_e}$, and $(D-\mu)z=-Xg$ as a Hilbert-space equality (both $D$ and $X$ are bounded). Set $b_*=\mu g-X^*z$. The scalar $\langle g,b_*\rangle$ is real because $\mu$ is real and
$$
 \langle Xg,z\rangle=-\langle(D-\mu)z,z\rangle\in\mathbb R.
$$
Therefore there exists a bounded self-adjoint base operator $B_*$ with $B_*g=b_*$. Explicitly take a unit vector $u=g/\|g\|$, write $b_*/\|g\|=\alpha u+w$ with $\alpha\in\mathbb R$, $w\perp u$, and define $B_*=\alpha|u\rangle\langle u|+|w\rangle\langle u|+|u\rangle\langle w|$. The eigen-equations now hold for $(g,z)$, since the cell equation holds and the base equation is $(B_*-\mu)g+X^*z=0$. So one bounded base operator has a cell-energy eigenvector with nonzero base.

In contrast, choose a real scalar $t$ with
$$
      (t-\mu)\|g\|^2+\langle g,X^*z\rangle\ne0.
$$
At most one value of $t$ is forbidden. For $B=tI$, the base equation of an eigenvector scaled to base $g$ would read
$$
       (t-\mu)g+X^*z+N_\tau a=0.
$$
Pairing with $g$ contradicts the choice of $t$, since $N_\tau^*g=0$. Thus for this constant base operator every eigenvector has zero base, proving that the eigenspaces are different. Part 4 follows. Finally, expanding the inverse on each finite cell's mutually orthogonal eigenspaces immediately gives the displayed inverse-series expression.

## 6. Checks against the source's radial case and a narrowing-gap example

Take the source's radial scalar cells $Q_e=[\mu]$, couplings $\alpha_{\rm in},\alpha_{\rm out}>0$, ratio $\theta=\alpha_{\rm out}/\alpha_{\rm in}$ and $q=k-1$. Then $m(v)=\theta^{-2|v|}$. Counting vertices at distance $d$ gives
$$
 M=1+\sum_{d\ge1}kq^{d-1}\theta^{-2d},
$$
which is finite exactly for $\theta^2>q$. In that case $L=0$ because every cell has dimension one, and part 4 yields non-independence, in agreement with Proposition 5.7. For an outward branch, its resistances are proportional at successive depths to $\theta^{2d}$, and the effective resistance at the root is a positive multiple of the geometric series $\sum_{d\ge0}(\theta^2/q)^d$ (equal currents on each level minimize the energy by symmetry). Therefore all directions of boundary edges of root balls have finite resistance exactly for $\theta^2<q$. In that case $p(K)$ for root balls is two when $k=2$, and grows without bound when $k\ge3$. For $\theta^2\ge q$ it is zero on all such balls. The dimension formula reproduces exactly the edge-kernel dimensions in Proposition 5.7, including the equality threshold.

The additional inverse-series obstruction in part 4 is not vacuous. Fix $\theta>\sqrt q$, and on an edge directed from a parent $v$ to a child $w$ give its two-vertex cell the matrix
$$
 Q_e=\varepsilon_e\begin{pmatrix}1&1\\1&1\end{pmatrix},
 \qquad \mu=0,\quad
 \psi_e=2^{-1/2}(1,-1).
$$
Use endpoint couplings $1$ at the parent and $\theta$ at the child. All matrices are irreducible uniformly bounded if $0<\varepsilon_e\le1$. Compatibility gives $g(v)=\theta^{-|v|}$ with no signs, so $M<\infty$. On each edge $(Xg)_e=\theta^{-|v|}(1,1)$ lies entirely in the eigenmode of energy $2\varepsilon_e$, and
$$
 \|z_e\|^2=\frac{\theta^{-2|v|}}{2\varepsilon_e^2}.
$$
If $\varepsilon_e=1$ for all edges, then $L<\infty$ and the eigenspace depends on $B$. But if $\varepsilon_e=\theta^{-|v|}$, then every summand is $1/2$ and $L=\infty$; the eigenspace is independent of $B$ despite the nonzero square-summable compatibility vector. These two decorations have identical endpoint mode weights and hence the same incidence map; it is the off-resonant cell energies that distinguish their persistence. No uniform cell spectral gap was among the source's hypotheses.

**Attribution and scope.** The closed-range theorem, weighted Cheeger/coarea argument and effective resistance of a tree are standard techniques; their detailed proofs above show how the weights are determined by the actual cell couplings and how each criterion applies. The finite-resistance direction count and the local inverse-series obstruction give explicit criteria that do not merely restate the original operator kernels. They resolve the four stated parts of Problem 6.1 under the source's uniform boundedness hypotheses in §5.1. Exact-title/statement web searches, the WRS paper and answer indexes, aiXiv/Hexagon, the current arXiv entry, and the project files were checked on 2026-12-27; no prior answer to this specific question was located. This is not a claim of guaranteed priority.
