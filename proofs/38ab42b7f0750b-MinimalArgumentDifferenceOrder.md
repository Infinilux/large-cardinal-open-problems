# Minimal q-difference order in the first argument of the extended beta function

Source: S. Ahmad Ali, [A symmetric q-extended beta function and its gamma companion](https://arxiv.org/html/2612.28506v2#S5), the minimal-order question for (3.23). The separate extension-parameter order was determined in [MinimalExtensionDifferenceOrder.md](MinimalExtensionDifferenceOrder.md).

Fix q∈(0,1), p>0, y∈R. Set a=(1−q)p>0, Y=q^y>0 and X=q^x. Consider F(X)=B_q(x,y;p)/c_q, as a function of positive X. The source's positive coefficient expansion (3.6) makes F entire in X, real positive and strictly increasing for X>0. The shift T is (Tf)(X)=f(X/q), and its inverse gives the source's x→x+1 direction. Work over the rational-function field in X, with the corresponding skew polynomial ring (T c(X)=c(X/q)T). Minimal order is unchanged by reversing shifts and clearing denominators.

**Theorem.** The minimal order is exactly two if a²=q^n or Y/a=q^{-n} for some integer n≥0 (either condition is sufficient). In all other cases it is exactly three. There is no order-one or order-zero annihilator.

## Moment system and explicit scalar annihilator

Use m_k of equation (3.16), so F=m₀. The shift in the weight gives Tm_k=m_k+X m_{k−1}. Therefore
\[
 m_{-1}=X^{-1}(T-1)F,\qquad
 m_{-2}=X^{-2}(qT-1)(T-1)F.
\]
Equation (3.18) at k=−1 yields
\[
 a m_1=a q^2 m_{-2}+[q(1+aY)-X]m_{-1}+[Y-1-aX]F.
\]
The three moments m_{-1},m₀,m₁ thus lie in the span of F,TF,T²F, and their span is T-stable by the shift identity and (3.18). Conversely those first three iterates lie in the moment span, so their span is the same and the minimal order is the dimension of this span. Indeed any relation at an earlier order expresses subsequent iterates by shifting, while dimension bounds the first dependent iterate.

Substitute the two negative moment formulas and this formula for m₁ into (T−1)m₁=XF. Multiplying by aX² and collecting coefficients gives the annihilator \(\mathcal{L}=\sum_{j=0}^3 c_j(X)T^j\), with
\[
\begin{split}
c_3&=a q^5,\\
c_2&=-a q^3(q^2+q+1)+q^2(1+aY)X-X^2,\\
c_1&=a q^2(q^2+q+1)-q(q+1)(1+aY)X+(Y+1)X^2-aX^3/q,\\
c_0&=-(X-aq)(YX-q).
\end{split}                                                     \tag{1}
\]
The moment identities above verify the scalar relation directly, and in particular give the universal upper bound three.

## A rational-ratio valuation lemma

Suppose a nonzero rational R is a solution of
\[
 \sum_{j=0}^3 d_j(X)\prod_{i=0}^{j-1}R(X/q^i)=0,
\]
where d_j are polynomials, d₀ a nonzero constant, and d₃ nonzero. Let ξ be a nonzero complex number and on its q-orbit put n_i=ord_{\xi q^i}R, S_i=Σ_{k≤i}n_k, with finite support of the n_i. Comparing orders of the summands at X=ξq^i shows that the maximum of
    S_{i-j}−ord_{\xi q^i}d_j,  j=0,1,2,3
must be attained at least twice (zero polynomial coefficients can simply be omitted). Since d₀ is constant, S_i≤M_{i-1}, where M_i=max(S_i,S_{i-1},S_{i-2}). Hence M_i is nonincreasing from zero. If it drops, necessarily S_{i-3}=M_{i-1}; avoiding a unique maximum at the last index implies
    M_{i-1}−M_i ≤ ord_{\xi q^i}d₃.
Thus the total order e=Σ_i n_i on this orbit is nonpositive, and only orbits of roots of d₃ can have negative total order, bounded in magnitude by their multiplicities. This argument applies just as well to the inverse shift, replacing q by q^{-1}.

We also need a more precise divisor description when R is finite and nonzero at zero. At each drop of size d in M_i use a denominator factor (1−X/(ξq^{i-2}))^d. On this orbit the cumulative denominator order through index k is M_{k+2}; by definition S_k≤M_{k+2}, so b_k=M_{k+2}−S_k is a finitely supported sequence of nonnegative integers. Insert b_k copies of ξq^k as roots of a polynomial P normalized by P(0)=1. For the product over all orbits, the rational functions
\[
 R(X)=R(0)\frac{P(X/q)}{P(X)}
   \prod_{\text{drops at roots } \xi q^i}
   (1-X/(\xi q^{i-2}))^{-d}
                                                                  \tag{2}
\]
have exactly the same divisor, since the polynomial quotient contributes b_{k-1}−b_k and the denominators supply the remaining drop; equality follows from normalization at zero. Each root of d₃ contributes at most its multiplicity, shifted by q^{-2}. This uses only complex factorization of rational functions, and so is valid also for real rational functions.

## Order one is impossible

If F has order one, R(X)=F(X/q)/F(X) is rational. It is >1 at every positive X and has no zero or pole there. In (1) the degrees of c₀,c₁,c₂,c₃ are 2,3,2,0; inserting R(X)~C X^m at infinity forces a tie between the largest degrees 2,3+m,2+2m,3m. Hence m∈{−1,1,2}. The first value contradicts R>1, and for m=1 the two leading terms give C=−a, also impossible. For m=2 they give C=1/(aq), positive.

Now reverse the shift by multiplying \(\mathcal L\) on the left by T^{-3}. The four coefficients for U=T^{-1} are c_{3-j}(q³X), with first coefficient a q^5 constant and last coefficient having its two roots at a q^{-2},q^{-2}/Y, both positive. The reverse ratio F(qX)/F(X)=1/R(qX) has degree −2 at infinity, positive and finite nonzero at all positive X, and finite nonzero at zero since F(0)>0. By the valuation lemma for the inverse shift, its negative total degree must be supplied by the two positive-root orbits. But on either positive orbit all divisors are zero, contradiction. Thus order one is impossible. Order zero is excluded by F>0.

## Necessary conditions for order two

If the minimal order is two, right division of \(\mathcal L\) by a minimal annihilator in the skew polynomial ring yields no remainder (a lower-order remainder would annihilate F). Thus \(\mathcal L\) has a left factor of order one. Take the formal Ore adjoint T↦T^{-1} (fixing coefficients and reversing multiplication), and multiply by T³ on the left. Its coefficients are
    d_j(X)=c_{3-j}(q^{-j}X).
The adjoint of the original left factor is of degree one in T^{-1}; multiply it by T on the left and absorb the inverse shift into the remaining left factor. The resulting polynomial operator has a right factor of degree one (over the skew field, shifts are invertible). Equivalently there is a nonzero rational ratio R with
\[
\sum_{j=0}^3d_j(X)\prod_{i=0}^{j-1}R(X/q^i)=0.
\]
Neither endpoint of the factor vanishes identically since (1) has nonzero highest and lowest coefficients. Evaluating orders at zero, where all d_j have nonzero constants, forces R finite and nonzero at zero: if it has a zero or pole, the first or last term alone has the least order. Its constant must be one of the roots 1,q,q² of the indicial cubic; write R(0)=q^r, r=0,1,2.

The leading powers of d_j are
    d₀=aq⁵,  d₁~−X²/q²,  d₂~−aX³/q⁷,  d₃~−YX²/q⁶ .
The Newton comparison of degrees 0,2+m,3+2m,2+3m restricts m=deg R to −2,−1,1. The valuation lemma excludes positive degree because R has order zero at zero and each nonzero orbit has nonpositive total order. The two roots of d₃ are a q⁴ and q⁴/Y. The normalized denominator factors in (2) therefore sit at a q² or q²/Y, counting multiplicities if the roots coincide. If deg P=d≥0, the leading coefficient C of R at infinity must be
\[
 C=\begin{cases}
 (a/Y)q^{r+4-d}, & m=-2,\\
 -a q^{r+2-d}\ \text{or}\ -q^{r+2-d}/Y,&m=-1.
 \end{cases}
\]
On the other hand when m=−2, balancing the first and second leading terms gives C=a q⁷; when m=−1, balancing the second and third gives C=−q⁴/a. Equating coefficients shows that order two requires at least one of
\[
 y\in\mathbb Z_{\le-1},\qquad
 a^2=q^n\ (n\ge0\text{ integer}),\qquad
 Y/a=q^{-n}\ (n\ge0\text{ integer}).                              \tag{3}
\]

## Two genuine exceptional families

Write Φ(t)=w_{x,y}(t)K(at)K(aq/t), with K(u)=1/(-u;q)_∞. Its shift in t obeys
\[
\Phi(qt)/\Phi(t)=
\frac{t(t+X)(1+at)}{(1+Yt)(t+a)}.
\]
All moments of this integrand exist since p>0.

If Y=a, cancel 1+at and change variables t↦qt in the shift relation. Integration yields
\[
 q^{-k}(m_k+aq\,m_{k-1})=m_{k+1}+Xm_k,\qquad k\in\mathbb Z .
\]
Since both outer coefficients are nonzero, every moment is in the span of two adjacent moments, and T preserves that span by the weight shift. If Y=a q^{-n}, n≥0, multiply the Y=a integrand by the polynomial \(\prod_{j=1}^n(1+a q^{-j}t)\) to recover the desired weight. Its coefficients are independent of X, so the corresponding F is also in that two-dimensional T-stable span. Hence order ≤2 and therefore exactly two.

If a²=q^n, n≥0, use the positive polynomial
\[
 P_a(t)=\prod_{j=0}^{n-1}(1+q^j t/a),\qquad\Psi(t)=\Phi(t)/P_a(t).
\]
Its ratio under qt is (1+at)/(1+t/a). Consequently
\[
 (1+Yt)\Psi(qt)=a^{-1}t(t+X)\Psi(t).
\]
Writing u_k for the moments of Ψ gives
\[
 q^{-k}(u_k+(Y/q)u_{k+1})=a^{-1}(u_{k+2}+Xu_{k+1}).
\]
Again all moments lie in the span of two adjacent ones (outer coefficients nonzero); the x shift obeys T u_k=u_k+X u_{k-1} since P_a is independent of X. The original F is a finite linear combination of these moments by Φ=P_aΨ. Thus it lies in a two-dimensional stable span and has order exactly two.

## Eliminating the remaining apparent negative-integer exception

Suppose y=−n<0 and neither actual exceptional family occurs. Apply the first-argument shift moment matrix in the paper, equation (3.13), with x,y interchanged and use the moment symmetry m_k(x,y)=q^k m_{-k}(y,x). Its determinant, up to the invertible moment permutation and scaling, is (XY−1)(Y−a)/a. For detail, the x-shift matrix with X in the source's orientation expressing the current moment vector by that at x+1 is
\[
 \begin{pmatrix}
 1+X(X-1-aY)/a & X(1+aqX-Y)/(aq) & X/q\\
 qX & 1 & 0\\
 0 & qX & 1
 \end{pmatrix},
\]
whose determinant is (XY−1)(X−a)/a. Exchanging parameters gives the determinant quoted above. This is not identically zero as a rational function of X provided Y≠a. In that case the two moment spans at successive y values are identical and thus have the same dimension.

Raise y to zero one integer at a time. If the successive value Yq^j ever equals a, then Y/a=q^{-j}, contrary to the assumed exclusion. Thus the moment dimension is unchanged through y=0. At y=0 the necessary condition (3) excludes order two unless a²=q^n or 1/a=q^{-n}, n≥0. The last condition means a=q^n and is contained in the first. Both exceptions were excluded, so at y=0 the order is three; therefore it was also three at the original negative integer. This completes all cases.

Status: complete first-argument order classification over rational-function coefficients. The original paper's two minimal-order questions in p and x are now both addressed. External review and priority remain pending.
