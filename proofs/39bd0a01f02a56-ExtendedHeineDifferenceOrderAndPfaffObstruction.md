# Extended Heine: explicit six-order annihilator, generic sharpness and a Pfaff obstruction

Source: S. Ahmad Ali, [An Extended Heine Function](https://arxiv.org/html/2612.34270v1#S5), Section 5, first and second questions. These are partial answers: a uniform explicit upper bound and an exact generic order (together with one resonance), and an obstruction to a natural meaning of Pfaff shape.

## Explicit argument equation

Fix p>0, a_H>0, 0<b<c, y=c−b, q∈(0,1). Let A=q^{a_H}, B=q^b, Y=q^y, e=(1−q)p. Write the series Φ(z)=Σ_{n≥0}τ_n z^n, τ_n=A_n β_n, with A_n=(A;q)_n/(q;q)_n and β_n the normalized extended beta at b+n and y. Our [minimal argument order note](MinimalArgumentDifferenceOrder.md) supplies the explicit c_j(X), j=0,1,2,3, an annihilator in the backward argument shift. Here its parameter a is e. Put
\[
 P_j(u)=c_j(Bu)\prod_{i=0}^{j-1}(1-Au/q^{i+1})
                    \prod_{i=j}^{2}(1-u/q^i),\quad j=0,1,2,3,
\]
with empty-product convention. Then the following homogeneous equation holds:
\[
 \boxed{\ \sum_{j=0}^3 z^j P_j(q^j\sigma)\Phi(z)=0,\qquad
 (\sigma\Phi)(z)=\Phi(qz).\ }                                    \tag{1}
\]
Indeed β satisfies Σ_j c_j(Bq^n)β_{n-j}=0. Dividing by A_{n-j} and multiplying by A_n uses
\[
 A_n/A_{n-j}=\prod_{i=0}^{j-1}\frac{1-Aq^n/q^{i+1}}{1-q^n/q^i},
\]
and clearing the three denominators gives Σ_j P_j(q^n)τ_{n-j}=0 for n≥3. Extend τ_n=0 at negative integers. At n=0,1,2 the same relation holds since each j≤n contains the zero factor with i=n and terms j>n use negative τ. Comparing z-coefficients gives (1) exactly, without an inhomogeneous polynomial. The degrees of P₀,P₁,P₂,P₃ are respectively 5,6,5,3, with nonzero leading coefficients; thus this has order six in σ.

## Sharpness for a generic parameter set

Assume the beta sequence's argument order is three, equivalently neither e²=q^k nor Y/e=q^{-k} for integers k≥0, by the previous note. Then the least order of the rational-coefficient backward recurrence of β_n in u=q^n is three, even if only required for sufficiently large n. This follows because the normalized beta is an entire function of X; after clearing denominators, any alleged lower-order recurrence gives an analytic identity evaluated at X=Bq^n tending to zero, hence holds identically by the identity theorem. Twisting by the nonzero A_n preserves rational-coefficient recurrence order, since the ratios above are rational in u. Hence
    R=Σ_{j=0}^3 P_j(u)T^j,   Tτ_n=τ_{n-1}
is minimal over the skew polynomial field (Tu=(u/q)T), and every annihilator for all sufficiently large n is its left multiple by right division with remainder.

Suppose furthermore
\[
 A\notin q^{\mathbb Z},\qquad Ae/B\notin q^{\mathbb Z},\qquad
 A/(YB)\notin q^{\mathbb Z}.                                     \tag{2}
\]
Then the nonzero roots of P₀, namely eq/B,q/(YB),1,q,q², have no common multiplicative q-orbits with the roots of P₃, q/A,q²/A,q³/A.

If a polynomial-coefficient recurrence W=UR is such a left multiple with U rational-coefficient, U must have polynomial coefficients. Otherwise choose a finite pole t of maximal pole order among U's finitely many coefficients at t, and the least and greatest shift indices i_low,i_high attaining that order. In the product W the principal pole part at the least possible shift index is only contributed by U_{i_low}P₀(q^{-i_low}u); at the greatest index it is only contributed by U_{i_high}P₃(q^{-i_high}u). Polynomiality forces P₀(q^{-i_low}t)=P₃(q^{-i_high}t)=0. At t=0 this is impossible since both have nonzero constant terms, and for nonzero t it contradicts (2). Thus U has no finite pole.

For polynomial U the maximum u-degree of UR is exactly 6+max_i deg U_i. Indeed its top u-degree coefficient in shift-polynomial form is the product of the two leading u-parts, with the nonzero q-power scalings coming from moving u past T. It cannot vanish: the largest shift index among those leading parts in each factor gives a unique nonzero product term at their sum. Hence every nonzero polynomial recurrence has u-degree at least six. Any polynomial-z-coefficient annihilator of Φ of order r in σ converts by comparing z-coefficients to a polynomial-u-coefficient recurrence of u-degree at most r, valid for all n≥0 with the negative-index convention. It is nonzero because the polynomial coefficient of each shift index in the recurrence corresponds exactly to the coefficient of the respective monomial z^j in the original operator. Therefore r≥6, matching (1). This proves generic exact minimal order six under the explicitly stated conditions.

## A resonance with exact order four

When a_H=1, A=q and A_n=1, so τ=β. Assume again that the beta order is three. Use the unpadded recurrence L=Σ c_j(Bu)T^j of u-degree three. Its first coefficient is nonzero at zero and its last coefficient is the nonzero constant eq⁵. The same principal-part argument shows any rational-coefficient left quotient producing polynomial coefficients must be polynomial. Therefore an order at most three annihilator of the series would give a recurrence U L with U a nonzero constant-coefficient shift polynomial, since deg_u(UL)=3+deg_u(U).

But on the sequence truncated to zero for n<0, Lβ is supported only at n=0,1,2, and not identically zero: at n=2 its value is −c₃(Bq²)β_{−1}≠0 by comparison with the integral-defined recurrence before truncation, since β_{−1}>0 for p>0 even if b−1≤0. Acting on this nonzero finite-support sequence with a nonzero constant-coefficient backward shift polynomial cannot yield zero, since this action corresponds to multiplication of polynomials in z. Thus order ≥4.

Conversely the order-three z-operator obtained by transforming L acts on Φ to give exactly a nonzero polynomial W(z) of degree ≤2. The first-order operator W(z)σ−W(qz) annihilates W, so its composition with that transformed L gives an order-four homogeneous annihilator. Thus order exactly four in this resonance when the beta order is three. Other resonant cases remain open.

## Obstruction to a natural Pfaff-shaped transformation

Suppose the transformed positive-parameter extended Heine series has numerator parameter 0<a'_H<1 and admissible other parameters. Then every q^{-m}, m≥0, is a genuine simple pole of that function, not merely a possible pole. In the source residue formula (3.4), all summands for k≤m are negative: (q^{a'_H+k-m};q)_∞ has precisely m−k negative factors (none zero), cancelling the sign (-1)^{m-k} in the denominator, while all other factors and the weights are positive and there is an overall minus sign.

The substitution z↦z/(z−1) pulls back these poles for m≥1 to z=1/(1−q^m), which accumulate at 1. No nonidentically-zero prefactor meromorphic on a neighborhood of 1 can cancel infinitely many such poles accumulating there, since its zeros would accumulate in that neighborhood. However the original positive-parameter extended Heine function is meromorphic near 1 with only a single simple pole there. Hence an identity of this Pfaff shape with such transformed parameters and a conventional meromorphic prefactor near 1 is impossible. This does not rule out every conceivable prefactor with an essential singularity or every distinct parameter transformation, and does not settle Heine's second transformation.

Status: explicit uniform bound and generic sharpness, one complete resonance, and a precise transformation obstruction. The all-parameter minimal-order classification and all conceivable transformations are not claimed.
