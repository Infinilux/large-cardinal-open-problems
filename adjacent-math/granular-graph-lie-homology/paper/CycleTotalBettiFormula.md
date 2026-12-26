# Total homology of cyclic graph Lie algebras

Source and setup: Hanlon–Moon–Park, [arXiv:2612.37901](https://arxiv.org/abs/2612.37901). After proving [every cycle granular](CyclesAreGranular.md), their Euler-characteristic approach yields a closed form for the total Betti number on cycles.

**Theorem.** For n≥3, let L_n be the Lucas number, L_0=2,L_1=1,L_n=L_{n-1}+L_{n-2}. Then
\[
 \dim_{\mathbb C} H_*(L_{C_n})=2^n L_n+\frac{2^n-4(-1)^n}{3}.
\]
The first values for n=3,4,5 are 36,116,364.

The alternating Euler characteristic of a fixed weight μ equals a sum over its admissible edge strings. With edge-bit grading as before, the rank of a term is |μ|−Σ e_i. Define 2×2 transfer matrices with rows x∈{0,1} (previous bit) and columns y∈{0,1} (next bit) by
    A_j[x,y]=(−1)^{j+x} if j−x−y∈{0,1}, otherwise 0.
The trace of the product A_{μ₁}…A_{μ_n} is exactly the Euler characteristic: the cyclic trace enforces equality of endpoint edge bits, and the sign is (−1)^{|μ|+Σ e_i}. Therefore by granularity the total homology dimension is the sum of absolute traces over all weight words of length n on {0,1,2,3}.

Explicitly
\[
 A_0=\mathrm{diag}(1,0),\quad A_3=\mathrm{diag}(0,1),\quad
 A_1=A=\begin{pmatrix}-1&-1\\1&0\end{pmatrix},\quad A_2=A^{-1}=A^2,
 \qquad A^3=I.
\]
All words over {1,2} give trace 2 if their exponent sum modulo 3 is zero, and −1 otherwise. The number N₀ of such length-n words with exponent zero is (2^n+2(-1)^n)/3 by the three-character roots-of-unity filter; each of the other two residues has equal count. Their contribution is \(2^n+N_0=(4\cdot2^n+2(-1)^n)/3\).

For the other words let r≥1 be the number of projection symbols A₀ or A₃. Mark one of the r projections in a cyclic word; fixing its position and then reading successive projections and the intervening strings of powers A or A^{-1} enumerates all such marked words. Between consecutive projections the trace factorizes into the corresponding entries of the intervening matrix powers, including the last block back to the marked projection. Hence its absolute value factors into the absolute values of those entries, independently block by block.

Define the matrix power series B(t)=Σ_{l≥0} B_l t^l where B_l is the sum of entrywise absolute values of A^{ε₁+…+ε_l} over ε_i∈{−1,1}. If N₀(l)=(2^l+2(-1)^l)/3 and N₁(l)=N₂(l)=(2^l−(-1)^l)/3, then B_l=(N₀(l)+N₁(l))I+2N₁(l)S, where S is the coordinate-swap matrix. Thus the absolute-trace contribution of words with r projections is
\[
 \frac{n}{r}[t^{n-r}]\operatorname{tr}(B(t)^r).
\]
Here n chooses the marked position and division by r forgets the mark; the matrix trace sums all cyclic choices of projection indices and intermediate blocks. This counts labeled weight words, not cyclic equivalence classes.

The two eigenvalues of B(t) on the fixed sum and difference coordinate lines are
\[
 b_+(t)=\frac{1+2t}{(1-2t)(1+t)},\qquad
 b_-(t)=\frac1{1+t}.
\]
Summing the above contribution for r≥1 gives
\[
\begin{split}
 n[t^n](-\log(1-tb_+)-\log(1-tb_-))
 &=n[t^n]\log\frac{(1-2t)(1+t)^2}{1-2t-4t^2}\\
 &=(1+\sqrt5)^n+(1-\sqrt5)^n-2^n-2(-1)^n.
\end{split}
\]
These are formal power-series identities; the logarithmic coefficients follow by factoring the denominator as (1−(1+√5)t)(1−(1−√5)t). Adding the {1,2}-only contribution found above and using \( (1+\sqrt5)^n+(1-\sqrt5)^n=2^n L_n\) proves the closed form.

Status: complete supplemental formula, based on the separately established cycle granularity; it is not an additional explicitly numbered open problem of the source.
