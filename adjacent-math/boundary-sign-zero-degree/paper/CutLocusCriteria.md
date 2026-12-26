# Cut-locus criteria for the radial boundary alternative (Question 8, partial)

Source: Nguyen–Doan, [Degree theory and its applications](https://arxiv.org/pdf/2612.41146#page=64), Question 8 and Proposition 8.52. We retain the original all-minimizing-geodesic boundary condition. The criteria below cover genuine multiple-minimizer cut points, not merely normal balls. General critical cut loci are not resolved.

Let \(M\) be a complete finite-dimensional Riemannian manifold, \(C\subset M\) compact with \(o\in C\). For \(x\ne o\) write \(\Gamma(x)\) for the compact nonempty set of unit initial velocities of minimizing geodesics from \(x\) to \(o\). Let \(V\) be continuous on \(C\) and satisfy \(\langle V(x),w\rangle\ge0\) for every \(x\in\partial C\setminus\{o\}\), \(w\in\Gamma(x)\). Write \(T\) for the set of limits of \(\log_o(x_i)/|\log_o(x_i)|\) for \(x_i\in C\setminus\{o\}\), \(x_i\to o\), taken in a normal neighborhood. We prove that the original alternative
\[
 V^{-1}(0)\ne\varnothing\quad\text{or}\quad
 V(o)\ne0,\quad \langle V(o),u\rangle\le0\quad(u\in T)
\]
holds in each of the following cases.

## 1. A continuous minimizing logarithm

Suppose there exists a continuous selection \(\ell:C\to T_oM\) with \(\exp_o\ell(x)=x\), \(|\ell(x)|=d(o,x)\). This is automatic when each point has a unique minimizing geodesic (compactness of bounded sequences of initial vectors and uniqueness of every accumulation point). The selection is a homeomorphism onto the compact set \(D=\ell(C)\), by injectivity and compactness. Invariance of domain applied to both \(\ell|_{\operatorname{int}C}\) and \(\exp_o|_{\operatorname{int}D}\) matches interiors, hence boundaries. Parallel transport back along the selected radial geodesic yields a continuous vector field \(F:D\to T_oM\) which has the same zeros, and satisfies \(\langle F(z),z\rangle\le0\) on the boundary. The Euclidean compact-set alternative (source Theorem 8.3) applies. Since \(\ell\) agrees with the ordinary logarithm near \(o\), the alternative is the one above. This includes unique-minimizer conjugate cut points. No differential of the possibly singular exponential is used.

## 2. No distance-critical point other than the basepoint in C

Assume \(0\notin\operatorname{conv}\Gamma(x)\) for each \(x\in C\setminus\{o\}\), the usual noncriticality condition for distance from \(o\). Then the alternative holds and its nonzero exceptional values are exactly the nonzero vectors in the polar of \(T\).

**Inward comparison field.** In local orthonormal frames the graph of \(\Gamma\) is closed away from \(o\): take limits in \(\exp_x(d(x,o)w)=o\) and use continuity of distance. Compact unit spheres give upper semicontinuity. Strict separation at each noncritical point gives a vector with positive inner product with every member of \(\Gamma(x)\); extending it in a local frame preserves strict positivity near \(x\) by upper semicontinuity. A partition of unity on a neighborhood of \(C\setminus\{o\}\) patches these local choices into a field \(Y\) with strict positivity on \(C\setminus\{o\}\). Near \(o\) we instead use \(Y(\exp_o z)=-P_z z\), where \(P_z\) is radial parallel transport from \(T_oM\); this has strict positivity since the unique minimizing initial velocity toward \(o\) is \(-P_z z/|z|\). A cutoff convex combination patches the two, so \(Y(o)=0\), \(Y\ne0\) elsewhere on \(C\), and \(Y=-P_z z\) on a normal ball about \(o\).

**Index argument.** Suppose \(V\) is nowhere zero and \(\langle V(o),u\rangle>0\) for some \(u\in T\). Choose a sequence \(\exp_o a_k\in C\setminus\{o\}\) approaching \(o\) in direction \(u\). Eventually these are interior points: a boundary subsequence would contradict the original boundary sign condition in the normal ball after division by \(|a_k|\) and passage to the limit. Fix a cutoff \(\chi\), supported inside the ball where \(Y=-P_z z\), identically 1 on a smaller ball. Define \(Y_k=Y+\chi P_z a_k\). It has precisely one zero on \(C\), at \(\exp_o a_k\) for all sufficiently large \(k\): inside the support its zeros require \(z=\chi(z)a_k\), hence \(|z|\le|a_k|\) and \(\chi=1\); outside the support there are no zeros. The zero lies in the interior and has index \((-1)^n\) in dimension \(n\).

For the straight homotopy \(H_t=tV+(1-t)Y_k\) there cannot be a boundary zero outside the support, using the strict inward sign of \(Y\) and the weak sign of \(V\) there. At the endpoints \(t=0,1\) there are none either. Inside the normal ball, a boundary zero at \(0<t<1\) implies
\[
 tP_z^{-1}V(\exp_o z)=(1-t)(z-\chi(z)a_k),
 \qquad |z|^2\le\chi(z)\langle z,a_k\rangle.
\]
The inequality uses the boundary sign (and is automatic at \(z=0\)). Consequently \(|z|\le\chi|a_k|\) and
\[
 \langle P_z^{-1}V(\exp_o z),a_k\rangle
 =\frac{1-t}{t}(\langle z,a_k\rangle-\chi|a_k|^2)\le0.
\]
If there were boundary zeros for infinitely many \(k\), then \(z\to0\), and dividing by \(|a_k|\) would give \(\langle V(o),u\rangle\le0\), a contradiction. For some sufficiently large \(k\) the homotopy is thus zero-free on the boundary. Its zero set is compact in \(\operatorname{int} C\times[0,1]\), so the usual vector-field index homotopy invariance applies on a relatively compact open interior neighborhood containing all its zeros. Equivalently, enclose the compact projected zero set in a smooth relatively compact domain of \(\operatorname{int} C\) using a regular level of a bump function. The total index at the \(V\) end is 0, while at the \(Y_k\) end it is \((-1)^n\), impossible. This argument does not require orientability or regularity of the boundary.

**Sharpness.** For any nonzero \(v\) with \(\langle v,u\rangle\le0\) for all \(u\in T\), set, for small \(r>0\),
\[
 \omega(r)=\sup_{x\in C,\ 0<|z|\le r}
 \left(\frac{\langle v,z\rangle}{|v||z|}\right)_+ ,
 \qquad \rho(r)=r+\frac1r\int_r^{2r}\omega(s)\,ds .
\]
Here \(z=\log_o x\), the empty supremum is 0. Compactness of the unit sphere gives \(\omega(r)\to0\), and \(\rho\) is continuous for \(r>0\), tends to 0, and is at least \(r+\omega(r)\). The near-origin field
\[
 F(\exp_o z)=P_z(v-|v|\rho(|z|)z/|z|),\qquad F(o)=v
\]
is continuous. On \(C\) for sufficiently small nonzero \(z\) its scalar product in the radial frame with \(z\) is at most \(-|v||z|^2<0\). It is therefore strictly inward for the minimizing direction and nonvanishing. Patch it to \(Y\) by a cutoff in this neighborhood. Away from \(o\) each field has strict inward sign wherever the weights are nonzero, so their convex combination cannot vanish. At \(o\) the field has value \(v\). Thus every permissible nonzero exceptional value is attained.

**A genuine multi-minimizer example.** In \(M=(\mathbb R/\mathbb Z)\times\mathbb R\) with the flat product metric, \(o=(0,0)\), let \(C=\{(s,y):0\le s\le3/5,\ |y-s|\le1/10\}\). At cut points with \(s=1/2\), \(y\in[.4,.6]\), the two unit minimizing directions are proportional to \((\pm1/2,-y)\), whose convex hull excludes zero; at other nonbase points the direction is unique. But the two one-sided minimizing logarithm limits at such a cut point have different first coordinate, so there is no continuous minimizing logarithm on \(C\). Criterion 2 is genuinely beyond criterion 1.

The remaining general case, including distance-critical cut points in \(C\), is open here; these sufficient criteria are not claimed necessary. The distance-regularity condition is classical (Grove–Shiohama); the proof above supplies its application to the specified boundary alternative, including its sharp attainable exception set and wild compact sets. Independent mathematical check completed; external review and formalization pending.
