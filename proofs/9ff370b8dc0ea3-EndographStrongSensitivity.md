# Strong sensitivity in the endograph metric

**Answer to Problem 6.1(a): affirmative.** The result holds for an arbitrary metric space, without compactness or completeness assumptions.

Source: I. Alvarez and A. López-Martínez, *Li-Yorke chaos on fuzzy dynamical systems*, [arXiv:2510.20240, Problem 6.1(a)](https://arxiv.org/pdf/2510.20240#page=33). We use the paper's normal upper-semicontinuous fuzzy sets with compact support, its Zadeh extension and the max-product metric on \(X\times[0,1]\).

Let \((X,f)\) have strong sensitivity constant \(\eta>0\). Write \(F=\widehat f\), and \(E(u)=\{(x,t): 0\le t\le u(x)\}\). Fix an arbitrary \(u\in\mathcal F(X)\) and radius \(\delta>0\).

Finite-support normal fuzzy sets are dense in \(d_E\). Indeed the sendograph of \(u\) is compact (closed inside the product of its compact support and \([0,1]\)). Select a finite \(\delta/4\)-net of it, omitting zero-height net points if desired, and include one point \((x_1,1)\) of height one. Give every chosen base point the maximum of its selected heights, and all other points value zero. This defines a normal upper-semicontinuous finite-support fuzzy set \(w\); its endograph is contained in \(E(u)\) and approximates it within \(\delta/4\), because a discarded zero-height point is still in every endograph. Write its positive support as \(x_1,\dots,x_m\), with grades \(a_i>0\), \(a_1=1\).

Strong sensitivity implies that for each \(i\) there is \(N_i\) so that for every \(n\ge N_i\) one can find \(z_i\) with \(d(x_i,z_i)<\delta/4\) and \(d(f^n x_i,f^n z_i)>\eta\). Fix \(n\ge\max_i N_i\) and put \(p=f^n x_1\). The triangle inequality shows that for each \(i\) at least one of \(f^n x_i,f^n z_i\) has distance greater than \(\eta/2\) from \(p\). Choose \(y_i\) to be that corresponding input, with \(d(x_i,y_i)<\delta/4\). Define \(v_n\) to have the grades \(a_i\) at \(y_i\), taking the maximum where points coincide, and zero elsewhere.

Both \(w\) and \(v_n\) lie in the \(\delta\)-ball about \(u\): moving each vertical segment from base \(x_i\) to \(y_i\) at unchanged height gives \(d_E(w,v_n)\le\delta/4\). On iteration, a finite-support fuzzy set retains the assigned grades at the iterated base points, again taking maxima at collisions. Thus \((p,1)\in E(F^n w)\), whereas every positive-height point of \(E(F^n v_n)\) has base at distance \(>\eta/2\) from \(p\). Every zero-height point has product distance at least \(1\) from \((p,1)\). It follows that
\[
d_E(F^n w,F^n v_n)\ge s:=\min(1,\eta/2)>0.
\]
By the triangle inequality at least one of \(w,v_n\) has iterated \(d_E\)-distance at least \(s/2\) from \(F^n u\). This is valid for every \(n\ge\max_i N_i\), and both possible choices remain within \(\delta\) of \(u\). Thus \(s/4\) is a strong sensitivity constant in the endograph metric. This gives the affirmative answer to (a); together with the paper's Theorem 4.2 it completes the equivalence for strong sensitivity across all four fuzzy metrics and the original and hyperspace dynamics.

Parts (b) and (c) are separate and are not asserted here. Paper proof, not yet externally refereed or Lean-formalized.
