# Exact APEP criterion for ℓ∞-sums via the c0-sum quotient (Question 8.4)

Source: Aliaga–García-Lirola–Guerrero-Viu–Raja–Rueda Zoca, [Almost preserved extreme points](https://arxiv.org/pdf/2510.21234#page=38), Question 8.4. The problem asks for necessary or sufficient conditions for APEPs in arbitrary infinite \(\ell_\infty\)-sums. We give a necessary-and-sufficient reduction to the coordinate APEPs and a single quotient APEP.

Let \(X=(\bigoplus_{i\in I}X_i)_\infty\), \(J=(\bigoplus_{i\in I}X_i)_{c_0}\) and \(Q=X/J\). Assume infinitely many nonzero summands, discarding zero spaces; hence \(Q\ne0\). Then for \(x=(x_i)\in B_X\),
\[
 \boxed{x\in\operatorname{ape}(B_X)
 \iff\left(x_i\in\operatorname{ape}(B_{X_i})\text{ for every }i\right)
       \text{ and } x+J\in\operatorname{ape}(B_Q).}
 \tag{1}
\]
If only finitely many summands are nonzero, the coordinate condition alone applies (the finite-sum case).

## 1. Dual decomposition

For \(F\in X^*\), let \(f_i\in X_i^*\) be its restrictions via the coordinate embeddings. Finite-support testing gives \(\sum_i\|f_i\|\le\|F\|\): for any finite set of coordinates, choose unit-ball vectors whose functional values are simultaneously arbitrarily close to their positive norms (using sign or phase). Their disjointly supported sum still has sup norm at most one. Therefore \(g(x)=\sum_i f_i(x_i)\) is a bounded functional with \(\|g\|=\sum_i\|f_i\|\), and \(h=F-g\) vanishes on every finitely supported vector, hence on their norm closure \(J\).

The decomposition has additive norm. The forward inequality is the triangle inequality. For its reverse, given \(\varepsilon>0\), choose a finite set \(F_0\) capturing all but \(\varepsilon\) of \(\sum_i\|f_i\|\); choose a vector \(u\) supported on \(F_0\), of norm at most one, with \(\operatorname{Re}g(u)\ge\sum_{i\in F_0}\|f_i\|-\varepsilon\). Choose \(v\in B_X\) with \(\operatorname{Re}h(v)>\|h\|-\varepsilon\); erase the \(F_0\) coordinates of \(v\) to obtain \(v'\) without changing \(h(v)\). Then \(u+v'\in B_X\), \(h(u)=0\), and \(|g(v')|\le\varepsilon\). It follows that
\[
 \|F\|\ge\operatorname{Re}F(u+v')\ge\|g\|+\|h\|-4\varepsilon.
\]
Letting \(\varepsilon\downarrow0\) proves the equality. Uniqueness follows by restriction to the coordinates. Thus isometrically
\[
 X^*=(\bigoplus_i X_i^*)_1\oplus_1 J^\perp
     =(\bigoplus_iX_i^*)_1\oplus_1 Q^* ,
\]
using the canonical isometry between \(J^\perp\) and \(Q^*\).

Dualizing gives the isometric decomposition
\[
 X^{**}=(\bigoplus_i X_i^{**})_\infty\oplus_\infty Q^{**}.
\]
Under it the original \(x\) corresponds to \(((x_i)_i,x+J)\) with the canonical bidual embeddings understood.

## 2. Transfer of extremes and weak* closures

On the product ball of the displayed bidual, the weak* topology is precisely the product of the coordinate weak* topologies and the quotient weak* topology. One direction follows from testing each summand separately. For the converse, a general predual tuple has absolutely summable coordinate norms, so finitely many coordinates give the desired control and all tails are uniformly small on the ball. The quotient is a single additional component.

The extreme points of a Cartesian product of convex balls are exactly those with every component extreme: a nonextreme component permits a midpoint perturbation in that component, and if all components are extreme every midpoint decomposition is trivial coordinatewise. Closure of a product of subsets in a product topology is the product of their closures, since basic neighborhoods constrain only finitely many components.

Now apply Theorem 3.9 of the source, which identifies \(\operatorname{ape}(B_Y)\) for every Banach space \(Y\) with the original-space points in the weak* closure of \(\operatorname{ext}(B_{Y^{**}})\). In the product described above, this closure is exactly the product of the individual weak* extreme closures, including the quotient factor. Restricting to the canonical embedded \(x\) proves (1).

The extra quotient condition is exactly the information not visible in the separate coordinates; it is necessary as well as sufficient. In particular all coordinate APEP conditions together with a preserved extreme quotient point imply the original point is APEP. This answers Question 8.4 by an exact criterion, without an explicit description of every possible quotient's APEP set. Independent mathematical checking completed; external review pending.
