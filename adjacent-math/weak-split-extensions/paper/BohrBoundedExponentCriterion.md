# Weak splitting of Bohr direct sums with bounded-exponent quotients

**Status:** complete answer for a subclass of Q5.24 and a general necessary obstruction; not a full answer for arbitrary Abelian groups. Source question: Ferrer–Hernández-Muñoz–Hernández-Paricio, arXiv:2606.08069v1, Q5.24, https://arxiv.org/pdf/2606.08069#page=27.

Let E_i=(B_i→X_i→^{p_i}A_i) be algebraic Abelian-group extensions, and denote their direct-sum quotient by p:X=⊕X_i→A=⊕A_i. All groups are equipped with their Bohr topologies.

## Theorem

If all A_i have exponent dividing one fixed integer N, then p admits a continuous pointed Bohr section if and only if both:

1. every p_i admits a continuous pointed Bohr section;
2. all but finitely many p_i admit algebraic homomorphic sections.

There is no bounded exponent requirement on X_i or B_i. More generally, for arbitrary quotient groups, the existence of a global section implies that for every fixed m>1 there are only finitely many i having an element y_i∈A_i of order m without an m-torsion lift to X_i.

## 1. Standard background

We use the Straightening Theorem, de Leo–Dikranjan, *Straightening Theorem for bounded Abelian groups*, Topology and its Applications 155 (2008), 2158–2176, Theorem 1.10, DOI https://doi.org/10.1016/j.topol.2007.07.010. In the form needed here: for any integer m>1 and bounded Abelian group J, a pointed continuous map (⊕_ω Z/mZ)^#→J^# sends the sums of m distinct basis elements from some infinite subset of the canonical basis into J[m]={x:mx=0}. This holds for composite m as well as prime m. It is the order consequence of agreement with a homomorphism on the indicated m-element subsets.

We also use the standard facts that every algebraic homomorphism of Abelian groups is Bohr-continuous, that a subgroup's induced Bohr topology is its intrinsic Bohr topology (characters extend into the divisible circle group), and that the Bohr topology of a finite direct sum is the product of the factor Bohr topologies.

## 2. General obstruction at a fixed torsion order

Suppose a continuous pointed section s exists and some m>1 has infinitely many bad indices i: choose y_i∈A_i of exact order m with y_i∉p_i(X_i[m]). Restrict to countably many such indices K. Define

    C_i=<y_i>,   Y_i=p_i^{-1}(C_i),   J_i=Y_i/mB_i.

The quotient map J_i→C_i is well defined. The group J_i has exponent dividing m²: for x∈Y_i, mx lies in B_i, hence m²x∈mB_i. Crucially y_i still has no m-torsion lift in J_i. If x+mB_i maps to y_i and has m times its class zero, then mx=mb for some b∈B_i, so x−b is an m-torsion lift of y_i in X_i, a contradiction.

Let C=⊕_{i∈K} C_i≅⊕_ω Z/mZ. Restrict s to C^#, project the value onto just the K coordinates, and quotient each resulting Y_i coordinate by mB_i. The intermediate map lands in ⊕Y_i because its images under p_i are in C_i. All restriction, inclusion, projection and quotient steps are continuous by the background facts, so this defines a continuous pointed map

    f : C^# → (⊕_{i∈K} J_i)^#

and its composition with ⊕(J_i→C_i) is the identity of C. The target is bounded of exponent dividing m². By the Straightening Theorem, for some infinite S⊆K, for every subset F⊆S of size m, the element f(∑_{i∈F} y_i) belongs to (⊕J_i)[m]. Its projection to each i∈F would then be an m-torsion lift of y_i in J_i. This is impossible. This proves the asserted general necessary condition.

Equivalently, for each fixed positive integer m, only finitely many coordinates can violate m-purity, i.e. have B_i∩mX_i≠mB_i. Indeed a witness mx∈B_i\mB_i determines y=p_i(x) killed by m with no m-torsion lift (a lift would differ by a member of B_i and contradict the witness). Its exact order r divides m, is >1, and no r-torsion lift exists either. Infinitely many violations of m-purity would give infinitely many bad coordinates of the same exact order r by finite pigeonhole. Conversely the same obstruction at a fixed exact order m yields a failure of m-purity by choosing any lift. This necessary condition is purely algebraic; it does not assert that a family with only finitely many failures for each m has a continuous section.

## 3. Bounded-exponent quotient classification

Suppose N A_i=0 for every i. By the standard Prüfer structure theorem for bounded Abelian groups, each A_i is a direct sum of cyclic groups of orders dividing N. If p_i fails to split algebraically, then at least one cyclic generator y_i of order m_i>1 in such a decomposition has no m_i-torsion lift to X_i: otherwise choose a lift of each cyclic generator of its own order, define a homomorphism from the direct sum of the cyclic groups, and obtain an algebraic section.

Infinitely many nonsplit indices would yield infinitely many with the same order m>1 dividing N, by the finite number of divisors of N. Section 2 rules this out. A global section also always induces each local continuous pointed section by inclusion of A_i into A, applying s, and projection to X_i. Thus conditions 1–2 are necessary.

If conditions 1–2 hold, on the cofinite collection of split indices choose homomorphic sections, and on the exceptional finite set choose the local continuous pointed sections. Their coordinate sum is continuous: it is the sum of a homomorphism on the cofinite part and finitely many continuous coordinate functions, with the canonical projections and inclusions Bohr-continuous. It is a pointed section of p. This proves sufficiency.

## 4. Scope

This proves finite-exception necessity even for arbitrary (possibly cross-coordinate) sections in the bounded-exponent **quotient** case. It also rules out infinitely many uniform-order torsion obstructions in arbitrary families. It does not dispose of nonsplit extensions of torsion-free quotient groups, of nonsplit extensions with torsion failures only at unbounded varying orders, or of other pure nonsplit extensions. Do not apply the bounded-exponent criterion to the unrestricted Q5.24.

中文：若所有商群 A_i 的指数都有同一个有限上界，那么直和的 Bohr 弱分裂完整等价于每个局部弱分裂且仅有限多个局部扩张不代数分裂。证明用有界群的 Straightening Theorem；通过把坏坐标的核模去 mB_i，把任意中间群都化为指数至多 m² 的情形，所以不要求中间群有界。这是一个完整子类判据，而一般问题仍需处理变化无界的阶及无挠障碍。

## 5. Why the unrestricted question involves an older open problem

Dikranjan, *A class of Abelian groups defined by continuous cross sections in the Bohr topology*, Rock Mountain J. Math. 32 (2002), DOI https://doi.org/10.1216/rmjm/1181070026, Question 3.4 / Problem 3.5 and Lemma 3.6(a), asks in particular about the ACCS property for the subgroup of Q generated by 1/p for all primes p, equivalently for the associated torsion group B=⊕_{p prime} C_p. Its divisible hull is D=⊕_{p prime} C_{p^∞}, with C_{p^∞} the Prüfer p-group. In this model the quotient D→D/B is isomorphic, factor by factor, to

    ⊕_{p prime} (C_{p^∞} →^{multiplication by p} C_{p^∞}).

Each local extension has finite kernel C_p and individually has a Bohr-continuous section by the ccs-group result for finite Abelian groups, but no algebraic section (a p-torsion element cannot lift to an element of order dividing p). The obstruction in §2 does not apply uniformly because the bad prime depends on the coordinate. The ACCS property of B is equivalent to the existence of a Bohr-continuous section in its divisible hull (Comfort–Hernández–Trigos-Arrieta, 2001; Dikranjan's §2). Thus this particular instance of Q5.24 expresses the earlier ACCS problem. No solution of that instance was identified in our literature check. This is a reason not to claim that the finite-exception criterion holds in general.
