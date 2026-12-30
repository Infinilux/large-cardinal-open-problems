# Nonzero tensor APEPs have APEP factors after rescaling (Question 8.6)

Source: Aliaga–García-Lirola–Guerrero-Viu–Raja–Rueda Zoca, [Almost preserved extreme points](https://arxiv.org/pdf/2510.21234#page=38), Question 8.6. The answer is **affirmative**: whenever \(z\ne0\) is an APEP of \(K=\overline{\operatorname{co}}(C\otimes D)\) in the projective tensor product \(X\widehat\otimes_\pi Y\), the elementary representation furnished by source Theorem 7.1 can be chosen with each factor an APEP of its respective set. Here \(C,D\) are symmetric bounded closed convex sets as in the source; no compact-operator assumption is needed.

By Theorem 7.1 write \(z=x\otimes y\) with \(x\in C,\ y\in D\), both nonzero. We show there are nonzero reciprocal scalars rescaling this pair into APEP factors.

Direct the relatively weakly open neighborhoods \(W\) of \(z\) in \(K\) by reverse inclusion, restricting to neighborhoods excluding zero (possible since \(z\ne0\)). For each, choose a nonempty slice \(S_W\subset W\), written as
\[
 S_W=\{z'\in K:\operatorname{Re}T_W(z')>M_W-\alpha_W\}
\]
for a continuous linear functional \(T_W\) on the tensor product, \(M_W=\sup_K\operatorname{Re}T_W,\ \alpha_W>0\). Because \(K\) is the closed convex hull of the elementary generators, the supremum over the generators equals \(M_W\); therefore some \(x_W\in C,y_W\in D\) satisfy \(x_W\otimes y_W\in S_W\). Their elementary tensors converge weakly to \(z\). Also the threshold \(M_W-\alpha_W\) is nonnegative because \(0\in K\) and \(0\notin S_W\).

Fix \(f_0\in X^*,g_0\in Y^*\) with \(f_0(x)g_0(y)\ne0\). The scalar nets \(f_0(x_W),g_0(y_W)\) are bounded, so on a subnet they converge to \(a_0,b_0\), respectively. The elementary product evaluation \(f_0\otimes g_0\) is a continuous functional on the projective tensor product, whence
\[
 a_0 b_0=f_0(x)g_0(y)\ne0.
\]
For every \(f\in X^*\) and \(g\in Y^*\) we therefore have
\[
 f(x_W)=\frac{(f\otimes g_0)(x_W\otimes y_W)}{g_0(y_W)}
       \longrightarrow \frac{g_0(y)}{b_0}f(x),\qquad
 g(y_W)\longrightarrow\frac{f_0(x)}{a_0}g(y)
\]
on this subnet, ignoring finitely early or nondominating indices with zero denominator. Thus the factors converge weakly to
\[
 x'=(g_0(y)/b_0)x,\qquad y'=(f_0(x)/a_0)y .
\]
They belong respectively to \(C,D\) because these sets are weakly closed by norm closedness and convexity. The scalar factors have product 1, so \(x'\otimes y'=z\).

We prove \(x'\in\operatorname{ape}(C)\). Given a basic weak neighborhood \(U\) of \(x'\) in \(C\), specified by finitely many functionals \(f_1,\ldots,f_m\) and positive tolerances, take an index sufficiently late in the subnet. Then \(g_0(y_W)\) is close to the nonzero scalar \(b_0\), and, because the subnet remains cofinal in the directed neighborhood net, every element \(z'\in W\) satisfies arbitrarily small prescribed bounds on
\[
 |(f_j\otimes g_0)(z'-z)|,\qquad j=1,\ldots,m.
\]
Consider the nonempty section
\[
 S_C=\{c\in C:\operatorname{Re}T_W(c\otimes y_W)>M_W-\alpha_W\}.
\]
It contains \(x_W\), and it is a slice of \(C\): the restricted linear functional is nonzero, since the threshold is nonnegative and the section is nonempty, and its supremum exceeds the threshold. For every \(c\in S_C\), the tensor \(c\otimes y_W\) is in \(S_W\subset W\). Hence its values on \(f_j\otimes g_0\) give arbitrarily small uniform bounds on
\[
 |f_j(c)g_0(y_W)-f_j(x)g_0(y)|.
\]
Dividing by \(g_0(y_W)\), whose modulus is bounded away from zero, makes \(f_j(c)\) uniformly close to \(f_j(x')\) for all \(j\), provided the chosen index is sufficiently late. Explicitly bound the deviation by the small test error divided by \(|g_0(y_W)|\), plus the fixed number \(|f_j(x)g_0(y)|\) times \(|1/g_0(y_W)-1/b_0|\). Thus \(S_C\subset U\). Every relative weak neighborhood of \(x'\) therefore contains a slice.

Interchanging the roles of \(X,Y\), using \(f_0(x_W)\to a_0\ne0\) and the nonempty sections \(\{d\in D:\operatorname{Re}T_W(x_W\otimes d)>M_W-\alpha_W\}\), proves \(y'\in\operatorname{ape}(D)\). This gives the required APEP factors. It does not say every elementary representation has APEP factors; the source's Example 7.8 concerns that stronger false assertion. Independent mathematical checking completed; external review pending.
