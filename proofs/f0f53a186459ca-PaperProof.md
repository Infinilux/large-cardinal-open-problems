# Menas lifting for all finite higher-stationarity levels in the powerset coding range

**Candidate answer to the (strongly) Mahlo case of Sakai–Torres, Question 4.13, and a uniform strengthening in that case.**

Source: H. Sakai and M. C. Torres, *On 2-stationarity of \(P_\kappa\lambda\)*, [arXiv:2607.16563v1, Question 4.13, p. 14](https://arxiv.org/pdf/2607.16563v1#page=14). They ask whether, for a "(weakly) Mahlo" \(\kappa\), a singular \(\lambda>\kappa\) of cofinality less than \(\kappa\), and 2-stationary \(P_\kappa\lambda\), the set \(P_\kappa\lambda^+\) is also 2-stationary. We answer affirmatively with the strongly Mahlo interpretation. The genuinely weakly Mahlo, non-strong-limit case is not established here and should not be represented as solved.

## Theorem

Suppose \(\kappa\) is Mahlo (strongly inaccessible, with the regular cardinals below it stationary). Let \(A\subseteq B\) be sets with \(\kappa\subseteq A\), and suppose there is an injection

\[
e:B\longrightarrow P_\kappa A
\quad\text{with}\quad e(a)=\{a\}\text{ for every }a\in A.
\tag{1}
\]

Then for every finite \(n\geq 1\) and every \(S\subseteq P_\kappa A\),

\[
S\text{ is }n\text{-stationary in }P_\kappa A
\quad\Longleftrightarrow\quad
S\uparrow B=\{y\in P_\kappa B:y\cap A\in S\}
\text{ is }n\text{-stationary in }P_\kappa B.
\tag{2}
\]

For nested infinite cardinals \(\kappa\leq\lambda\leq\nu\leq\lambda^{<\kappa}\), condition (1) is automatic for \(A=\lambda, B=\nu\): \(|P_\kappa\lambda|=\lambda^{<\kappa}\), and the reserved singleton codes for \(A\) do not exhaust the available codes when \(\nu>\lambda\). When \(\nu=\lambda\), use the singleton injection.

In particular, if \(\lambda>\kappa\) is singular with \(\operatorname{cf}(\lambda)<\kappa\), then \(\lambda^+\leq\lambda^{\operatorname{cf}(\lambda)}\leq\lambda^{<\kappa}\), by König's theorem. Thus (2), applied with \(n=2\) and \(S=P_\kappa\lambda\), gives the affirmative answer in the strongly Mahlo case of the original Question 4.13. It in fact gives full two-way Menas transfer for each 2-stationary subset, throughout this bounded range of larger domains. The result is compatible with the counterexample in source Proposition 4.11, since that proposition assumes \(\lambda^{<\kappa}=\lambda\) and lifts to \(\lambda^+\), which is outside the range of (1). We do not claim the unrestricted lifting assertion from Question 4.12.

## 1. Definitions and three preliminary observations

Use exactly the source's definitions. For regular \(\kappa\) and \(A\supseteq\kappa\), \(P_\kappa A\) is the family of subsets of \(A\) of cardinality less than \(\kappa\). A set is 0-stationary when it is inclusion-cofinal. For weakly inaccessible \(\kappa\), a set \(S\subseteq P_\kappa A\) is \(n\)-stationary, \(n>0\), if for every \(m<n\) and every \(m\)-stationary \(T\subseteq P_\kappa A\), there exists \(x\in S\) such that \(\mu=x\cap\kappa\) is a weakly inaccessible cardinal and \(T\cap P_\mu x\) is \(m\)-stationary in \(P_\mu x\). Thus

\[
d_m(T)=\{x\in P_\kappa A:x\cap\kappa=\mu\text{ is weakly inaccessible and }
       T\cap P_\mu x\text{ is }m\text{-stationary}\}.
\]

Every higher-stationary family is lower-stationary, and stationarity of each fixed level is preserved under supersets. We always regard \(\mu\subseteq x\) literally, not merely equicardinally, when passing to one of the local structures.

We use the following two established facts, stated in the original source:

- Fact 3.1(2): when \(\kappa\) is Mahlo, 1-stationarity is equivalent to **strong stationarity**: for every \(f:P_\kappa A\to P_\kappa A\), there exists \(x\in S\) such that \(x\cap\kappa=\mu\) is strongly inaccessible and \(f[P_\mu x]\subseteq P_\mu x\).
- Fact 3.4: if \(\kappa\) is weakly inaccessible, \(S\) is 1-stationary, and \(U\) is unbounded, then \(S\cap d_0(U)\) is 1-stationary.

Both are credited there to Cody–Lambie-Hanson–Zhang and Torres. We record the precise consequences needed at all finite levels.

**Observation 1 (reflection of a cofinal reflection set).** For unbounded \(U\subseteq P_\kappa A\) and \(m\geq 1\),

\[
d_m(d_0(U))\subseteq d_0(U).
\tag{3}
\]

Let \(x\in d_m(d_0(U))\) and \(\mu=x\cap\kappa\). Then \(d_0(U)\cap P_\mu x\) is in particular unbounded. Given \(w\in P_\mu x\), choose \(\beta<\mu\) with \(\beta>|w|\). Find \(t\in d_0(U)\cap P_\mu x\) containing \(w\cup(\beta+1)\), possible since this latter set has size less than \(\mu\) and is contained in \(x\). Put \(\tau=t\cap\kappa\), so \(|w|<\tau<\mu\). The definition of \(d_0(U)\) provides \(z\in U\cap P_\tau t\) containing \(w\). This \(z\) belongs to \(U\cap P_\mu x\). Hence \(x\in d_0(U)\).

**Observation 2 (restriction at every finite positive level).** For \(n\geq1\), if \(S\) is \(n\)-stationary and \(U\) is unbounded, then

\[
S\cap d_0(U)\text{ is }n\text{-stationary}.
\tag{4}
\]

Use induction on \(n\). The case 1 is Fact 3.4. For any test \(T\) at level \(m<n\), the case \(m=0\) follows already from that fact applied to \(S\)'s 1-stationarity. If \(m\geq1\), the induction hypothesis gives that \(T\cap d_0(U)\) is \(m\)-stationary. Choose \(x\in S\cap d_m(T\cap d_0(U))\) by the definition of \(n\)-stationarity. By monotonicity of all local stationarity properties and (3), this \(x\) belongs to \(S\cap d_m(T)\cap d_0(U)\), as needed. This is the standard type of derivative restriction mentioned before the source's Fact 3.4; the short proof is included to make its range explicit.

**Observation 3 (nontriviality gives weak Mahloness).** If \(\mu\) is weakly inaccessible, \(x\supseteq\mu\), and some family in \(P_\mu x\) is 1-stationary, then \(\mu\) is weakly Mahlo. This is the result of Torres cited just before Fact 3.1, and follows directly: otherwise fix a club \(C\subseteq\mu\) missing the weakly inaccessible cardinals. Here the weakly inaccessible cardinals must be stationary for weak Mahloness; at a regular limit cardinal the limit cardinals below it form a club, so one may equivalently use stationarity of the regular cardinals. The family of \(z\in P_\mu x\) with \(z\cap\mu\in C\) is unbounded, since any given \(z\) can be enlarged by an ordinal in \(C\) above its bounded intersection with \(\mu\). If it reflected at \(t\cap\mu=\tau\) weakly inaccessible, then its intersection with \(P_\tau t\) would be cofinal, forcing \(C\cap\tau\) unbounded: for each \(\xi<\tau\) take a member containing \(\xi\), whose \(\mu\)-intersection is an ordinal below \(\tau\) and above \(\xi\). Closedness of \(C\) would give \(\tau\in C\), contradiction.

Consequently a strongly inaccessible \(\mu\) at which one of these local families is \(m\)-stationary for any \(m\geq1\) is Mahlo. Indeed, weak Mahloness together with strong inaccessibility is Mahloness, since the strong-limit cardinals below a strongly inaccessible cardinal form a club.

## 2. Canonically saturated lifts are forced by a single cofinality test

Assume (1) at a strongly inaccessible \(\kappa\). For \(a\in P_\kappa A\) write

\[
L(a)=\{b\in B:e(b)\subseteq a\}.
\]

For a cardinal \(\mu\leq\kappa\), also write

\[
L_\mu(a)=\{b\in B:e(b)\in P_\mu a\}.
\]

The injectivity of \(e\) gives \(|L(a)|\leq 2^{|a|}<\kappa\), and the singleton rule ensures \(L(a)\cap A=a\). If \(a\in P_\kappa A\), \(L_\mu(a)\cap A=a\) also holds whenever \(\mu\) is infinite.

Let

\[
\mathcal U_B=\{L(a):a\in P_\kappa A,\ a\cap\kappa
    \text{ is an uncountable strong-limit cardinal}\}.
\]

This is unbounded in \(P_\kappa B\). Namely, given \(w\in P_\kappa B\), form \(a_0=\bigcup_{b\in w}e(b)\in P_\kappa A\). Choose an uncountable strong-limit cardinal \(\rho<\kappa\) above \(\sup(a_0\cap\kappa)\). Such cardinals are unbounded in a strongly inaccessible cardinal (iterate the power set operation countably many times above a given bound). Then \(a=a_0\cup\rho\) has \(a\cap\kappa=\rho\) and \(w\subseteq L(a)\).

**Canonical-saturation lemma.** If \(y\in d_0(\mathcal U_B)\), set \(\mu=y\cap\kappa\) and \(x=y\cap A\). Then \(\mu\) is strongly inaccessible and

\[
y=L_\mu(x).
\tag{5}
\]

By the definition of \(d_0\), \(\mu\) is weakly inaccessible. For every \(\xi<\mu\), choose \(u\in\mathcal U_B\cap P_\mu y\) containing \(\xi\). The ordinal \(u\cap\kappa\) is a strong-limit cardinal greater than \(\xi\) and less than \(\mu\) (because \(|u|<\mu\)). Thus the strong-limit cardinals are unbounded in \(\mu\), proving that it is itself a strong limit, hence strongly inaccessible.

For \(b\in y\), choose \(u=L(a)\in\mathcal U_B\cap P_\mu y\) containing \(b\). Then \(a=u\cap A\) is a subset of \(x\) of size less than \(\mu\), and \(e(b)\subseteq a\). This proves \(y\subseteq L_\mu(x)\). Conversely, if \(b\in L_\mu(x)\), then \(e(b)\in P_\mu y\). Choose \(u=L(a)\in\mathcal U_B\cap P_\mu y\) containing this entire set \(e(b)\). Since \(e(b)\subseteq A\), it is contained in \(a=u\cap A\). Thus \(b\in L(a)=u\subseteq y\). This proves (5). Notice that the saturation is not asserted to be an ordinary club; it is specifically obtained by reflecting the unbounded family \(\mathcal U_B\).

We also use the special family

\[
\mathcal U_A=\{a\in P_\kappa A:a\cap\kappa
      \text{ is an uncountable strong-limit cardinal}\}
\]

on \(A\), which is unbounded by the same argument or by taking the singleton injection on \(A\). Its reflecting points \(x\in d_0(\mathcal U_A)\) have \(x\cap\kappa\) strongly inaccessible, by the preceding lemma with that identity-domain encoding.

A useful coherent feature of (5) is local. For \(x\in P_\kappa A\) with \(\mu=x\cap\kappa\) strongly inaccessible, put \(y=L_\mu(x)\). This is in \(P_\kappa B\), contains \(x\), and \(y\cap A=x, y\cap\kappa=\mu\). The restriction \(e\upharpoonright y:y\to P_\mu x\) is itself an injection with the singleton rule on \(x\). If \(t\subseteq x\) and \(\tau<\mu\) is an infinite cardinal, then

\[
L_\tau(t)\subseteq y,
\]

and the local map \(L_\tau\) built using \(e\upharpoonright y\) has exactly the same value as the global one on such \(t\). The inclusion follows because \(e(b)\in P_\tau t\) implies \(e(b)\in P_\mu x\). Finally, for any local \(w\in P_\mu y\), we have \(w\cap\mu=w\cap\kappa\), since \(y\cap\kappa=\mu\). These are the required coherence identities between reflection levels.

## 3. Base of the simultaneous upward/downward induction

At level 1 the downward direction holds for arbitrary nested domains without (1), as in source Proposition 4.2. If \(S\uparrow B\) is 1-stationary and \(T\subseteq P_\kappa A\) is unbounded, then \(T\uparrow B\) is unbounded: extend \(w\cap A\) to \(t\in T\) and take \(w\cup t\) for a given \(w\in P_\kappa B\). A witness \(y\in S\uparrow B\) reflecting \(T\uparrow B\) at \(\mu=y\cap\kappa\) therefore yields \(x=y\cap A\in S\) reflecting \(T\) at the same \(\mu\), by projecting its cofinal family.

For upward transfer at level 1, we give the coding proof for general nested domains, in the spirit of source Lemma 4.4. Suppose \(S\) is 1-stationary in \(P_\kappa A\) and \(T'\subseteq P_\kappa B\) is unbounded. Choose \(g(w)\in T'\) extending each \(w\in P_\kappa B\), and put

\[
h(w)=\bigcup_{v\subseteq w}g(v).
\]

This defines a monotone \(h:P_\kappa B\to P_\kappa B\), because \(\kappa\) is strongly inaccessible and regular. Define

\[
f(z)=\bigcup_{b\in h(L(z))}e(b)\quad(z\in P_\kappa A),
\]

a valid member of \(P_\kappa A\) for each \(z\), again by regularity and the bound on \(|L(z)|\). By strong stationarity (Fact 3.1(2)), choose \(x\in S\) with \(\mu=x\cap\kappa\) strongly inaccessible and \(P_\mu x\) closed under \(f\). Set \(y=L_\mu(x)\in S\uparrow B\).

For \(w\in P_\mu y\), let \(z=\bigcup_{b\in w}e(b)\in P_\mu x\). This belongs to \(P_\mu x\) by regularity of \(\mu\), since all the codes of elements of \(y\) have size less than \(\mu\). Since \(w\subseteq L(z)\), monotonicity gives \(h(w)\subseteq h(L(z))\). Thus for every \(b\in h(w)\) we have \(e(b)\subseteq f(z)\in P_\mu x\), so \(b\in y\). More strongly, injectivity bounds \(|h(w)|\leq 2^{|f(z)|}<\mu\), because \(\mu\) is strongly inaccessible. Hence \(g(w)\in T'\cap P_\mu y\), with \(w\subseteq g(w)\). This holds for every \(w\), proving 1-stationarity of the lift. In particular both directions hold at level 1 for the entire class of encoded pairs (1).

## 4. Finite-level simultaneous induction

Assume now \(n>1\), and that both directions of (2) have been proved for all levels \(1,\dots,n-1\) and for every Mahlo cardinal and encoded pair (1). We prove both directions at level \(n\). The uniformity in the base cardinal and the domains is essential: the induction will be applied at the local cardinal \(\mu\) with the restricted injection.

### 4.1 Upward direction

Suppose \(S\) is \(n\)-stationary in \(P_\kappa A\). The unbounded-set tests for \(S\uparrow B\) are already covered by the level-1 upward result. Fix \(1\leq m<n\) and an arbitrary \(m\)-stationary set \(T'\subseteq P_\kappa B\).

Set

\[
T'_* = T'\cap d_0(\mathcal U_B),\qquad
T=\{t'\cap A:t'\in T'_*\}.
\]

By (4), \(T'_*\) is \(m\)-stationary, and its members have the precise canonical saturation (5). As \(T\uparrow B\supseteq T'_*\), the former set is \(m\)-stationary. The already proved downward result at level \(m\) implies that \(T\) itself is \(m\)-stationary in \(P_\kappa A\).

Use (4) again to see that \(T_0=T\cap d_0(\mathcal U_A)\) is \(m\)-stationary. By \(n\)-stationarity of \(S\), find

\[
x\in S\cap d_m(T_0).
\]

Monotonicity and (3) yield \(x\in d_0(\mathcal U_A)\); hence \(\mu=x\cap\kappa\) is strongly inaccessible. The family \(T_0\cap P_\mu x\) is \(m\)-stationary, so by Observation 3 this \(\mu\) is weakly Mahlo and therefore Mahlo. Put \(y=L_\mu(x)\). The coherent local identities from Section 2 show \(y\in S\uparrow B\) and give an encoded pair \(x\subseteq y\) at the Mahlo cardinal \(\mu\).

The family \(T^{\mathrm{loc}}=T\cap P_\mu x\) is \(m\)-stationary (it contains the corresponding reflected \(T_0\)). Apply the induction hypothesis's upward direction at level \(m\), now at base \(\mu\) with the local injection \(e\upharpoonright y\). This shows

\[
V=(T^{\mathrm{loc}})\uparrow y
   =\{w\in P_\mu y:w\cap x\in T^{\mathrm{loc}}\}
\]

is \(m\)-stationary in \(P_\mu y\). Form the unbounded canonical-testing family \(\mathcal U_y^{\mathrm{loc}}\) for this local encoded pair (Section 2). By (4), \(V_* = V\cap d_0(\mathcal U_y^{\mathrm{loc}})\) remains \(m\)-stationary.

We claim \(V_*\subseteq T'\cap P_\mu y\). For \(w\in V_*\), set \(t=w\cap x\in T^{\mathrm{loc}}\) and \(\tau=w\cap\mu\). By (5) locally,

\[
w=L_\tau(t)
\]

where the local and global meanings of \(L_\tau\) agree because \(\tau<\mu\) and \(t\subseteq x\). The singleton rule for \(x\subseteq y\) gives \(\tau=t\cap\mu=t\cap\kappa\). Since \(t\in T\), there is \(t'\in T'_*\) with \(t'\cap A=t\), and thus \(t'\cap\kappa=\tau\). By (5) globally, this \(t'\) must equal \(L_\tau(t)\). Therefore \(w=t'\in T'\), as claimed.

The reflected family \(T'\cap P_\mu y\) is consequently \(m\)-stationary. This was the arbitrary test at level \(m<n\). The upward direction follows.

### 4.2 Downward direction

Suppose \(S\uparrow B\) is \(n\)-stationary. Again level 1 handles the unbounded-set tests for \(S\). For \(1\leq m<n\), fix an arbitrary \(m\)-stationary set \(T\subseteq P_\kappa A\). The upward induction hypothesis at level \(m\) shows \(T\uparrow B\) is \(m\)-stationary. By (4), the same holds of

\[
W=(T\uparrow B)\cap d_0(\mathcal U_B).
\]

Choose \(y\in (S\uparrow B)\cap d_m(W)\). By (3) and monotonicity, \(y\in d_0(\mathcal U_B)\). Put \(x=y\cap A\in S\) and \(\mu=y\cap\kappa\). By (5), \(\mu\) is strongly inaccessible and \(y=L_\mu(x)\). The local \(m\)-stationary family \(W\cap P_\mu y\) shows that \(\mu\) is Mahlo, by Observation 3.

The local pair \(x\subseteq y\) thus again satisfies (1) at base \(\mu\). The lift of \(T\cap P_\mu x\) to \(P_\mu y\) is exactly

\[
(T\uparrow B)\cap P_\mu y,
\]

as is seen from \(y\cap A=x\) and \(|w|<\mu\) for each local \(w\). It contains the \(m\)-stationary reflected family \(W\cap P_\mu y\). Apply the downward induction hypothesis at level \(m\) on the local encoded pair; this proves \(T\cap P_\mu x\) is \(m\)-stationary. Thus \(x\in S\) passes the required reflection test. Since \(m\) and \(T\) were arbitrary, the downward direction at level \(n\) holds.

This completes the simultaneous induction, and the theorem follows. \(\square\)

## Scope and source review

- Source Sakai–Torres [arXiv:2607.16563v1, Sections 3–4](https://arxiv.org/pdf/2607.16563v1#page=9) proves a 1-stationarity Menas theorem (Theorem 4.6), the unrestricted downward 2-stationarity transfer under Mahloness (Proposition 4.8), and failure of upward 2-stationarity in a forcing extension when the larger domain's cardinality exceeds \(\lambda^{<\kappa}=\lambda\) (Proposition 4.11). It explicitly asks Question 4.13 in the complementary singular-cardinal situation. The new bounded coding range result proves the strong-Mahlo branch positively and gives higher finite levels simultaneously; it does not replace the paper's counterexample or address unrestricted upward transfer.
- We credit the original Lemma 4.4 for the powerset coding method and Fact 3.1(2)/Fact 3.4 for the necessary reflection facts. The key additional ingredient here is canonical **local saturation** as (5), obtained by reflecting one unbounded family. It makes the codes compatible at successive reflection points and is what allows the simultaneous induction.
- The proof depends genuinely on strong-limit bounds for the domains of code fibers: \(|\{b:e(b)\subseteq a\}|\leq 2^{|a|}<\kappa\), and the analogous estimates at strongly inaccessible reflection cardinals. It cannot be applied without change when \(\kappa\) is merely weakly Mahlo and not a strong limit. No resolution of that broader branch is asserted. In particular we do not infer strong inaccessibility from weak Mahloness or from higher stationarity without proof.
- Bounded searches using the exact question number, source title, Menas lifting and higher-stationarity/powerset coding terminology, the related original sources, and the author's September 2026 [talk on Menas transfer and strong compactness](https://www.esi.ac.at/events/t3374/) found no matching higher-level theorem in this coding range. No corresponding entry was found in the latest repository backlog. This is a candidate paper proof of the strong-Mahlo answer, not a claim of priority, a completed Lean formalization, or a solution of the full weakly Mahlo question.

Independent mathematical audit passed for the strong-Mahlo theorem. Direct Hexagon queries Sakai Torres Question 4.13, Menas higher stationarity powerset lifting, and higher stationarity canonical saturation returned zero works. Torres arXiv:2402.00805 Proposition 3.20 treats ordinary club restrictions and §5 treats equinumerous domains; these prior methods are credited. The weakly Mahlo non-strong-limit case remains open.
