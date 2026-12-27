# A general lower bound for the cofinality of countable row-bound ideals

This note supplements the repository's earlier solution [PolynomialRowsCofinality.md](https://github.com/Infinilux/xiaoti-kuangzuo/commit/b547acff) to Question 2 of P. Das, R. Filipów, S. Głąb and J. Tryba, [*On the structure of Borel ideals in-between the ideals \(\mathcal{ED}\) and \(\mathrm{Fin}\otimes\mathrm{Fin}\) in the Katětov order*](https://doi.org/10.1016/j.apal.2021.102976), *Annals of Pure and Applied Logic* 172(8) (2021), 102976; [arXiv:2011.03777v3](https://arxiv.org/pdf/2011.03777v3), p. 15.

The previous paper establishes the explicit polynomial-family example
\[
   \operatorname{cof}^{*}\big(\mathcal I(\{n\mapsto(n+1)^k:k<\omega\})\big)
          =\operatorname{cof}(\mathcal N),
\]
where \(\mathcal N\) is the null ideal, giving a consistent negative answer to the original question.

Here we strengthen this to a general theorem and deduce the exact equivalence of the **universal** assertion in Question 2 to \(\operatorname{cof}(\mathcal N)=\mathfrak c\). This is a supplement to the same original question, not a second count of it. The earlier polynomial calculation is invoked, not reproved.

## 1. General lower bound

**Theorem.** In ZFC, for every nonempty countable family \(\mathcal F\subseteq\omega^\omega\) with \(\mathcal I(\mathcal F)\ne\mathrm{Fin}\otimes\{\varnothing\}\),
\[
              \operatorname{cof}^*(\mathcal I(\mathcal F))
                           \ge\operatorname{cof}(\mathcal N).
\]
This improves the source's lower bound \(\mathfrak d\) in Proposition 6.2 for the countable-family case.

**Proof.** In the source's notation, for \(A\subseteq\omega\times\omega\) write \(A(n)=\{k:(n,k)\in A\}\). Proposition 3.3 of the original paper gives
\[
 \mathcal I(\mathcal F)=
 \{A\subseteq\omega\times\omega:
          \exists f\in\mathrm{FS}(\mathcal F)\ \forall^\infty n\
                                    |A(n)|\le f(n)\},
\]
where \(\mathrm{FS}(\mathcal F)\) consists of all nonempty finite sums of members of \(\mathcal F\), allowing repetitions. Thus there exists \(f\in\mathcal F\) with infinite positive support: if none existed, then every finite sum would have finite support, the ideal would be exactly \(\mathrm{Fin}\otimes\{\varnothing\}\), contrary to the hypothesis.

Let \(a:\omega\to\omega\) be the increasing enumeration of an infinite subset of \(\{n:f(n)>0\}\), and enumerate the countable set of finite sums as \((g_j)_{j<\omega}\), allowing repetitions. Define
\[
          h(m)=\max(\{m+1\}\cup\{g_j(a(m)):j\le m\}).
\]
Then \(h(m)\to\infty\); each particular \(g_j(a(m))\le h(m)\) for all sufficiently large \(m\).

Take any modulo-finite cofinal family \(\mathcal C\subseteq\mathcal I(\mathcal F)\). Here modulo finite is exactly the source's \(A\subseteq^* C\), meaning that \(A\setminus C\) contains only finitely many **points**, not the weaker finite-row condition. For each \(C\in\mathcal C\), define the width-\(h\) slalom
\[
 S_C(m)=
 \begin{cases}
 C(a(m)),&|C(a(m))|\le h(m),\\
 \varnothing,&\text{otherwise}.
 \end{cases}
\]
Indeed \(C\in\mathcal I(\mathcal F)\) means that \(|C(n)|\le g_j(n)\) for all but finitely many \(n\), for some \(j\). Consequently \(S_C(m)=C(a(m))\) for all but finitely many \(m\).

For an arbitrary function \(x\in\omega^\omega\), take its graph on the selected rows:
\[
                       A_x=\{(a(m),x(m)):m<\omega\}.
\]
Every section has size at most \(f(n)\), so \(A_x\in\mathcal I(\mathcal F)\). Some \(C\in\mathcal C\) satisfies \(A_x\subseteq^* C\). Only finitely many \(m\) can have their distinct graph points outside \(C\). Hence \(x(m)\in S_C(m)\) for all but finitely many \(m\).

We have shown that \(\{S_C:C\in\mathcal C\}\) is a family of width-\(h\) slaloms localizing every function in \(\omega^\omega\).

For arbitrary \(h(m)\to\infty\), the classical localization theorem of Bartoszyński says that the least cardinality of such a family is precisely \(\operatorname{cof}(\mathcal N)\). Its exact statement and full proof are in M. A. Cardona and D. A. Mejía, [*Localization and anti-localization cardinals*](https://arxiv.org/pdf/2305.03248), Theorem 4.2, p. 12: \(\mathfrak d_{\omega,h}^{\rm Lc}=\operatorname{cof}(\mathcal N)\). This uses fixed width bound \(|S(m)|\le h(m)\) and eventual membership in the slalom. Therefore \(|\mathcal C|\ge\operatorname{cof}(\mathcal N)\), as required. \(\square\)

## 2. The precise logical status of the universal assertion

**Corollary.** In ZFC, the following are equivalent:

1. For every countable family \(\mathcal F\) with \(\mathcal I(\mathcal F)\ne\mathrm{Fin}\otimes\{\varnothing\}\), one has \(\operatorname{cof}^*(\mathcal I(\mathcal F))=\mathfrak c\).
2. \(\operatorname{cof}(\mathcal N)=\mathfrak c\).

If (2) holds, our theorem implies the lower bound by \(\mathfrak c\) for every nontrivial countable family, and the opposite inequality is immediate since the grid is countable. Conversely, apply (1) to the explicit polynomial family treated in the earlier repository proof: its exact cofinality is \(\operatorname{cof}(\mathcal N)\). This proves (2).

In particular the statement in the original Question 2 holds under CH, and consistently fails in models of \(\operatorname{cof}(\mathcal N)<\mathfrak c\). The countable-support side-by-side Sacks product over CH provides such a model; see S. Geschke and S. Quickert, [*On Sacks Forcing and the Sacks Property*](https://www.math.uni-hamburg.de/home/geschke/papers/OnSacks_main.pdf), Corollary 66, p. 36.

Thus the earlier consistent negative answer has the exact converse given above.

## Attribution and scope

The source's definitions and original Question 2 are unchanged in its latest arXiv version and the 2021 author's preprint. The polynomial example is already proved in the repository, commit b547acff. The theorem here is the additional bound for **all countable nontrivial row-bound families**, with the ensuing universal equivalence. The localization theorem is classical (T. Bartoszyński, *Additivity of measure implies additivity of category*, Trans. Amer. Math. Soc. 281 (1984), 209–213, as presented in Cardona–Mejía). No priority claim beyond this explicit supplemental argument is made.

Status: supplementary complete mathematical proof; the original question is counted only once, with its earlier polynomial-example solution. No Lean formalization or human peer review is claimed.


Independent audit: checked the actual original Question 2, the localization theorem’s arbitrary diverging fixed width version, and the finite-points relation. The graph reduction works on an increasing infinite support of one generator and the diagonal maximum bounds all finite sums; the previously established polynomial calculation supplies the converse. Onsite Hexagon queries `2011.03777`, `cofinality localization` and `Filipów Głąb` found no matching works. This is a non-counted strengthening, not a new answer to a different original question.
