# Defective moduli for Fibonacci-weighted block differences

**Source problem.** Yubo Ding, *Abelian and Factor Complexity of Meta-Automatic Sequences via Ruler Words*, [arXiv:2612.29266v1](https://arxiv.org/html/2612.29266v1), §7, question (3), referring to Theorem 1 and equations (3.1)–(3.6). The question asks for the moduli exhibiting incomplete block-difference coverage in terms of the Pisano residue image. This note gives the complete modulus classification (a modulus is defective if **some positive** offset has incomplete coverage), and an exact formula for every fixed offset, so it also distinguishes which offsets are defective within a given modulus.

## 1. Result

Let \(m\geq2\), \(F_0=0,F_1=1,F_{j+2}=F_{j+1}+F_j\). Write \(\mathbb Z_m=\mathbb Z/m\mathbb Z\), and define

\[
 B(k)=\mathcal M_2^{(m)}(mk)
 =\sum_{j\ge0} F_j k_j\pmod m
 \quad\left(k=\sum_{j\ge0} k_jm^j,\;0\le k_j<m\right).
\]

This is precisely Ding's \(B\) in (3.1)–(3.2). Put

\[
 R_m=\{F_j\bmod m:j\ge0\}, \qquad
 \Delta_m(q)=\{B(k+q)-B(k):k\ge0\}\subseteq\mathbb Z_m.
\]

All sumsets below are in \(\mathbb Z_m\). For \(q>0\), write \(q=\sum_{j=0}^e q_jm^j\), \(q_e>0\).

Define the finite set \(C(q)\) of internal carry strings \((c_0,\ldots,c_e)\in\{0,1\}^{e+1}\) by \(c_0=0\) and, for every \(0\le j<e\),

* if \(q_j+c_j=0\), then \(c_{j+1}=0\);
* if \(q_j+c_j=m\), then \(c_{j+1}=1\);
* if \(1\le q_j+c_j\le m-1\), either value of \(c_{j+1}\) is permitted.

Let \(L_m(q)=\{\sum_{j=1}^e F_jc_j:(c_0,\ldots,c_e)\in C(q)\}\). In particular \(L_m(q)=\{0\}\) when \(e=0\).

**Theorem.** For every \(m\ge2\) and every positive integer \(q\),

\[
 \boxed{\quad
 \Delta_m(q)=B(q)-F_{e+2}+L_m(q)+R_m .
 \quad} \tag{1}
\]

Consequently the following are equivalent:

1. Every positive offset has full coverage: \(\Delta_m(q)=\mathbb Z_m\) for all \(q\ge1\).
2. The offset \(q=1\) has full coverage.
3. \(R_m=\mathbb Z_m\).
4. \(m\) belongs to one of the following families, omitting \(m=1\):

\[
 \boxed{\quad
 5^k,\quad 2\cdot5^k,\quad4\cdot5^k,\quad
 3^j5^k,\quad6\cdot5^k,\quad7\cdot5^k,\quad14\cdot5^k
 \qquad(k\ge0,\ j\ge1).\quad} \tag{2}
\]

Thus these and only these moduli are nondefective in the uniform-positive-offset sense; the complementary moduli are precisely the defective ones. Equation (1) also gives the exact criterion \(L_m(q)+R_m\ne\mathbb Z_m\) for defect at any individually specified positive offset. The case \(q=0\) is excluded from the modulus classification since \(\Delta_m(0)=\{0\}\) for *every* modulus. Equation (2) is the classical residue-completeness theorem of S. A. Burr (1971); the new link needed for Ding's question is (1) and the ensuing equivalence of statements 1–3.

## 2. Proof of the exact carry formula

If \(k_j,\ell_j\) are the base-\(m\) digits of \(k,k+q\), let \(c_j\) be the incoming carry at position \(j\) in their addition, \(c_0=0\). Thus
\[
 \ell_j=k_j+q_j+c_j-mc_{j+1},
 \quad 0\le\ell_j<m,
\]
with \(q_j=0\) above \(e\). Carries are eventually zero for finite \(k,q\). Multiplying by \(F_j\), summing, and reducing modulo \(m\) gives
\[
 B(k+q)-B(k)=B(q)+\sum_{j\ge1}F_j c_j . \tag{3}
\]
The stated conditions on an internal carry string are exactly necessary and sufficient for it to be realizable by some lower digits \(k_0,\ldots,k_{e-1}\). Indeed, for \(u=q_j+c_j\), if \(u=0\) no carry can occur, and if \(u=m\) a carry must occur. For \(1\le u<m\) choose \(k_j=0\) to avoid a carry or \(k_j=m-u\) to produce one. At \(u=0\) and \(u=m\), \(k_j=0\) realizes the required carry. These choices can be made in order, one digit at a time, so any internal string is realizable.

Fix an internal string, contributing \(s=\sum_{j=1}^eF_jc_j\). The top digit satisfies \(q_e>0\), hence \(1\le q_e+c_e\le m\). A carry \(c_{e+1}=1\) can **always** be produced by choosing \(k_e=m-(q_e+c_e)\), a legitimate digit. At positions above \(e\), the added digit \(q_j=0\). With an incoming carry \(1\), setting \(k_j=m-1\) propagates it, while setting \(k_j=0\) terminates it.

Therefore, for any \(h\ge e+1\), choose the upper digits so that \(c_{e+1}=\cdots=c_h=1\) and \(c_{h+1}=0\); take \(k_j=m-1\) for \(e+1\le j<h\), \(k_h=0\), and all subsequent digits zero. This constructs a finite nonnegative \(k\) for each such \(h\). Its contribution above \(e\) is

\[
 \sum_{j=e+1}^{h} F_j=F_{h+2}-F_{e+2}. \tag{4}
\]

The identity follows by summing \(F_j=F_{j+2}-F_{j+1}\). The Fibonacci sequence modulo \(m\) is purely periodic: the map \((a,b)\mapsto(b,a+b)\) is a permutation of the finite space \(\mathbb Z_m^2\). Its orbit from \((0,1)\) returns to that state and repeats. In particular \(\{F_{h+2}\bmod m:h\ge e+1\}=R_m\). Hence all values in the translate \(R_m-F_{e+2}\) can be realized as the upper carry contribution, with the chosen lower string fixed.

Conversely every upper carry string either starts with \(c_{e+1}=0\) and then remains zero, or is exactly one contiguous run of ones as in (4), followed by zeros. In the first case the contribution is zero, which already belongs to \(R_m-F_{e+2}\) because \(F_{e+2}\in R_m\). Thus there are no additional values. Combining this exact upper set with each internal string in (3) proves (1).

For \(q=1\), \(e=0\), \(B(1)=F_0=0\), \(F_{e+2}=F_2=1\); hence \(\Delta_m(1)=R_m-1\). For all positive \(q\), the carry string set \(C(q)\) is nonempty (e.g. the all-zero string, because \(q_j\le m-1\)). Equation (1) contains at least one translate of \(R_m\). It follows immediately that statements 1–3 are equivalent.

For 3⇔4 invoke **S. A. Burr, “On moduli for which the Fibonacci sequence contains a complete system of residues,” *The Fibonacci Quarterly* 9(5) (1971), 497–504, [Theorem on p. 497](https://www.fq.math.ca/Scanned/9-5/burr.pdf)**. Its standard Fibonacci sequence contains every class precisely for the families in (2). This completes the classification.

## 3. Consequences and individual offsets

For a single nonzero digit \(q=c m^e\), \(1\le c<m\), every lower \(q_j=0\), and inductively \(c_j=0\) for all internal carries. Equation (1) specializes to

\[
 \boxed{\Delta_m(c m^e)=cF_e-F_{e+2}+R_m.} \tag{5}
\]

This extends Ding's displayed \(m=8\) single-digit formula in Theorem 1(3) to **every** modulus. In particular at each defective modulus *all* single-digit offsets are defective, not just \(q=1\).

There are nevertheless infinitely many fully covered offsets at every modulus. For \(m=2\) this follows from (2). For \(m\ge3\), use offsets having every digit equal to \(1\), namely \(q=\sum_{j=0}^e m^j\). For any internal \(c_j=0,1\), \(1\le 1+c_j\le m-1\), so all internal carry bits \(c_1,\ldots,c_e\) can be chosen independently. Let \(\pi\) denote the Pisano period. If \(e\ge 1+(m-2)\pi\), indices \(1,1+\pi,\ldots,1+(m-2)\pi\) all have \(F_j=1\bmod m\). By setting exactly \(t\) of those carry bits to one and all other bits to zero, any residue \(t=0,\ldots,m-1\) is attained in \(L_m(q)\). Thus \(L_m(q)=\mathbb Z_m\) and (1) gives full coverage. This explains why a defective modulus should not be interpreted as a modulus defective at *every* positive offset.

In particular:

* \(R_8=\{0,1,2,3,5,7\}\) and (5) recovers Ding's \(m=8\) example. For the multidigit \(q=576\), (1) gives \(\Delta_8(576)=\mathbb Z_8\setminus\{4\}\).
* \(R_{11}=\{0,1,2,3,5,8,10\}\), hence \(\Delta_{11}(1)=\{0,1,2,4,7,9,10\}\).
* \(R_{12}=\mathbb Z_{12}\setminus\{6\}\), hence \(\Delta_{12}(1)=\Delta_{12}(2)=\mathbb Z_{12}\setminus\{5\}\). The offset \(q=143=12^2-1\), however, has full coverage.

Ding's Remark 1 notes that the loss of residues need not reduce the Parikh-vector count for every remainder \(r\). The classification above concerns the literal condition \(\Delta_m(q)\subsetneq\mathbb Z_m\) asked in question (3), not a different condition requiring every missing residue to cause a complexity deficit at each remainder. Equations (1) and (3.3) of the source yield the offset-dependent Parikh counts even in defective cases.

## 4. Independent exact checks

The companion standard-library script check_defective_moduli.py computes (1) via digit carries and independently computes \(\Delta_m(q)\) via cyclic sliding sums of the ruler difference word. For the latter, the identity
\[
 B(k+1)-B(k)=F_{v_m(k+1)+2}-1\pmod m
\]
follows directly from incrementing \(k\) by \(1\): all trailing digits \(m-1\) become zero and the first remaining digit increments, so the difference is \(\sum_{j=0}^{v_m(k+1)}F_j\).

Take a power \(M\) of \(m\) strictly larger than \(q\). Every interval \(k+1,\ldots,k+q\) contains at most one multiple of \(M\); all other valuations are determined by their residue modulo \(M\). If it contains a multiple of \(M\), the valuation of that multiple can be any \(v\ge\log_m M\) while leaving all other valuations fixed, because one can vary the start by multiples of \(M\). Pure periodicity of \(F_j\bmod m\) makes the possible contribution at the multiple exactly \(R_m-1\). Thus this computation is exhaustive, not a numerical heuristic or unbounded prefix guess. The script also verifies Burr's classification for \(2\le m\le500\) as a sanity check (the theorem, not the bounded check, proves all moduli).

Actual execution completed **499** modulus checks and **2506** exact offset comparisons, all agreeing. The five sample sets above (including both \(m=12,q=1,2\)) match the script. These checks illustrate the symbolic proof; no unverified search is needed for it.

## Status and references

This is a complete paper-proof candidate for Ding's §7 question (3), with a formula for every \(q\), and a full classification of defective moduli using an explicit published theorem. It does not prove the other two questions in §7. It does not claim Burr's result as new, or that Ding's previously computed examples are new.

- Y. Ding, *Abelian and Factor Complexity of Meta-Automatic Sequences via Ruler Words*, [arXiv:2612.29266v1](https://arxiv.org/abs/2612.29266), December 2026; Theorem 1, Remark 1 and §7(3).
- S. A. Burr, *On moduli for which the Fibonacci sequence contains a complete system of residues*, [The Fibonacci Quarterly 9(5), 497–504 (1971)](https://www.fq.math.ca/Scanned/9-5/burr.pdf).

Prior-art check: the source's latest visible arXiv version was v1. The repository exact-ID/keyword searches and cached WRS problem/answer index contained no matching work; public web-index searches for the source ID, question terminology and author across Hexagon, WRS, Left to Solve, aixiv, Transoperability and Trureturing did not surface a prior answer to this specific question. These negative searches cannot establish absolute priority.
