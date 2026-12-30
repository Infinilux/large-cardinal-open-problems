# A strictly stronger after axiom for Minkowski spacetime

**Status:** Complete paper proof, pending independent review.

**Source and scope.** This answers Conjecture 6.2 in Shu Suzuki, [*Strong Completeness of Causal and Chronological Future Modal Logics in Minkowski Spacetime*, arXiv:2612.44431v1, §6](https://arxiv.org/html/2612.44431v1#S6). Use Suzuki's dimension convention, so \(\mathbb{R}^n\) has one time and \(n-1\) space coordinates. For every \(n\ge3\) we give the same four-variable Sahlqvist formula in \(L(\mathbb{R}^n,\alpha)\) but not in \(\mathrm{D4.2}+ad+a\alpha f\). The separation from **this** base also holds at \(n=2\). Suzuki §5.2 states a different, stronger-base separation for \(n=2\), using \(a\alpha_2 f\); we do not claim that separation here. Conjecture 6.1, a complete axiomatisation, strong completeness, and the FMP are not settled.

## 1. Formula and exact frame meaning

Write
\[
 A=p\land\neg s\land\Box\neg s,\qquad B=s\land\neg p\land\Box\neg p.
\]
The new formula is
\[
 \chi:\quad
 \Diamond(\Diamond A\land\Diamond B)\land\Diamond q\land\Diamond r
 \ \longrightarrow\
 \Diamond(\Diamond p\land\Diamond q)\ \lor\
 \Diamond(\Diamond s\land\Diamond r).
\]
In a frame with relation \(R\), write \(a\perp b\) for distinct points with neither \(aRb\) nor \(bRa\), and \(E_x(a,b)\) for \(\exists u(xRu\land uRa\land uRb)\). Validity of \(\chi\) is equivalent to
\[
 xRy,\quad yRa,\quad yRb,\quad a\perp b,\quad xRq_0,\quad xRr_0
 \quad\Longrightarrow\quad E_x(a,q_0)\ \lor\ E_x(b,r_0). \tag{1}
\]
Indeed, the antecedent supplies witnesses to the hypotheses; the guards ensure \(a\perp b\), and an intermediate on either side of (1) witnesses the corresponding consequent. Conversely, any violation of (1) falsifies \(\chi\) on interpreting \(p,s,q,r\) as the singletons \(\{a\},\{b\},\{q_0\},\{r_0\}\), respectively.

Equivalently, for each fixed incomparable fork \(xRyRa,b\), one of \(a,b\) shares an \(x\)-intermediate with **every** \(R\)-successor of \(x\). The older after axiom \(a\alpha f\) is the substitution \(r:=q\) in \(\chi\) (with the duplicate conjunct removed): it allows the choice between \(a\) and \(b\) to depend on the tested point. The antecedent of \(\chi\) is built from boxed atoms (allowing zero boxes) and negative formulas by conjunction and diamonds, and the consequent is positive. Thus \(\chi\) is Sahlqvist and canonical.

## 2. Validity on strict causal Minkowski frames

Let a point be \((t,v)\in\mathbb R\times\mathbb R^{n-1}\). Write \(x\ll z\) when \(t_z-t_x>\lVert v_z-v_x\rVert\), and \(x\alpha z\) when \(x\ne z\) and \(t_z-t_x\ge\lVert v_z-v_x\rVert\).

If \(x\alpha y\alpha a\) and \(x\not\ll a\), then
\[
 \lVert v_a-v_x\rVert\le \lVert v_y-v_x\rVert+\lVert v_a-v_y\rVert
 \le(t_y-t_x)+(t_a-t_y)=t_a-t_x=\lVert v_a-v_x\rVert.
\]
All inequalities are equalities. Each time increment is positive because the causal edge is strict. Each displacement norm is therefore positive, and equality in the Euclidean triangle inequality makes the two spatial displacements positive multiples. If also \(x\alpha y\alpha b\) and \(x\not\ll b\), then \(a,b\) lie on the same future null ray through \(x,y\). Distinct points on that ray are \(\alpha\)-comparable. An incomparable fork must therefore have \(x\ll a\) or \(x\ll b\).

If \(x\ll a\) and \(x\alpha q_0\), then \(u=x+\epsilon(q_0-x)\) is strictly between \(x\) and \(q_0\) in \(\alpha\) for \(0<\epsilon<1\). For sufficiently small positive \(\epsilon\), \(u\ll a\) because the chronological past of \(a\) is open at \(x\). This gives \(E_x(a,q_0)\). If instead \(x\ll b\), use \(r_0\) and obtain \(E_x(b,r_0)\). This verifies (1) for all \(n\ge2\).

**Extension to smooth spacetimes.** The same argument at the level of causal relations applies in every smooth time-oriented spacetime in the sense of Marco Lewis and Nesta van der Schaaf, [*Some Results on Causal Modalities in General Spacetimes*, AiML 2026](https://doi.org/10.4204/EPTCS.447.33), [full text](https://arxiv.org/pdf/2606.31927). Their Lemma 4.5 supplies the incomparable-fork claim for such spacetimes: \(a\perp b\) is their spacelike separation. Once \(x\ll a\) is chosen, take an interior point of a witnessing nondegenerate causal curve from \(x\) to \(q_0\), sufficiently close to \(x\) to be in the open chronological past of \(a\), as in their proof of Theorem 4.6. If the tested successor is x itself, then x is reflexive for the after relation, and x serves directly as the intermediate, as in their proof. Otherwise choose the interior point on the causal curve, with both directed subcurves nondegenerate. Use the curve to \(r_0\) in the other case. This gives (1) without changing the hypothesis on the spacetime.

## 3. Seven-point counterframe for the proposed base

Use points \(x,m_1,m_2,m_3,a,b,t\). Let \(x\) see all the other points, \(m_1\) see \(a\), \(m_2\) see \(a,b\), and \(m_3\) see \(b\). Let all points other than \(t\) see \(t\). Put a loop at each point other than \(x\); close transitively and add no other edges.

The frame is serial and transitive. Every pair of successors of a point has \(t\) as a common successor, since \(t\) also sees itself. This is confluence, which validates Suzuki's \(.2\), \(\Diamond\Box p\to\Box\Diamond p\). Every edge \(uRv\) has \(uRvRv\), since \(v\ne x\) is reflexive, validating \(ad=ad_1\), the one-witness density axiom \(\Diamond p\to\Diamond\Diamond p\).

To check \(a\alpha f\), suppose \(wRyRa_0,b_0\), \(a_0\perp b_0\), and \(wRz\). We must have \(E_w(a_0,z)\) or \(E_w(b_0,z)\), by the \(r=q\) case of §1. If \(w\ne x\), reflexivity makes \(w\) itself an intermediate. For a successor \(v\) of \(x\), let \(S_v=\{i:m_iRv\}\). These supports are
\[
 S_{m_i}=\{i\},\qquad S_a=\{1,2\},\qquad S_b=\{2,3\},\qquad S_t=\{1,2,3\}.
\]
Every successor lies at or above some reflexive minimum \(m_i\); hence \(E_x(v,z)\) is exactly \(S_v\cap S_z\ne\varnothing\): go via a common minimum in one direction and via a minimum below an intermediate in the other. The distinct incomparable pairs are pairs of different minima, \(m_3,a\), \(m_1,b\), and \(a,b\). Only \(a,b\) have intersecting supports, and \(S_a\cup S_b=\{1,2,3\}\) meets every nonempty support. This establishes \(a\alpha f\).

Now choose \(y=m_2,q_0=m_3,r_0=m_1\) in (1). Both required intersections are empty, \(a,b\) are incomparable, and the other hypotheses hold. Thus the singleton valuations at \(a,b,m_3,m_1\) falsify \(\chi\) at \(x\). Normal modal proofs are sound for this frame, yielding \(\chi\notin\mathrm{D4.2}+ad+a\alpha f\).

## 4. Minimality of the separating frame

Any transitive, dense, confluent frame validating \(a\alpha f\) but failing \(\chi\) has at least seven points. Choose \(x,y,a,b,q_0,r_0\) witnessing a failure of (1). The point \(x\) is irreflexive, or \(x\) itself would witness \(E_x(a,q_0)\). Two comparable \(x\)-successors are \(E_x\)-related: interpolate below the earlier point by density and use transitivity to reach the later one. Diagonal pairs \(E_x(v,v)\) also hold for every \(xRv\) by density.

The six displayed points are distinct. The points \(a,b\) are incomparable and distinct, so neither equals \(y\). The witness \(q_0\) differs from \(y,a,b\): these three equalities would give \(E_x(a,q_0)\) via comparability, the diagonal, or the intermediate \(y\), respectively. The same argument exchanges the roles for \(r_0\). If \(q_0=r_0\), the old after axiom at the fork contradicts the two failed \(E_x\) claims. All five witnesses are \(x\)-successors by transitivity, hence distinct from the irreflexive \(x\).

Also \(E_x(q_0,r_0)\) fails. If an intermediate \(z\) lay below both, apply \(a\alpha f\) at the original fork and test \(z\). By transitivity, \(E_x(a,z)\) implies \(E_x(a,q_0)\), and \(E_x(b,z)\) implies \(E_x(b,r_0)\), neither allowed. In particular \(q_0,r_0\) are incomparable. Let \(t\) be a common \(R\)-successor of \(q_0,r_0\) by confluence. It is neither \(q_0\) nor \(r_0\) by their incomparability. If \(t=x\) then \(xRq_0Rx\) forces \(xRx\), which would witness \(E_x(a,q_0)\). If \(t=a\) or \(t=b\) then \(q_0Ra\) or \(r_0Rb\), a forbidden comparability. If \(t=y\), then \(q_0RyRa\) yields the first forbidden comparability. The bound seven is therefore sharp.

## 5. Provenance

The base and its geometric validity go back to I. Shapirovsky and V. Shehtman, [*Modal Logics of Regions and Minkowski Spacetime*, J. Logic Comput. 15 (2005), §6](https://doi.org/10.1093/logcom/exi039), [author copy](https://ilyashap.github.io/papers/shapirovsky2005.pdf#page=9). The incomparable-fork and interpolation arguments are not claimed as new. The point is that choosing the timelike branch **before** testing the two independent successors gives a strictly stronger modal formula, with a minimal finite separation. Targeted searches for the exact conjecture and for a strengthening of the 2005 after formula found no prior statement of this separation; the present source explicitly asks it. The public project's main tree at a745aa68cf50a1cf72a8fcc4c23686eb5c660d64 had no preceding solution. No claim of exhaustive priority is made.
