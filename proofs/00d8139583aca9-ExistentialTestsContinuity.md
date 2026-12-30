# A single existential test detects every discontinuity

**Source.** Noah Schweber, [Which functions have all the common \(\forall\exists\)-properties of continuous functions?](https://mathoverflow.net/questions/453830/which-functions-have-all-the-common-forall-exists-properties-of-continuous-fu), MathOverflow 453830, 1 September 2023.

**Status.** Exact characterization giving negative answers to both original questions: in the question's sense, \(\forall\exists\)-continuish maps \(\mathbb R\to\mathbb R\) are precisely continuous maps. In fact, even the purely existential tests characterize continuity. The purely universal tests distinguish no functions at all. A previously accepted Lean submission gives a particular Darboux counterexample to the second question; the present result is the stronger general characterization and settles Conway's function itself.

## 1. Definitions

A map \(f:X\to X\) is \(\Gamma\)-continuish if the following holds. For each finite tuple of continuous, finite-arity maps \(\bar h\) on \(X\), and each first-order sentence \(\varphi\in\Gamma\) in the function language consisting of \(\bar h\) and one additional unary map symbol \(F\), if
\[
 (X;\bar h,g)\models\varphi
 \quad\text{for every continuous }g:X\to X,
\]
then \((X;\bar h,f)\models\varphi\).

The auxiliary maps may be chosen differently for different tests, as explicitly allowed by the question. Here \(\exists\) and \(\forall\) refer to sentences with purely existential and purely universal quantifier prefixes, respectively, and quantifier-free matrices.

## 2. Exact characterization on the real line

**Theorem 1.** For \(f:\mathbb R\to\mathbb R\), the following are equivalent:

1. \(f\) is continuous;
2. \(f\) is \(\forall^*\exists^*\)-continuish;
3. \(f\) is \(\forall\exists\)-continuish with just one universal and one existential variable;
4. \(f\) is continuish for sentences having a single existential variable.

**Proof.** Continuity implies all three testing properties by definition. Conversely, suppose \(f\) is not continuous. There are \(a\in\mathbb R\), \(\varepsilon>0\), and a sequence of distinct reals \(a_n\ne a\) converging to \(a\) such that
\[
 |f(a_n)-f(a)|\ge\varepsilon \qquad(n\in\mathbb N).
\]
Indeed, the failure of continuity at \(a\) supplies a point violating the given \(\varepsilon\)-test in every sufficiently small neighborhood; at each step we can make the neighborhood small enough to exclude earlier chosen points.

Let
\[
 A=\{a\}\cup\{a_n:n\in\mathbb N\}.
\]
It is compact (a convergent sequence together with its limit), in particular closed. The following auxiliary functions have the appropriate real domains and codomain and are continuous:
\[
 d(x)=\operatorname{dist}(x,A),\qquad
 c(x)=a,\qquad z(x)=0,\qquad
 H(u,v)=\max\{|u-v|-\varepsilon/2,0\}.
\]
The distance to a nonempty set is 1-Lipschitz, and \(d(x)=0\) holds exactly on \(A\) by closedness. Thus no assumption about nullary function symbols is needed.

Consider the sentence
\[
 \exists x\bigl(d(x)=z(x)\ \land\ x\ne c(x)\
       \land\ H(F(x),F(c(x)))=z(x)\bigr).
 \tag{1}
\]
For every continuous \(g\), the convergence \(a_n\to a\) entails \(g(a_n)\to g(a)\), so sufficiently late \(a_n\) satisfy all three conjuncts. Hence (1) is true in every \((\mathbb R;d,c,z,H,g)\) with \(g\) continuous.

For \(F=f\), the first two conjuncts force \(x=a_n\) for some \(n\). Its distance in output from \(f(a)\) is at least \(\varepsilon\), so the last conjunct fails. Consequently (1) is false for \(f\).

Sentence (1) has only one existential quantifier. Adding an unused universal variable at the beginning, over the nonempty universe \(\mathbb R\), makes it a \(\forall\exists\)-sentence without changing its truth value. It therefore also refutes both kinds of universal-existential continuishness. \(\square\)

The argument chooses auxiliary functions depending on the counterexample \(f\), but once chosen they are fixed while (1) is tested on **every** continuous \(g\). This is exactly the order of quantifiers in the question.

**Corollary 1 (Conway's function).** Conway's base-13 function is not \(\forall\exists\)-continuish. Its everywhere-surjective-on-intervals property implies it is nowhere continuous, so Theorem 1 applies.

**Corollary 2 (the intermediate-value property).** The \(\forall\exists\)-continuish maps are a proper subclass of the Darboux maps. Every continuous map has the intermediate-value property. Conversely, Conway's function takes every value on every nonempty open interval and hence on each nondegenerate closed interval, so it has the intermediate-value property and is not continuous. Corollary 1 excludes it from the continuish class.

## 3. Sharpness among the quantifier classes

**Theorem 2.** Every map \(f:\mathbb R\to\mathbb R\) is \(\forall^*\)-continuish.

**Proof.** Fix any finite tuple of continuous auxiliary maps \(\bar h\). If the universal sentence \(\forall\bar x\,\theta(\bar x)\), with quantifier-free matrix \(\theta\), fails in \((\mathbb R;\bar h,f)\), choose a witnessing tuple \(\bar b\). Evaluate all subterms of \(\theta(\bar b)\) in this structure. Only finitely many evaluations ask for the value of the distinguished unary map \(f\). Record the finite set \(S\) of arguments of these calls and \(f|_S\). This is a consistent finite partial function even if some arguments are repeated.

There exists a continuous \(g:\mathbb R\to\mathbb R\) agreeing with \(f\) on \(S\), for example by sorting its arguments and interpolating linearly between consecutive arguments, extending constantly on the two exterior half-lines. For \(S\) empty simply choose a constant function. Induction on the finitely many subterms shows that replacing \(f\) by \(g\) preserves every term value at \(\bar b\): ordinary auxiliary functions receive unchanged arguments, and each occurrence of \(F\) receives one of the recorded arguments. Consequently \(\theta(\bar b)\) is false with \(F=g\) too. The universal sentence could not have been true for every continuous map. \(\square\)

In this family-of-tests setting, zero quantifiers, and even arbitrary pure universal prefixes, have no power to distinguish continuous from discontinuous maps. One existential quantifier already makes the distinction exact.

This conclusion concerns continuishness as defined in the source, not the problem of expressing continuity by one first-order sentence in a fixed finite language. In particular, the auxiliary distance function in (1) can vary with the discontinuity witness. The finite-evaluation technique in Theorem 2 is closely related to the finite-partial-function/finite-flexibility arguments already discussed by Joel David Hamkins and Noah Schweber in the linked [MathOverflow question 453146](https://mathoverflow.net/questions/453146/quantifier-complexity-of-the-definition-of-continuity-of-functions). We do not claim that technique as new or purport to settle the distinct single-sentence question.

## 4. Optional extension to metric spaces

**Theorem 3.** If a metric space \((X,d_X)\) admits a nonconstant continuous path, every \(\exists\)-continuish (and hence every \(\forall\exists\)-continuish) self-map of \(X\) is continuous.

**Proof.** A nonconstant path restricts and reparametrizes to a continuous \(q:[0,1]\to X\) with \(q(0)\ne q(1)\). The set \(q^{-1}(\{q(0)\})\) is closed in \([0,1]\) and contains 0 but not 1. Its maximum \(t_0\) exists and is less than 1. Put
\[
 p(t)=q(t_0+(1-t_0)t).
\]
It is continuous and satisfies \(p(t)=p(0)\) exactly when \(t=0\).

For a discontinuous \(f:X\to X\), choose \(a_n\to a\), \(a_n\ne a\), and \(\varepsilon>0\) such that \(d_X(f(a_n),f(a))\ge\varepsilon\). The set \(A=\{a\}\cup\{a_n:n\in\mathbb N\}\) is again compact by convergence of the sequence, hence closed because \(X\) is metric. Define the continuous \(X\)-valued auxiliary functions
\[
 \begin{aligned}
 D(x)&=p\bigl(\min\{1,\operatorname{dist}_{d_X}(x,A)\}\bigr),\\
 C(x)&=a,\qquad Z(x)=p(0),\\
 B(u,v)&=p\bigl(\min\{1,\max(d_X(u,v)-\varepsilon/2,0)\}\bigr).
 \end{aligned}
\]
By the unique preimage property of \(p(0)\), the equality \(D(x)=Z(x)\) is equivalent to \(x\in A\), and \(B(u,v)=Z(x)\) is equivalent to \(d_X(u,v)\le\varepsilon/2\). The same sentence (1) with \(D,C,Z,B\) replacing \(d,c,z,H\) holds for all continuous \(g:X\to X\) by \(g(a_n)\to g(a)\), and fails for \(f\). Adding a dummy universal variable again gives the claimed implication for universal-existential continuishness. \(\square\)

## Literature and priority

- Original question MO453830, dated 2023, currently has no posted answer.
- Public [LeftToSolve record mo-453830](https://lefttosolve.com/p/mo-453830), submission [PR 241454](https://github.com/lefttosolve2/open-math-agents/pull/241454), reports a Lean-accepted formal result by @Masquer, 10 December 2026. The exact formal statement asserts a fixed-point sentence holds for every continuous real map, and some Darboux real map fails that sentence. This is an earlier Darboux counterexample to part of the source. It is credited here and not presented as a new answer. The submitted statement does not quantify over all discontinuous maps and does not treat Conway's particular function.
- The current proof is a different, uniform characterization, deriving Conway's negative case and the full class of functions, with a single existential witness per test.
- Exact-ID/title searches of the source, repository, WRS index and publicly indexed Hexagon/Aixiv pages did not reveal a prior instance of the full characterization. No exhaustive priority claim is made.
