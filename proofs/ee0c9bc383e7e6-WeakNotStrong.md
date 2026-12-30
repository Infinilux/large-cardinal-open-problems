# Weak projections need not be strong

**Candidate complete answers to Questions 5.23 and 5.24** of Spencer Unger and Clement Yung, [*Projections between Ramsey quasi-orders and topological Ramsey spaces*, arXiv:2611.12505v1, PDF p.111](https://arxiv.org/pdf/2611.12505#page=111). Use authoritative PDF numbering (the HTML rendering's numbering is shifted by one). In both examples use the exact Definitions 3.19, 3.23, 5.2 and 5.3.

## 1. Q5.23: a natural continuous weak projection which is not strong

Let R=[N]^∞ be the Ellentuck space with order inclusion and initial-segment finite approximations r_n. Let π be the finite permutation interchanging 0 and 1 and fixing all other natural numbers; define f(A)=π[A]. This is a continuous order automorphism (indeed a projection under Definition 3.23): it is monotone, onto, and for X⊆f(A) take B=π^{-1}[X]⊆A. By Lemma 3.24 it is a weak projection.

Suppose it were a strong projection induced by a homomorphism α of finite approximations. Let a={0}. For every infinite A whose first entry is 0, the prefix-preserving property of α and its induction of f require α(a) to be an initial segment of f(A). But A=N and A'=N−{1} both have this first entry; their images begin with 0 and 1 respectively. The only common finite initial segment is the empty approximation, thus α(a)=∅. By Definition 5.3(2), the restriction of f to [a] must be a projection into [α(a)]=R, in particular its image must be dense/cofinal in R. Every f(B) with B∈[a] contains 1, so no such f(B) is a subset of N−{1}. This contradicts required cofinality. Hence even a simple finite permutation of the underlying Ellentuck coordinates is a weak projection which is not strong.

## 2. Q5.24: weak projectability without any strong projection

Use R as above. Define S as two tagged disjoint copies of Ellentuck space:
```
S={0,1}×[N]^∞,   (i,A)≤(j,B) iff i=j and A⊆B.
```
Put s_0=∅, and for n≥1 put s_n(i,A)=(i,r_n(A)). The finite approximation order is subset inclusion within a tag, and the common empty approximation is below every approximation in this order.

This is an A2-space in the exact sense of the paper. The finite approximations determine objects, lengths and prefixes as in the usual Ellentuck space, with tag determined at the first nonempty approximation. The lower sets in the finite approximation quasi-order are finite, the infinite order is characterized by the approximation order, and the prefix-compatibility axiom reduces to the usual Ellentuck one within a tag (the empty approximation is immediate). The set of approximation sequences is closed in the product of discrete spaces, because a coherent limit has a fixed tag starting from its first nonempty approximation and the ordinary increasing finite sets determine an infinite set. In fact A3 and A4 also reduce to the original Ellentuck amalgamation and pigeonhole axioms within a tag: each basic neighborhood below a fixed object stays in its tag, including with empty prefix. Thus the example does not use atomic or isolated degeneration.

The embedding f:R→S given by f(A)=(0,A) is monotone. If D is a dense open subset of S, its tag-0 slice has dense open preimage in R, because below (0,A) every extension stays in tag 0, and density and openness restrict. Hence f is Alaoglu–Birkhoff convergent and by Definition 3.19 a weak projection.

However, there is no strong projection g whatsoever from R into S. Every strong projection is an ordinary projection by Definition 5.3(2) at ∅, so it is monotone with dense image. R has a largest element N. Monotonicity implies g(A)≤g(N) for every A∈R; therefore all values carry the single tag of g(N). This cannot be dense in S, where every condition in the other tag is incompatible with all image points. Contradiction.

This answers the literal Q5.24, including the given permission for A2-spaces without a largest element (see the discussion after Definition 3.23). It does not claim failure of strong projectability if both spaces are required to have greatest elements or if the weak projection is additionally required to be cofinal; those are stronger formulations not proved here.

## Source and priority

The PDF fixes the exact question numbers and definitions; v1 Nov9 2026, both authors' current research pages and the Dec1 seminar were checked. Actual WRS (12,446 papers), IIS, TR, Transoperability, Luminary indexes, and targeted author/title/ID/aiXiv/Hexagon/GitHub queries found no corresponding solution. The original Ellentuck axioms, projection-to-weak implication, and difference between monotone dense and merely weak projections are known and credited. Both are distinct explicit numbered questions and complete constructions. Bounded audit, external review pending.

## 3. Stronger Q5.24 example: both tops and an ordinary projection

The preceding counterexample is atomless but uses a target without a largest element and a weak map not dense in the other tag. Both restrictions can be removed simultaneously, at the expense of atoms in the target.

Use R=[N]^∞ again. Let S={t,u,v} with u and v incomparable atoms below the greatest element t. Define s_0=∅ and s_n(x)=(x,n) for n≥1, with (x,n)≤fin(y,m) iff x≤y and n≤m, and ∅ below all approximations. This finite closed space satisfies A1–A2 immediately (finite approximation lower sets, infinite order equivalence and prefix compatibility); A3 at a nonempty approximation naming x has [a,A]={x} whenever x≤A and [depth_A(a),A]={A}, while at the empty approximation choose the usual refinement B. A4 at a nonempty approximation is a singleton choice, and at the empty approximation choose an atom below A. Thus it even satisfies A1–A4.

Define f(A)=t when A contains infinitely many even and odd integers, f(A)=u when it has infinitely many even and only finitely many odd integers, and f(A)=v in the opposite case. This is monotone and onto. The projection lifting property holds by refining to an infinite subset of the requested parity when refining to an atom, and doing nothing for t. Hence f is an ordinary projection and in particular weak.

There cannot be a continuous monotone cofinal g:R→S: cofinality and atomhood yield A,C with g(A)=u and g(C)=v. Continuity at A in the approximation topology gives a finite prefix a of A such that every B extending a maps to u. Choose an infinite tail C'⊂C above all elements of a, so monotonicity gives g(C')=v. Now B=a∪C' extends a, and C'⊂B gives v=g(C')≤g(B)=u, contradiction. Any strong projection is continuous by its induced-approximation definition, monotone, and cofinal. Thus none exists. This strengthens the same Q5.24 answer, not a third question.
