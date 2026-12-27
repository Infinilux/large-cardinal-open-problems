# Cyclic prime-power groups are Tarski-prime among finite semigroups

**Independent reproof of Question 2.9; earlier theorem takes priority (not counted as new)** from George M. Bergman, [*On semigroups that are prime in the sense of Tarski, and groups prime in that sense or in the sense of Rhodes*, author's PDF, p.4](https://math.berkeley.edu/~gbergman/papers/prime_semigps.pdf#page=4), [Communications in Algebra 54 (2026), DOI 10.1080/00927872.2025.2578211](https://doi.org/10.1080/00927872.2025.2578211). The question asks whether finite semigroups have any prime objects under direct products. We prove more: every cyclic group of order p^n (p prime, n≥1) is prime in that category. The factors need not have identities or be cancellative.

## Statement

Let N=p^n and S,T be nonempty finite semigroups. If S×T is isomorphic to C_N×U for a semigroup U, then C_N is a direct factor of S or T. Since C_N is nonterminal, this is Tarski-primeness in the sense of Definition 2.1. Write C_N additively.

Transfer translation by 1 in the cyclic coordinate to a bijection σ:S×T→S×T, and the projection onto that coordinate to a homomorphism φ:S×T→C_N. Then σ^N=id, φσ=φ+1, and σ and σ^{-1} are central multipliers:
σ(x)y=xσ(y)=σ(xy) for all x,y in S×T.

By the paper's Corollary 3.3, or directly using idempotents e_S∈S,e_T∈T, write φ(s,t)=α(s)+β(t) with α:S→C_N and β:T→C_N homomorphisms. Directly, α(s)=φ(s,e_T), β(t)=φ(e_S,t); the idempotents map to zero in the cyclic group, and (s,t)(e_S,e_T)=(s,e_T)(e_S,t).

## Step 1. The actions on equivalence classes

Elements a,b of a semigroup are action-equivalent when their left and right multiplication agree on every element. The quotient into equivalence classes is used only to label equal actions; elements in a class need not be equal. A homomorphism to a group is constant on each class, by cancellation in the target after multiplying on either side by any fixed element.

The central multiplier σ induces an independent coordinate permutation on the action-equivalence classes of S and T. To see this, write x=(s,t), y=(u,v). Then
```
pr_S σ(s,t) · u = s · pr_S σ(u,v),
u · pr_S σ(s,t) = pr_S σ(u,v) · s .
```
Fixing v, the right-hand sides depend only on the action class of s, not on t. Thus the output's S-coordinate action class is independent of t and depends only on the class A of s. Denote it by a(A); similarly b(B) on T classes. Applying the same argument to σ^{-1} proves that a,b are permutations inverse to the corresponding induced maps of σ^{-1}. They satisfy a^N=b^N=id. The image of A×B is exactly a(A)×b(B), since both σ and its inverse respect these maps.

For class values α(A),β(B), the equality φσ=φ+1 gives
[α(a(A))−α(A)] + [β(b(B))−β(B)] = 1
for all pairs of classes. Both bracketed expressions are therefore constant, say d,e with d+e=1 in C_N. As N is a prime power, at least one of d,e is a unit modulo N. Exchange S,T if necessary so d is a unit. Then every orbit of a has length N, because an orbit of length h must obey hd=0 and a^N=id.

By the bijection on product classes, finiteness gives
|a(A)| |b(B)|=|A| |B|.
All classes are nonempty, so the ratio |a(A)|/|A| is a fixed positive rational independent of A, being the inverse ratio |b(B)|/|B| for any fixed B. Multiplying it over an a-orbit gives its N-th power 1. Hence each a(A) has exactly the same cardinality as A.

## Step 2. Lift the class permutation while preserving every product

This is the key point beyond a cancellation argument. Let S²={uv:u,v∈S}, T² defined similarly. For s∈S² put
q(s)=pr_S σ(s,t₀)
for any fixed t₀∈T². This definition is independent of the t₀ choice: write s=uv and t=xy∈T². Then
pr_S σ(s,t)=pr_S σ((u,x)(v,y))=pr_S σ(u,x)·v.
The action class of pr_S σ(u,x) is a([u]), independent of x, so the product on the right is fixed independent of t. The definition also cannot depend on the chosen factorization of s because evaluation at t₀ is fixed.

The central multiplier and its inverse preserve S²×T²; indeed σ sends any product xy to the product σ(x)y, and the same applies to its inverse. Repeating the construction for σ^{-1} and composing at σ(s,t) shows that q is a permutation of S² and q^N=id. It maps S²∩A bijectively onto S²∩a(A). Thus the number of nonproduct elements in each class A equals their number in a(A).

For each a-cycle, extend q to a permutation h on the nonproduct elements as follows. Choose arbitrary bijections along the first N−1 consecutive class pairs, and take their composite inverse for the last-to-first map. This is possible by the equal finite counts, including empty residual sets. Doing so on each cycle yields a permutation h of all S, inducing a, extending q on products, and satisfying h^N=id.

Now h is a central multiplier of S: for arbitrary u,v∈S choose arbitrary t,x∈T. Since uv and tx are products,
h(uv)=q(uv)=pr_S σ(uv,tx)=pr_S σ(u,t)·v=h(u)v,
where the last identity follows because both factors multiplying v belong to a([u]). The corresponding calculation using xσ(y) gives h(uv)=u h(v). This uses equality on products, not merely action equivalence of those products.

## Step 3. Split off the cyclic factor

The homomorphism α obeys α(h(s))=α(s)+d because it is constant on classes and h induces a. Normalize α'=d^{-1}α, so α'h=α'+1. Put B=(α')^{-1}(0), a nonempty subsemigroup (e.g. it includes every idempotent).

Define
```
C_N × B → S,    (i,u) ↦ h^i(u).
```
This is well-defined modulo N and bijective with inverse sending s to (α'(s), h^{-α'(s)}(s)). It is multiplicative, since the central-multiplier identity iterated gives h^i(u)h^j(v)=h^{i+j}(uv). Therefore S≅C_N×B. If instead e was selected as the unit modulo N, the symmetric argument applies to T.

This proves the claimed Tarski-primeness for each cyclic prime-power group, and in particular answers the existence question Q2.9 affirmatively. It does not claim this for every finite group or for the category of all infinite semigroups (the source's Theorem 2.7 makes clear why finiteness matters); both Rhodes notions and the other sections' questions are separate.

## Source and priority

Checked the original author's PDF including Q2.9, Definition 2.1, Corollary 3.3 and the negative result for all semigroups, plus current published journal full text and bibliographic record. Actual live WRS paper index, IIS claims, Transoperability timeline, TruReTuring research, Luminary papers, and targeted title/Q2.9/author-site/aiXiv/Hexagon/GitHub queries revealed no directly corresponding prior answer. This is a bounded priority check, not proof of first discovery. The coordinate group-homomorphism decomposition and the source's action equivalence idea are credited; the finite lifting and class-cycle argument supply the candidate proof. The result was independently checked; external review pending.

## Priority correction (2026-12-27)

An additional historical check located McKenzie–McNulty–Taylor, *Algebras, Lattices, Varieties*, vol. 1, §3.2 p.103, stating McKenzie’s 1968 result that every finite directly indecomposable group is prime among finite groupoids. See [McKenzie 1968](https://doi.org/10.2307/1994934). This directly covers finite semigroups (a factor of an associative product is associative). Therefore Bergman's explicit Q2.9 has a substantially earlier answer even though the later paper poses it; this file is retained solely as an independent elementary proof and is not counted among new candidate answers. No claim of novelty or priority is made. The earlier paragraph records the initial bounded search, not the final priority decision.
