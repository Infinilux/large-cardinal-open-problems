# Regular Boolean sigma tensor products are not functorial

Candidate negative resolution of Fritz–Lorenzin, [*Categories of abstract and noncommutative measurable spaces*, arXiv:2504.13708v2, §2.5 after Definition 2.5.3, p.19](https://arxiv.org/pdf/2504.13708v2#page=19). The question asks whether the regular tensor product induces a symmetric monoidal structure on the category of Boolean sigma-algebras and sigma-homomorphisms. We disprove the canonical functoriality itself.

**Theorem.** There are Boolean sigma-algebras A,B,C and a sigma-homomorphism f:A→C such that no sigma-homomorphism A⊗ʳB→C⊗ʳB extends the two prescribed coordinate maps a⊗1↦f(a)⊗1 and 1⊗b↦1⊗b.

In the source's terminology, D⊗ʳE is the regular sigma-completion of the Boolean coproduct D⊗E. We use two standard properties: its embedding preserves every existing supremum/infimum of the Boolean coproduct, by Definition 2.4.5(ii); and the ordinary Boolean coproduct is order dense in the regular completion, as follows from the Stone-space Baire-meager representation in Proposition 2.4.11. Indeed Baire sets have the Baire property and every nonzero class contains a nonempty clopen set modulo meager sets. Clopen rectangles form a base of the product of the Stone spaces. Thus every nonzero element of D⊗ʳE has a nonzero rectangle d⊗e below it.

Also the coordinate inclusions preserve existing joins and meets. For instance, if b is the supremum of a family b_i in E, 1⊗b is their supremum in the Boolean coproduct: any nonzero rectangle lying below 1⊗b has second coordinate meeting some b_i, so no strictly smaller upper bound is possible. The regular embedding preserves that join. The same argument handles the first coordinate. We shall repeatedly use the countable instances of these facts.

## Construction

Let X=2^N with its usual Cantor topology, A its Borel sigma-algebra, C its quotient by the null ideal for the ordinary fair-coin probability, and f:A→C the quotient sigma-homomorphism. For x∈X set e_x={x} in A; f(e_x)=0. Let a_k={x:x(k)=1} in A and c_k=f(a_k).

Give the same underlying set X the discrete topology, and put Z=X^N with the product topology (the factors now discrete). Set B=RO(Z), the complete Boolean algebra of regular open sets. For n,k∈N and x∈X define clopen elements

b_{n,k}={z∈Z:z(n)(k)=1},    b_{n,x}={z∈Z:z(n)=x}.

With b^1=b and b^0=¬b, we have ∧_k b_{n,k}^{x(k)}=b_{n,x} in B: the intersection is precisely the clopen singleton-coordinate condition. Also ∨_n b_{n,x}=1 for each fixed x, since the union is dense open; every nonempty basic cylinder restricts only finitely many sequence coordinates, and another coordinate may be set to x.

In A⊗ʳB define

d_n = ∧_k [(a_k⊗b_{n,k}) ∨ (¬a_k⊗¬b_{n,k})],     d=∨_n d_n.

For fixed x, intersect with e_x⊗1. Because e_x decides all bits, the coordinate join/meet preservation gives

(e_x⊗1)∧d_n=e_x⊗b_{n,x}.

Distributing over the countable join and using ∨_n b_{n,x}=1 yields (e_x⊗1)∧d=e_x⊗1. Every e_x⊗1 is consequently below d. In the ordinary Boolean coproduct their unrestricted supremum is 1: a nonzero element has a nonzero rectangle a⊗b below it, and any x∈a gives a nonzero intersection with e_x⊗1. This supremum is preserved by the regular sigma-completion, hence d=1.

## Obstruction after the quotient

Suppose F:A⊗ʳB→C⊗ʳB is a sigma-homomorphism extending the prescribed coordinates. Its value at d is forced by the countable formula to be

d′=∨_n d′_n,    d′_n=∧_k[(c_k⊗b_{n,k})∨(¬c_k⊗¬b_{n,k})].

We show each d′_n=0. Otherwise choose a nonzero rectangle r⊗s≤d′_n with r∈C⁺, s∈B⁺. There must be some k for which both r∧c_k and r∧¬c_k are nonzero: if every bit were decided by r, a unique x∈2^N would record those decisions, and r≤∧_k c_k^{x(k)}=f(e_x)=0, a contradiction. At least one of s∧b_{n,k} and s∧¬b_{n,k} is nonzero. Combine that nonzero part with the opposite-bit nonzero part of r. The resulting nonzero rectangle lies below r⊗s≤d′_n but is disjoint from the kth factor defining d′_n, impossible.

Therefore d′=0. Yet d=1, and a unital Boolean sigma-homomorphism sends 1 to 1. This contradiction proves the theorem. ∎

The argument rules out the canonical action of the regular tensor construction on morphisms (and thus the symmetric monoidal structure proposed in the source), without claiming anything about arbitrary unrelated choices of a bifunctor on the same object assignments. It is in ZFC and uses no probabilistic forcing hypothesis: the regular-open algebra above gives all the needed collapse-style relations directly. The source's concrete subcategory and the universal tensor product are not contradicted.

**Audit:** source Definition 2.4.5(ii), Proposition 2.4.11, Definition 2.5.3 and p.19 explicit open question verified; actual WRS 19,716 answers and 13,537 papers, TR complete directory, repository ledgers and precise public title/regular-tensor searches found no direct counterexample. The old nonfunctoriality of regular completions in Remark 2.4.12 is credited; this new obstruction is for tensor products of already sigma-complete algebras and genuine sigma-homomorphisms. Candidate proof awaits outside review; not Lean checked.
