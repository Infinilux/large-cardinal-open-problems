# A low-complexity infinite-generator left-distributive algebra with elementary left translations

**Question and hypothesis.** Cramer, Ho, Miller Edwards and Trang, *Free Left Distributive Algebras and a Canonical Extension*, [arXiv:2604.08768v1, Question 67, p. 34](https://arxiv.org/pdf/2604.08768v1#page=34), asks in particular whether there is a (simply definable) left-distributive algebra embedding the free two-generator algebra A₂ in which application is elementary. We answer this explicit existence subquestion affirmatively, assuming exactly the same large-cardinal hypothesis used in the source's Theorems 36(1), 50 and 59: a nontrivial elementary embedding V_{λ+1} → V_{λ+1} (I1).

In fact, under this hypothesis we construct a countable algebra embedding the free algebra A_ω on countably many generators, all of whose left translations are elementary embeddings, whose automorphism group acts transitively on its underlying set, and which has a fixed presentation computable in the ordinary halting problem 0′. The construction does not require choosing an arbitrary ultrafilter, a large-cardinal embedding as a parameter of the new algebra, or the full first-order truth set of the source algebra C₁.

## 1. Inputs and finite satisfiability

The language of left-distributive algebras (LDAs) contains a single binary function symbol · . Its equation is

\[
 a\cdot(x\cdot y)=(a\cdot x)\cdot(a\cdot y).
\]

For n≤ω, let A_n be the free LDA on n generators. The source defines the direct-limit algebra C₁ in Definition 48, p. 24; its first copy of A₁ embeds into C₁.

We use three stated results from the source under I1:

- Theorem 36(1), pp. 16–18: A_ω and A₁ have the same existential first-order theory in the LDA language.
- Theorem 50, p. 25: every left translation in C₁, t↦a·t, is an elementary embedding C₁→C₁.
- Theorem 59, p. 29: for every a,b∈C₁ there is an automorphism sending a to b.

The first result implies the following exact finite approximation fact. Suppose t_1,s_1,…,t_k,s_k are LD terms in a finite number of variables such that each t_i and s_i represents a different element of A_ω when evaluated at the corresponding free generators. Then

\[
 A_1\models \exists\bar x\bigwedge_{i=1}^k t_i(\bar x)\ne s_i(\bar x).
\]

Indeed the free generators witness this existential sentence in A_ω, so Theorem 36(1) transfers it to A₁. The same witnesses also belong to C₁ since A₁ embeds as a subalgebra; the inequalities are quantifier-free. This argument concerns **finite simultaneous** lists of inequalities, not merely separating each pair by unrelated witnesses.

## 2. A recursively axiomatized theory

Work in the countable expanded language with ·, distinct constant symbols c_0,c_1,…, and two ternary function symbols G and H. We define a theory T as follows.

**LD:** the left-distributive equation above.

**Elementary translations:** for every formula φ(x_1,…,x_r) in the *pure* binary-operation language (whose free variables are among the displayed variables), include

\[
 \forall a\forall x_1\cdots\forall x_r
 \bigl(\varphi(x_1,\ldots,x_r)
 \leftrightarrow
 \varphi(a\cdot x_1,\ldots,a\cdot x_r)\bigr).
\]

Here a is fresh, bound variables are renamed to avoid capture, and substitutions affect only free occurrences. Parameters in an elementary-embedding test are included as additional displayed variables; they too are translated. Thus this is the full first-order elementarity schema, not just preservation of equations or existential formulas. In particular the equality instance gives injectivity. No elementarity in the expanded language with named constants or G,H is required.

**Free generators:** for each pair of finite terms t,s on the variable set {x_n:n<ω} that are unequal modulo the LD identity, include

\[
 t(c_0,c_1,\ldots)\ne s(c_0,c_1,\ldots).
\]

Only finitely many constants occur in any one such sentence. LD itself ensures all positive equational identities valid in the free algebra, so there is no need for an additional positive diagram.

**Homogeneity:** put G_{a,b}(x)=G(a,b,x), H_{a,b}(x)=H(a,b,x), and include the finite list of universal axioms

\[
\begin{aligned}
 H_{a,b}(G_{a,b}(x))&=x,\\
 G_{a,b}(H_{a,b}(x))&=x,\\
 G_{a,b}(x\cdot y)&=G_{a,b}(x)\cdot G_{a,b}(y),\\
 G_{a,b}(a)&=b .
\end{aligned}
\]

These merely encode a chosen automorphism of the pure LDA for every ordered pair (a,b), with an inverse. In any model they imply that the automorphism group of the pure reduct acts transitively. The symbols G,H are subsequently discarded.

### Effectivity of T

The elementarity schema is effectively enumerable, as are the finite auxiliary axioms. The word problem for free LDAs is decidable; see Dehornoy's [*Construction of self-distributive operations and charged braids*, Proposition 3.2, p. 11](https://dehornoy.lmno.cnrs.fr/Papers/Dfn.pdf#page=11) for the arbitrary-generator realization. In any case it suffices to use just the classical one-generator decision theorem together with Theorem 36(1), as follows. On input t,s involving finitely many variables, dovetail two effective searches:

1. Enumerate finite equational derivations using LD, looking for one proving t=s.
2. Enumerate all finite tuples of terms in one generator and substitute them for the variables of t,s. Using the one-generator word-problem decision procedure (Dehornoy–Laver; see [survey, §2, Theorems 2.1 and 2.10](https://dehornoy.lmno.cnrs.fr/Surveys/Dgs.pdf#page=25), the latter explicitly under I3, which is weaker than the source hypothesis I1), look for a substitution making t,s unequal in A₁.

If t=s in A_ω, the first search terminates by the free term-algebra construction and the second cannot terminate. If t≠s in A_ω, the second search terminates by the finite approximation fact (with k=1) and the first cannot terminate. Consequently even the one-generator word-problem result suffices here under the stated I1 assumption. The inequations in the free-generators scheme form a recursively enumerable set. In particular a single algorithm enumerates T; no large-cardinal oracle is involved.

### Consistency of T under I1

Let T_0⊆T be finite. Its free-generator requirements are finitely many inequations. Section 1 gives simultaneous values for the finitely many constants involved in the embedded copy of A₁ inside C₁; assign any fixed element to other constants.

Interpret the remaining function symbols in C₁ by choosing, for each pair (a,b), an automorphism G_{a,b} of C₁ sending a to b, and taking H_{a,b} to be its inverse. Such automorphisms exist by Theorem 59. This temporary expansion of C₁ uses ordinary Choice, which is allowed since our ambient hypothesis is ZFC+I1, and satisfies the finite homogeneity axioms. It also satisfies all instances of the elementary-translation schema by Theorem 50. Since the universe is an LDA, it follows that the expansion satisfies T_0.

Every finite subset of T is satisfiable. By first-order compactness T is consistent. This already proves existence, but we now make the resulting algebra explicit at a low definability level.

## 3. A fixed 0′-computable model

Fix effective Gödel numberings of terms, formulas and finite proofs in the countable language. Build the ordinary Henkin language by successive countable layers of fresh constants: for every existential sentence ∃x ψ(x) in a layer, put in the next layer a distinct new constant h_ψ, and add the axiom ∃x ψ(x) → ψ(h_ψ). At every finite collection of these additions, freshness gives consistency preservation; thus the full Henkin expansion T^H is consistent and recursively axiomatized. Every existential sentence in the eventual language has a Henkin witness axiom.

Enumerate all sentences θ_0,θ_1,… of this fixed Henkin language without choice. Recursively, having made finitely many decisions Γ_n, append θ_n if

\[
 T^H\cup\Gamma_n\cup\{\theta_n\}
\]

is consistent, and otherwise append ¬θ_n. This consistency test is computable in the ordinary halting problem 0′: inconsistency of a recursively axiomatized theory together with a finite list is witnessed by a finite proof of contradiction, and existence of such a proof is a recursively enumerable condition. Every step preserves consistency; the union is a complete consistent Henkin theory T*. The set of sentences in T* is decidable in 0′ by running the specified construction until the relevant sentence is decided. Equivalently, one may take the deductive closure, which has the same decisions by completeness and consistency.

Use the canonical Henkin term model. Two closed terms u,v represent the same element exactly when T* contains u=v. Choose the least Gödel-numbered closed term in each such equivalence class. Let D have these chosen codes as its underlying set and define u·_D v to be the least code of a term equivalent in T* to the formal term u·v. This is well-defined by the equality axioms. Membership in the domain and the operation are computable in 0′, since the tests use the 0′-decidable theory and search just for a least representative. The same construction interprets the other expanded function and constant symbols. The standard Henkin truth lemma (proved by first-order formula induction, using the witness axioms at the existential step) makes this expanded term model a model of T. No arbitrary model or ultrafilter search remains in the definition of D.

Thus D is an explicitly and parameter-freely defined countable LDA, with a presentation recursive in 0′ (hence hyperarithmetical, indeed Δ²₀). It is infinite by the free-generator requirements; if desired its domain can be effectively renumbered to ω relative to the same oracle. The coding conventions can be fixed once and for all. Different choices of routine effective numberings are not claimed to give isomorphic algebras.

## 4. Exact scope

By freeness there is a unique LDA homomorphism A_ω→D sending the nth free generator to the interpretation of c_n. Every pair of unequal free terms remains unequal by T, so this homomorphism is injective. In particular A₂ and every finitely generated free LDA embed in D.

For every a∈D the left translation x↦a·_D x is elementary in the pure LDA language by the full schema from §2. The interpretations of G,H also demonstrate an automorphism sending any a to any b in the pure reduct. This proves the existence of the requested simply definable algebra, and strengthens the requested two-generator embedding to a single countable algebra accommodating countably many free generators and transitive singleton homogeneity.

A further ordinary compactness consequence, if low effective complexity is not required, is that one can demand an elementary copy of C₁ in the new algebra as well: add its full elementary diagram with new disjoint names. For each finite fragment, interpret those names by their original C₁ elements and use §1 for the other constants, with no cross constraints. The resulting model contains C₁ elementarily and A_ω as a subalgebra. This optional refinement uses the complete diagram and is not needed for the 0′ presentation above.

We have answered the precise existence subquestion of Question 67 under the paper's original large-cardinal hypothesis. We do **not** claim that this algebra is a canonical direct limit like C₁, that it satisfies every proposed universality property for arbitrary sets of rank embeddings, or that I1 can be removed (Question 66). The extra homogeneity here is precisely transitivity on individual elements, as in the source's Theorem 59, not an assertion about arbitrary finite subalgebras.

## 5. Why the literal fixed-generator direct limit does not work

There is a complementary ZFC obstruction to simply copying Definition 48 with two or more free generators. Let I be a set with distinct labels 0 and 1, and let A_I be the free LDA with generators x_i for i∈I. Consider the direct limit D_I of the sequence

\[
 A_I\xrightarrow{L_{x_0}}A_I\xrightarrow{L_{x_0}}A_I
        \xrightarrow{L_{x_0}}\cdots ,
 \qquad L_{x_0}(t)=x_0\cdot t .
\]

The transition maps are homomorphisms by LD. This literal fixed-generator analogue of C₁ cannot have all left translations elementary.

To prove this without any large-cardinal assumption, let N^{(I)} denote the finitely supported vectors of natural numbers with coordinates indexed by I, and write e_i for the vector which is 1 at coordinate i and zero elsewhere. Give B=I×N^{(I)} the operation

\[
 (i,v)\cdot(j,w)=(j,w+e_i).
\]

It is an LDA: for elements (i,v),(j,w),(k,u), the two sides of the LD law are respectively (k,u+e_j+e_i) and (k,u+e_i+e_j), which agree. The universal property of A_I gives an evaluation homomorphism into B sending x_i to (i,0). The image under this evaluation of the stage-zero x_1, when transported through n transitions, is (1,n e_0), as each transition adds one e_0 and preserves the right-hand label. On the other hand the square of any element (j,w) of B is (j,w+e_j). In particular every square with label 1 has coordinate 1 at least one.

If the direct-limit image a of the stage-zero x_1 had a square root b, represent b at some finite stage m. The equality b·b=a in the direct limit would hold after transporting both representatives to a common later stage n≥m. Their evaluations in B would therefore be equal. This is impossible: the transported representative of a evaluates to (1,n e_0), whose coordinate 1 is zero, whereas any square with that label has positive coordinate 1. This also shows that no injectivity assumption on the transition maps is needed for the obstruction.

Consequently the parameter formula ∃u(u·u=a) is false in D_I but ∃u(u·u=a·a) is true there, witnessed by a itself. The translation L_a takes a to a·a and cannot be elementary. This explains a concrete limitation of the most literal direct-limit construction; our positive answer in §§1–4 instead constructs a low-complexity model by finite satisfiability. We do not assert that every possible varying-transition direct limit fails.

## Independent audit and prior-work scope

The reviewer verified arXiv:2604.08768v1 Question 67, Theorems 36(1), 50 and 59, the finite simultaneous inequation transfer, recursive enumerability and Henkin construction with 0′, the pure-language elementary translations, automorphism expansion, and the fixed-generator direct-limit obstruction. The mathematical audit passed. Bounded searches of the exact source, author subsequent work and Hexagon found no matching solution (three targeted Hexagon queries zero records). This is a candidate affirmative answer to the explicit existence subquestion under I1, not the full canonical many-generator analogue or the ZFC-alone question, and not a claim of absolute priority or peer/Lean review.

## Related upper-bound supplement

[paper/I2ExistentialEquivalence.md](paper/I2ExistentialEquivalence.md) proves the existential-equivalence conclusion of source Th36(1) from the weaker I2 hypothesis via almost-disjoint inverse-limit rank embeddings. This does not lower the I1 assumptions of the separate application/homogeneity theorems in the present Q67 proof or resolve Q66. Workshop prior credited; independent audit passed. [Main d939312](https://github.com/Infinilux/xiaoti-kuangzuo/commit/d939312f9ab5bb0a0613f21458c3c6879253e0d0).
