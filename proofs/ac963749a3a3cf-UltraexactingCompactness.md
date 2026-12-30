# An ordinal-definable chain-compactness characterization of ultraexacting cardinals

**Candidate answer to Jonathan Osinski, *Compactness beyond choice and HOD*, [Question 7.4, arXiv:2609.25291v2, §7](https://arxiv.org/html/2609.25291v2#S7), which asks for a compactness characterization of ultraexacting cardinals.** The following gives a relation-type compactness principle for ordinary first-order logic with ordinal-definable theories and filtrations. It characterizes ultraexactness in ZFC; in ZF it characterizes the OD-predicate definition of ultraexactness in Aguilera–Bagaria–Goldberg–Lücke, Definition 3.2. We do not equate ultraexactness to unrestricted first-order compactness, and do not claim new consistency strength.

Use [Aguilera–Bagaria–Goldberg–Lücke, *Large cardinals beyond HOD*, arXiv:2509.10254v1, Theorem B and Theorem 3.1](https://arxiv.org/html/2509.10254v1#S3): in ZFC, an infinite cardinal λ is ultraexacting iff every ordinal-definable subset A of V_{λ+1} admits a nontrivial elementary self-embedding of (V_{λ+1},∈,A) with critical point below λ. For ZF without DC_λ this predicate condition is their stated Definition 3.2.

## 1. Compactness property

Let λ be an infinite cardinal, write U=V_{λ+1}, and use first-order vocabulary symbols indexed by elements of U with finite arity. Include two fixed designated symbols E and P for membership and a unary predicate; their interpretations in every allowed model are the actual (U,∈,A), where A⊆U is fixed. Additional symbols may be interpreted arbitrarily. Syntax and finite tuples are coded within U as specified below. Allow vocabularies of any set size possible with these tokens.

Define CP(λ) to mean:

For every ordinal-definable A⊆U there exists an infinite cardinal μ<λ such that every **ordinal-definable** pair (τ,f), where τ is a vocabulary of the stated form and f:μ→P(Sent(τ)) is an increasing chain of first-order theories, has the following property: if each stage f(i) admits a τ-expansion of (U,∈,A), then the union of the stages admits such an expansion.

The witness expansions need not be ordinal definable. One can equivalently formulate this using models whose fixed two-relation reduct is isomorphic to (U,∈,A), because transporting an expansion through an isomorphism gives an expansion of the designated base. The OD restriction covers all such theories and chains, not just elementary diagrams.

**Theorem.** In ZFC, λ is ultraexacting iff CP(λ). Under ZF the same proof gives CP(λ) iff the OD-predicate definition cited above holds.

## 2. Rank-bounded finite codes

Every element of U is a subset of V_λ. Since λ is an infinite initial ordinal and hence a limit ordinal, for finitely many x₀,…,x_{k−1}∈U we may code their tuple by
    C(x₀,…,x_{k−1})={⟨0,k⟩} ∪ {⟨i+1,y⟩: i<k, y∈x_i}.
Every Kuratowski pair on the right lies in V_λ, since its components have rank below the limit λ and finite pairing adds only finite rank. Thus C belongs to U, uniquely recovers the tuple and its length, and is internally first-order definable in (U,∈) by its displayed membership rule. In particular any elementary self-embedding of U preserves this coding: it fixes the natural-number tags and carries each x_i to its image. The natural number constants and ordinary finite logical/arity tags are fixed. Tokenize vocabulary symbols by a finite code of type/arity and a label from U, and code finite first-order formula trees by repeated finite tuple codes. This yields a set of possible symbols/formulas, each an element of U. Such an embedding carries a formula code exactly to the code of that same formula with its symbols renamed by the embedding. This is immediate by finite induction on the syntax; variable names may use fixed natural-number tags. The tokens for E and P can be chosen from finite codes fixed by every such embedding.

## 3. From ultraexactness to compactness

Suppose the OD-predicate condition holds, and fix A⊆U ordinal definable. Assume toward contradiction that no μ works in CP(λ). For every infinite cardinal μ<λ a counterexample exists consisting of an ordinal-definable vocabulary and chain (τ_μ,f_μ), each stage having an expansion of the fixed base (U,∈,A) but the union T_μ having none. Choose the least OD counterexample tuple using the canonical ordinal-definable wellorder of OD (the usual wellorder by formula and ordinal parameters over rank structures). This is a definable selection of OD objects, not a use of unqualified global choice. The selected family is ordinal definable from λ,A, and A is itself OD, so the following single predicate is OD:
    B={ C(μ,i,φ) : μ an infinite cardinal <λ, i<μ, φ∈f_μ(i) } ⊆ U.
All codes have the required rank by §2.

Apply the OD-predicate characterization to B: there is an elementary self-embedding j of (U,∈,B) with critical point μ<λ. The largest ordinal of U is λ, hence j(λ)=λ and j(μ)>μ lies below λ. Both μ and j(μ) are actual infinite cardinals: the first is a critical point, and cardinality of ordinals below λ is correctly computed in U because any bijection between such ordinals has rank below the limit λ. If needed the critical-point argument is direct: a bijection from a smaller ordinal to μ would be in U, and its image under j would have unchanged domain and all values fixed but a different ordinal range. Thus the counterexample family includes the indices μ and j(μ).

For every φ∈T_μ take i<μ with φ∈f_μ(i). Since j(i)=i and the tuple code is preserved,
    C(j(μ),i,j(φ))=j(C(μ,i,φ))∈B.
It follows that j(φ) belongs to f_{j(μ)}(i), and hence to f_{j(μ)}(μ) because the filtration is increasing and μ<j(μ). By the choice of the latter counterexample, this stage has an expansion M of the original fixed base (U,∈,A). It satisfies j(φ) for every φ∈T_μ. Interpret each symbol occurring in T_μ by the interpretation in M of its j-image token, possible by the finite syntax property of §2 and injectivity of j. The fixed tokens E,P are unchanged. This produces an expansion satisfying T_μ, extending to any unused vocabulary tokens by fixed arbitrary interpretations (e.g. empty relation, constant ∅, or function with value ∅). This does not require the vocabulary as a whole to lie in U, only its individual symbol and formula codes. The expansion contradicts the choice of T_μ. Hence CP(λ) holds.

## 4. From compactness to ultraexactness

Assume CP(λ). Fix any OD A⊆U and choose the cardinal μ furnished by the property. Add a constant c_x for every x∈U and an extra fresh constant c, all uniquely tagged tokens of the form above. Let each stage ξ<μ consist of the full first-order elementary diagram of (U,∈,A) in the constants c_x, together with the formulas c∈c_μ and c_γ∈c for γ<ξ (and, if desired, an ordinal condition on c). The designated E notation is membership in this diagram. The tuple (vocabulary, chain) is OD: the rank U, A, μ and all the tagged tokens have a canonical description and ordinary first-order set-structure satisfaction is definable. Each initial stage has the required expansion by assigning c_x=x and c=ξ. Thus there is an expansion satisfying the union.

The interpretation of the diagram constants defines a first-order elementary self-embedding e:(U,∈,A)→(U,∈,A). It is nontrivial: if all c_x had their original interpretations, the extra c would be an element of μ containing every smaller ordinal, which is impossible. Its critical point is below λ. Indeed an elementary self-embedding of the rank U fixes natural numbers and λ, the largest ordinal. If it fixed all ordinals below λ, the usual rank induction shows it is identity on V_λ: every candidate member of an image at a lower rank is itself fixed, and rank levels below λ are correctly defined and computed in U. It would then fix every subset of V_λ as well, so it would be identity on U. This contradicts nontriviality. Thus there is a moved ordinal below λ and the least is its critical point. (It is not necessary to assert that e fixes every ordinal below the chosen compactness μ.)

We have established the stipulated elementary self-embedding for arbitrary OD A. The cited ABGL characterization proves ultraexactness under ZFC and its OD-predicate version in ZF.

## Scope and provenance

Question 7.4 is open-ended: the result gives one explicit compactness characterization, with the OD restriction and the fixed rank-relation type part of the precise statement. It is not an equivalence for arbitrary non-OD theories. The previously known ABGL predicate characterization is the large-cardinal input; the new step is to package all OD counterexample filtrations into a single rank-coded predicate and use the image stage to contradict their failure. The stated equiconsistency between ultraexacting-cardinal existence and I0 is an already known result of ABGL (their Theorem A), not a newly obtained stronger consistency statement. Osinski v2 still asks Q7.4. The actual WRS source-ID search and TruReTuring corpus searches, author's current publication page, and targeted literature searches found no matching OD relation-type compactness characterization. Candidate proof pending expert review.
