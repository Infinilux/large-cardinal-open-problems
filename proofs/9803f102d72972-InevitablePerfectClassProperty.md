# The perfect-class property at every level of forcing-potentialist inevitability

**Status:** prior-backed correction of the negative assertion following Corollary 19 in Scambler–Straffelini, with a direct set-forcing proof of the translated ZFC scheme. This is **not** a claim of priority for full projective regularity in class-collapse models; the key earlier result is Regula Krapf's 2017 dissertation. It is also not a claim of new determinacy or of the ordinary unrelativized PSP in ZFC.

## 1. Source and earlier result

Christopher Scambler and Cesare Straffelini, [*Set-theoretic inevitability*, arXiv:2610.31040v1, §3 pp.9–10](https://arxiv.org/html/2610.31040v1#S3), give the exact perfect-**class** formulation in the set-theoretic language: every definable real class is countable or contains a perfect subclass, with the latter witnessed by a tree code whose every path belongs to the class. They distinguish the parameter-free and parameter-allowed (boldface) schemes. Their Theorem 18 and Corollary 19 show Π¹₁ and Σ¹₂ PSP are ZFC-inevitable. Immediately after Corollary 19 they assert that boldface Π¹₂-PSP is not ZFC-inevitable, with its argument omitted, and repeat that statement at the start of §4. The arXiv HTML explicitly typesets the boldface pointclass; this is not merely a lightface/boldface ambiguity.

There is an earlier result that must be credited before assessing this claim. Regula Krapf, [*Class forcing and second-order arithmetic*, doctoral dissertation, Bonn, 2017, §5.3, Theorem 5.3.7, printed pp.123–124](https://jdh.hamkins.org/wp-content/uploads/2017/01/Regula-Krapf-dissertation-Bonn-2017.pdf#page=132), proves that every projective class in the all-ordinals collapse extension of a countable transitive ZFC model has the perfect set property. Her Corollary 5.3.8 gives equiconsistency of SOA plus full projective topological regularity with ZFC. She explicitly credits Solovay and Kanamori's standard fusion technique. Her stronger equiconsistency with ZFC plus sharps for all sets of ordinals (Theorem 5.3.12) additionally includes Π¹₁-determinacy, not Π¹₂-PSP alone.

Krapf's result already exposes tension with the later paper's claim, in view of the class-collapse characterization in its Theorem 26. Rather than rely on a countable-transitive-model assumption or infer formal ZFC provability from the model construction, we give a direct proof of the ZFC modal statement using only ordinary set forcing. The proof is the fusion argument in potentialist form; we credit the earlier proof and do not count the collapse-model regularity result as an original discovery.

**Theorem.** For every first-order membership formula φ(x,a_1,...,a_k), ZFC proves the forcing-potentialist translation of its perfect-class property, universally closed over the parameters. In particular **all boldface projective PSP schemes, including Π¹₂-PSP, are ZFC-inevitable** in the sense of the source.

## 2. Exact formula and its translation

Write a for a finite tuple of parameters, and put ψ(x,a)=φ^◇(x,a), using the paper's forcing-potentialist translation (the superscript ◇ denotes the recursive translation, rather than merely prefixing a formula by a modal diamond). Two source facts are used:

* Lemma 10: for any formula ρ, ZFC proves ρ^◇ ↔ ◇ρ^◇ ↔ □ρ^◇. In particular its truth or falsity with ground parameters is preserved to all further set-forcing extensions.
* Lemma 11: a bounded-quantifier formula is equivalent to its potentialist translation.

Use the Cantor real representation x⊆ω, consistent with the paper's projective-formula convention. A class of such reals is countable if it is the exact range of a function e whose domain D is a subset of ω. This includes the empty and finite cases. Let Enum(D,e) say that D⊆ω and e is a function with domain D and real values. Membership in ran(e), and this function-and-domain condition, are expressible using bounded quantifiers with D,e,ω. For instance the possible coordinates of an ordered-pair element of e are bounded by the unions of e. We need only the usual set-coding of finite pairs, not a set of all reals.

Take a tree T coded by a subset of ω, via an arithmetic coding of finite binary words. Let Perf(T) say that T is nonempty, closed under initial segments, and every node has two incompatible extensions in T. Let Br(x,T) say that x⊆ω and all its finite binary prefixes belong to T. Both are arithmetic in the real codes, equivalently bounded by ω and T. A nonempty perfect tree in this sense has a perfect class of paths; the source uses the same definition, allowing Baire-space codes. If Baire space rather than Cantor space is preferred, the identical proof below uses finite sequences of natural numbers and a binary splitting tree inside them.

For fixed parameters a, the precise perfect-class sentence is the disjunction
```
  ∃D ∃e [Enum(D,e) ∧
          ∀x (x⊆ω → (φ(x,a) ↔ x∈ran(e)))]
  OR
  ∃T [Perf(T) ∧ ∀x (Br(x,T) → φ(x,a))].
```
The first disjunct expresses equality with the countable range, rather than merely a covering by it. Thus it is valid even if the intended countability convention requires exact enumeration.

Under the translation, the first disjunct becomes
```
◇∃D ◇∃e [Enum(D,e) ∧
          □∀x (x⊆ω → (ψ(x,a) ↔ x∈ran(e)))],
```
and the second becomes
```
◇∃T [Perf(T) ∧ □∀x (Br(x,T) → ψ(x,a))].
```
All arithmetic and bounded predicates have been simplified using Lemma 11. If ω is made an explicit parameter for these bounded statements, it is preserved by forcing; the standard characterization of ω also has a preserved witness (as already used in the source's Theorem 12). We will prove one of these disjuncts in every ZFC universe with any fixed ground parameters a. Universally closing the original sentence over the parameters translates to a finite string of □∀ quantifiers; the uniform statement over all ZFC forcing extensions proves those prefixes as well. Restricting parameters to reals gives exactly the source's boldface scheme.

## 3. First case: no possible new qualifying real

Work in a ZFC universe V with the fixed set parameters a. Let R=(2^ω)^V be its set of reals. Suppose there is no set forcing over V which can give a real outside R satisfying ψ(x,a); equivalently
```
¬◇∃x (x⊆ω ∧ x∉R ∧ ψ(x,a)).
```

The set
```
S = { x∈R : V models ψ(x,a) }
```
exists in V by ordinary Separation, since for a fixed formula the iterated forcing translation is a first-order formula (set-forcing assertions have a definable forcing relation). In every further set-forcing extension of V the ψ-qualifying reals are exactly the same set S: there are no new ones by the case hypothesis, and for old reals membership is invariant by Lemma 10.

Force to make S countable (if already countable use the trivial forcing). Choose a subset D of ω and a bijection from D to S, including D=e=∅ if S is empty. In this extension Enum(D,e) holds and the boxed universal statement in the first translated disjunct holds by the preceding invariance, since any further extension is again a set-forcing extension of V. The diamond-existentials are witnessed in this extension (and, if necessary for the second diamond, by the trivial forcing there). This proves the translated countable alternative exactly, without using power set in any collapsed limit model.

## 4. Second case: a possible new qualifying real

Suppose instead there is a set forcing P, a P-name τ and p∈P such that
```
p forces (τ⊆ω ∧ τ∉check R ∧ ψ(τ,check a)).
```
This follows from the forcing theorem applied to the negation of the first case. All conditions, names and forcing relations used in what follows are those of ordinary set forcing P over V.

### 4.1 Splitting the name below every extension of p

For every q≤p, there must be some integer k whose bit of τ is not decided by q in V. Otherwise the forcing relation would define in V a real r by the bits that q forces, and q would force τ=check r. This contradicts q≤p and p forcing τ∉check R. Therefore each q≤p has two extensions forcing different values at some integer coordinate. This gives binary splitting of the possible values of τ below every such q.

Moreover, for each finite number L, every condition below p can be strengthened to decide the first L bits. These two facts are facts about the ground forcing relation on ground sets, so their witnesses remain available after any additional forcing. The needed fragment of that relation (decisions of finitely many bits and incompatibility of prefixes) can itself be recorded as a set in V.

### 4.2 Build a perfect tree in one set extension

Let ℐ be the set in V of all its dense subsets of P. Force over V with a set-sized collapse making ℐ countable, and call the resulting universe W. In W enumerate all the old dense sets as (D_n)_{n<ω}, repetitions allowed.

In W construct a binary system of conditions and finite binary words
```
(q_s,u_s)_{s∈2^{<ω}}
```
and strictly increasing integers L_n, so that at level |s|=n:

* q_s≤p and q_s forces τ restricted to L_n equals the ground finite word u_s;
* |u_s|=L_n;
* q_{s0},q_{s1}≤q_s and u_{s0},u_{s1} are incompatible extensions of u_s;
* the two children q_{s0},q_{s1} lie in D_n.

Start with q_∅=p,u_∅=∅,L_0=0. Use §4.1 to split each of the finitely many q_s at level n. Choose a single new length L_{n+1}>L_n larger than all splitting coordinates at that level; refine each split condition to decide the first L_{n+1} bits. Then strengthen it into D_n by density and preserve all finite decisions. The two child words remain incompatible. This is a recursion on ω among the ground sets enumerated in W.

Let T be the set of all finite binary prefixes of the words u_s. This is a real-coded tree in W. It is nonempty and every node extends to a splitting pair by the construction. The common lengths L_n ensure that every infinite path x through T, **in W or in any further extension**, determines a unique branch z∈2^ω with x restricted to L_n equal to u_{z restricted to n} for every n. To check this explicitly, any prefix of x of length L_n in T is one of the words at level n (each longer word has a level-n ancestor and earlier words are shorter), and distinct words at level n are incompatible. The unique node indices are nested by the same reasoning.

Thus Perf(T) holds in W. Importantly, we next prove the universal path statement in *all* further extensions, not just for paths already present at this stage.

### 4.3 Every later path is qualifying

Let W' be any further ordinary set-forcing extension of W and let x be a real path through T there. Decode its branch z within W'. In W' the set
```
g_z = {q∈P : ∃n (q_{z restricted to n}≤q)}
```
is a filter on the ground P. It is upward closed, directed by the descending chain, and meets every dense subset of P in V, since the level n+1 condition belongs to D_n. Hence it is P-generic over V. In particular the ground name evaluates to τ^{g_z}=x by all the finite-prefix decisions; and since p∈g_z,
```
V[g_z] models ψ(x,a).
```

Now W' is an ordinary set-forcing extension of V (two-step iteration), and it contains g_z. Consequently V[g_z] is an intermediate generic extension of V inside W'. By the standard intermediate-model theorem (or the complete Boolean algebra obtained from a name for g_z), W' is itself a set-forcing extension of V[g_z]. All models in this application have the same ordinals; V[g_z] is an ordinary ZFC set-generic extension of V, not an arbitrary inner model lacking Power Set. Lemma 10 therefore implies
```
W' models ψ(x,a).
```
The argument applies to an arbitrary further set forcing over W and every resulting path. It establishes
```
W models □∀x (Br(x,T) → ψ(x,a)).
```
The tree code T and its perfectness are preserved by these further extensions, because the latter is arithmetic in the same tree. Thus the collapse to W is a witness to the diamond-existential in the second translated disjunct.

All uses of generic extensions in this proof are set forcings. The last intermediate-model application is available in the ordinary Boolean-valued ZFC proof, not contingent on the existence of a countable transitive model: a name for g_z in the two-step extension meets every dense subset from the fixed ground set ℐ, giving the usual complete Boolean algebra embedding (below a condition forcing its genericity) and quotient factorization. Thus the generic-extension argument is a proof by the ordinary forcing theorem of the translated ZFC sentence itself.

## 5. Conclusion and scope

In every ZFC universe one of the two cases holds. The first gives exactly the translated countable alternative and the second gives exactly the translated perfect-class alternative. The argument is uniform in the original formula φ and its finite tuple of set parameters, so it is valid at every projective level and for all real parameters as required by the source. In fact the formula may have arbitrary first-order complexity and arbitrary set parameters. This proves the stated ZFC scheme.

The proof uses Lemmas 10–11 of Scambler–Straffelini and ordinary forcing, but neither their Shoenfield (Theorem 16) argument nor their class-collapse equivalence (Theorem 26). The source's quoted boldface Π¹₂-PSP noninevitability claim therefore cannot hold under its own definitions and Lemma 10. The previously known class-collapse result of Krapf already points to this correction; the contribution here is the direct set-forcing modal derivation of formal inevitability, without needing to pass from CTM class-collapse models to ZFC provability.

It also clarifies the difference between (i) ordinary PSP in an arbitrary ZFC model, (ii) PSP for all definable classes in the source's SOA/inevitability interpretation, and (iii) determinacy. We prove only (ii); neither ordinary PSP in ZFC nor projective determinacy follows. There is likewise no implication that sharps ordinarily exist in the ground universe; Krapf's stronger lower-bound theorem involves the additional determinacy hypothesis. We make no claim here about the possible lower bounds for inevitability of projective determinacy, or about the separate complete-convergent-chain question of §6.

## 6. Prior search and publication scope

The only indexed arXiv version (v1, 22 Oct 2026), §3 exact boldface typography and §1 Lemmas 10–11 were checked directly in both PDF and HTML. The author's current publication page lists the article as accepted for *Review of Symbolic Logic* (2026+); no published correction to the specific Π¹₂-PSP assertion was located. Exact source/title/author searches also identified Krapf's dissertation Theorem 5.3.7 and Corollaries 5.3.8 and 5.3.12; these are explicitly credited above. The existing repository's separate §6 result concerns the cardinality of convergent unions and does not overlap with this correction. This is a correction and simplification using prior standard mathematics, **not** a novelty claim for the previously established consistency/class-collapse result. Independent mathematical and source audit passed; no human peer review or formalization is claimed.
