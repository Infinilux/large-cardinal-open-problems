# Club Berkeley cardinals and fixed-level sort-logic chain compactness

Native ZF formalization of the proof in [`../paper/ClubBerkeleyCompactness.md`](../paper/ClubBerkeleyCompactness.md), answering Jonathan Osinski, *Compactness beyond choice and HOD*, [Question 7.3](https://arxiv.org/html/2609.25291v2#S7). The target is the equivalence of club Berkeleyness and compactness for every fixed finite level of sort logic, with relation type as in §4 and actual increasing chains as in [Definition 4.3(1) and Theorem 4.9](https://arxiv.org/html/2609.25291v2#S4). The exact syntax and semantic conventions are compared to the author's [dissertation, Definitions 1.1.1–1.1.2 and §1.2.4, Definition 1.2.12](https://jonathanosinski.github.io/dissertation.pdf#page=31).

## Endpoint and scope

The final target is `YesMetaZFC.SetTheory.Internal.question7_3_full_carrier` in `SortLogicClubBerkeleyQuestion7_3.lean`:

```lean
theorem question7_3_full_carrier (k : Nat) {ω lam}
    (hω : M.IsOmega ω) (reg : M.IsRegularCardinal I lam) :
    CbBerkeley Z ω lam ↔ SLUnionExactFixedLevelCompact Z k ω lam
```

Here `M` is **any** set-theoretic structure satisfying ZF (`Z : M.Models ZF`), `I = kp_pair_l (ZF.modelsKP Z)` is the native Kuratowski-pair interpretation, and λ is regular as required in the source. The level `k` is a fixed external finite natural, indexing a separately definable satisfaction predicate, as required in Q7.3. This is not a claim about one truth predicate uniform over all internal (potentially nonstandard) levels. All ordinary formula programs, finite arities, variable assignments, theory chains, model codes, ordinals, and the elementary embedding on the reverse side are internal actual sets. In particular, the object model is not assumed externally well-founded or to have standard ω, and it need not satisfy Choice or Dependent Choice.

The right side expands to the following: for every club `C` on λ, every relation base `(Nbase,Bbase)`, and every fixed designated binary-relation name `d`, there is an infinite cardinal μ in `C` such that, for every vocabulary, every actual μ-indexed increasing sequence of theories with union `T` and each stage having a model of that relation type, `T` has a model of the same relation type. The designated label may be arbitrary; it is fixed together with the truth records, not assumed to be a natural number. Fixing a particular designated label throughout the vocabularies is a coding convention: other labels can be tagged to avoid the designated token, and renamed back without changing semantics. The forward proof even produces an uncountable μ. The infinite cardinal convention is the one used in infinitary logic. The relation type is the isomorphism type of the designated relation on the **union of all sort domains**, not just a selected domain; additional sorts and mixed-sort relations are covered by `SortLogicUnionType.lean` and `SortLogicUnionPullback.lean`. Models with one sort are a special case (`sl_union_single_sort_type_iff_l`).

`CbActualChainCompact` explicitly requires the stage object to be a native function with domain μ, and the union to be equal to `T` in both directions. The earlier frozen-record theorem permits a more general covering relation. The checked `cb_chain_cover_iff_actual_l` converts that formulation back to the exact sequence formulation when μ is infinite: at index i take the union of all strictly earlier stages, intersected with T. Any model at i satisfies this prefix; extensionality gives unique prefix sets, so the new sequence is constructed without choice. Its union is exactly T because μ is a limit ordinal. `SLUnionExactFixedLevelCompact` uses only the actual-sequence formulation.

## Source syntax and semantics correspondence

The formalization uses a normalized tagged set syntax, **not** a literal machine-checked parser for the author's Appendix A bit/tuple encoding. It retains each primitive and its actual typed meaning. The following is the correspondence with the author's presentation; it also explains why the slightly broader formal legality test is sufficient for the question.

| Source operation | Native formalization |
|---|---|
| Sort labels, constants, typed relation/function symbols and individual/relation variables | `SortLogicVocabulary.lean`: actual code, symbol declarations and finite ordinal configuration functions; `SL_full_union_modeltype_d` in `SortLogicUnionType.lean` includes the entire carrier reduct. The model stores nonempty (not necessarily disjoint) sort domains. |
| Equality of named elements, even from different sorts | `SortLogicAtomSemantics.lean`: values read by actual constant and assignment graphs, and equality is object equality. |
| Relation atoms and relation-variable atoms | `SortLogicTypedModels.lean`, `SortLogicAtomSemantics.lean`: actual finite typed tuples and actual relation membership. Relation-variable values comprise every subset of the typed product, not a sampled collection. |
| Function atom `f(x₁,…,xₘ)=y` | `SL_fun_valid_d` in `SortLogicVocabulary.lean`: a typed graph with exactly one full tuple over every permitted input prefix; the same tuple-membership atom therefore has precisely the source function-atom meaning. |
| Negation, infinitary conjunction and disjunction | `RankedWFTruth.lean`, `SortLogicSyntaxGraphs.lean`: actual well-founded syntax rank and full conjunction constituent set. Disjunction is normalized by De Morgan duality, preserving constituent width. |
| Ordinary existential and universal quantification | `SortLogicAssignments.lean`, `SortLogicQueryTables.lean`: every actual variable variant over its permitted values; universal is the negated existential dual. For a relation variable on existing sorts, permitted values are the full power set of the typed tuple set, so ordinary second-order quantification is supported as well. The dissertation's base presentation uses `L(Q_WF)` and individual quantifiers. |
| Well-foundedness quantifier | `SortLogicWFVariants.lean`, `RankedWFTruth.lean`: actual simultaneous two-variable variants, the real relation of resulting value pairs, and the test that every nonempty internal subset has a relation-minimal element. This is internal well-foundedness, not an external `WellFounded` assumption. |
| New-sort quantification | `SortLogicExpansions.lean`, `SortLogicActualExpansion.lean`: an arbitrary new domain assignment for **all** sort labels in the relation variable's finite configuration, keeping old domains and symbol interpretations unchanged and allowing domain overlaps. Quantification is over these actual set-coded extensions and typed extending variable assignments. The relation variable may receive any subset of the complete new typed tuple space. Universal sort quantification is the negation dual. |
| Finite sort-alternation levels and Boolean closure | `SortLogicRankedSemantics.lean`, `SortLogicActualSatisfaction.lean`: each additional sort transition invokes the separately constructed lower-level satisfaction definition; the Boolean/ordinary/WF evaluation at each level is true native ranked recursion. Thus the source finite alternating prefix with its infinitary Boolean combinations is included, with exactly the fixed level bound. |

For a set of source formulas the finitely coded subformula supports and their variable occurrences form a set; take the variable-declaration registries on that entire set. Adding an unused declaration does not change a sentence's semantics. Source dual operators normalize to negation and the corresponding existential/conjunction, and the author's atomic function syntax already has an explicit result variable, so no unbounded term language is needed. Where an assignment extension gives additional values irrelevant to a closed subformula, restricting it to the occurring variables does not change its value; the transition includes every actual permitted value of the bound relation. The source imposes stricter grammar conditions (a finite initial sort set, proper typed variable occurrences, fresh sorts, restricted placement of sort quantifiers, fixed alternating prefixes, and genuine closed sentences). The test `SL_legal_raw_d` is deliberately a **weaker grammar restriction**: actual child-closed support, the correct name and finite argument conditions, and injective constituent-width bounds. The main forward proof is consequently stronger than necessary, and applies to every normalized source sentence. It does not claim to recognize exactly the author's particular syntactic fragment or to machine-check each of the Appendix A encoding conversions. The reverse direction, by contrast, uses only actual closed ordinary first-order sentences and the explicit ordinal-defining infinitary clauses with β < μ. Those clauses are in the author's ordinary infinitary sublogic, hence in every fixed sort level. The two directions therefore bracket the exact source logic, rather than proving only a restricted fragment in the forward direction.

## Mathematical proof layers

- `ClubBerkeleyParameters`, `ClubBerkeleyFrozenRecords`, `ClubBerkeleyTableConstruction`, `ClubBerkeleyBadFamilies` and `ClubBerkeleyFixedParameterCompactness`: actual internal Collection/Replacement and Separation produce bounded true type/satisfaction records; an elementary self-map fixes them and the designated label. The image-stage proof finds one actual model of the image theory without assuming the ambient transitive target knows higher-sort truth.
- `SortLogic*` syntax, assignment, truth and world modules: actual model pullback along the elementary renaming, preserving domain graphs, constants, relations, functions, all permitted assignments and arbitrary domain expansions. The syntax renaming proves all constituents of small conjunctions are pointwise images, with no extraneous constituents. The actual bounded-level truth relation is preserved by internal ranked bisimulation. `sl_club_berkeley_union_forward_l` discharges the generic pullback law, rather than leaving it as an input assumption.
- `ClubBerkeleyOrdinalDiagram`, `ClubBerkeleyOrdinalSyntax`, `SortLogicNativeFOL*`, `SortLogicOrdinaryLegal`, and `SortLogicDiagramTranslation`: translate the complete internal elementary diagram and the explicit ordinal clauses into actual ordinary source syntax. The signed FOL translation works for every internal formula code and finite variable prefix, including nonstandard codes. Native Separation and Collection produce the full actual theory chain. The local models live in the original set; satisfaction in the single union model transports through its actual reduct isomorphism, giving an actual elementary self-map with critical point exactly μ. The proof does not invoke the converse of source Theorem 4.9 as an unproved axiom.
- `SortLogicUnionSourceCoding`, `SortLogicClubBerkeleyUnionReverse`, and the final endpoint combine both directions; the fixed finite numeric syntax tags are proved to exist in any ambient ZF model.

No `sorry`, custom axiom, assumed regularity of the object model beyond the source hypotheses, or assumed source compactness/renaming result is used in the endpoint.

## Dependencies and strict replay

- Lean v4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
- [YesMetaZFC](https://github.com/lanxinge/YesMetaZFC), pinned commit `fdf328e5e071457225cbe981b98f7091b7e341b5`.
- No Mathlib dependency.

This directory is a self-contained frozen copy of the 76-module import closure (including reused native arithmetic and truth infrastructure). Do not mix the `.olean` files with previously built intermediate versions. With the exact pinned dependency built in a Lake environment, the following can run from this directory; `BASE_LEAN_PATH` may instead be taken from the other Lake project containing the exact built dependency.

```sh
set -eu
SRC="$(pwd)"
BASE_LEAN_PATH="$(lake env printenv LEAN_PATH)"
OUT="$(mktemp -d)"
export LEAN_PATH="$OUT:$BASE_LEAN_PATH"
sha256sum -c SHA256SUMS
while IFS= read -r f; do
  lean --trust=0 -DwarningAsError=true -R "$SRC" \
    -o "$OUT/$f.olean" "$SRC/$f.lean"
done < BUILD_ORDER.txt
```

The complete order was replayed in a fresh directory, with every one of the 76 modules passing strict compilation. The final axiom list is exactly `propext`, `Classical.choice`, `Quot.sound`. In particular Lean's host-level `Classical.choice` is not Choice in the arbitrary object ZF model.

## Independent kernel replay

Keep the `OUT` and `LEAN_PATH` of the strict replay. With `leanexport` and `nanoda_bin` for this toolchain on PATH:

```sh
leanexport SortLogicClubBerkeleyQuestion7_3 -- \
  YesMetaZFC.SetTheory.Internal.question7_3_full_carrier > "$OUT/theorem.ndjson"
cat > "$OUT/nanoda.json" <<JSON
{"export_file_path":"$OUT/theorem.ndjson","permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"pp_to_stdout":true,"pp_declars":[],"print_success_message":true}
JSON
nanoda_bin "$OUT/nanoda.json"
sha256sum "$OUT/theorem.ndjson"
```

The independent kernel checked **5,624 declarations with no errors**, accepting exactly the three standard axioms. Export SHA-256: `34bfe4d2d5f7cd43cdadb218136a120ec2cab4396f2775a53d79e4bb6e074496`. The source manifest `SHA256SUMS` has SHA-256 `f6d8d16a096aa8d4d218b525150c0636dd261398be7f91d23f3b6495b2a50482`. The endpoint source SHA-256 is `bbf56afffd22a0b0a38ba6b4940303aa5a09c5986f0ed935257be1effd980ceb`. Serialization differences in exports from different tool builds need not indicate a change in mathematical content.
