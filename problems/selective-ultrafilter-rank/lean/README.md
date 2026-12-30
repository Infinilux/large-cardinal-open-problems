# Formalization of Question 3.21

Source: David Fernández-Bretón, J. Navarro-Castillo and J. Soria-Rojas,
*Q-points, selective ultrafilters, and idempotents, with an application to
choiceless set theory*, [arXiv:2412.13499v2](https://arxiv.org/html/2412.13499v2),
§3, [Question 3.21](https://arxiv.org/html/2412.13499v2#S3.SS3),
J. London Math. Soc. **112** (2025), e70249,
[DOI 10.1112/jlms.70249](https://doi.org/10.1112/jlms.70249).
Definitions 3.7 and 3.9 give the cumulative hierarchy and rank,
respectively. The introduction explicitly identifies selectivity of
nonprincipal ultrafilters with the Ramsey property for binary pair
colourings. Ordered index pairs (i<j) encode unordered pairs, giving
the equivalent predicate `Selective` used here.

**Final endpoint:** `SelectiveRank.question3_21_source` in
`SelectiveRankSource.lean`.

For an actual selective `Ultrafilter ℕ` and any two actual members of
its generated class, the theorem gives

$$
\rho_p(u+v)=\rho_p(v)+\rho_p(u).
$$

The addition on the left is Mathlib's Čech–Stone ultrafilter addition;
the right uses Mathlib's ordinary (not natural) ordinal addition.
The following are proved, rather than postulated:

1. `SelectiveLimits.lean`: actual ultrafilter bind and the unique
   limit of two injective-on-a-large-set sequences modulo the selective
   ultrafilter (the source's Theorem 3.6).
2. `SelectiveHierarchy.lean`: set-sized countably branching
   well-founded derivation trees, ordinal heights, and all recursion
   equations for the source's cumulative hierarchy. Minimal height is
   the entry rank. The rank of the limit of a large-set-injective
   sequence of generated ultrafilters is the supremum of the successor
   ranks on an actual large set.
3. `SelectiveRankAddition.lean`: actual pushforwards, closure of the
   generated class under the Fubini sum, and a joint transfinite
   induction proving the addition formula and right cancellation.
4. `SelectiveRankSource.lean`: verifies all heights are below
   `ω₁`, the class stabilizes there, and the ordinal rank is exactly
   least entry rank in Definition 3.9. Identifies the sum with
   Mathlib's actual `Ultrafilter.add`.

Thus no application of the source's Corollary 3.17 is an assumed law.
The result answers Q3.21 only, not the subsequent Blass conjecture.

## Reproduction

Lean **4.36.0**, Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
With that Mathlib checkout and its cached compiled dependencies:

```sh
cd /path/to/mathlib
SRC=/absolute/path/to/problems/selective-ultrafilter-rank/lean
OUT=$(mktemp -d)
export LEAN_PATH="$OUT:$(pwd)/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)"
for m in SelectiveLimits SelectiveHierarchy SelectiveRankAddition SelectiveRankSource; do
  lean --trust=0 -DwarningAsError=true -R "$SRC" -o "$OUT/$m.olean" "$SRC/$m.lean"
done
leanexport SelectiveRankSource -- SelectiveRank.question3_21_source > "$OUT/theorem.ndjson"
```

The standard Lean logical dependencies are `propext`,
`Classical.choice` and `Quot.sound`. The result is in classical
mathematics (ZFC); it does not claim choice-free derivation of the
source theorem. No custom axioms, `sorry`, or assumed characterization
of rank are used. Verify the export using Nanoda with those three
standard permitted axioms and unpermitted-axiom hard errors enabled.

**Verification:** all four source modules rebuilt from an empty output
folder with `--trust=0 -DwarningAsError=true`; final theorem reported
only the three standard axioms. Independent Nanoda checked 8,328
transitive declarations from the exported final theorem with no errors.
