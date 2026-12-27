# Exact list strong rainbow connection of the ten-rim wheel

**Lean entry point:** `WheelTen.exact_list_strong_rainbow_number_wheel_ten`
in `WheelTen.lean`.

This is the exact-value refinement in
`adjacent-math/list-rainbow-connection/paper/WheelBounds.md`:
the wheel with a ten-vertex rim and one hub has list strong rainbow
connection number **4**. The general residue-class upper bound in that
note is not formalized here.

The graph has 11 actual vertices and 20 labeled undirected edges:
spokes from the hub to each rim vertex and cyclic edges on `Fin 10`.
The predicate requires, for **every** pair, a graph walk of globally
minimum length whose edge colors are distinct. Upper-bound witnesses
are simple paths of lengths zero, one or two. Lists are arbitrary
finite subsets of an arbitrary color type; the result is not a
finite-palette search.

The proof checks a direct combinatorial Nullstellensatz certificate
on the complement of the squared ten-cycle: the product of the 25
edge-difference factors has coefficient 6 at the exponent vector
`(3,3,3,3,0,3,3,1,3,3)`. The coefficient and the finite graph
facts are computed by Lean's kernel. This avoids importing the
complete multipartite list-coloring classification cited in the
paper. The rim colors are obtained by applying the same coloring
result after the permutation `i ↦ 3i mod 10`; lower-bound
geodesics force every spoke-color class to have size at most 3.

From the project root with Mathlib dependencies cached:

```bash
export PATH="$PWD/lean-next/toolchain/lean-4.36.0-linux/bin:$PATH"
cd lean-next/mathlib4
lake env lean --trust=0 -DwarningAsError=true ../sol-wheel/WheelTen.lean
```

The final line prints the kernel-accepted theorem's axiom dependencies;
no placeholders or native-computation axioms are used.

