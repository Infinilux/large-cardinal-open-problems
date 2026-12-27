# Internal graph of the actual positive rank ultrapower

`actual_mathlib_coded_ZF` uses the actual W satisfying the checked ZF
presentation. It derives the ordinary W set operations needed for the
bounded quotient, produces the local Mostowski collapse through internal
ZF recursion, and uses the actual rank domain to get an internal bound
for the relevant representatives. It then constructs a transitive
target set and a Kuratowski graph belonging to W for the same
elementary critical ultrapower restriction.

This removes independent assumptions that a W-coded collapse or the
final embedding graph exists. The theorem still requires the admitted
rank object and the supporting lift, seed/measure, genericity, and
name-code inputs for the concrete symmetric model. It must not be read
as the relative-consistency statement of Q4.2.
