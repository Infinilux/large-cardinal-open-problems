# Lean formalization status

This directory contains pieces of the paper proof in
[UniformSupportConstruction.md](../paper/UniformSupportConstruction.md).
**The end-to-end Q4.1 and Q4.2 statements are not yet formalized.**

| Paper step | Lean entry point | Scope |
| --- | --- | --- |
| §2 | `UniformSupportTail.lean` | Uniform block-kernel filter, pullback for the factored product, coding bound, and construction of an ordinal-enumerated generic filter |
| §3 | `UniformSupportChoice.lean` | Construction of a supported choice graph on a measure-large domain, given appropriate name/forcing inputs |
| §3 | `InternalLos.lean` | Łoś's theorem and diagonal elementarity for the quotient of **model-admitted** functions |
| §4 | `KYLocalCohen.lean`, `KYEastonCohen.lean` | Cardinal-bounded partial bits, Easton support, and transposition contradiction with explicit forcing-semantics inputs |
| §5 | `UniformNameGluing.lean`, `HighCoordinateObstruction.lean`, `TailElementaryTransfer.lean` | Name restriction and orbit union, high-coordinate obstruction, and first-order transfer from formulas for the tail domain and equality of evaluations |

In particular, a quotient over all ambient Lean functions would not
establish the internal ultrapower in §3. The remaining model-level
work includes the symmetric forcing truth/lifting theorems and their
instantiation on this particular Easton product, plus connecting the
choice and obstruction conclusions in one actual symmetric model.

Use Lean 4.36.0 and Mathlib v4.36.0
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
Compile `KYLocalCohen` before `KYEastonCohen` and
`UniformNameGluing` before `HighCoordinateObstruction`, with the
olean output directory on `LEAN_PATH`.
The source checks use `--trust=0 -DwarningAsError=true`.
