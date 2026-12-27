# Ground admission of the orbit-sequence name

`KYGroundOrbitReplacement` uses the internal Separation and Replacement
schemas of a transitive ground. A single formula, evaluated on each
natural-number code and ground parameters, cuts out the root entries.
The predicate specifying the exact cut is itself represented by a finite
membership formula. Replacement therefore collects all of the resulting
root entries as one ground set, not as an assumed external ω sequence.

`KYGroundOrbitAdmission` identifies these entries with the actual
`orbitSeqName` and applies the syntax decoder. The theorem retains
uniform internal definability of the specific guarded filtering predicate,
its ground parameter codes, and the check-name code assignment as
inputs. Ground ZF alone has not been shown to provide this forcing
definability and coding for the particular measurable model.

Both files were checked with Lean 4.36.0 in strict mode.
