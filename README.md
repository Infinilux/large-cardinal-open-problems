# Large Cardinal Open Problems

A private research collection for narrowly scoped questions in large-cardinal set theory. It preserves source provenance and explicitly distinguishes checked formal proofs, conditional paper arguments, and unresolved problems.

## Index

| Problem | Lean / source | Paper | Status |
|---|---|---|---|
| Goldberg Q5.1 | [Exact original snapshot](problems/goldberg-q5-1/source) | [Paper proof](problems/goldberg-q5-1/source/goldberg-q5-1.md) | Completed in the original repository; no new audit claimed here |
| Goldberg Q5.2 | [Research-branch Lean snapshot](problems/goldberg-q5-2/source) | [Collaborator notes](problems/goldberg-q5-2/source/Q52-Research.md), [independent notes](problems/goldberg-q5-2/independent-paper/GoldbergQ5.2.md) | Open; verified prerequisites and conditional results only |
| Dimonte LD-algebras beyond I0 | [Lean core](problems/dimonte-ld/lean) | [Paper proof and open questions](problems/dimonte-ld/paper) | First inequality paper proof; second inequality existential forked-game paper proof candidate, both abstract Lean cores checked (empty axiom audits); freeness open |

## Provenance and non-destructive migration

- Q5.1: [Infinilux/goldberg-q5-1 main at 988b4c1](https://github.com/Infinilux/goldberg-q5-1/commit/988b4c1350d4914679aff3990f533614d44fd081).
- Q5.2 Lean and collaborator papers: [research/q5-2 at 3f7b78f](https://github.com/Infinilux/goldberg-q5-1/commit/3f7b78fcf67a2fb8b3a4565cc50454a91ff739ad).
- Independent Q5.2 paper: [rank-berkeley-countable-tests at 663b73e](https://github.com/Infinilux/rank-berkeley-countable-tests/commit/663b73e003a67f837b429deae0e0639f131c9da9), file GoldbergQ5.2.md only.
- Both original repositories and their histories remain unchanged. Source snapshots are copied as tracked files, without Git metadata or build caches. Existing original authorship and dependency notices are retained; this repository does not relicense upstream material.
- Imported Goldberg snapshots retain their own lakefile, manifest and Lean 4.36.0 toolchain. Run each original project's checks in its source directory. Migration does not claim a fresh compile.

The repository is private; do not treat unpublished proofs or research notes as completed results.
