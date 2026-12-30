# A strict bound on Θ in the new derived model under covering

Suhan Li · Preprint v1 · 29 December 2026

[Read the paper](paper/DerivedModelTheta.pdf) · [LaTeX source](paper/DerivedModelTheta.tex) · [Release](https://github.com/Infinilux/xiaoti-kuangzuo/releases/tag/pfa-derived-model-v1)

## Scope

The manuscript gives a proposed proof of the strict bound for the new derived model at a singular limit of Woodin cardinals under the covering property of Viale. Its main PFA application is the case of countable cofinality in [Levinson–Trang–Wilson, Conjecture 1.1(1), v1](https://arxiv.org/pdf/2602.16854#page=2). It removes the non-LSA hypothesis of their Theorem 2.4 and Corollary 2.13. The paper does not settle the conjecture at all cofinalities from PFA alone, or prove that PFA rules out LSA.

The main point to check is Lemma 3.1 on pages 3–4. Two bounded collapse generics supply a fixed target for a reduction. Its name is chosen before varying the source. Sections 5–6 develop preservation and a relative consistency result separating the bound from covering at uncountable cofinality. Appendix A compares two presentations of the symmetric model on sets of derived reals. Appendix B gives direct checks of the P-ideal and strong compactness applications.

## Verification and provenance

This is an unrefereed, primarily AI-generated manuscript. OpenAI Codex was used for mathematical reasoning, reconstructing the proof, developing the extensions, literature searches and writing. Independent human verification and priority are not claimed.

The [partial Lean development at commit 230f324](https://github.com/Infinilux/xiaoti-kuangzuo/tree/230f3243997e1e9c1f422f6c5639b4150ba1d0b2/research-audits/pfa-derived-model-lean) checks implications from abstract inputs. The proof in the paper stands on its own. In particular, the unrestricted `toGround` premise in the companion would apply even to an arbitrary constant family. The paper uses the forcing relation for a specific definition over the ground, as explained in Section 4. A successful Lean build does not certify the full set-theoretic result.

## Build

Run these commands in the `paper` directory. The bibliography is included in the source.

```sh
pdflatex -halt-on-error DerivedModelTheta.tex
pdflatex -halt-on-error DerivedModelTheta.tex
pdflatex -halt-on-error DerivedModelTheta.tex
```

The manuscript and its LaTeX source are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This notice applies only to the manuscript and source in this directory.
