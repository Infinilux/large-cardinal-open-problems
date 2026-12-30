# Finiteness of the two-parameter pseudopower spectrum below the first infinitely many successor blocks

**Candidate scoped paper proof.** This gives an unconditional ZFC positive answer to the first nontrivial cofinality case expressly identified in Todd Eisworth, *The Pseudopower Dichotomy*, JSL 88 (2023), 1655–1681, §7.4 Question 2 (equation 7.4.1), and extends it through every regular cofinality below `aleph_{omega^2}`. The unrestricted Question 2 is not asserted to be solved. The separately formulated representability question in the next sentence of §7.4 and the full identity of §7.5 Question 3 are not claimed.

- [Published original, DOI 10.1017/jsl.2023.1](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/pseudopower-dichotomy/F625A332CFCF3BEEAE39AA5A16E31178)
- [arXiv:2101.12687v2](https://arxiv.org/abs/2101.12687)
- [Published §7.4–7.5, PDF p.26](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F625A332CFCF3BEEAE39AA5A16E31178/S0022481223000014a.pdf/the-pseudopower-dichotomy.pdf#page=26)

## 1. The statement

For a singular cardinal `mu`, put `nu=cf(mu)`. For regular cardinals satisfying

```
aleph_0 <= sigma <= nu < theta < mu
```

write

```
F(theta,sigma) = pp_{Gamma(theta,sigma)}(mu).
a(sigma)       = pp_{Gamma(sigma)}(mu)
               = pp_{Gamma(nu^+,sigma)}(mu).
```

These are exactly the author's pseudopower notations: the first parameter bounds the size of the domain of the representing reduced product strictly from above, and the second is the completeness of its ideal; `Gamma(sigma)` is shorthand for `Gamma(cf(mu)^+,sigma)` in this fixed-`mu` notation.

**Theorem.** Let `nu<aleph_{omega^2}`. Then

```
{ F(theta,sigma) : aleph_0 <= sigma=cf(sigma) <= nu
                   < theta=cf(theta) < mu }
```

is finite.

More generally, it is finite whenever the regular cardinals in `[aleph_0,nu]` meet only finitely many finite-successor equivalence classes. Two infinite cardinals are in the same such class if the larger is obtained from the smaller by finitely many successive cardinal successors. In general, if their number of classes is an infinite cardinal `b`, the displayed spectrum has size at most `b`.

The first nontrivial case named in Question 2 is `nu=aleph_{omega+1}`. At this cofinality there are just two classes: the finite-index infinite alephs and the single regular cardinal `aleph_{omega+1}`. The singular `aleph_omega` is not among the admissible completeness parameters. No large-cardinal or GCH assumption is used.

## 2. The only PCF inputs

We use exactly two published results of the source.

1. **Corollary 5.2.2, (5.2.7).** If `sigma` and `theta` are regular and `sigma^{+n} <= nu < theta < mu`, where `n<omega`, then
   ```
   F(theta,sigma) = a(sigma) + F(theta,sigma^{+n}).
   ```
   In particular the equality is available separately for every pair of regular completeness parameters at a finite-successor distance, whenever both are at most `nu` and with no extra restriction on the regular `theta` beyond `nu<theta<mu`. This is a statement of the published corollary, not an extrapolation at a limit of successor cardinals.
2. **Theorem 5.3.1 (Gitik–Shelah).** For each fixed regular `sigma <= nu`, the set of values of `F(theta,sigma)` as the regular `theta` ranges over `(nu,mu)` is finite.

In addition, directly from the definitions, `a(sigma)` is non-increasing with increasing regular `sigma`: requiring an ideal to be more complete cannot add possible representations. Also `a(sigma) <= F(theta,sigma)`, because `theta >= nu^+` and the first parameter gives an inclusive enlargement of the permitted class of domains. We will use both elementary monotonicities explicitly.

## 3. The uniform row reduction

First, the set `R` of all values `a(sigma)`, for regular `sigma <= nu`, is finite. Indeed, if a non-increasing ordinal-valued function on a well-ordered domain had infinitely many distinct values, recursively choosing the least index where the value strictly decreases would produce an infinite strictly decreasing sequence of ordinals. This is impossible. No uniform bound on the finite length of that decreasing sequence is assumed.

Partition the admissible regular completeness parameters according to the pair

```
(finite-successor equivalence class of sigma, a(sigma)).
```

For each nonempty part `D`, let `sigma_D` be its least member. By the definition of its equivalence class, for every `sigma in D` there is a finite `n` such that

```
sigma = sigma_D^{+n},      a(sigma) = a(sigma_D).
```

If `sigma=sigma_D`, the reduction below is tautological. Otherwise, fix any regular `theta` with `nu<theta<mu`. The exact hypotheses of Corollary 5.2.2 hold: `sigma_D` and `theta` are regular, and `sigma_D^{+n}=sigma<=nu<theta<mu`. Consequently

```
F(theta,sigma_D)
  = a(sigma_D) + F(theta,sigma)
  = a(sigma) + F(theta,sigma)
  = F(theta,sigma).
```

The last equality uses `a(sigma)<=F(theta,sigma)` and addition of infinite cardinals. Thus each entire nonempty part D can be replaced by its single representative `sigma_D`, **uniformly in every admissible theta**. This is stronger than separate finiteness of the two parameters, which by itself would not justify finiteness of a two-dimensional spectrum.

By Theorem 5.3.1, each representative row has a finite spectrum. If the number of finite-successor classes is finite, there are only finitely many parts D because R is finite. Hence the entire two-parameter spectrum is a finite union of finite sets. If there are infinitely many classes, say b, there are at most b times |R|=b parts, each contributing a finite set; their union has cardinality at most b. This proves the general claim.

## 4. Application to the cofinality range

If `nu<aleph_{omega^2}`, then `nu=aleph_alpha` for some `alpha<omega^2`. Write `alpha=omega*m+n` for finite ordinals `m,n`. Every infinite cardinal at most `nu` has aleph index in one of the finitely many ordinal blocks

```
[omega*j, omega*(j+1))   (j<=m).
```

All cardinals in each block differ by finitely many cardinal successors. Intersecting with the regulars only decreases the number of classes. Therefore the hypothesis of the general claim holds. Notice that `aleph_{omega^2}` itself is singular, so it could not occur as the regular `nu=cf(mu)` in any event.

In particular, when `nu=aleph_{omega+1}`, it suffices to take one representative for each distinct a-value among the finite-index regular alephs, together with the final regular parameter `aleph_{omega+1}`. The source explicitly identifies this as its first interesting case. The proof above resolves that case and, without changing the argument, all finitely many successor blocks.

## 5. Scope and the remaining gap

The proof uses the source's finite-successor formula only within a block. It does **not** identify distinct blocks or infer uniform finiteness from row/column monotonicity alone. If there are infinitely many successor blocks, the bound by their cardinality need not be finite. The unrestricted Q2 remains open from this argument. Also, no implication is claimed from representability for all finite completeness parameters to representability for their singular-limit successor, which is the stronger specific issue mentioned after Question 2.

This is a ZFC consequence of published PCF theorems, not a construction conditional on the failure of SCH or the existence of a particular large cardinal. It handles precisely singular-cardinal pseudopowers appearing in the source, including arbitrary large violations of SCH in the displayed range.

**Prior-answer check (bounded, 2026-12-30):** the published JSL article retains the exact general question and explicitly singles out cofinality `aleph_{omega+1}`, contrasting it with the previously established finite-index case. Direct targeted searches for the title plus Question 2, its first nontrivial cofinality, and finite-successor spectrum returned the original paper, not a later direct resolution. We will credit immediately any source establishing the same scoped consequence. The repository's current checked-out main 021f19a has no file answering this question (the Lücke PCF-boundary paper concerns a different problem). This is a bounded check, not a global-priority claim.


**Independent check.** A second reader verified the exact hypotheses of Corollary 5.2.2 and Theorem 5.3.1 against arXiv v2 and the first cofinality singled out in §7.4. The bounded targeted follow-up search, including an indexed Hexagon search, did not identify a prior explicit solution of this scoped case. This is not independent human review or a claim of priority.


[Covering-gap supplement](CoveringGapSupplement.md): this extends the finiteness conclusion to any cofinality with finitely many specified large covering gaps, in particular under GCH below the cofinality or at finite successors of a strong limit. General Q2 remains open.
