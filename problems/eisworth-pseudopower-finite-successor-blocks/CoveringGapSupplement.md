# Supplement: a covering-number bound for the two-parameter pseudopower spectrum

This is a further scoped ZFC result for Eisworth's §7.4 Question 2, complementing the earlier finite-successor-block proof. No complete solution of Question 2 or Question 3 is asserted.

Source: Todd Eisworth, *The Pseudopower Dichotomy*, JSL 88 (2023), 1655–1681, DOI [10.1017/jsl.2023.1](https://doi.org/10.1017/jsl.2023.1), particularly Definitions 1.3.1, 1.4.1–1.4.2, equation (1.4.6), Theorem 5.2.1 equations (5.2.2)–(5.2.3), and Theorem 5.3.1. [Open access article](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/pseudopower-dichotomy/F625A332CFCF3BEEAE39AA5A16E31178); [arXiv:2101.12687v2](https://arxiv.org/abs/2101.12687).

## 1. Result

Let `mu` be singular, let `nu=cf(mu)`, and let

```
S_nu = { rho : rho is an infinite cardinal, rho<nu, and
                there is a regular sigma with aleph_0<=sigma<=rho
                and cov(rho,rho,sigma,2)>=nu }.
```

The parameters here are cardinals; the covering-number convention is exactly Definition 1.3.1 of the source: a family of subsets of `rho` of size less than `rho` must cover each subset of size less than `sigma` by a single member of the family.

**Theorem.** If `S_nu` is finite, then Eisworth's two-parameter spectrum

```
T_mu = { pp_{Gamma(theta,sigma)}(mu) :
         aleph_0<=sigma=cf(sigma)<=nu<theta=cf(theta)<mu }
```

is finite. If `S_nu` is infinite, then `|T_mu|<=|S_nu|`. In particular, failure of the desired finiteness requires infinitely many distinct cardinals in `S_nu`.

This implies the positive answer for every `nu` which is a strong limit cardinal or a finite cardinal successor of a strong limit cardinal, even when there are infinitely many finite-successor blocks of regular completeness parameters below `nu`. It equally implies the positive answer when GCH holds below `nu`. These are separate arithmetic scopes, not assumptions on `mu` being a strong limit.

## 2. Proof

Continue to write

```
F(theta,sigma) = pp_{Gamma(theta,sigma)}(mu)
a(sigma)       = pp_{Gamma(sigma)}(mu)
               = pp_{Gamma(nu^+,sigma)}(mu).
```

As in the earlier proof and by the definitions, `a` is a non-increasing ordinal-valued function of the regular `sigma`, its range R is finite, and `a(sigma)<=F(theta,sigma)` for every pair of permissible parameters.

Use Theorem 5.2.1 of the source in the following restricted instance (the printed theorem also allows τ=ν): for regular `sigma0<tau<nu<theta<mu`, if

```
for every cardinal rho with sigma0<=rho<tau,
    cov(rho,rho,sigma0,2) < nu,
```

then equation (5.2.3) gives

```
F(theta,sigma0) = a(sigma0) + F(theta,tau).
```

We will only use this theorem with `tau<nu`, and therefore handle `sigma=nu` separately at the end.

Partition all the admissible regular `sigma<nu` according to the pair

```
(S_nu intersect sigma, a(sigma)).
```

For each nonempty part D, fix the least parameter `sigma_D` in D. If `sigma_D<sigma` is any other member of D, then

```
S_nu intersect sigma_D = S_nu intersect sigma,
a(sigma_D)=a(sigma).
```

The first of these equalities says that **no** cardinal `rho` in `[sigma_D,sigma)` belongs to `S_nu`. Since `sigma_D` is regular and at most each such `rho`, the defining condition of `S_nu` shows

```
cov(rho,rho,sigma_D,2) < nu
```

for every such `rho`. Thus the hypothesis of Theorem 5.2.1 holds, with `sigma0=sigma_D` and `tau=sigma`, for every regular `theta` in `(nu,mu)`. We obtain

```
F(theta,sigma_D)
  = a(sigma_D) + F(theta,sigma)
  = a(sigma) + F(theta,sigma)
  = F(theta,sigma).
```

The last equality is cardinal addition and the previously noted inequality. The case `sigma=sigma_D` needs no application of the theorem. Hence the part D is represented by one row uniformly at every `theta`.

If `S_nu` has n elements, its initial segments number at most n+1. If `|S_nu|=b` is infinite, its initial segments number at most b (they are indexed by the ordinals at most its order type). Since |R| is finite, the number of representative rows is finite in the first case and at most b in the second. Add the single row `sigma=nu`, which is a valid regular parameter and to which we have not applied the `tau<nu` result. Each representative row has finite range by Theorem 5.3.1 (Gitik–Shelah) of the source. Taking their union proves the two claims about `T_mu`.

## 3. Where large covering gaps can occur

For completeness, these covering gaps can occur only at singular `rho` with a completeness parameter exceeding its cofinality. Indeed, if the regular parameter satisfies `sigma<=cf(rho)`, every set of ordinals below `rho` of size less than `sigma` is bounded there. A cofinal collection of initial segments of `rho` of cardinality `cf(rho)` is consequently a cover, so

```
cov(rho,rho,sigma,2) <= cf(rho) <= rho < nu.
```

In particular no regular `rho` is in `S_nu`. Independently, using all subsets of `rho` of size less than `rho` gives

```
cov(rho,rho,sigma,2) <= 2^rho.
```

So any possible gap must also satisfy `2^rho>=nu`.

If `nu=delta^{+n}` is regular, where `delta` is an infinite strong limit cardinal and `n<omega`, then there is no gap below `delta`: the displayed bound is at most `2^rho<delta<=nu` there. Between `delta` and `nu` are at most n cardinals. Thus `S_nu` is finite and the theorem applies. If `nu` itself is a strong limit, n=0 covers that case. Under GCH below `nu`, the bound `2^rho=rho^+` shows directly that there can be at most one gap, and that only at the immediate predecessor of the regular `nu`, if such a predecessor exists.

Combining this result with the earlier finite-successor-block bound gives two separate cardinality bounds on the spectrum. In the case where both numbers of classes/gaps are infinite, the smaller of those two cardinal bounds is valid. No claim is made that either number must be finite in all models of ZFC. In particular, the unresolved general case still permits infinitely many singular covering gaps.

If S_nu is empty, the source theorem also applies directly with τ=ν and gives the identity in Q3 in this scope; this is an immediate application of the source, not a separately new result.

## 4. Source and scope

This uses only the two already published PCF identities stated in the proof, not the conjectural formula of §7.5. It is a further corollary of the published Theorem 5.2.1 and Theorem 5.3.1, obtained by partitioning completeness parameters according to their finite baseline spectrum and to positions of large covering gaps. It is not a separate numbered open-problem answer and should not be counted again. The independent limitation of the argument is exactly the possible infinitude of both the relevant successor blocks and the large covering gaps.


Independent reader: verified the original hypotheses and both elementary covering bounds; bounded novelty check only, no claim of human peer review.
