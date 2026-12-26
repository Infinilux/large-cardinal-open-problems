# Every finite-dimensional algebra embeds in a finite strict magma algebra

Source: Kaygorodov–Khudoyberdiyev–Yusupov, [arXiv:2612.38449](https://arxiv.org/abs/2612.38449), Question 7. This gives an affirmative answer, with a single universal finite magma for each dimension. No associativity, commutativity, or unit is required of the starting algebra.

**Theorem.** For every field K and positive integer n there is a finite magma S_n of size n(n³+1)+1 whose K-linear magma algebra contains an isomorphic copy of every n-dimensional K-algebra.

**Proof.** Put Λ={0} ⊔ [n]³. Define an auxiliary vector space B with basis g_{i,α}, i∈[n], α∈Λ. Give it the bilinear multiplication
```
g_{i,α} g_{j,β} = g_{k,β}   if α=(i,j,k);
                   0         otherwise.
```
It has only basis-vector or zero products, and is independent of the target algebra.

Let A have basis e_1,…,e_n and structure constants e_i e_j=Σ_k c_{ijk}e_k. Write c_0=1 and c_α=c_{ijk} for α=(i,j,k). Define
```
ι(e_i)=Σ_{α∈Λ} c_α g_{i,α}.
```
The coordinates g_{i,0} prove injectivity. Direct expansion gives
```
ι(e_i)ι(e_j)
 = Σ_{k,β} c_{ijk} c_β g_{k,β}
 = Σ_k c_{ijk} ι(e_k)
 = ι(e_i e_j).
```
Thus A embeds into B.

To eliminate zero products, take the set S_n of all labels g_{i,α} and one new absorbing label z. In S_n a previously nonzero basis product stays unchanged and every zero product is replaced by z; z times any label, on either side, is z. The linear map B→K[S_n] given by g↦g−z is injective by its g-coordinates. Since (g−z)(h−z)=gh−z when the product in K[S_n] is a basis vector, this map respects every nonzero product of B; if the old product was zero then gh=z and the result is zero. Bilinearity completes the proof. This holds also in positive characteristic. For n=0 the zero algebra embeds trivially.

The construction establishes the embedding claim even for all fields and gives a dimension-only bound for strict (hence also weighted) magma hosts. It does **not** imply a same-dimensional orbit degeneration: changing ambient dimension makes that inference invalid. The distinction matters for the source's Question 10, treated separately in [the degeneration note](ExactDimensionsAndDegenerationObstructions.md).

Status: complete independent paper proof for the stated embedding question; prior-answer searches found no matching result, but external review and formalization remain pending.
