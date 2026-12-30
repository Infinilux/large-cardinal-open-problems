# The antisymmetric kernel of every weak Leibniz bimodule is invariant

Source: Feldvoss–Wagemann, [arXiv:2411.01044](https://arxiv.org/abs/2411.01044), discussion after Proposition 3.7 (PDF p. 12), and Remark 4.1. The first asks whether the antisymmetric kernel is invariant under the right action. Affirmative over any field and in all dimensions.

Let L be a left Leibniz algebra and M a weak Leibniz bimodule. Write ℓ_x(m)=x·m and r_x(m)=m·x. The two weak identities (LLM),(LML) are

    [ℓ_y,ℓ_x]=ℓ_{yx},      [ℓ_y,r_x]=r_{yx}.

Put C_x=ℓ_x+r_x and M₀=sum_{x∈L} im C_x, the antisymmetric kernel. Then [ℓ_y,C_x]=C_{yx}, hence

    ℓ_y C_x m = C_x ℓ_y m + C_{yx}m ∈ M₀.

So M₀ is invariant under every left action, as the source already observes. But r_y=C_y−ℓ_y. By definition the image of C_y on *all of M* is contained in M₀, so in particular C_y preserves M₀. Subtracting the invariant left action proves r_y(M₀)⊆M₀. No third identity (MLL) is used. Thus M₀ is always a weak subbimodule, even though its right action need not vanish.

Consequently for any two weak bimodules M,N the space T₀=M₀⊗N^L+M^L⊗N₀ is a weak subbimodule of their tensor product: Lemma 3.8 proves invariance of right-action image spans M^L,N^L, the present argument proves invariance of the remaining factors, and the diagonal tensor actions preserve their tensor products and sums. Hence the T₀-truncated quotient from Remark 4.1 is well-defined as a weak bimodule also in this generality. We do not assert it automatically satisfies the ordinary third bimodule identity for weak inputs.

This resolves the right-invariance question and its indicated consequence. External review pending.
